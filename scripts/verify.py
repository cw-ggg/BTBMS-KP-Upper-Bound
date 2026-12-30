#!/usr/bin/env python3
"""Strictly rebuild Proof, audit every declaration and replay all root theorems from scratch."""
import argparse
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import subprocess


PROOF = Path('Proof')
BUILD = Path('.build')
OUT = BUILD / 'proof'
CHECK = BUILD / 'verify'
REPLAY = BUILD / 'repos/ptopin/Replay.lean'
UPSTREAM = BUILD / "upstream"
ENTRIES = ('R5TRExtraComplete', 'R5TriLowerLimit', 'R5TriUpper', 'R5TriDepthShortest', 'R5NewClock', 'R5NewLocated', 'R5NewPositionGraph', 'R5NewClockComplete', 'R5AddressFinite', 'R5BandGraph')
# Check the defining module as well as the theorem name. Two depth theorems
# are imported by the entry module, not defined in it.
ROOTS = {
    **{'R5TRExtraComplete.' + n: 'R5TRExtraComplete' for n in
       ('stopsAll', 'perSeed', 'globalWO', 'upper_checked', 'checked_chain', 'upper')},
    **{'R5TriLower.' + n: 'R5TriLowerLimit' for n in
       ('final', 'by_Q', 'cofinal', 'actual', 'stage_inc')},
    **{'R5TriUpper.' + n: 'R5TriUpper' for n in ('source', 'start_iff', 'location', 'child')},
    'R5TriDepth.optimum': 'R5TriDepthShortest',
    'R5TriDepth.plus_optimal': 'R5TriDepthShortest',
    'R5TriDepth.certificate': 'R5TriDepthCheck',
    'R5TriDepth.joint': 'R5TriDepthHigh',
    **{'R5NewClock.' + n: 'R5NewClock' for n in
       ('ordinary', 'bound', 'strict', 'spectrum', 'station', 'each_seed')},
    'R5NewClock.solve': 'R5NewClockSolve',
    'R5NewClock.scheme': 'R5NewClockSolve',
    'R5NewClock.hasW': 'R5NewClockView',
    'R5NewClock.transfer': 'R5NewClockTransfer',
    'R5NewClock.minimum': 'R5NewClockTransfer',
    'R5NewClock.prevent': 'R5NewClockTransfer',
    **{'R5NewLocated.' + n: 'R5NewLocated' for n in
       ('bounds', 'optimum', 'at_Q', 'native', 'corridor', 'plus_optimal', 'joint')},
    'OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition.result': 'R5NewPositionGraph',
    **{'R5NewClock.' + n: 'R5NewClockComplete' for n in
       ('tree_minima', 'first_support', 'first_cut', 'strict_upper', 'ordinary_strict')},
    **{'R5NewClock.' + n: 'R5NewClockReflection' for n in ('alignment', 'good', 'no_obstruction')},
    'R5Address.one': 'R5AddressLength',
    'R5Address.full': 'R5AddressLength',
    'R5Address.next_width': 'R5AddressLength',
    'R5Address.follows': 'R5AddressLength',
    'R5Address.finite': 'R5AddressSearch',
    'R5Address.finish': 'R5AddressSearch',
    'R5Address.strict_test': 'R5AddressSearch',
    'R5Address.ones': 'R5AddressTail',
    'R5Address.tail': 'R5AddressTail',
    'R5Address.final_row': 'R5AddressTail',
    'R5Address.share': 'R5AddressCarry',
    'R5Address.last': 'R5AddressCarry',
    'R5Address.carry': 'R5AddressCarry',
    'R5Address.decrease': 'R5AddressBound',
    'R5Address.count': 'R5AddressBound',
    'R5Address.batch_spec': 'R5AddressRun',
    'R5Address.runs': 'R5AddressRun',
    'R5Address.computes': 'R5AddressRun',
    'R5Address.upgrade_spec': 'R5AddressTotal',
    'R5Address.limit': 'R5AddressTotal',
    'R5Address.shortest': 'R5AddressTotal',
    'R5Address.actual': 'R5AddressTotal',
    'R5Address.iteration': 'R5AddressFinite',
    'R5Address.series': 'R5AddressFinite',
    'R5Address.example_Q': 'R5AddressFinite',
    'R5Pos.lower_parent': 'R5PosSpine',
    'R5Pos.seed_control': 'R5PosDouble',
    'R5Pos.block_return': 'R5PosDouble',
    'R5Pos.seeds_twice': 'R5PosDouble',
    'R5Pos.compare_sh': 'R5PosMove',
    'R5Pos.loop_sh': 'R5PosMove',
    'R5Pos.run_sh': 'R5PosLift',
    'R5Pos.embedding': 'R5PosPrincipal',
    'R5Pos.principal': 'R5PosPrincipal',
    'R5Pos.control_children': 'R5PosOmega',
    'R5Pos.lifted': 'R5PosOmega',
    'R5Pos.control_bound': 'R5PosOmega',
    'R5Pos.times_omega': 'R5PosOmega',
    'R5Pos.Graph.address': 'R5PosGraph',
    'R5Pos.Graph.mp': 'R5PosGraph',
    'R5Pos.Graph.price': 'R5PosGraph',
    'R5Pos.Graph.bounds': 'R5PosGraph',
    'R5Pos.Graph.separation': 'R5PosGraph',
    'R5Pos.Graph.gaps': 'R5PosGraph',
    'R5Pos.Graph.table': 'R5PosGraph',
    'R5Pos.Graph.high': 'R5PosGraph',
    'R5Pos.Graph.live_step': 'R5PosRows',
    'R5Pos.Graph.turns': 'R5PosAddress',
    'R5Pos.Graph.stable_rows': 'R5PosAddress',
    'R5Pos.Graph.prefix_filter': 'R5PosAddress',
    'R5Pos.Tower.handle_std': 'R5PosTower',
    'R5Pos.Tower.handle_read': 'R5PosTower',
    'R5Pos.Tower.even_bound': 'R5PosTower',
    'R5Pos.Tower.steps': 'R5PosTower',
    'R5Pos.Tower.handle_bound': 'R5PosTower',
    'R5Pos.Tower.times_omega_pow_omega': 'R5PosTower',
    'R5Pos.TowerGraph.address': 'R5PosTowerGraph',
    'R5Pos.TowerGraph.reached': 'R5PosTowerGraph',
    'R5Pos.TowerGraph.price': 'R5PosTowerGraph',
    'R5Pos.TowerGraph.bound': 'R5PosTowerGraph',
    'R5Pos.TowerGraph.U_path': 'R5PosTowerGraph',
    'R5Pos.TowerGraph.P_path': 'R5PosTowerGraph',
    'R5Pos.TowerGraph.windows': 'R5PosTowerGraph',
    'R5Pos.Window.below': 'R5PosWindow',
    'R5Pos.Window.upper': 'R5PosWindow',
    'R5Pos.Window.unified': 'R5PosWindow',
    'R5Pos.Window.seven': 'R5PosWindow',
    'R5Pos.Deep.strip_props': 'R5PosDeepBlock',
    'R5Pos.Deep.loop_live': 'R5PosDeepBlock',
    'R5Pos.Deep.loop_empty': 'R5PosDeepBlock',
    'R5Pos.Deep.splice_ext': 'R5PosDeepStep',
    'R5Pos.Deep.live_step': 'R5PosDeepStep',
    'R5Pos.Deep.even_step': 'R5PosDeepStep',
    'R5Pos.Deep.rep_read_any': 'R5PosDeepRep',
    'R5Pos.Deep.mark_bound': 'R5PosDeepRep',
    'R5Pos.Deep.limit_eq': 'R5PosDeepPower',
    'R5Pos.Deep.succ_le': 'R5PosDeepPower',
    'R5Pos.Deep.power': 'R5PosDeepPower',
    'R5Pos.Deep.seed_image': 'R5PosDeepEpsilon',
    'R5Pos.Deep.seed_bound': 'R5PosDeepEpsilon',
    'R5Pos.Deep.mixed': 'R5PosDeepEpsilon',
    'R5Pos.Deep.principal_mul': 'R5PosDeepEpsilon',
    'R5Pos.Deep.omega_power': 'R5PosDeepEpsilon',
    'R5Pos.Deep.epsilon': 'R5PosDeepEpsilon',
    'R5Pos.Deep.seq_cols': 'R5PosDeepDouble',
    'R5Pos.Deep.pair_read_any': 'R5PosDeepDouble',
    'R5Pos.Deep.pair_bound': 'R5PosDeepNext',
    'R5Pos.Deep.next': 'R5PosDeepNext',
    'R5Pos.Deep.handlePair_std': 'R5PosDeepLimit',
    'R5Pos.Deep.handlePair_read': 'R5PosDeepLimit',
    'R5Pos.Deep.handlePair_bound': 'R5PosDeepLimit',
    'R5Pos.Deep.next_limit': 'R5PosDeepLimit',
    'R5Pos.DeepGraph.addresses': 'R5PosDeepGraph',
    'R5Pos.DeepGraph.after_path': 'R5PosDeepGraph',
    'R5Pos.DeepGraph.peak_path': 'R5PosDeepGraph',
    'R5Pos.DeepGraph.gap': 'R5PosDeepGraph',
    'R5Pos.DeepGraph.bounds': 'R5PosDeepGraph',
    'R5Pos.DeepGraph.peakU': 'R5PosDeepGraph',
    'R5Pos.DeepGraph.peakP': 'R5PosDeepGraph',
    'R5Pos.DeepGraph.gaps': 'R5PosDeepGraph',
    'R5Pos.DeepGraph.eight': 'R5PosDeepGraph',
    'R5Pos.DeepGraph.upper': 'R5PosDeepGraph',
    'R5Pos.DeepGraph.seven': 'R5PosDeepGraph',
    'R5Pos.DeepGraph.barrier': 'R5PosDeepGraph',
    'R5Pos.DeepGraph.terminal': 'R5PosDeepGraph',
    'R5Pos.DeepGraph.turn': 'R5PosDeepGraph',
    'R5Band.identity': 'R5BandShift',
    'R5Band.initial': 'R5BandShift',
    'R5Band.trunk_path': 'R5BandShift',
    'R5Band.actual': 'R5BandShift',
    'R5Band.reached': 'R5BandShift',
    'R5Band.join': 'R5BandShift',
    'R5Band.cofinal': 'R5BandShift',
    'R5Band.inside': 'R5BandShift',
    'R5Band.reserve': 'R5BandSeries',
    'R5Band.basic': 'R5BandSeries',
    'R5Band.slide_lift': 'R5BandSeries',
    'R5Band.series_next': 'R5BandSeries',
    'R5Band.stepped': 'R5BandSeries',
    'R5Band.wrapped': 'R5BandSeries',
    'R5Band.wrap_le': 'R5BandSeries',
    'R5Band.upgrade': 'R5BandSeries',
    'R5Band.stages_bound': 'R5BandSeries',
    'R5Band.low': 'R5BandSeries',
    'R5Band.floor_bound': 'R5BandSeries',
    'R5Band.address': 'R5BandLimit',
    'R5Band.high_path': 'R5BandLimit',
    'R5Band.stage_eq': 'R5BandLimit',
    'R5Band.child': 'R5BandLimit',
    'R5Band.below': 'R5BandLimit',
    'R5Band.above': 'R5BandGraph',
    'R5Band.bound': 'R5BandGraph',
    'R5Band.before': 'R5BandGraph',
}
STRICT = ["-j2", "-DElab.async=false", "-DwarningAsError=true"]

EXTERNAL = {'Mathlib', 'ConstructibleUniverse', 'YesMetaZFC', 'Batteries', 'Aesop',
            'Qq', 'ImportGraph', 'Plausible', 'ProofWidgets', 'LeanSearchClient', 'Cli'}

# Only these compiler-generated partial implementations may be omitted by
# Replay.lean. No exceptions are made in the root proof closures.
HELPERS = {
    'ArithEdge': ['R3Logic.Data.exec'],
    'OrdinalBridge.KCheck.KCheck': ['KCheck.fields', 'KCheck.physical'],
    'QBase': ['KCheck.QB.chain'],
    'R4ForestF5': ['R4Forest.indices', 'R4Forest.liftChain'],
    'R4ForestQB': ['_private.R4ForestQB.0.R4Forest.' + n for n in
                   ('count', 'depth', 'depthCol', 'depthCols', 'lastMap', 'put')],
    'R4LogicMatrix': ['R4Logic.run'],
    'R4ValidityCode': ['R4Validity.enc'],
    'R5WCodeBase': ['R5WCode.ec', 'R5WCode.cc', 'R5WCode.unpack'],
    'R5UpperKernelRead': ['R5UpperKernel.groups'],
    'R5UpperKernelWrite': ['R5UpperKernel.emit'],
    'Ferry': ['OrdinalBridge.TbmsLower.Higher.Multi.Further.Ferry.repeatRows'],
    'FerryGrid': ['OrdinalBridge.TbmsLower.Higher.Multi.Further.Ferry.ribbon'],
    'Grammar': ['QB.Safe', 'QB.blocks', 'QB.rows', 'QB.times'],
    'OrdinalBridge.Beyond': ['OrdinalBridge.TbmsLower.Beyond.Val', 'OrdinalBridge.TbmsLower.Beyond.stage'],
    'OrdinalBridge.Cap.Bundle': ['OrdinalBridge.TbmsLower.Higher.Multi.Reach.bare'],
    'OrdinalBridge.Cap.BundleCopy': ['OrdinalBridge.TbmsLower.Higher.Multi.Reach.runRows'],
    'OrdinalBridge.Cap.Chain': ['OrdinalBridge.TbmsLower.Higher.Multi.Forest.chain'],
    'OrdinalBridge.Cap.Cross': ['OrdinalBridge.TbmsLower.Higher.Multi.Reach.Cross.repeatRows'],
    'OrdinalBridge.Cap.Deck': [
        'OrdinalBridge.TbmsLower.Higher.Multi.More.Deck.packet',
        'OrdinalBridge.TbmsLower.Higher.Multi.More.Deck.runDeck',
    ],
    'OrdinalBridge.Cap.Fruit': [
        'OrdinalBridge.TbmsLower.Higher.Multi.More.body',
        'OrdinalBridge.TbmsLower.Higher.Multi.More.mass',
        'OrdinalBridge.TbmsLower.Higher.Multi.More.span',
        'OrdinalBridge.TbmsLower.Higher.Multi.More.stream',
    ],
    'OrdinalBridge.Cap.Marked': ['OrdinalBridge.TbmsLower.Higher.Multi.Marked.ladder'],
    'OrdinalBridge.Cap.Twin': ['OrdinalBridge.TbmsLower.Higher.Multi.Next.Twin.blocks'],
    'OrdinalBridge.Cap.Upper': ['OrdinalBridge.TbmsLower.Higher.Multi.Next.Upper.raw'],
    'OrdinalBridge.Capacity': ['OrdinalBridge.Graft.weight', 'OrdinalBridge.Graft.write'],
    'OrdinalBridge.CellRanks': ['OrdinalBridge.level', 'OrdinalBridge.links'],
    'OrdinalBridge.FairSeed': ['OrdinalBridge.FairSeed.jump'],
    'OrdinalBridge.Fork.Fork': ['BranchCheck.blocks', 'BranchCheck.chain3'],
    'OrdinalBridge.Graft': ['OrdinalBridge.Graft.many'],
    'OrdinalBridge.High.Guards': ['OrdinalBridge.TbmsLower.Higher.Strong'],
    'OrdinalBridge.High.Hierarchy': ['OrdinalBridge.TbmsLower.Higher.psi'],
    'OrdinalBridge.High.Level': ['OrdinalBridge.TbmsLower.Higher.level'],
    'OrdinalBridge.High.Multi': [
        'OrdinalBridge.TbmsLower.Higher.Multi.level',
        'OrdinalBridge.TbmsLower.Higher.Multi.stack',
    ],
    'OrdinalBridge.KMore.KSecondFamily': ['KCheck.UnderK.Second.tail'],
    'OrdinalBridge.OmegaExit.Bough': ['OmegaExit.copies'],
    'OrdinalBridge.Payments.Incoming': ['WeakRelay.LinkFair.Incoming.pack'],
    'OrdinalBridge.Refresh.Revisit': ['OrdinalBridge.Deeper.Revisit.time'],
    'OrdinalBridge.Refresh.Words': ['WeakRelay.LinkFair.Refresh.Word.weight'],
    'OrdinalBridge.Relay': ['WeakRelay.fan'],
    'OrdinalBridge.StepUp': ['StepUp.beamSeries', 'StepUp.chain', 'StepUp.pairs'],
    'OrdinalBridge.TbmsLadder': ['OrdinalBridge.TbmsLower.Ladder.block'],
    'OrdinalBridge.TbmsLower': ['OrdinalBridge.TbmsLower.Strong'],
    'OrdinalBridge.TbmsVeblen': ['OrdinalBridge.TbmsLower.phi'],
    'OrdinalBridge.TreeProjection': ['WeakRelay.LinkFair.Projection.Supported'],
    'R4HistoryMoves': ['QB.History.Shaped'],
    'R4HistorySeed': ['QB.History.Phys.follow'],
    'R4LogicPure': ['R4Logic.PureProof.project'],
    'WordPrice': ['WordPrice.cursor'],
    'R5NewLogicSearch': ['R5NewLogic.Search.tree', 'R5NewLogic.Form.holds'],
    'R5NewSyntaxCore': ['R5NewSyntax.Term.eval', 'R5NewSyntax.Sentence.holds'],
    'R5NewSyntaxChart': ['R5NewSyntax.lowCode', 'R5NewSyntax.gateCode'],
    'R5NewGraph': ['R5NewGraph.dual', 'R5NewGraph.value', 'R5NewGraph.compile'],
    'R5NewSyntaxBind': ['R5NewSyntax.FO.blockBody', 'R5NewSyntax.Term.up'],
    'R5NewSyntaxNumbers': ['R5NewSyntax.FO.numeric', 'R5NewSyntax.FO.width'],
    'R5NewSyntaxEnum': ['R5NewSyntax.FO.walkGate', 'R5NewSyntax.FO.walkLow'],
}
EXPECTED = [(m, n + '._unsafe_rec') for m, names in HELPERS.items() for n in names]


def sources():
    files = {}
    manifest = []
    for path in sorted(PROOF.rglob('*.lean'), key=lambda p: p.as_posix()):
        name = '.'.join(path.relative_to(PROOF).with_suffix('').parts)
        if not re.fullmatch(r'[A-Za-z]\w*(?:\.[A-Za-z]\w*)*', name) or name in files or path.is_symlink():
            raise SystemExit(f'Invalid or duplicate module {path}')
        if path != PROOF / (name.replace('.', '/') + '.lean'):
            raise SystemExit(f'Invalid module path {path}')
        code = path.read_bytes()
        manifest.append(f'{hashlib.sha256(code).hexdigest()}  {path.as_posix()}')
        if re.search(rb'\b(sorry|sorryAx|axiom|unsafe|native_decide|admit)\b', code):
            raise SystemExit(f'Forbidden token in {path}')
        files[name] = path
    data = ('\n'.join(manifest) + '\n').encode()
    if data != Path('PROOF.sha256').read_bytes() or not set(ENTRIES) <= files.keys():
        raise SystemExit('Proof sources differ from PROOF.sha256 or root is missing')
    return files, data


def input_environment(files, lock):
    if hashlib.sha256(REPLAY.read_bytes()).hexdigest() != lock['replaySHA256']:
        raise SystemExit('Replay.lean differs from upstream lock')
    if (UPSTREAM / 'upstream-modules.txt').read_text().splitlines() != sorted(lock['modules']):
        raise SystemExit('Upstream inventory differs from lock')
    for name in lock['modules']:
        if name in files or not (UPSTREAM / (name.replace('.', '/') + '.olean')).is_file():
            raise SystemExit(f'Conflicting or missing upstream module {name}')
    libs = [Path(p).resolve() for p in os.environ.get('LIBS', '').split(os.pathsep) if p]
    if not libs or not all(p.is_dir() for p in libs):
        raise SystemExit('Set LIBS to the external libraries first')
    for dep in ['Mathlib/Logic/Godel/GodelBetaFunction.olean',
                'Mathlib/SetTheory/Cardinal/Cofinality/Club.olean']:
        if not any((p / dep).is_file() for p in [UPSTREAM, *libs]):
            raise SystemExit(f'Missing Mathlib dependency {dep}')
    for base in [UPSTREAM, *libs]:
        for name in files:
            obj = base / (name.replace('.', '/') + '.olean')
            if obj.exists():
                raise SystemExit(f'Stale Proof object in input search path: {obj}')
    env = os.environ.copy()
    env.pop('LEAN_SRC_PATH', None)
    env['LEAN_PATH'] = os.pathsep.join(str(p.resolve()) for p in [OUT, UPSTREAM, *libs])
    return env


def environment(files, lock):
    env = input_environment(files, lock)
    for dest in [OUT, CHECK]:
        if dest.is_symlink() or os.pathsep in str(dest.resolve()):
            raise SystemExit(f'Invalid output directory {dest}')
        dest.mkdir(exist_ok=True)
        if any(dest.iterdir()):
            raise SystemExit(f'Use a new or empty directory for {dest}')
    return env


def dependencies(lean, env, files, lock):
    headers = subprocess.check_output([lean, '--deps-json', '--stdin'], env=env, text=True,
                                      input=''.join(f'{p}\n' for p in files.values()))
    graph = {}
    for name, header in zip(files, json.loads(headers)['imports'], strict=True):
        if header['errors']:
            raise SystemExit(f"Invalid imports {name}: {header['errors']}")
        deps = {i['module'] for i in header['result']['imports']}
        for dep in deps - files.keys() - lock['modules'].keys():
            if dep.split('.')[0] not in EXTERNAL | {'Init', 'Std', 'Lean'}:
                raise SystemExit(f'Unlocked import {name} -> {dep}')
        graph[name] = sorted(deps & files.keys())
    order = list(TopologicalSorter(graph).static_order())
    # Retain the original six-root module boundary within the union.
    baseline = {ENTRIES[0]}
    depth = dict.fromkeys(ENTRIES, 0)
    for name in reversed(order):
        if name not in depth:
            raise SystemExit(f'Module outside the entry import closure: {name}')
        if name in baseline:
            baseline.update(graph[name])
        for dep in graph[name]:
            depth[dep] = max(depth.get(dep, 0), depth[name] + 1)
    if len(baseline) != 916 or sum(n.startswith('R5') for n in baseline) != 880:
        raise SystemExit('Expected 880 R5 modules and 36 bridges in the original entry closure')
    print(f'{len(graph)} local modules, {sum(map(len, graph.values()))} local imports', flush=True)
    return graph, depth


def run(lean, env, args, log, cwd=None):
    with log.open('w') as stream:
        result = subprocess.run([lean, *STRICT, *args], env=env, cwd=cwd,
                                stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(f'Lean failed ({result.returncode}), see {log}\n' + log.read_text()[-3000:])
    return log.read_text().splitlines()


def compile_all(lean, env, files, graph, depth, jobs):
    logs = CHECK / 'compile'
    logs.mkdir()

    def compile_one(name):
        path = files[name]
        obj = OUT / path.relative_to(PROOF).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        if obj.exists():
            raise SystemExit(f'Unexpected existing compiler output {obj}')
        run(lean, env, ['-R', PROOF, '-o', obj, path], logs / (name + '.log'))
        if not obj.is_file():
            raise SystemExit(f'Missing compiler output {obj}')

    scheduler = TopologicalSorter(graph)
    scheduler.prepare()
    ready, pending, done = [], {}, 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while scheduler.is_active():
            for name in scheduler.get_ready():
                heapq.heappush(ready, (-depth[name], name))
            while ready and len(pending) < jobs:
                _, name = heapq.heappop(ready)
                pending[pool.submit(compile_one, name)] = name
            for future in wait(pending, return_when=FIRST_COMPLETED).done:
                future.result()
                scheduler.done(pending.pop(future))
                done += 1
                if done % 50 == 0 or done == len(files):
                    print(f'Compiled {done}/{len(files)}', flush=True)


def check_inventory(files, lock):
    counts, skipped = {}, {}
    for row in (CHECK / 'modules.tsv').read_text().splitlines():
        name, count, omitted, _ = row.split('\t')
        if name in counts:
            raise SystemExit(f'Duplicate module in inventory: {name}')
        counts[name] = int(count)
        skipped[name] = int(omitted)
    imported = files.keys() | lock['modules'].keys()
    if not imported <= counts.keys() or any(
            m.split('.')[0] not in EXTERNAL | {'Init', 'Std', 'Lean'} for m in counts.keys() - imported):
        raise SystemExit('Loaded modules differ from the import closure')
    exclusions = Counter()
    kinds = Counter()
    local_helpers = []
    for row in (CHECK / 'excluded.tsv').read_text().splitlines():
        mod, kind, name = row.split('\t', 2)
        if kind not in {'unsafe', 'partial'} or mod not in counts:
            raise SystemExit(f'Invalid exclusion: {row}')
        exclusions[mod] += 1
        kinds[kind] += 1
        if mod in files:
            local_helpers.append((mod, kind, name))
    if (any(exclusions[m] != n for m, n in skipped.items()) or
            sorted(local_helpers) != sorted((m, 'partial', n) for m, n in EXPECTED)):
        raise SystemExit('Exclusions differ from module counts or local runtime helpers')
    print(f"Outside root closure (all imported records): {kinds['unsafe']} unsafe, "
          f"{kinds['partial']} partial. Local subset: 0 unsafe, {len(local_helpers)} partial.", flush=True)
    generators = [m for m, p in files.items() if 'run_elab' in p.read_text()]
    records = sum(counts[m] for m in generators)
    if len(generators) != 13 or records != 1911 or any(counts[m] == 0 for m in generators):
        raise SystemExit('Unexpected declaration count in modules using run_elab')
    print(f'{len(generators)} modules using run_elab: {records} declaration records', flush=True)


def audit(lean, env, modules):
    log = CHECK / 'audit.log'
    script = Path('scripts/Audit.lean.in').read_text()
    script = script.replace('-- ENTRY_IMPORTS', '\n'.join('import ' + m for m in ENTRIES))
    script = script.replace('-- MODULE_NAMES', ', '.join('`' + m for m in modules))
    script += ''.join(f'\n#check @{n}\n#print axioms {n}\n' for n in ROOTS)
    audit_file = CHECK / 'Audit.lean'
    audit_file.write_text(script)
    lines = run(lean, env, [audit_file], log)
    if sorted(s for s in lines if s.startswith('runtime ')) != sorted(
            f'runtime {m} {n}' for m, n in EXPECTED):
        raise SystemExit(f'Unexpected runtime implementations, see {log}')
    for name in ROOTS:
        axioms = 'propext, Quot.sound' if name in ('R5TriLower.by_Q', 'R5Address.example_Q', 'R5Pos.Graph.address', 'R5Pos.TowerGraph.address', 'R5Pos.Deep.loop_empty', 'R5Pos.Deep.seq_cols', 'R5Pos.DeepGraph.addresses', 'R5Band.identity', 'R5Band.initial', 'R5Band.trunk_path', 'R5Band.slide_lift', 'R5Band.series_next', 'R5Band.wrapped', 'R5Band.address', 'R5Band.stage_eq') else 'propext, Classical.choice, Quot.sound'
        expected = f"'{name}' depends on axioms: [{axioms}]"
        if lines.count(expected) != 1:
            raise SystemExit(f'Unexpected axioms for {name}, see {log}')
        print(expected)
    summary = next((re.fullmatch(rf'Axiom audit passed for ([1-9]\d*) records, ([1-9]\d*) '
                                 rf'unique declarations across {len(modules)} modules', s)
                    for s in lines if s.startswith('Axiom audit passed')), None)
    if not summary:
        raise SystemExit(f'Incomplete axiom audit, see {log}')
    print(summary[0], flush=True)
    repeated = [s for s in lines if s.startswith('duplicate ')]
    if len(repeated) != int(summary[1]) - int(summary[2]):
        raise SystemExit('Inconsistent duplicate count')
    print(f'Duplicate records checked: {len(repeated)}', flush=True)

    log = CHECK / 'replay.log'
    lines = run(lean, env, ['--run', REPLAY, *modules], log)
    omitted = [f'outside kernel replay (unsafe or partial): {n}' for _, n in EXPECTED]
    if (sorted(lines[:-2]) != sorted(omitted) or len(lines) != len(omitted) + 2 or
            lines[-2] != f'{len(modules)} modules, {summary[2]} unique declarations, '
                         f'{len(omitted)} unsafe or partial' or
            lines[-1] != 'joint kernel replay complete'):
        raise SystemExit(f'Unexpected joint replay result, see {log}')
    print(*lines[-2:], sep='\n', flush=True)

    closure = CHECK / 'UpperClosure.lean'
    script = Path('scripts/UpperClosure.lean.in').read_text()
    script = script.replace('-- ENTRY_MODULES', ', '.join(f'{{module := `{m}}}' for m in ENTRIES))
    roots = ',\n    '.join(f'(`{n}, `{m})' for n, m in ROOTS.items())
    closure.write_text(script.replace('-- ROOT_ORIGINS', roots))
    log = CHECK / 'closure.log'
    lines = run(lean, env, ['--run', closure.name], log, cwd=CHECK)
    bases = [s for s in lines if s.startswith('empty_imports=')]
    complete = [s for s in lines if ' kernel replay complete:' in s]
    labels = ['alternate List.foldl.eq_def', 'alternate OmegaY.Canonical.growColumn.eq_def', 'combined']
    if ([s.split()[0] for s in lines if s.startswith('root=')] != ['root=' + n for n in ROOTS]
            or len(bases) != len(labels) or not all(s.startswith('empty_imports=0 ') for s in bases)
            or len(complete) != len(labels) or lines[-1] != complete[-1]
            or any(not re.fullmatch(re.escape(label) + r' kernel replay complete: types=[1-9]\d* '
                                    r'values=[1-9]\d* unsafe_or_partial=0', line)
                   for label, line in zip(labels, complete, strict=True))):
        raise SystemExit(f'Incomplete proof replay, see {log}')
    print(*lines, sep='\n', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-j', '--jobs', type=int, default=1, help='parallel module builds')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('jobs must be positive')
    prefix = subprocess.check_output(['lean', '--print-prefix'], text=True).strip()
    lean = Path(prefix).resolve() / 'bin' / 'lean'
    lock = json.loads(Path('scripts/upstream-lock.json').read_bytes())
    if subprocess.check_output([lean, '--short-version'], text=True).strip() != '4.33.1' or lock['lean'] != '4.33.1':
        parser.error('Lean 4.33.1 required')
    files, manifest = sources()
    if len(files) != 1971 or sum(n.startswith('R5') for n in files) != 1711:
        parser.error('Expected 1711 R5 modules and 260 bridge modules')
    if len(lock['modules']) != 5021:
        parser.error('Expected 5021 upstream modules')
    env = environment(files, lock)
    print(f'Lean 4.33.1, PROOF.sha256 digest {hashlib.sha256(manifest).hexdigest()}', flush=True)
    graph, depth = dependencies(lean, env, files, lock)
    compile_all(lean, env, files, graph, depth, args.jobs)
    audit(lean, env, sorted(files))
    check_inventory(files, lock)
    if sources() != (files, manifest):
        raise SystemExit('Source list changed during verification')
    print(f'Verification complete. Logs and proof graph in {CHECK}')


if __name__ == '__main__':
    main()
