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
ENTRIES = ('R5TRExtraComplete', 'R5TriLowerLimit', 'R5TriUpper', 'R5TriDepthShortest', 'R5NewClock', 'R5NewLocated', 'R5NewPositionGraph', 'R5NewClockComplete', 'R5AddressFinite', 'R5BandGraph', 'R5BandUniform')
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
    'R5Pos.Iter.cancel': 'R5PosIterMove',
    'R5Pos.Iter.loc_floor': 'R5PosIterMove',
    'R5Pos.Iter.remove': 'R5PosIterMove',
    'R5Pos.Iter.remove_splice': 'R5PosIterMove',
    'R5Pos.Iter.step': 'R5PosIterMove',
    'R5Pos.Iter.base_gen': 'R5PosIterSeed',
    'R5Pos.Iter.control_gen': 'R5PosIterSeed',
    'R5Pos.Iter.fourth_mark': 'R5PosIterSeed',
    'R5Pos.Iter.guard_gen': 'R5PosIterSeed',
    'R5Pos.Iter.initial': 'R5PosIterSeed',
    'R5Pos.Iter.raised_guard': 'R5PosIterSeed',
    'R5Pos.Iter.above_mono': 'R5PosIterBound',
    'R5Pos.Iter.marker': 'R5PosIterBound',
    'R5Pos.Iter.pair_solid': 'R5PosIterBound',
    'R5Pos.Iter.read_three': 'R5PosIterBound',
    'R5Pos.Iter.second': 'R5PosIterBound',
    'R5Pos.Iter.two': 'R5PosIterBound',
    'R5Pos.Iter.bottom': 'R5PosIterClosure',
    'R5Pos.Iter.closed': 'R5PosIterClosure',
    'R5Pos.Iter.enumerate': 'R5PosIterClosure',
    'R5Pos.Iter.eps_fixed': 'R5PosIterClosure',
    'R5Pos.Iter.eps_pos': 'R5PosIterClosure',
    'R5Pos.Iter.eps_succ': 'R5PosIterClosure',
    'R5Pos.Iter.eps_zero': 'R5PosIterClosure',
    'R5Pos.Iter.fixed': 'R5PosIterClosure',
    'R5Pos.Iter.normal': 'R5PosIterClosure',
    'R5Pos.Iter.solid': 'R5PosIterClosure',
    'R5Pos.Iter.source_solid': 'R5PosIterClosure',
    'R5Pos.Iter.control_read': 'R5PosIterZeta',
    'R5Pos.Iter.copies_solid': 'R5PosIterZeta',
    'R5Pos.Iter.place_columns': 'R5PosIterZeta',
    'R5Pos.Iter.zeta_bound': 'R5PosIterZeta',
    'R5Pos.Iter.limit_bound': 'R5PosIterLimit',
    'R5Pos.Iter.read_guard': 'R5PosIterLimit',
    'R5Pos.Iter.row_props': 'R5PosIterLimit',
    'R5Pos.Iter.zeta': 'R5PosIterLimit',
    'R5Pos.Iter.zeta_limit': 'R5PosIterLimit',
    'R5Pos.Iter.double_gen': 'R5PosIterRepeat',
    'R5Pos.Iter.props': 'R5PosIterRepeat',
    'R5Pos.Iter.read_double': 'R5PosIterRepeat',
    'R5Pos.Iter.strict': 'R5PosIterRepeat',
    'R5Pos.IterGraph.addresses': 'R5PosIterGraph',
    'R5Pos.IterGraph.barrier': 'R5PosIterGraph',
    'R5Pos.IterGraph.bounds': 'R5PosIterGraph',
    'R5Pos.IterGraph.crown_eq': 'R5PosIterGraph',
    'R5Pos.IterGraph.gap': 'R5PosIterGraph',
    'R5Pos.IterGraph.inside': 'R5PosIterGraph',
    'R5Pos.IterGraph.price': 'R5PosIterGraph',
    'R5Pos.IterGraph.reached': 'R5PosIterGraph',
    'R5Pos.IterGraph.rising': 'R5PosIterGraph',
    'R5Pos.IterGraph.seq': 'R5PosIterGraph',
    'R5Pos.IterGraph.seq_rank': 'R5PosIterGraph',
    'R5Pos.IterGraph.terminal': 'R5PosIterGraph',
    'R5Pos.IterGraph.turn': 'R5PosIterGraph',
    'R5Pos.IterGraph.address': 'R5PosIterLadder',
    'R5Pos.IterGraph.climbing': 'R5PosIterLadder',
    'R5Pos.IterGraph.exclusion': 'R5PosIterLadder',
    'R5Pos.IterGraph.forbid': 'R5PosIterLadder',
    'R5Pos.IterGraph.ladder_eq': 'R5PosIterLadder',
    'R5Pos.IterGraph.ladder_rank': 'R5PosIterLadder',
    'R5Pos.IterGraph.low': 'R5PosIterLadder',
    'R5Pos.IterGraph.next_stage': 'R5PosIterLadder',
    'R5Pos.IterGraph.stages': 'R5PosIterLadder',
    'R5Pos.IterGraph.triple_eq': 'R5PosIterLadder',
    'R5Pos.IterGraph.P_frame': 'R5PosIterWindow',
    'R5Pos.IterGraph.U_frame': 'R5PosIterWindow',
    'R5Pos.IterGraph.bands': 'R5PosIterWindow',
    'R5Pos.IterGraph.descend': 'R5PosIterWindow',
    'R5Pos.IterGraph.gaps': 'R5PosIterWindow',
    'R5Pos.IterGraph.literal': 'R5PosIterWindow',
    'R5Pos.IterGraph.nine': 'R5PosIterWindow',
    'R5Pos.IterGraph.path_front': 'R5PosIterWindow',
    'R5Pos.IterGraph.path_next': 'R5PosIterWindow',
    'R5Pos.IterGraph.seven': 'R5PosIterWindow',
    'R5Pos.IterGraph.upper': 'R5PosIterWindow',
    'R5Pos.Zeta.control_read': 'R5PosZetaMove',
    'R5Pos.Zeta.copies_solid': 'R5PosZetaMove',
    'R5Pos.Zeta.empty': 'R5PosZetaMove',
    'R5Pos.Zeta.insert_columns': 'R5PosZetaMove',
    'R5Pos.Zeta.lift_run': 'R5PosZetaMove',
    'R5Pos.Zeta.solid': 'R5PosZetaMove',
    'R5Pos.Zeta.step': 'R5PosZetaMove',
    'R5Pos.Zeta.advance': 'R5PosZetaSeed',
    'R5Pos.Zeta.back': 'R5PosZetaSeed',
    'R5Pos.Zeta.clip_pile': 'R5PosZetaSeed',
    'R5Pos.Zeta.descend': 'R5PosZetaSeed',
    'R5Pos.Zeta.entries': 'R5PosZetaSeed',
    'R5Pos.Zeta.extend_mask': 'R5PosZetaSeed',
    'R5Pos.Zeta.pad_len': 'R5PosZetaSeed',
    'R5Pos.Zeta.pad_solid': 'R5PosZetaSeed',
    'R5Pos.Zeta.peel': 'R5PosZetaSeed',
    'R5Pos.Zeta.shift_pile': 'R5PosZetaSeed',
    'R5Pos.Zeta.splice_one': 'R5PosZetaSeed',
    'R5Pos.Zeta.start': 'R5PosZetaSeed',
    'R5Pos.Zeta.supply': 'R5PosZetaSeed',
    'R5Pos.Zeta.earlier': 'R5PosZetaMarker',
    'R5Pos.Zeta.read_guard': 'R5PosZetaMarker',
    'R5Pos.Zeta.read_marker': 'R5PosZetaMarker',
    'R5Pos.Zeta.row_props': 'R5PosZetaMarker',
    'R5Pos.Zeta.derivative': 'R5PosZetaRank',
    'R5Pos.Zeta.fixed_of_estimate': 'R5PosZetaRank',
    'R5Pos.Zeta.initial': 'R5PosZetaRank',
    'R5Pos.Zeta.marker': 'R5PosZetaRank',
    'R5Pos.Zeta.normal': 'R5PosZetaRank',
    'R5Pos.Zeta.common': 'R5PosZetaEnum',
    'R5Pos.Zeta.enumerate': 'R5PosZetaEnum',
    'R5Pos.Zeta.fixed': 'R5PosZetaEnum',
    'R5Pos.Zeta.source_prefix': 'R5PosZetaEnum',
    'R5Pos.Zeta.strict_prefix': 'R5PosZetaEnum',
    'R5Pos.Zeta.successor': 'R5PosZetaEnum',
    'R5Pos.Zeta.above': 'R5PosZetaClosure',
    'R5Pos.Zeta.bounded': 'R5PosZetaClosure',
    'R5Pos.Zeta.closed': 'R5PosZetaClosure',
    'R5Pos.Zeta.fixed_B': 'R5PosZetaClosure',
    'R5Pos.Zeta.limit': 'R5PosZetaClosure',
    'R5Pos.Zeta.next_le': 'R5PosZetaClosure',
    'R5Pos.Zeta.next_mono': 'R5PosZetaClosure',
    'R5Pos.Zeta.omega_value': 'R5PosZetaClosure',
    'R5Pos.Zeta.phi_two': 'R5PosZetaClosure',
    'R5Pos.Zeta.strict': 'R5PosZetaClosure',
    'R5Pos.Zeta.threshold_fixed': 'R5PosZetaClosure',
    'R5Pos.Zeta.zeta_closed': 'R5PosZetaClosure',
    'R5Pos.Zeta.zeta_fixed': 'R5PosZetaClosure',
    'R5Pos.Zeta.improve': 'R5PosZetaStrict',
    'R5Pos.Zeta.iter_bound': 'R5PosZetaStrict',
    'R5Pos.Zeta.iter_twice': 'R5PosZetaStrict',
    'R5Pos.Zeta.stronger': 'R5PosZetaStrict',
    'R5Pos.Zeta.zmono': 'R5PosZetaStrict',
    'R5Pos.Zeta.zn': 'R5PosZetaStrict',
    'R5Pos.ZetaGraph.address': 'R5PosZetaGraph',
    'R5Pos.ZetaGraph.all_blocks': 'R5PosZetaGraph',
    'R5Pos.ZetaGraph.barrier': 'R5PosZetaGraph',
    'R5Pos.ZetaGraph.block_gap': 'R5PosZetaGraph',
    'R5Pos.ZetaGraph.gap': 'R5PosZetaGraph',
    'R5Pos.ZetaGraph.gate_eq': 'R5PosZetaGraph',
    'R5Pos.ZetaGraph.low': 'R5PosZetaGraph',
    'R5Pos.ZetaGraph.rank': 'R5PosZetaGraph',
    'R5Pos.ZetaGraph.terminal': 'R5PosZetaGraph',
    'R5Pos.ZetaGraph.turn': 'R5PosZetaGraph',
    'R5Pos.ZetaGraph.base_lt': 'R5PosZetaDecor',
    'R5Pos.ZetaGraph.decor_gap': 'R5PosZetaDecor',
    'R5Pos.ZetaGraph.decor_ne': 'R5PosZetaDecor',
    'R5Pos.ZetaGraph.starts': 'R5PosZetaDecor',
    'R5Pos.ZetaGraph.tail_lt': 'R5PosZetaDecor',
    'R5Pos.ZetaGraph.transfer': 'R5PosZetaDecor',
    'R5Pos.ZetaGraph.gaps': 'R5PosZetaWindow',
    'R5Pos.ZetaGraph.inner': 'R5PosZetaWindow',
    'R5Pos.ZetaGraph.literal': 'R5PosZetaWindow',
    'R5Pos.ZetaGraph.nine': 'R5PosZetaWindow',
    'R5Pos.ZetaGraph.seven': 'R5PosZetaWindow',
    'R5Pos.ZetaGraph.upper': 'R5PosZetaWindow',
    'R5Pos.Limit.family': 'R5PosLimitEnum',
    'R5Pos.Limit.fixed': 'R5PosLimitEnum',
    'R5Pos.Limit.lift_of_marker': 'R5PosLimitEnum',
    'R5Pos.Limit.chunk_solid': 'R5PosLimitMove',
    'R5Pos.Limit.reach': 'R5PosLimitMove',
    'R5Pos.Limit.reach_high': 'R5PosLimitMove',
    'R5Pos.Limit.two': 'R5PosLimitMove',
    'R5Pos.Limit.advance': 'R5PosLimitPile',
    'R5Pos.Limit.back': 'R5PosLimitPile',
    'R5Pos.Limit.descend': 'R5PosLimitPile',
    'R5Pos.Limit.grouped_len': 'R5PosLimitPile',
    'R5Pos.Limit.grouped_solid': 'R5PosLimitPile',
    'R5Pos.Limit.peel': 'R5PosLimitPile',
    'R5Pos.Limit.extend': 'R5PosLimitRaise',
    'R5Pos.Limit.lower_bound': 'R5PosLimitRaise',
    'R5Pos.Limit.promote': 'R5PosLimitRaise',
    'R5Pos.Limit.witness': 'R5PosLimitRaise',
    'R5Pos.Limit.high_bound': 'R5PosLimitOmega',
    'R5Pos.Limit.omega_step': 'R5PosLimitOmega',
    'R5Pos.Limit.start': 'R5PosLimitOmega',
    'R5Pos.Limit.supply': 'R5PosLimitOmega',
    'R5Pos.Limit.common': 'R5PosLimitSeries',
    'R5Pos.Limit.props': 'R5PosLimitSeries',
    'R5Pos.Limit.read': 'R5PosLimitSeries',
    'R5Pos.Limit.seed_std': 'R5PosLimitSeries',
    'R5Pos.Limit.above': 'R5PosLimitClosure',
    'R5Pos.Limit.ceiling_fixed': 'R5PosLimitClosure',
    'R5Pos.Limit.closed': 'R5PosLimitClosure',
    'R5Pos.Limit.fixed_B': 'R5PosLimitClosure',
    'R5Pos.Limit.omega_closed': 'R5PosLimitClosure',
    'R5Pos.Limit.omega_fixed': 'R5PosLimitClosure',
    'R5Pos.Limit.omega_lt': 'R5PosLimitClosure',
    'R5Pos.Limit.square_value': 'R5PosLimitClosure',
    'R5Pos.Limit.strict': 'R5PosLimitClosure',
    'R5Pos.Limit.stronger': 'R5PosLimitClosure',
    'R5Pos.LimitGraph.barrier': 'R5PosLimitGraph',
    'R5Pos.LimitGraph.child': 'R5PosLimitGraph',
    'R5Pos.LimitGraph.gap': 'R5PosLimitGraph',
    'R5Pos.LimitGraph.price': 'R5PosLimitGraph',
    'R5Pos.LimitGraph.root_path': 'R5PosLimitGraph',
    'R5Pos.LimitGraph.root_rank': 'R5PosLimitGraph',
    'R5Pos.LimitGraph.size': 'R5PosLimitGraph',
    'R5Pos.LimitGraph.small': 'R5PosLimitGraph',
    'R5Pos.LimitGraph.square_eq': 'R5PosLimitGraph',
    'R5Pos.LimitGraph.address': 'R5PosLimitAddress',
    'R5Pos.LimitGraph.frame': 'R5PosLimitAddress',
    'R5Pos.LimitGraph.inner': 'R5PosLimitAddress',
    'R5Pos.LimitGraph.low': 'R5PosLimitAddress',
    'R5Pos.LimitGraph.seven': 'R5PosLimitWindow',
    'R5Pos.LimitGraph.ten': 'R5PosLimitWindow',
    'R5Pos.LimitGraph.upper': 'R5PosLimitWindow',
    'R5Pos.LimitGraph.block_gap': 'R5PosLimitDecor',
    'R5Pos.LimitGraph.decor_gap': 'R5PosLimitDecor',
    'R5Pos.LimitGraph.decor_ne': 'R5PosLimitDecor',
    'R5Pos.LimitGraph.inputs': 'R5PosLimitDecor',
    'R5Pos.Diag.be': 'R5PosDiagHeight',
    'R5Pos.Diag.bp': 'R5PosDiagHeight',
    'R5Pos.Diag.first': 'R5PosDiagHeight',
    'R5Pos.Diag.hc': 'R5PosDiagHeight',
    'R5Pos.Diag.moved': 'R5PosDiagHeight',
    'R5Pos.Diag.peel': 'R5PosDiagHeight',
    'R5Pos.Diag.shift': 'R5PosDiagHeight',
    'R5Pos.Diag.start': 'R5PosDiagHeight',
    'R5Pos.Diag.advance': 'R5PosDiagDown',
    'R5Pos.Diag.back': 'R5PosDiagDown',
    'R5Pos.Diag.descend': 'R5PosDiagDown',
    'R5Pos.Diag.short': 'R5PosDiagDown',
    'R5Pos.Diag.bound': 'R5PosDiagPower',
    'R5Pos.Diag.gain': 'R5PosDiagPower',
    'R5Pos.Diag.supply': 'R5PosDiagPower',
    'R5Pos.Diag.general': 'R5PosDiagInitial',
    'R5Pos.Diag.initial': 'R5PosDiagInitial',
    'R5Pos.Diag.pair_path': 'R5PosDiagInitial',
    'R5Pos.Diag.big_std': 'R5PosDiagSeed',
    'R5Pos.Diag.common': 'R5PosDiagSeed',
    'R5Pos.Diag.path': 'R5PosDiagSeed',
    'R5Pos.Diag.read': 'R5PosDiagSeed',
    'R5Pos.Diag.seed_std': 'R5PosDiagSeed',
    'R5Pos.Diag.above': 'R5PosDiagClosure',
    'R5Pos.Diag.ceiling_fixed': 'R5PosDiagClosure',
    'R5Pos.Diag.closed': 'R5PosDiagClosure',
    'R5Pos.Diag.diag_value': 'R5PosDiagClosure',
    'R5Pos.Diag.fixed_B': 'R5PosDiagClosure',
    'R5Pos.Diag.large_index': 'R5PosDiagClosure',
    'R5Pos.Diag.positive': 'R5PosDiagClosure',
    'R5Pos.Diag.strict': 'R5PosDiagClosure',
    'R5Pos.Diag.stronger': 'R5PosDiagClosure',
    'R5Pos.DiagGraph.barrier': 'R5PosDiagGraph',
    'R5Pos.DiagGraph.diag_eq': 'R5PosDiagGraph',
    'R5Pos.DiagGraph.exact_block': 'R5PosDiagGraph',
    'R5Pos.DiagGraph.gap': 'R5PosDiagGraph',
    'R5Pos.DiagGraph.price': 'R5PosDiagGraph',
    'R5Pos.DiagGraph.small': 'R5PosDiagGraph',
    'R5Pos.DiagGraph.tile_path': 'R5PosDiagGraph',
    'R5Pos.DiagGraph.tile_rank': 'R5PosDiagGraph',
    'R5Pos.DiagGraph.address': 'R5PosDiagAddress',
    'R5Pos.DiagGraph.before': 'R5PosDiagAddress',
    'R5Pos.DiagGraph.between': 'R5PosDiagAddress',
    'R5Pos.DiagGraph.frame': 'R5PosDiagAddress',
    'R5Pos.DiagGraph.literal': 'R5PosDiagAddress',
    'R5Pos.DiagGraph.low': 'R5PosDiagAddress',
    'R5Pos.DiagGraph.lower': 'R5PosDiagWindow',
    'R5Pos.DiagGraph.refine_upper': 'R5PosDiagWindow',
    'R5Pos.DiagGraph.seven': 'R5PosDiagWindow',
    'R5Pos.Vertical.dn': 'R5PosDiagDress',
    'R5Pos.Vertical.dressed': 'R5PosDiagDress',
    'R5Pos.Vertical.ds': 'R5PosDiagDress',
    'R5Pos.Vertical.ext_len': 'R5PosDiagDress',
    'R5Pos.Vertical.ext_snoc': 'R5PosDiagDress',
    'R5Pos.Vertical.full_shift': 'R5PosDiagDress',
    'R5Pos.Vertical.live_step': 'R5PosDiagDress',
    'R5Pos.Vertical.loop_empty': 'R5PosDiagDress',
    'R5Pos.Vertical.loop_live': 'R5PosDiagDress',
    'R5Pos.Vertical.map_full': 'R5PosDiagDress',
    'R5Pos.Vertical.remove': 'R5PosDiagDress',
    'R5Pos.Vertical.rep_ext': 'R5PosDiagDress',
    'R5Pos.Vertical.retain_dc': 'R5PosDiagDress',
    'R5Pos.Vertical.retained_empty': 'R5PosDiagDress',
    'R5Pos.Vertical.splice_ext': 'R5PosDiagDress',
    'R5Pos.Vertical.app': 'R5PosDiagMove',
    'R5Pos.Vertical.base_step': 'R5PosDiagMove',
    'R5Pos.Vertical.cols': 'R5PosDiagMove',
    'R5Pos.Vertical.outside': 'R5PosDiagMove',
    'R5Pos.Vertical.run_image': 'R5PosDiagMove',
    'R5Pos.Vertical.shift': 'R5PosDiagMove',
    'R5Pos.Vertical.be': 'R5PosDiagBunch',
    'R5Pos.Vertical.bp': 'R5PosDiagBunch',
    'R5Pos.Vertical.first': 'R5PosDiagBunch',
    'R5Pos.Vertical.leading': 'R5PosDiagBunch',
    'R5Pos.Vertical.moved': 'R5PosDiagBunch',
    'R5Pos.Vertical.peel': 'R5PosDiagBunch',
    'R5Pos.Vertical.start': 'R5PosDiagBunch',
    'R5Pos.Vertical.advance': 'R5PosDiagChain',
    'R5Pos.Vertical.back': 'R5PosDiagChain',
    'R5Pos.Vertical.descend': 'R5PosDiagChain',
    'R5Pos.Vertical.short': 'R5PosDiagChain',
    'R5Pos.Vertical.gain': 'R5PosDiagGain',
    'R5Pos.Vertical.successor': 'R5PosDiagGain',
    'R5Pos.Vertical.supply': 'R5PosDiagGain',
    'R5Pos.Vertical.blank': 'R5PosDiagInduction',
    'R5Pos.Vertical.child': 'R5PosDiagInduction',
    'R5Pos.Vertical.cover_all': 'R5PosDiagInduction',
    'R5Pos.Vertical.empty_rank': 'R5PosDiagInduction',
    'R5Pos.Vertical.gain_all': 'R5PosDiagInduction',
    'R5Pos.Vertical.below': 'R5PosDiagSeedPath',
    'R5Pos.Vertical.big': 'R5PosDiagSeedPath',
    'R5Pos.Vertical.lift_path': 'R5PosDiagSeedPath',
    'R5Pos.Vertical.predecessor': 'R5PosDiagSeedPath',
    'R5Pos.Vertical.read': 'R5PosDiagSeedPath',
    'R5Pos.Vertical.add_one': 'R5PosDiagTotal',
    'R5Pos.Vertical.closed': 'R5PosDiagTotal',
    'R5Pos.Vertical.diagonal': 'R5PosDiagTotal',
    'R5Pos.Vertical.fixed_B': 'R5PosDiagTotal',
    'R5Pos.Vertical.gamma_le': 'R5PosDiagTotal',
    'R5Pos.Vertical.pos': 'R5PosDiagTotal',
    'R5Pos.Vertical.strict': 'R5PosDiagTotal',
    'R5Pos.Vertical.stronger': 'R5PosDiagTotal',
    'R5Pos.Vertical.uniform': 'R5PosDiagTotal',
    'R5Pos.VerticalGraph.block_gap': 'R5PosDiagInputs',
    'R5Pos.VerticalGraph.block_ne': 'R5PosDiagInputs',
    'R5Pos.VerticalGraph.decor_gap': 'R5PosDiagInputs',
    'R5Pos.VerticalGraph.decor_ne': 'R5PosDiagInputs',
    'R5Pos.VerticalGraph.mass_bound': 'R5PosDiagInputs',
    'R5Pos.VerticalGraph.member_bound': 'R5PosDiagInputs',
    'R5Pos.VerticalGraph.member_lt': 'R5PosDiagInputs',
    'R5Pos.VerticalGraph.shorter': 'R5PosDiagInputs',
    'R5Pos.VerticalGraph.small': 'R5PosDiagInputs',
    'R5Pos.VerticalGraph.tail_cross': 'R5PosDiagInputs',
    'R5Pos.VerticalGraph.no_floor_cross': 'R5PosDiagTransfer',
    'R5Pos.VerticalGraph.seat_cross': 'R5PosDiagTransfer',
    'R5Pos.VerticalGraph.child': 'R5PosDiagFork',
    'R5Pos.VerticalGraph.fork_eq': 'R5PosDiagFork',
    'R5Pos.VerticalGraph.gap': 'R5PosDiagFork',
    'R5Pos.VerticalGraph.no_inside': 'R5PosDiagFork',
    'R5Pos.VerticalGraph.price': 'R5PosDiagFork',
    'R5Pos.VerticalGraph.supremum': 'R5PosDiagFork',
    'R5Pos.VerticalGraph.address': 'R5PosDiagRoute',
    'R5Pos.VerticalGraph.low': 'R5PosDiagRoute',
    'R5Pos.VerticalGraph.reached': 'R5PosDiagRoute',
    'R5Pos.VerticalGraph.rising': 'R5PosDiagRoute',
    'R5Pos.VerticalGraph.series': 'R5PosDiagRoute',
    'R5Pos.VerticalGraph.strict': 'R5PosDiagRoute',
    'R5Pos.VerticalGraph.no_gate': 'R5PosDiagExclusion',
    'R5Pos.VerticalGraph.no_nested': 'R5PosDiagExclusion',
    'R5Pos.VerticalGraph.refine_upper': 'R5PosDiagExclusion',
    'R5Pos.VerticalGraph.seven': 'R5PosDiagExclusion',
    'R5Pos.VerticalGraph.turn': 'R5PosDiagExclusion',
    'R5Pos.Fork.extended': 'R5PosForkRead',
    'R5Pos.Fork.generated_handle': 'R5PosForkRead',
    'R5Pos.Fork.nested_loop': 'R5PosForkRead',
    'R5Pos.Fork.read': 'R5PosForkRead',
    'R5Pos.Fork.cofinal': 'R5PosForkBound',
    'R5Pos.Fork.fixed': 'R5PosForkBound',
    'R5Pos.Fork.lift_path': 'R5PosForkBound',
    'R5Pos.Fork.local_bound': 'R5PosForkBound',
    'R5Pos.Fork.local_closed': 'R5PosForkBound',
    'R5Pos.Fork.local_fixed': 'R5PosForkBound',
    'R5Pos.Fork.return_path': 'R5PosForkBound',
    'R5Pos.Fork.step': 'R5PosForkBound',
    'R5Pos.Fork.strict': 'R5PosForkBound',
    'R5Pos.Fork.successor_lt': 'R5PosForkBound',
    'R5Pos.Fork.table': 'R5PosForkBound',
    'R5Pos.ForkGraph.address': 'R5PosForkGraph',
    'R5Pos.ForkGraph.gap': 'R5PosForkGraph',
    'R5Pos.ForkGraph.no_turn': 'R5PosForkGraph',
    'R5Pos.ForkGraph.series': 'R5PosForkGraph',
    'R5Pos.ForkGraph.unequal': 'R5PosForkGraph',
    'R5Pos.Fork.initial': 'R5PosForkInitial',
    'R5Pos.Fork.pair_path': 'R5PosForkInitial',
    'R5Pos.Fork.chunk_solid': 'R5PosForkMove',
    'R5Pos.Fork.reach': 'R5PosForkMove',
    'R5Pos.Fork.return_cap': 'R5PosForkMove',
    'R5Pos.Fork.two': 'R5PosForkMove',
    'R5Pos.Fork.enumerate': 'R5PosForkEnum',
    'R5Pos.Fork.fixed_enum': 'R5PosForkEnum',
    'R5Pos.Fork.marker': 'R5PosForkEnum',
    'R5Pos.Fork.normal': 'R5PosForkEnum',
    'R5Pos.Fork.enum_closed': 'R5PosForkControl',
    'R5Pos.Fork.enum_cofinal': 'R5PosForkControl',
    'R5Pos.Fork.enum_fixed': 'R5PosForkControl',
    'R5Pos.Fork.gamma_iter': 'R5PosForkControl',
    'R5Pos.Fork.gamma_limit': 'R5PosForkControl',
    'R5Pos.Fork.generated_top': 'R5PosForkControl',
    'R5Pos.Fork.high': 'R5PosForkControl',
    'R5Pos.Fork.next_strict': 'R5PosForkControl',
    'R5Pos.Fork.solid_handle': 'R5PosForkControl',
    'R5Pos.Fork.token_mark': 'R5PosForkControl',
    'R5Pos.Fork.top_fixed': 'R5PosForkControl',
    'R5Pos.ForkGraph.bounds': 'R5PosForkAddress',
    'R5Pos.ForkGraph.bridge_eq': 'R5PosForkAddress',
    'R5Pos.ForkGraph.bridge_gap': 'R5PosForkAddress',
    'R5Pos.ForkGraph.bridge_ne': 'R5PosForkAddress',
    'R5Pos.ForkGraph.bridge_path': 'R5PosForkAddress',
    'R5Pos.ForkGraph.literal_bridge': 'R5PosForkAddress',
    'R5Pos.ForkGraph.literal_roof': 'R5PosForkAddress',
    'R5Pos.ForkGraph.partial_route': 'R5PosForkAddress',
    'R5Pos.ForkGraph.prices': 'R5PosForkAddress',
    'R5Pos.ForkGraph.roof_eq': 'R5PosForkAddress',
    'R5Pos.ForkGraph.roof_gap': 'R5PosForkAddress',
    'R5Pos.ForkGraph.roof_ne': 'R5PosForkAddress',
    'R5Pos.ForkGraph.roof_path': 'R5PosForkAddress',
    'R5Pos.ForkGraph.run_digits': 'R5PosForkAddress',
    'R5Pos.ForkGraph.frame': 'R5PosForkWindow',
    'R5Pos.ForkGraph.seven': 'R5PosForkWindow',
    'R5Pos.ForkGraph.tighten': 'R5PosForkWindow',
    'R5Pos.Enum.Base.above': 'R5PosEnumNormal',
    'R5Pos.Enum.Base.continuous': 'R5PosEnumNormal',
    'R5Pos.Enum.Base.descend': 'R5PosEnumNormal',
    'R5Pos.Enum.Base.fp': 'R5PosEnumNormal',
    'R5Pos.Enum.Base.positive': 'R5PosEnumNormal',
    'R5Pos.Enum.Base.regular': 'R5PosEnumNormal',
    'R5Pos.Enum.Base.strict': 'R5PosEnumNormal',
    'R5Pos.Enum.Base.zero': 'R5PosEnumNormal',
    'R5Pos.Enum.extend': 'R5PosEnumLift',
    'R5Pos.Enum.family': 'R5PosEnumLift',
    'R5Pos.Enum.family_lift': 'R5PosEnumLift',
    'R5Pos.Enum.fixed': 'R5PosEnumLift',
    'R5Pos.Enum.lift_of_marker': 'R5PosEnumLift',
    'R5Pos.Enum.witness': 'R5PosEnumLift',
    'R5Pos.Enum.blank': 'R5PosEnumGain',
    'R5Pos.Enum.cover_all': 'R5PosEnumGain',
    'R5Pos.Enum.gain': 'R5PosEnumGain',
    'R5Pos.Enum.successor': 'R5PosEnumGain',
    'R5Pos.Enum.supply': 'R5PosEnumGain',
    'R5Pos.Enum.lift_path': 'R5PosEnumRead',
    'R5Pos.Enum.nested_loop': 'R5PosEnumRead',
    'R5Pos.Enum.read': 'R5PosEnumRead',
    'R5Pos.Enum.return_path': 'R5PosEnumRead',
    'R5Pos.Enum.step': 'R5PosEnumRead',
    'R5Pos.Enum.successor_lt': 'R5PosEnumRead',
    'R5Pos.Enum.table': 'R5PosEnumRead',
    'R5Pos.Enum.local_closed': 'R5PosEnumNext',
    'R5Pos.Enum.local_fixed': 'R5PosEnumNext',
    'R5Pos.Enum.promote': 'R5PosEnumNext',
    'R5Pos.Enum.return_cap': 'R5PosEnumNext',
    'R5Pos.Enum.down': 'R5PosEnumSeries',
    'R5Pos.Enum.seed_std': 'R5PosEnumSeries',
    'R5Pos.Enum.double_fixed': 'R5PosEnumTower',
    'R5Pos.Enum.inherit_seq': 'R5PosEnumTower',
    'R5Pos.Enum.tower_props': 'R5PosEnumTower',
    'R5Pos.Enum.tower_read': 'R5PosEnumTower',
    'R5Pos.Enum.closed': 'R5PosEnumClosure',
    'R5Pos.Enum.cofinal': 'R5PosEnumClosure',
    'R5Pos.Enum.inherit_fixed': 'R5PosEnumClosure',
    'R5Pos.Enum.seed_fixed': 'R5PosEnumClosure',
    'R5Pos.Enum.strict': 'R5PosEnumClosure',
    'R5Pos.EnumGraph.block_next': 'R5PosEnumSeats',
    'R5Pos.EnumGraph.cap_eq': 'R5PosEnumSeats',
    'R5Pos.EnumGraph.endSeat': 'R5PosEnumSeats',
    'R5Pos.EnumGraph.len': 'R5PosEnumSeats',
    'R5Pos.EnumGraph.move': 'R5PosEnumSeats',
    'R5Pos.EnumGraph.ne': 'R5PosEnumSeats',
    'R5Pos.EnumGraph.seat_series': 'R5PosEnumSeats',
    'R5Pos.EnumGraph.seat_step': 'R5PosEnumSeats',
    'R5Pos.EnumGraph.snoc': 'R5PosEnumSeats',
    'R5Pos.EnumGraph.Match.epsilon': 'R5PosEnumMatch',
    'R5Pos.EnumGraph.block_fixed': 'R5PosEnumMatch',
    'R5Pos.EnumGraph.block_strict': 'R5PosEnumMatch',
    'R5Pos.EnumGraph.bounded': 'R5PosEnumMatch',
    'R5Pos.EnumGraph.above': 'R5PosEnumTop',
    'R5Pos.EnumGraph.joint_eq': 'R5PosEnumTop',
    'R5Pos.EnumGraph.price_closed': 'R5PosEnumTop',
    'R5Pos.EnumGraph.price_fp': 'R5PosEnumTop',
    'R5Pos.EnumGraph.top_cut': 'R5PosEnumTop',
    'R5Pos.EnumGraph.top_op': 'R5PosEnumTop',
    'R5Pos.EnumGraph.top_rank': 'R5PosEnumTop',
    'R5Pos.EnumGraph.Match.up': 'R5PosEnumBrick',
    'R5Pos.EnumGraph.slide_pair': 'R5PosEnumBrick',
    'R5Pos.EnumGraph.upgrade_eq': 'R5PosEnumBrick',
    'R5Pos.EnumGraph.gap': 'R5PosEnumLimit',
    'R5Pos.EnumGraph.graph_rank': 'R5PosEnumLimit',
    'R5Pos.EnumGraph.limit_eq': 'R5PosEnumLimit',
    'R5Pos.EnumGraph.limit_rank': 'R5PosEnumLimit',
    'R5Pos.EnumGraph.reached': 'R5PosEnumLimit',
    'R5Pos.EnumGraph.rising': 'R5PosEnumLimit',
    'R5Pos.EnumGraph.series_eq': 'R5PosEnumLimit',
    'R5Pos.EnumGraph.supremum': 'R5PosEnumLimit',
    'R5Pos.EnumGraph.unequal': 'R5PosEnumLimit',
    'R5Pos.EnumGraph.bounds': 'R5PosEnumAddress',
    'R5Pos.EnumGraph.digits_eq': 'R5PosEnumAddress',
    'R5Pos.EnumGraph.literal': 'R5PosEnumAddress',
    'R5Pos.EnumGraph.path': 'R5PosEnumAddress',
    'R5Pos.EnumGraph.prices': 'R5PosEnumAddress',
    'R5Pos.EnumGraph.series_rank': 'R5PosEnumAddress',
    'R5Pos.Enum.reach2': 'R5PosEnumCopy',
    'R5Pos.Enum.shift_cap': 'R5PosEnumCopy',
    'R5Pos.Enum.shift_seed': 'R5PosEnumCopy',
    'R5Pos.Enum.solid_cap': 'R5PosEnumCopy',
    'R5Pos.Enum.cap_fixed': 'R5PosEnumJoint',
    'R5Pos.Enum.gamma_lift': 'R5PosEnumJoint',
    'R5Pos.Enum.joint_lift': 'R5PosEnumJoint',
    'R5Pos.Enum.tower_fixed': 'R5PosEnumJoint',
    'R5Pos.Enum.base_solid': 'R5PosEnumHigher',
    'R5Pos.Enum.generated_double': 'R5PosEnumHigher',
    'R5Pos.Enum.generated_upper': 'R5PosEnumHigher',
    'R5Pos.Enum.high_closed': 'R5PosEnumHigher',
    'R5Pos.Enum.high_cofinal': 'R5PosEnumHigher',
    'R5Pos.Enum.high_strict': 'R5PosEnumHigher',
    'R5Pos.Enum.joint_closed': 'R5PosEnumHigher',
    'R5Pos.Enum.joint_strict': 'R5PosEnumHigher',
    'R5Pos.Enum.upper_fixed': 'R5PosEnumHigher',
    'R5Pos.EnumGraph.cap_rank': 'R5PosEnumOmega',
    'R5Pos.EnumGraph.omega_eq': 'R5PosEnumOmega',
    'R5Pos.EnumGraph.cap_gap': 'R5PosEnumBelt',
    'R5Pos.EnumGraph.high_eq': 'R5PosEnumBelt',
    'R5Pos.EnumGraph.high_path': 'R5PosEnumBelt',
    'R5Pos.EnumGraph.low_eq': 'R5PosEnumBelt',
    'R5Pos.EnumGraph.low_path': 'R5PosEnumBelt',
    'R5Pos.EnumGraph.more': 'R5PosEnumBelt',
    'R5Pos.EnumGraph.more_bounds': 'R5PosEnumBelt',
    'R5Pos.EnumGraph.more_prices': 'R5PosEnumBelt',
    'R5Pos.EnumGraph.top_gap': 'R5PosEnumBelt',
    'R5Pos.EnumGraph.turn_eq': 'R5PosEnumBelt',
    'R5Pos.Enum.later_closed': 'R5PosEnumLater',
    'R5Pos.Enum.later_cofinal': 'R5PosEnumLater',
    'R5Pos.Enum.later_strict': 'R5PosEnumLater',
    'R5Pos.Enum.second_fixed': 'R5PosEnumLater',
    'R5Pos.EnumGraph.layer_match': 'R5PosEnumRepeat',
    'R5Pos.EnumGraph.repeat_rank': 'R5PosEnumRepeat',
    'R5Pos.EnumGraph.repeat_series': 'R5PosEnumRepeat',
    'R5Pos.EnumGraph.repeated': 'R5PosEnumRepeat',
    'R5Pos.EnumGraph.repeated_rank': 'R5PosEnumRepeat',
    'R5Pos.EnumGraph.repeated_rising': 'R5PosEnumRepeat',
    'R5Pos.EnumGraph.repeated_sup': 'R5PosEnumRepeat',
    'R5Pos.EnumGraph.last_bounds': 'R5PosEnumFinal',
    'R5Pos.EnumGraph.last_eq': 'R5PosEnumFinal',
    'R5Pos.EnumGraph.last_gap': 'R5PosEnumFinal',
    'R5Pos.EnumGraph.last_path': 'R5PosEnumFinal',
    'R5Pos.EnumGraph.last_price': 'R5PosEnumFinal',
    'R5Pos.EnumGraph.last_series': 'R5PosEnumFinal',
    'R5Pos.EnumGraph.repeat_eq': 'R5PosEnumFinal',
    'R5Pos.EnumGraph.stage_eq': 'R5PosEnumFinal',
    'R5Pos.EnumGraph.stage_price': 'R5PosEnumFinal',
    'R5Pos.EnumGraph.block_gap': 'R5PosEnumGap',
    'R5Pos.EnumGraph.block_ne': 'R5PosEnumGap',
    'R5Pos.EnumGraph.decor_gap': 'R5PosEnumGap',
    'R5Pos.EnumGraph.decor_ne': 'R5PosEnumGap',
    'R5Pos.EnumGraph.early': 'R5PosEnumGap',
    'R5Pos.EnumGraph.inputs': 'R5PosEnumGap',
    'R5Pos.EnumGraph.late': 'R5PosEnumGap',
    'R5Pos.EnumGraph.mass_bound': 'R5PosEnumGap',
    'R5Pos.EnumGraph.member_lt': 'R5PosEnumGap',
    'R5Pos.EnumGraph.shorter': 'R5PosEnumGap',
    'R5Pos.EnumGraph.tail_cross': 'R5PosEnumGap',
    'R5Pos.EnumGraph.frame': 'R5PosEnumWindow',
    'R5Pos.EnumGraph.seven': 'R5PosEnumWindow',
    'R5Pos.EnumGraph.tighten': 'R5PosEnumWindow',
    'R5Pos.Enum.all_fixed': 'R5PosEnumTotal',
    'R5Pos.Enum.both': 'R5PosEnumTotal',
    'R5Pos.Closure.above': 'R5PosClosureIndex',
    'R5Pos.Closure.descend': 'R5PosClosureIndex',
    'R5Pos.Closure.ext': 'R5PosClosureIndex',
    'R5Pos.Closure.family': 'R5PosClosureIndex',
    'R5Pos.Closure.first_normal': 'R5PosClosureIndex',
    'R5Pos.Closure.first_strict': 'R5PosClosureIndex',
    'R5Pos.Closure.fp': 'R5PosClosureIndex',
    'R5Pos.Closure.succ': 'R5PosClosureIndex',
    'R5Pos.Closure.zero': 'R5PosClosureIndex',
    'R5Pos.Closure.be': 'R5PosClosureFrame',
    'R5Pos.Closure.bunch_succ': 'R5PosClosureFrame',
    'R5Pos.Closure.child': 'R5PosClosureFrame',
    'R5Pos.Closure.first': 'R5PosClosureFrame',
    'R5Pos.Closure.frame_solid': 'R5PosClosureFrame',
    'R5Pos.Closure.moved': 'R5PosClosureFrame',
    'R5Pos.Closure.pad_ext': 'R5PosClosureFrame',
    'R5Pos.Closure.pad_len': 'R5PosClosureFrame',
    'R5Pos.Closure.pad_solid': 'R5PosClosureFrame',
    'R5Pos.Closure.shift_frame': 'R5PosClosureFrame',
    'R5Pos.Closure.snoc_solid': 'R5PosClosureFrame',
    'R5Pos.Closure.start': 'R5PosClosureFrame',
    'R5Pos.Closure.advance': 'R5PosClosurePeel',
    'R5Pos.Closure.peel': 'R5PosClosurePeel',
    'R5Pos.Closure.advance_path': 'R5PosClosureChain',
    'R5Pos.Closure.back': 'R5PosClosureChain',
    'R5Pos.Closure.short': 'R5PosClosureChain',
    'R5Pos.Closure.body_eq': 'R5PosClosureCopy',
    'R5Pos.Closure.reach': 'R5PosClosureCopy',
    'R5Pos.Closure.gain': 'R5PosClosureGain',
    'R5Pos.Closure.price': 'R5PosClosureGain',
    'R5Pos.Closure.witness': 'R5PosClosureGain',
    'R5Pos.Closure.blank': 'R5PosClosureInduction',
    'R5Pos.Closure.cover_all': 'R5PosClosureInduction',
    'R5Pos.Closure.successor': 'R5PosClosureInduction',
    'R5Pos.Closure.supply': 'R5PosClosureInduction',
    'R5Pos.Closure.below': 'R5PosClosureSeed',
    'R5Pos.Closure.big': 'R5PosClosureSeed',
    'R5Pos.Closure.lift_path': 'R5PosClosureSeed',
    'R5Pos.Closure.read': 'R5PosClosureSeed',
    'R5Pos.Closure.supply_first': 'R5PosClosureSeed',
    'R5Pos.Closure.supply_under': 'R5PosClosureSeed',
    'R5Pos.Closure.closed': 'R5PosClosureBound',
    'R5Pos.Closure.cofinal': 'R5PosClosureBound',
    'R5Pos.Closure.diag_closed': 'R5PosClosureBound',
    'R5Pos.Closure.endpoint': 'R5PosClosureBound',
    'R5Pos.Closure.fixed': 'R5PosClosureBound',
    'R5Pos.Closure.fn_closed': 'R5PosClosureBound',
    'R5Pos.Closure.strict': 'R5PosClosureBound',
    'R5Pos.ClosureGraph.empty_seat': 'R5PosClosureSeats',
    'R5Pos.ClosureGraph.endSeat': 'R5PosClosureSeats',
    'R5Pos.ClosureGraph.len': 'R5PosClosureSeats',
    'R5Pos.ClosureGraph.move': 'R5PosClosureSeats',
    'R5Pos.ClosureGraph.ne': 'R5PosClosureSeats',
    'R5Pos.ClosureGraph.seat_join': 'R5PosClosureSeats',
    'R5Pos.ClosureGraph.seat_name': 'R5PosClosureSeats',
    'R5Pos.ClosureGraph.seat_series': 'R5PosClosureSeats',
    'R5Pos.ClosureGraph.seat_step': 'R5PosClosureSeats',
    'R5Pos.ClosureGraph.slide_seat': 'R5PosClosureSeats',
    'R5Pos.ClosureGraph.snoc': 'R5PosClosureSeats',
    'R5Pos.ClosureGraph.block_strict': 'R5PosClosurePrice',
    'R5Pos.ClosureGraph.cost_fixed': 'R5PosClosurePrice',
    'R5Pos.ClosureGraph.cost_gt': 'R5PosClosurePrice',
    'R5Pos.ClosureGraph.cost_succ': 'R5PosClosurePrice',
    'R5Pos.ClosureGraph.evaluate': 'R5PosClosurePrice',
    'R5Pos.ClosureGraph.mass_pos': 'R5PosClosurePrice',
    'R5Pos.ClosureGraph.of_rank': 'R5PosClosurePrice',
    'R5Pos.ClosureGraph.controlled': 'R5PosClosureGap',
    'R5Pos.ClosureGraph.cost_ge': 'R5PosClosureGap',
    'R5Pos.ClosureGraph.exclude': 'R5PosClosureGap',
    'R5Pos.ClosureGraph.gap': 'R5PosClosureGap',
    'R5Pos.ClosureGraph.join_gap': 'R5PosClosureGap',
    'R5Pos.ClosureGraph.join_ne': 'R5PosClosureGap',
    'R5Pos.ClosureGraph.join_prefix': 'R5PosClosureGap',
    'R5Pos.ClosureGraph.mass_bound': 'R5PosClosureGap',
    'R5Pos.ClosureGraph.member_lt': 'R5PosClosureGap',
    'R5Pos.ClosureGraph.origin': 'R5PosClosureGap',
    'R5Pos.ClosureGraph.original': 'R5PosClosureGap',
    'R5Pos.ClosureGraph.rank': 'R5PosClosureGap',
    'R5Pos.ClosureGraph.shorter': 'R5PosClosureGap',
    'R5Pos.ClosureGraph.small_add': 'R5PosClosureGap',
    'R5Pos.ClosureGraph.count': 'R5PosClosureStart',
    'R5Pos.ClosureGraph.first_big': 'R5PosClosureStart',
    'R5Pos.ClosureGraph.initial': 'R5PosClosureStart',
    'R5Pos.Closure.adjust': 'R5PosClosureGate',
    'R5Pos.Closure.gate_std': 'R5PosClosureGate',
    'R5Pos.Closure.loop_eq': 'R5PosClosureGate',
    'R5Pos.Closure.push': 'R5PosClosureGate',
    'R5Pos.Closure.read_gate': 'R5PosClosureGate',
    'R5Pos.Closure.first_next': 'R5PosClosureFixed',
    'R5Pos.Closure.gate_cofinal': 'R5PosClosureFixed',
    'R5Pos.Closure.gate_fixed': 'R5PosClosureFixed',
    'R5Pos.ClosureGraph.eps': 'R5PosClosureTop',
    'R5Pos.ClosureGraph.joint_eq': 'R5PosClosureTop',
    'R5Pos.ClosureGraph.single_price': 'R5PosClosureTop',
    'R5Pos.ClosureGraph.small_step': 'R5PosClosureTop',
    'R5Pos.ClosureGraph.top_cut': 'R5PosClosureTop',
    'R5Pos.ClosureGraph.top_gap': 'R5PosClosureTop',
    'R5Pos.ClosureGraph.top_op': 'R5PosClosureTop',
    'R5Pos.ClosureGraph.top_rank': 'R5PosClosureTop',
    'R5Pos.Closure.finite': 'R5PosClosureLater',
    'R5Pos.Closure.later_bound': 'R5PosClosureLater',
    'R5Pos.Closure.later_closed': 'R5PosClosureLater',
    'R5Pos.Closure.later_eq': 'R5PosClosureLater',
    'R5Pos.Closure.later_fixed': 'R5PosClosureLater',
    'R5Pos.Closure.later_fn': 'R5PosClosureLater',
    'R5Pos.Closure.later_next': 'R5PosClosureLater',
    'R5Pos.Closure.limit_fn': 'R5PosClosureLater',
    'R5Pos.Closure.omega': 'R5PosClosureLater',
    'R5Pos.Closure.omega_lt': 'R5PosClosureLater',
    'R5Pos.ClosureGraph.base_control': 'R5PosClosureGeneral',
    'R5Pos.ClosureGraph.base_gap': 'R5PosClosureGeneral',
    'R5Pos.ClosureGraph.base_member': 'R5PosClosureGeneral',
    'R5Pos.ClosureGraph.base_ne': 'R5PosClosureGeneral',
    'R5Pos.ClosureGraph.cost_gap': 'R5PosClosureGeneral',
    'R5Pos.ClosureGraph.exact_base': 'R5PosClosureGeneral',
    'R5Pos.ClosureGraph.bounds': 'R5PosClosureAddress',
    'R5Pos.ClosureGraph.child_eq': 'R5PosClosureAddress',
    'R5Pos.ClosureGraph.literal': 'R5PosClosureAddress',
    'R5Pos.ClosureGraph.path': 'R5PosClosureAddress',
    'R5Pos.ClosureGraph.prices': 'R5PosClosureAddress',
    'R5Pos.ClosureGraph.rising': 'R5PosClosureAddress',
    'R5Pos.ClosureGraph.series_rank': 'R5PosClosureAddress',
    'R5Pos.ClosureGraph.frame': 'R5PosClosureWindow',
    'R5Pos.ClosureGraph.seven': 'R5PosClosureWindow',
    'R5Pos.ClosureGraph.tighten': 'R5PosClosureWindow',
    'R5Pos.Closure.enum_eq': 'R5PosClosureFamily',
    'R5Pos.Closure.enum_lt': 'R5PosClosureFamily',
    'R5Pos.Closure.exact_boundary': 'R5PosClosureFamily',
    'R5Pos.Closure.fixed_iff': 'R5PosClosureFamily',
    'R5Pos.Closure.next_eq': 'R5PosClosureFamily',
    'R5Pos.Closure.next_lt': 'R5PosClosureFamily',
    'R5Pos.ClosureGraph.attained': 'R5PosClosureTotal',
    'R5Pos.ClosureGraph.bounded_family': 'R5PosClosureTotal',
    'R5Pos.ClosureGraph.gap_jump': 'R5PosClosureTotal',
    'R5Pos.ClosureGraph.outside': 'R5PosClosureTotal',
    'R5Pos.ClosureGraph.strict_address': 'R5PosClosureTotal',
    'R5Pos.Uniform.Scale.above': 'R5PosUniformScale',
    'R5Pos.Uniform.Scale.descend': 'R5PosUniformScale',
    'R5Pos.Uniform.Scale.family': 'R5PosUniformScale',
    'R5Pos.Uniform.Scale.first_normal': 'R5PosUniformScale',
    'R5Pos.Uniform.Scale.first_strict': 'R5PosUniformScale',
    'R5Pos.Uniform.Scale.fp': 'R5PosUniformScale',
    'R5Pos.Uniform.Scale.inherit': 'R5PosUniformScale',
    'R5Pos.Uniform.Scale.next_zero': 'R5PosUniformScale',
    'R5Pos.Uniform.Scale.start': 'R5PosUniformScale',
    'R5Pos.Uniform.Scale.succ': 'R5PosUniformScale',
    'R5Pos.Uniform.down': 'R5PosUniformScale',
    'R5Pos.Uniform.origin': 'R5PosUniformScale',
    'R5Pos.Uniform.Scale.blank': 'R5PosUniformGain',
    'R5Pos.Uniform.Scale.cover_all': 'R5PosUniformGain',
    'R5Pos.Uniform.Scale.gain': 'R5PosUniformGain',
    'R5Pos.Uniform.Scale.successor': 'R5PosUniformGain',
    'R5Pos.Uniform.Scale.supply': 'R5PosUniformGain',
    'R5Pos.Uniform.Scale.witness': 'R5PosUniformGain',
    'R5Pos.Uniform.lift_path': 'R5PosUniformRead',
    'R5Pos.Uniform.nested_loop': 'R5PosUniformRead',
    'R5Pos.Uniform.read': 'R5PosUniformRead',
    'R5Pos.Uniform.return_path': 'R5PosUniformRead',
    'R5Pos.Uniform.step': 'R5PosUniformRead',
    'R5Pos.Uniform.successor_lt': 'R5PosUniformRead',
    'R5Pos.Uniform.table': 'R5PosUniformRead',
    'R5Pos.Uniform.body_eq': 'R5PosUniformCopy',
    'R5Pos.Uniform.shift_cap': 'R5PosUniformCopy',
    'R5Pos.Uniform.Root.pos': 'R5PosUniformPromote',
    'R5Pos.Uniform.Scale.cell_lift': 'R5PosUniformPromote',
    'R5Pos.Uniform.Scale.local_fixed': 'R5PosUniformPromote',
    'R5Pos.Uniform.Scale.promote': 'R5PosUniformPromote',
    'R5Pos.Uniform.Scale.promote_of': 'R5PosUniformPromote',
    'R5Pos.Uniform.cap_prefix': 'R5PosUniformPromote',
    'R5Pos.Uniform.cap_solid': 'R5PosUniformPromote',
    'R5Pos.Uniform.initial_lift': 'R5PosUniformPromote',
    'R5Pos.Uniform.double_fixed': 'R5PosUniformTower',
    'R5Pos.Uniform.down_seq': 'R5PosUniformTower',
    'R5Pos.Uniform.tower_prefix': 'R5PosUniformTower',
    'R5Pos.Uniform.tower_props': 'R5PosUniformTower',
    'R5Pos.Uniform.tower_read': 'R5PosUniformTower',
    'R5Pos.Uniform.cofinal': 'R5PosUniformSeed',
    'R5Pos.Uniform.seed_std': 'R5PosUniformSeed',
    'R5Pos.Uniform.strict': 'R5PosUniformSeed',
    'R5Pos.Uniform.uniform_seed': 'R5PosUniformSeed',
    'R5Pos.Uniform.Scale.cost_fixed': 'R5PosUniformPrice',
    'R5Pos.Uniform.Scale.cost_gt': 'R5PosUniformPrice',
    'R5Pos.Uniform.Scale.cost_succ': 'R5PosUniformPrice',
    'R5Pos.Uniform.Scale.evaluate': 'R5PosUniformPrice',
    'R5Pos.Uniform.Scale.of_rank': 'R5PosUniformPrice',
    'R5Pos.Uniform.Scale.diag_of_first': 'R5PosUniformTop',
    'R5Pos.Uniform.Scale.eps': 'R5PosUniformTop',
    'R5Pos.Uniform.Scale.first_le': 'R5PosUniformTop',
    'R5Pos.Uniform.Scale.index_le': 'R5PosUniformTop',
    'R5Pos.Uniform.Scale.jump_gt': 'R5PosUniformTop',
    'R5Pos.Uniform.Scale.small_step': 'R5PosUniformTop',
    'R5Pos.Uniform.Scale.top_rank': 'R5PosUniformTop',
    'R5Pos.UniformGraph.graph_eq': 'R5PosUniformBrick',
    'R5Pos.UniformGraph.graph_rank': 'R5PosUniformBrick',
    'R5Pos.UniformGraph.matching': 'R5PosUniformBrick',
    'R5Pos.UniformGraph.promote': 'R5PosUniformBrick',
    'R5Pos.UniformGraph.slide_triple': 'R5PosUniformBrick',
    'R5Pos.UniformGraph.up_eq': 'R5PosUniformBrick',
    'R5Pos.UniformGraph.chain_step': 'R5PosUniformLimit',
    'R5Pos.UniformGraph.gap': 'R5PosUniformLimit',
    'R5Pos.UniformGraph.limit_eq': 'R5PosUniformLimit',
    'R5Pos.UniformGraph.limit_rank': 'R5PosUniformLimit',
    'R5Pos.UniformGraph.reached': 'R5PosUniformLimit',
    'R5Pos.UniformGraph.rising': 'R5PosUniformLimit',
    'R5Pos.UniformGraph.series_eq': 'R5PosUniformLimit',
    'R5Pos.UniformGraph.supremum': 'R5PosUniformLimit',
    'R5Pos.UniformGraph.unequal': 'R5PosUniformLimit',
    'R5Pos.UniformGraph.bounds': 'R5PosUniformAddress',
    'R5Pos.UniformGraph.digits_eq': 'R5PosUniformAddress',
    'R5Pos.UniformGraph.literal': 'R5PosUniformAddress',
    'R5Pos.UniformGraph.old': 'R5PosUniformAddress',
    'R5Pos.UniformGraph.path': 'R5PosUniformAddress',
    'R5Pos.UniformGraph.ranks': 'R5PosUniformAddress',
    'R5Pos.UniformGraph.series_rank': 'R5PosUniformAddress',
    'R5Pos.UniformGraph.attained': 'R5PosUniformWindow',
    'R5Pos.UniformGraph.branch': 'R5PosUniformWindow',
    'R5Pos.UniformGraph.frame': 'R5PosUniformWindow',
    'R5Pos.UniformGraph.seven': 'R5PosUniformWindow',
    'R5Pos.UniformGraph.tighten': 'R5PosUniformWindow',
    'R5Pos.Uniform.between_seed': 'R5PosUniformDecode',
    'R5Pos.Uniform.count_head': 'R5PosUniformDecode',
    'R5Pos.Uniform.decode': 'R5PosUniformDecode',
    'R5Pos.Uniform.depth_head': 'R5PosUniformDecode',
    'R5Pos.Uniform.depth_stair': 'R5PosUniformDecode',
    'R5Pos.Uniform.run_empty': 'R5PosUniformDecode',
    'R5Pos.Uniform.run_one': 'R5PosUniformDecode',
    'R5Pos.Uniform.seed_index': 'R5PosUniformDecode',
    'R5Pos.Uniform.stair_depth': 'R5PosUniformDecode',
    'R5Pos.Uniform.stair_lt': 'R5PosUniformDecode',
    'R5Pos.Uniform.strip': 'R5PosUniformDecode',
    'R5Pos.Translate.ceiling': 'R5PosUniformTranslate',
    'R5Pos.Translate.compare': 'R5PosUniformTranslate',
    'R5Pos.Translate.decode': 'R5PosUniformTranslate',
    'R5Pos.Translate.digits': 'R5PosUniformTranslate',
    'R5Pos.Translate.first_iff': 'R5PosUniformTranslate',
    'R5Pos.Translate.first_unique': 'R5PosUniformTranslate',
    'R5Pos.Translate.high': 'R5PosUniformTranslate',
    'R5Pos.Translate.path': 'R5PosUniformTranslate',
    'R5Pos.Translate.range': 'R5PosUniformTranslate',
    'R5Pos.Translate.rank': 'R5PosUniformTranslate',
    'R5Pos.Translate.row_time': 'R5PosUniformTranslate',
    'R5Pos.Translate.selected': 'R5PosUniformTranslate',
    'R5Pos.Translate.strict_cut': 'R5PosUniformTranslate',
    'R5Pos.Translate.upper': 'R5PosUniformTranslate',
    'R5Pos.Uniform.Hull.bound': 'R5PosUniformHull',
    'R5Pos.Uniform.add': 'R5PosUniformHull',
    'R5Pos.Uniform.cost_lt': 'R5PosUniformHull',
    'R5Pos.Uniform.derivative_at': 'R5PosUniformHull',
    'R5Pos.Uniform.eps': 'R5PosUniformHull',
    'R5Pos.Uniform.fn_at': 'R5PosUniformHull',
    'R5Pos.Uniform.hull_iff': 'R5PosUniformHull',
    'R5Pos.Uniform.joint_next': 'R5PosUniformHull',
    'R5Pos.Uniform.jump_lt': 'R5PosUniformHull',
    'R5Pos.Uniform.next_gt': 'R5PosUniformHull',
    'R5Pos.Uniform.normal_at': 'R5PosUniformHull',
    'R5Pos.Uniform.plus': 'R5PosUniformHull',
    'R5Pos.UniformGraph.inputs': 'R5PosUniformJoin',
    'R5Pos.UniformGraph.join_gap': 'R5PosUniformJoin',
    'R5Pos.UniformGraph.join_ne': 'R5PosUniformJoin',
    'R5Pos.UniformGraph.small': 'R5PosUniformJoin',
    'R5Pos.UniformGraph.top_gap': 'R5PosUniformJoin',
    'R5Pos.Uniform.double_eq': 'R5PosUniformShift',
    'R5Pos.Uniform.shift_double': 'R5PosUniformShift',
    'R5Pos.Uniform.joint_lift': 'R5PosUniformJoint',
    'R5Pos.Uniform.base_solid': 'R5PosUniformHigh',
    'R5Pos.Uniform.generated_high': 'R5PosUniformHigh',
    'R5Pos.Uniform.high_lift': 'R5PosUniformHigh',
    'R5Pos.Uniform.all_fixed': 'R5PosUniformLater',
    'R5Pos.Uniform.before': 'R5PosUniformLater',
    'R5Pos.Uniform.bracket': 'R5PosUniformLater',
    'R5Pos.Uniform.first_fixed': 'R5PosUniformLater',
    'R5Pos.Uniform.high_fixed': 'R5PosUniformLater',
    'R5Pos.Uniform.later_bound': 'R5PosUniformLater',
    'R5Pos.Uniform.later_strict': 'R5PosUniformLater',
    'R5Pos.UniformGraph.layer_match': 'R5PosUniformOmega',
    'R5Pos.UniformGraph.omega_eq': 'R5PosUniformOmega',
    'R5Pos.UniformGraph.repeat_rank': 'R5PosUniformOmega',
    'R5Pos.UniformGraph.repeat_series': 'R5PosUniformOmega',
    'R5Pos.UniformGraph.repeated': 'R5PosUniformOmega',
    'R5Pos.UniformGraph.repeated_rank': 'R5PosUniformOmega',
    'R5Pos.UniformGraph.repeated_rising': 'R5PosUniformOmega',
    'R5Pos.UniformGraph.repeated_sup': 'R5PosUniformOmega',
    'R5Pos.UniformGraph.last_bounds': 'R5PosUniformLast',
    'R5Pos.UniformGraph.last_digits': 'R5PosUniformLast',
    'R5Pos.UniformGraph.last_eq': 'R5PosUniformLast',
    'R5Pos.UniformGraph.last_gap': 'R5PosUniformLast',
    'R5Pos.UniformGraph.last_literal': 'R5PosUniformLast',
    'R5Pos.UniformGraph.last_path': 'R5PosUniformLast',
    'R5Pos.UniformGraph.last_rank': 'R5PosUniformLast',
    'R5Pos.UniformGraph.last_series': 'R5PosUniformLast',
    'R5Pos.UniformGraph.later_match': 'R5PosUniformLast',
    'R5Pos.UniformGraph.limit_lt': 'R5PosUniformLast',
    'R5Pos.UniformGraph.attained_last': 'R5PosUniformEdge',
    'R5Pos.UniformGraph.classification': 'R5PosUniformEdge',
    'R5Pos.UniformGraph.edges': 'R5PosUniformEdge',
    'R5Pos.UniformGraph.inside': 'R5PosUniformEdge',
    'R5Pos.UniformGraph.route': 'R5PosUniformEdge',
    'R5Pos.UniformGraph.tighten_last': 'R5PosUniformEdge',
    'R5Pos.Uniform.Mix.bound': 'R5PosUniformMix',
    'R5Pos.Uniform.complete_next': 'R5PosUniformMix',
    'R5Pos.Uniform.later_cost': 'R5PosUniformMix',
    'R5Pos.Uniform.later_fn': 'R5PosUniformMix',
    'R5Pos.Uniform.later_gt': 'R5PosUniformMix',
    'R5Pos.Uniform.later_jump': 'R5PosUniformMix',
    'R5Pos.Uniform.later_level': 'R5PosUniformMix',
    'R5Pos.Uniform.mix_iff': 'R5PosUniformMix',
    'R5Pos.Uniform.next_lt': 'R5PosUniformMix',
    'R5Pos.Translate.code_last': 'R5PosUniformTotal',
    'R5Pos.Translate.equal': 'R5PosUniformTotal',
    'R5Pos.Translate.generated_cut': 'R5PosUniformTotal',
    'R5Pos.Translate.left': 'R5PosUniformTotal',
    'R5Pos.Translate.one_step': 'R5PosUniformTotal',
    'R5Pos.Translate.right': 'R5PosUniformTotal',
    'R5Band.order': 'R5BandOrder',
    'R5Band.strict': 'R5BandOrder',
    'R5Band.higher': 'R5BandCofinal',
    'R5Band.uniform': 'R5BandCofinal',
    'R5Band.common': 'R5BandUniform',
    'R5Band.later': 'R5BandUniform',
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
        axioms = 'propext, Quot.sound' if name in ('R5TriLower.by_Q', 'R5Address.example_Q', 'R5Pos.Graph.address', 'R5Pos.TowerGraph.address', 'R5Pos.Deep.loop_empty', 'R5Pos.Deep.seq_cols', 'R5Pos.DeepGraph.addresses', 'R5Band.identity', 'R5Band.initial', 'R5Band.trunk_path', 'R5Band.slide_lift', 'R5Band.series_next', 'R5Band.wrapped', 'R5Band.address', 'R5Band.stage_eq', 'R5Pos.Iter.cancel', 'R5Pos.Iter.solid', 'R5Pos.Iter.copies_solid', 'R5Pos.Iter.place_columns', 'R5Pos.Iter.row_props', 'R5Pos.Iter.props', 'R5Pos.IterGraph.addresses', 'R5Pos.IterGraph.address', 'R5Pos.IterGraph.P_frame', 'R5Pos.IterGraph.U_frame', 'R5Pos.IterGraph.literal', 'R5Pos.Zeta.copies_solid', 'R5Pos.Zeta.empty', 'R5Pos.Zeta.insert_columns', 'R5Pos.Zeta.solid', 'R5Pos.Zeta.pad_len', 'R5Pos.Zeta.earlier', 'R5Pos.Zeta.row_props', 'R5Pos.Zeta.source_prefix', 'R5Pos.ZetaGraph.address', 'R5Pos.ZetaGraph.literal', 'R5Pos.Limit.chunk_solid', 'R5Pos.Limit.grouped_len', 'R5Pos.LimitGraph.child', 'R5Pos.LimitGraph.square_eq', 'R5Pos.LimitGraph.address', 'R5Pos.LimitGraph.frame', 'R5Pos.Diag.moved', 'R5Pos.DiagGraph.diag_eq', 'R5Pos.DiagGraph.address', 'R5Pos.DiagGraph.frame', 'R5Pos.DiagGraph.literal', 'R5Pos.Vertical.ds', 'R5Pos.Vertical.ext_snoc', 'R5Pos.Vertical.full_shift', 'R5Pos.Vertical.loop_empty', 'R5Pos.Vertical.map_full', 'R5Pos.Vertical.app', 'R5Pos.Vertical.shift', 'R5Pos.Vertical.moved', 'R5Pos.VerticalGraph.shorter', 'R5Pos.VerticalGraph.address', 'R5Pos.Fork.chunk_solid', 'R5Pos.Fork.solid_handle', 'R5Pos.ForkGraph.literal_bridge', 'R5Pos.ForkGraph.partial_route', 'R5Pos.ForkGraph.run_digits', 'R5Pos.EnumGraph.block_next', 'R5Pos.EnumGraph.cap_eq', 'R5Pos.EnumGraph.endSeat', 'R5Pos.EnumGraph.len', 'R5Pos.EnumGraph.move', 'R5Pos.EnumGraph.ne', 'R5Pos.EnumGraph.seat_series', 'R5Pos.EnumGraph.snoc', 'R5Pos.EnumGraph.joint_eq', 'R5Pos.EnumGraph.slide_pair', 'R5Pos.EnumGraph.upgrade_eq', 'R5Pos.EnumGraph.literal', 'R5Pos.Enum.base_solid', 'R5Pos.EnumGraph.more', 'R5Pos.EnumGraph.turn_eq', 'R5Pos.EnumGraph.repeat_series', 'R5Pos.EnumGraph.shorter', 'R5Pos.Closure.moved', 'R5Pos.Closure.pad_len', 'R5Pos.Closure.shift_frame', 'R5Pos.ClosureGraph.empty_seat', 'R5Pos.ClosureGraph.endSeat', 'R5Pos.ClosureGraph.len', 'R5Pos.ClosureGraph.move', 'R5Pos.ClosureGraph.ne', 'R5Pos.ClosureGraph.seat_join', 'R5Pos.ClosureGraph.seat_name', 'R5Pos.ClosureGraph.seat_series', 'R5Pos.ClosureGraph.slide_seat', 'R5Pos.ClosureGraph.snoc', 'R5Pos.ClosureGraph.join_prefix', 'R5Pos.ClosureGraph.shorter', 'R5Pos.ClosureGraph.joint_eq', 'R5Pos.Uniform.Root.pos', 'R5Pos.UniformGraph.slide_triple', 'R5Pos.UniformGraph.up_eq', 'R5Pos.Uniform.base_solid', 'R5Pos.UniformGraph.repeat_series') else 'propext, Classical.choice, Quot.sound'
        if name in ('R5Pos.Iter.pair_solid', 'R5Pos.Iter.source_solid', 'R5Pos.IterGraph.crown_eq', 'R5Pos.IterGraph.ladder_eq', 'R5Pos.IterGraph.triple_eq', 'R5Pos.Zeta.entries', 'R5Pos.Zeta.extend_mask', 'R5Pos.Zeta.pad_solid', 'R5Pos.Zeta.shift_pile', 'R5Pos.ZetaGraph.gate_eq', 'R5Pos.Limit.grouped_solid', 'R5Pos.Diag.be', 'R5Pos.Diag.bp', 'R5Pos.Diag.hc', 'R5Pos.Diag.shift', 'R5Pos.Vertical.dressed', 'R5Pos.Vertical.ext_len', 'R5Pos.Vertical.cols', 'R5Pos.Vertical.be', 'R5Pos.Vertical.bp', 'R5Pos.Vertical.leading', 'R5Pos.VerticalGraph.fork_eq', 'R5Pos.ForkGraph.bridge_eq', 'R5Pos.EnumGraph.top_cut', 'R5Pos.EnumGraph.limit_eq', 'R5Pos.Enum.solid_cap', 'R5Pos.Closure.be', 'R5Pos.Closure.frame_solid', 'R5Pos.Closure.pad_ext', 'R5Pos.Closure.pad_solid', 'R5Pos.Closure.snoc_solid', 'R5Pos.Closure.body_eq', 'R5Pos.ClosureGraph.top_cut', 'R5Pos.Uniform.body_eq', 'R5Pos.Uniform.cap_prefix', 'R5Pos.Uniform.cap_solid', 'R5Pos.Uniform.tower_prefix', 'R5Pos.Uniform.count_head', 'R5Pos.Uniform.depth_head', 'R5Pos.Uniform.depth_stair', 'R5Pos.Uniform.run_empty', 'R5Pos.Uniform.run_one', 'R5Pos.Uniform.seed_index', 'R5Pos.Uniform.double_eq'):
            axioms = 'propext'
        expected = f"'{name}' depends on axioms: [{axioms}]"
        if name in ('R5Pos.Vertical.dn', 'R5Pos.Closure.bunch_succ', 'R5Pos.Closure.push'):
            expected = f"'{name}' does not depend on any axioms"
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
    script = script.replace('namespace UpperClosure', 'set_option maxRecDepth 16000\nset_option maxHeartbeats 10000000\nnamespace UpperClosure')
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
    if len(files) != 2109 or sum(n.startswith('R5') for n in files) != 1849:
        parser.error('Expected 1849 R5 modules and 260 bridge modules')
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
