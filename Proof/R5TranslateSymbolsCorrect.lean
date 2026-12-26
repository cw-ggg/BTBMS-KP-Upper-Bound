import R5TranslateSymbolsAlias
import R5TranslateImpSingle

/-! 直接提供原子目录所需的三项全模型方程。 -/
set_option autoImplicit false
namespace R5TranslateSymbols
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateEnd R5TranslateImp R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))

theorem correct_P : Correct R (R5TruthArithmetic.fuel P) := program_iff R

variable {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G) {d e : N L}

theorem single_P (s : Shared J (tests fuel d e)) : Single ((catalogue J).rule (env R d e)) :=
  R5TranslateImp.single J R (correct_P R) s

theorem decoder_P (s : Shared J (tests fuel d e)) (Q : Diagram R ((catalogue J).rule (env R d e)))
    {T : Obj V} (r : Q.Reads T) : R5TranslateRows.Decoder R Q.d T Q.I :=
  R5TranslateImp.decoder J R (correct_P R) s Q r

end R5TranslateSymbols
