import Statements.BombieriLangConjecture
import P.ArithmeticHyperbolicity.LogGeneralType.LangVojtaGenerated

namespace BombieriLangConjectureProofB

theorem definitions_agree :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.Arithmetic.V.SchemeSetting.wedgeD ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.Arithmetic.V.SchemeSetting.PluriForm ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.Arithmetic.V.SchemeSetting.HasTrdeg ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.Arithmetic.V.SchemeSetting.IndependentRatios ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.OffBoundary = @_root_.Arithmetic.Hyperbolic.Log.OffBoundary ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogOn = @_root_.Arithmetic.Hyperbolic.Log.IsLogOn ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @_root_.Arithmetic.Hyperbolic.Log.IsLogGeneralType ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.HyperbolicFinite = @_root_.Arithmetic.Hyperbolic.HyperbolicFinite :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def rootArithmetic_4 {k K : Type} [Field k] [Field K] [Algebra k K] (Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K) :
    _root_.Arithmetic.V.SchemeSetting.Model k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  adjoin_x := Y.adjoin_x

def bombieriLangConjectureArithmetic {k K : Type} [Field k] [Field K] [Algebra k K] (Y : _root_.Arithmetic.V.SchemeSetting.Model k K) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  adjoin_x := Y.adjoin_x

theorem inverse {k K : Type} [Field k] [Field K] [Algebra k K] :
    (∀ Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K, bombieriLangConjectureArithmetic (rootArithmetic_4 Y) = Y) ∧
      ∀ Y : _root_.Arithmetic.V.SchemeSetting.Model k K, rootArithmetic_4 (bombieriLangConjectureArithmetic Y) = Y :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem bombieriLangConjectureIffRoot_2 : BombieriLangConjecture.Arithmetic.Hyperbolic.Log.LangVojtaGenerated ↔ _root_.Arithmetic.Hyperbolic.Log.LangVojtaGenerated :=
  ⟨fun h k K _ _ _ _ Y => h k K (bombieriLangConjectureArithmetic Y), fun h k K _ _ _ _ Y => h k K (rootArithmetic_4 Y)⟩

theorem iff : BombieriLangConjecture.LangVojtaFiniteness ↔
    ((type_of% @Arithmetic.Hyperbolic.Log.langVojtaGenerated) ∧ (type_of% @Arithmetic.Hyperbolic.hyperbolicFinite)) :=
  and_congr bombieriLangConjectureIffRoot_2 Iff.rfl

theorem theoremProved : BombieriLangConjecture.LangVojtaFiniteness :=
  iff.2 ⟨Arithmetic.Hyperbolic.Log.langVojtaGenerated, Arithmetic.Hyperbolic.hyperbolicFinite⟩

end BombieriLangConjectureProofB
