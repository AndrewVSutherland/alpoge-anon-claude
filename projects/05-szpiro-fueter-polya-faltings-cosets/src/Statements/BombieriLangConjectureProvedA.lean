import Statements.BombieriLangConjecture
import P.BombieriLangHeights.DivisorialModels.SchemeSetting2

namespace BombieriLangConjectureProofA

theorem definitions_agree :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.Arithmetic.V.EffectiveForm.Bounded ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.Arithmetic.V.EffectiveForm.Exceptional ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.Arithmetic.V.EffectiveForm.AlgOfSize ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.Arithmetic.V.EffectiveForm.QuotOfSize ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.Arithmetic.V.SchemeSetting.wedgeD ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.Arithmetic.V.SchemeSetting.PluriForm ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.Arithmetic.V.SchemeSetting.IsRegularOn ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.Arithmetic.V.SchemeSetting.HasTrdeg ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.Arithmetic.V.SchemeSetting.IsDivisorial ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.Arithmetic.V.SchemeSetting.IndependentRatios ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.Arithmetic.V.SchemeSetting.IsGeneralType ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @_root_.Arithmetic.V.SchemeSetting.BigDivisorial :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def rootArithmetic_4 {k : Type} [Field k] (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : _root_.Arithmetic.V.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def bombieriLangConjectureArithmetic {k : Type} [Field k] (V : _root_.Arithmetic.V.SchemeSetting.ProjVariety k) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, bombieriLangConjectureArithmetic (rootArithmetic_4 V) = V) ∧
      ∀ V : _root_.Arithmetic.V.SchemeSetting.ProjVariety k, rootArithmetic_4 (bombieriLangConjectureArithmetic V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem bombieriLangConjectureIffRoot_3 : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ↔ _root_.Arithmetic.V.SchemeSetting.BombieriLang :=
  ⟨fun h k _ _ V => h k (bombieriLangConjectureArithmetic V), fun h k _ _ V => h k (rootArithmetic_4 V)⟩

theorem bombieriLangConjectureIffRoot (G : ℕ → ℕ) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G ↔ _root_.Arithmetic.V.SchemeSetting.BombieriLangWith G :=
  ⟨fun h g k _ _ θ V => h g k θ (bombieriLangConjectureArithmetic V), fun h g k _ _ θ V => h g k θ (rootArithmetic_4 V)⟩

theorem iff : BombieriLangConjecture.BombieriLangBound ↔
    ((type_of% @Arithmetic.DivisorialModels.bombieriLang) ∧ (type_of% @Arithmetic.DivisorialModels.bombieriLangWith_ack)) :=
  and_congr bombieriLangConjectureIffRoot_3 (bombieriLangConjectureIffRoot _)

theorem theoremProved : BombieriLangConjecture.BombieriLangBound :=
  iff.2 ⟨Arithmetic.DivisorialModels.bombieriLang, Arithmetic.DivisorialModels.bombieriLangWith_ack⟩

end BombieriLangConjectureProofA
