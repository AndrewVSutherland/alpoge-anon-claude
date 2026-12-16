import Statements.BombieriLangHypersurface
import P.TranscendenceValuations.CurvePlaces.GeneralOver
import P.BombieriLangHeights.GeneralTypeModels.SizedDataExist

namespace BombieriLangHypersurfaceProof

theorem definitions_agree :
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.Arithmetic.V.EffectiveForm.Bounded ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.Arithmetic.V.EffectiveForm.Exceptional ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.Arithmetic.V.EffectiveForm.AlgOfSize ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.Arithmetic.V.EffectiveForm.QuotOfSize ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.Arithmetic.V.SchemeSetting.wedgeD ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.Arithmetic.V.SchemeSetting.PluriForm ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.Arithmetic.V.SchemeSetting.IsRegularOn ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.Arithmetic.V.SchemeSetting.HasTrdeg ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.Arithmetic.V.SchemeSetting.IsDivisorial ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.Arithmetic.V.SchemeSetting.IndependentRatios ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.Arithmetic.V.SchemeSetting.IsGeneralType ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @_root_.Arithmetic.V.SchemeSetting.BigDivisorial :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def rootArithmetic_4 {k : Type} [Field k] (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : _root_.Arithmetic.V.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def bombieriLangConjectureArithmetic {k : Type} [Field k] (V : _root_.Arithmetic.V.SchemeSetting.ProjVariety k) : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, bombieriLangConjectureArithmetic (rootArithmetic_4 V) = V) ∧
      ∀ V : _root_.Arithmetic.V.SchemeSetting.ProjVariety k, rootArithmetic_4 (bombieriLangConjectureArithmetic V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem bombieriLangHypersurfaceIffRoot_2 (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.DivisorialModels.OneHypersurface G ↔ _root_.Arithmetic.DivisorialModels.OneHypersurface G :=
  ⟨fun h g k _ _ θ V => h g k θ (bombieriLangConjectureArithmetic V), fun h g k _ _ θ V => h g k θ (rootArithmetic_4 V)⟩

theorem shafarevichVarietiesIffRoot_2 (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver G ↔ _root_.Arithmetic.ProjectiveHeights.GeneralOver G :=
  ⟨fun h g k _ _ θ V => h g k θ (bombieriLangConjectureArithmetic V), fun h g k _ _ θ V => h g k θ (rootArithmetic_4 V)⟩

theorem bombieriLangHypersurfaceIffRoot (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.OneHypersurfaceOver G ↔ _root_.Arithmetic.ProjectiveHeights.OneHypersurfaceOver G :=
  ⟨fun h g k _ _ θ V => h g k θ (bombieriLangConjectureArithmetic V), fun h g k _ _ θ V => h g k θ (rootArithmetic_4 V)⟩

theorem bombieriLangHypersurfaceIffRoot_3 : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist ↔ _root_.Arithmetic.V.SchemeSetting.SizedDataExist :=
  ⟨fun h k _ _ V => h k (bombieriLangConjectureArithmetic V), fun h k _ _ V => h k (rootArithmetic_4 V)⟩

theorem iff : BombieriLangHypersurface.Statement ↔ ((type_of% @Arithmetic.DivisorialModels.oneHypersurface_ack) ∧
    ((type_of% @Arithmetic.ProjectiveHeights.generalOver_ack) ∧ (type_of% @Arithmetic.ProjectiveHeights.oneHypersurfaceOver_ack)) ∧
      (type_of% @Arithmetic.V.SchemeSetting.sizedDataExist)) :=
  and_congr (bombieriLangHypersurfaceIffRoot_2 _) (and_congr (and_congr (shafarevichVarietiesIffRoot_2 _) (bombieriLangHypersurfaceIffRoot _)) bombieriLangHypersurfaceIffRoot_3)

theorem theoremProved : BombieriLangHypersurface.Statement :=
  iff.2 ⟨Arithmetic.DivisorialModels.oneHypersurface_ack, ⟨Arithmetic.ProjectiveHeights.generalOver_ack,
    Arithmetic.ProjectiveHeights.oneHypersurfaceOver_ack⟩, Arithmetic.V.SchemeSetting.sizedDataExist⟩

end BombieriLangHypersurfaceProof
