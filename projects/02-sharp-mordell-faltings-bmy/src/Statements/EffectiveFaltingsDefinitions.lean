import Statements.EffectiveFaltings
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.GroundNumberFieldCondition

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace EffectiveFaltingsAdditionLawsExistTheory

theorem definitions_agree :
    @EffectiveFaltings.AbelianSetting.Algebraic = @_root_.AbelianSetting.Algebraic ∧
    @EffectiveFaltings.AbelianSetting.Ground = @_root_.AbelianSetting.Ground ∧
    @EffectiveFaltings.AbelianSetting.specMap = @_root_.AbelianSetting.specMap ∧
    @EffectiveFaltings.AbelianSetting.value = @_root_.AbelianSetting.value ∧
    @EffectiveFaltings.Corollaries.LogCotangent.Homogeneous = @_root_.Corollaries.LogCotangent.Homogeneous ∧
    @EffectiveFaltings.Corollaries.LogCotangent.coeffHeight = @_root_.Corollaries.LogCotangent.coeffHeight :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev rootAbelianSetting_2 {K : Type} [Field K] (A : EffectiveFaltings.AbelianSetting.AbelianVariety K) :
    _root_.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev rootAbelianSetting {K : EffectiveFaltings.AbelianSetting.Ground} {A : EffectiveFaltings.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : _root_.AbelianSetting.AbelianVariety.Charts (K := K) (rootAbelianSetting_2 A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev effectiveFaltingsAbelianSetting {K : Type} [Field K] (A : _root_.AbelianSetting.AbelianVariety K) :
    EffectiveFaltings.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev effectiveFaltingsAbelianSetting_2 {K : _root_.AbelianSetting.Ground} {A : _root_.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : EffectiveFaltings.AbelianSetting.AbelianVariety.Charts (K := K) (effectiveFaltingsAbelianSetting A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

theorem effectiveFaltingsIffRoot (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltings.AbelianSetting.OffCosetsWith a B ↔ _root_.AbelianSetting.OffCosetsWith a B := by
  constructor
  · intro h g K i1Impl A r c
    exact @h g K i1Impl (effectiveFaltingsAbelianSetting A) r (effectiveFaltingsAbelianSetting_2 c)
  · intro h g K i1Impl A r c
    exact @h g K i1Impl (rootAbelianSetting_2 A) r (rootAbelianSetting c)

theorem bGt : EffectiveFaltings.AbelianSetting.AdditionLawsExist ↔ _root_.AbelianSetting.AdditionLawsExist := by
  constructor
  · intro h K i1Impl A r c
    exact @h K i1Impl (effectiveFaltingsAbelianSetting A) r (effectiveFaltingsAbelianSetting_2 c)
  · intro h K i1Impl A r c
    exact @h K i1Impl (rootAbelianSetting_2 A) r (rootAbelianSetting c)

end EffectiveFaltingsAdditionLawsExistTheory

end
