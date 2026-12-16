import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem zNeAlgebraMap_2 (hC : PlaceValuationIdentityCondition_3) (P : PlaceImpl k F) {z : F}
    (hz : P.valuationIdentity z = 1) (c : k) : z ≠ algebraMap k F c := by
  intro hc
  by_cases h0 : c = 0
  · rw [hc, h0, map_zero, P.valuationEqWithZero] at hz
    exact absurd hz (by norm_num)
  · rw [hc, hC k F P c h0] at hz
    exact absurd hz (by norm_num)

private theorem restrictScalarsDerivation (hX : PlaceDerivationCondition) (hR : PlaceCondition_3) (P : PlaceImpl k F) {t : F}
    (ht : P.valuationIdentity t = 1) (D : Derivation k F F) (hD : D t = 1) {f : F} (hf : P.oneLeFinrank 0 f) :
    P.oneLeFinrank 0 (D f) := by
  have h := (hX k F P t (D.restrictScalars ℤ) 0 ht (fun c => by simp)).1
  have h1 : (D.restrictScalars ℤ) t ∈ P.R := by
    rw [Derivation.restrictScalars_apply, hD]
    exact P.R.one_mem
  exact (hR k F P _).mp (h.mpr h1 f ((hR k F P f).mpr hf))

private theorem valuationIdentityIdentity_93 (hX : PlaceDerivationCondition) (hO : DerivationCondition_4) (hM : PlaceValuationIdentityCondition_2)
    (hE : FrameCondition_3) (hC : PlaceValuationIdentityCondition_3) (hR : PlaceCondition_3) (Φ : Frame k F) (P : PlaceImpl k F) {z t : F}
    (hz : P.valuationIdentity z = 1) (ht : P.valuationIdentity t = 1) : P.valuationIdentity (Φ.D z) = P.valuationIdentity (Φ.D t) := by
  obtain ⟨Dt, hDt⟩ := hE k F t (zNeAlgebraMap_2 hC P ht)
  obtain ⟨SizedSubringUnivDescPochhammerClass, hDz⟩ := hE k F z (zNeAlgebraMap_2 hC P hz)
  have hΦ : Φ.D z = Φ.D t * Dt z := by
    conv_lhs => rw [hO k F Dt Φ.D t hDt]
    rw [Derivation.smul_apply, smul_eq_mul]
  have hprodImpl : Dt z * SizedSubringUnivDescPochhammerClass t = 1 := by
    have h := congrArg (fun d : Derivation k F F => d t) (hO k F SizedSubringUnivDescPochhammerClass Dt z hDz)
    simp only [Derivation.smul_apply, smul_eq_mul] at h
    rw [← h, hDt]
  have hz0Impl : Dt z ≠ 0 := left_ne_zero_of_mul_eq_one hprodImpl
  have ht0Impl : SizedSubringUnivDescPochhammerClass t ≠ 0 := right_ne_zero_of_mul_eq_one hprodImpl
  have hgzImpl : P.oneLeFinrank 0 (Dt z) :=
    restrictScalarsDerivation hX hR P ht Dt hDt (Or.inr (by rw [hz]; norm_num))
  have hgt : P.oneLeFinrank 0 (SizedSubringUnivDescPochhammerClass t) :=
    restrictScalarsDerivation hX hR P hz SizedSubringUnivDescPochhammerClass hDz (Or.inr (by rw [ht]; norm_num))
  have hsum : P.valuationIdentity (Dt z) + P.valuationIdentity (SizedSubringUnivDescPochhammerClass t) = 0 := by
    rw [← hM k F P _ _ hz0Impl ht0Impl, hprodImpl, P.valuationIdentityIffExp hM]
  have h1 := (P.valuationIdentityIff hz0Impl).mp hgzImpl
  have h2 := (P.valuationIdentityIff ht0Impl).mp hgt
  have hD0 : Φ.D t ≠ 0 := Φ.valueNeZero_19 hC hE hO P ht
  rw [hΦ, hM k F P _ _ hD0 hz0Impl]
  omega

theorem unfoldFrame_3 : DerivationConditionFrameCondition := by
  intro hX _ hO hM hP hF hE _ hC hR k F _ _ _ _ Φ P z hz
  unfold Frame.K
  rw [EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ (hF k F Φ)]
  rw [valuationIdentityIdentity_93 hX hO hM hE hC hR Φ P (P.evalIdentity_6 hP) hz]

end Arithmetic.FunctionFieldCurves
