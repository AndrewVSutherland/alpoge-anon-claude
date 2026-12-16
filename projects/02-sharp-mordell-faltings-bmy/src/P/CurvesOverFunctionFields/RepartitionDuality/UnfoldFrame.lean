import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace IsPWONegSuccEqTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem valueEqZero_668 (P : PlaceImpl k F) (z f : F) {i : ℤ} (h : i < P.valuationIdentity f) :
    P.aevalEqZero_4 z i f = 0 := by
  unfold PlaceImpl.aevalEqZero_4
  simp [h]

private theorem coeffIdentity_58 (P : PlaceImpl k F) (z f : F) (i : ℤ) :
    (P.powerSeriesExpand z f).coeff i = P.aevalEqZero_4 z i f := by
  have hs : (Function.support fun i => P.aevalEqZero_4 z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.valuationIdentity f, ?_⟩).isPWO
    intro j hj
    by_contra hlt
    exact hj (valueEqZero_668 P z f (lt_of_not_ge hlt))
  unfold PlaceImpl.powerSeriesExpand
  simp only [hs, ↓reduceDIte]

variable [IrreducibleSubmoduleCondition k F]

private theorem valuationIdentityIffExp (hC : PlaceValuationIdentityCondition_3) (P : PlaceImpl k F) : P.valuationIdentity 1 = 0 := by
  simpa using hC k F P 1 one_ne_zero

private theorem orderIdentity (hC : PlaceValuationIdentityCondition_3) (hM : PlaceValuationIdentityCondition_2) (P : PlaceImpl k F) {a : F} (ha : a ≠ 0) :
    P.valuationIdentity a⁻¹ = -P.valuationIdentity a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valuationIdentityIffExp hC] at h
  omega

private theorem orderIdentity_3 (hC : PlaceValuationIdentityCondition_3) (hM : PlaceValuationIdentityCondition_2) (P : PlaceImpl k F) {a : F} (ha : a ≠ 0) :
    ∀ n : ℕ, P.valuationIdentity (a ^ n) = n * P.valuationIdentity a
  | 0 => by simp [valuationIdentityIffExp hC]
  | n + 1 => by
    rw [pow_succ, hM k F P _ _ (pow_ne_zero n ha) ha, orderIdentity_3 hC hM P ha n]
    push_cast
    ring

private theorem valuationIdentityIdentity (hC : PlaceValuationIdentityCondition_3) (hM : PlaceValuationIdentityCondition_2) (P : PlaceImpl k F) {a : F} (ha : a ≠ 0)
    (n : ℤ) : P.valuationIdentity (a ^ n) = n * P.valuationIdentity a := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, orderIdentity_3 hC hM P ha]
  | negSucc n =>
    rw [zpow_negSucc, orderIdentity hC hM P (pow_ne_zero _ ha), orderIdentity_3 hC hM P ha, Int.negSucc_eq]
    push_cast
    ring

private theorem derivWeierstrassPNeZero (hH : PlaceValuationIdentityCondition_7) (hDv : PlaceDerivationCondition) (Φ : Frame k F)
    (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) : Φ.D z ≠ 0 := by
  intro h0
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  have hcoefImpl : ∀ (i : ℤ) (f : F), P.aevalEqZero_4 z i f = (φ f).coeff i := fun i f => by
    rw [hφ, coeffIdentity_58]
  have h1 := (hDv k F P z (Φ.D.restrictScalars ℤ) 0 hz (fun c => by simp)).2 Φ.x 0
  simp only [Derivation.restrictScalars_apply, Φ.hD, h0, Derivation.zero_apply] at h1
  simp [hcoefImpl] at h1

end IsPWONegSuccEqTheory

open IsPWONegSuccEqTheory in
theorem unfoldFrame_2 : DerivationConditionPlaceCondition_3 := by
  intro hH _ hDv _ _ hM hP _ hC hR k F _ _ _ _ Φ P g hg
  unfold Frame.finrankBound
  have hz : P.valuationIdentity P.aevalIff_4 = 1 := by
    have h := hP k F P
    unfold PlaceImpl.aevalIff_4
    simp only [h, ↓reduceDIte]
    exact Classical.choose_spec h
  set z := P.aevalIff_4
  have hz0Impl : z ≠ 0 := fun h => by
    rw [h, P.valuationEqWithZero] at hz
    exact absurd hz (by norm_num)
  have hDz : Φ.D z ≠ 0 := derivWeierstrassPNeZero hH hDv Φ P hz
  obtain ⟨φ, hφ, expInProof_152⟩ := hH k F P z hz
  set m := P.valuationIdentity g
  have hzmImpl : z ^ m ≠ 0 := zpow_ne_zero m hz0Impl
  set u := g * (z ^ m)⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero hg (inv_ne_zero hzmImpl)
  have hgu : g = u * z ^ m := by rw [hu, mul_assoc, inv_mul_cancel₀ hzmImpl, mul_one]
  have onePosFinrank : P.valuationIdentity u = 0 := by
    rw [hu, hM k F P _ _ hg (inv_ne_zero hzmImpl), orderIdentity hC hM P hzmImpl, valuationIdentityIdentity hC hM P hz0Impl, hz]
    ring
  set Y := (Φ.D z)⁻¹ * Φ.D u / u with hAlgebraMapEqAeval
  have hY : -1 < P.valuationIdentity Y := by
    let D' : Derivation ℤ F F := ((Φ.D z)⁻¹ • Φ.D).restrictScalars ℤ
    have hD' : ∀ f, D' f = (Φ.D z)⁻¹ * Φ.D f := fun f => rfl
    have hLogLeR_2 : D' z ∈ P.R := by
      rw [hD', inv_mul_cancel₀ hDz]
      exact P.R.one_mem
    have hSpecEqFromSpec : u ∈ P.R := (hR k F P u).2 (Or.inr (by rw [onePosFinrank]))
    have hdu : D' u ∈ P.R :=
      (hDv k F P z D' 0 hz (fun c => by simp [hD'])).1.2 hLogLeR_2 u hSpecEqFromSpec
    rw [hD'] at hdu
    by_cases h0 : (Φ.D z)⁻¹ * Φ.D u = 0
    · rw [hAlgebraMapEqAeval, h0, zero_div, P.valuationEqWithZero]
      norm_num
    · rcases (hR k F P _).1 hdu with h | h
      · exact absurd h h0
      · rw [hAlgebraMapEqAeval, div_eq_mul_inv, hM k F P _ _ h0 (inv_ne_zero hu0), orderIdentity hC hM P hu0, onePosFinrank]
        omega
  have hX : Φ.D g / g / Φ.D z = Y + (m : F) * z⁻¹ := by
    rw [hAlgebraMapEqAeval]
    conv_lhs => rw [hgu, Derivation.leibniz, Derivation.leibniz_zpow]
    simp only [smul_eq_mul, zsmul_eq_mul]
    rw [zpow_sub_one₀ hz0Impl]
    field_simp
    ring
  have hcoefImpl : ∀ (i : ℤ) (f : F), P.aevalEqZero_4 z i f = (φ f).coeff i := fun i f => by
    rw [hφ, coeffIdentity_58]
  have hinv : (HahnSeries.single (1 : ℤ) (1 : k))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single]
    simp
  rw [hcoefImpl, hX, map_add, map_mul, map_inv₀, expInProof_152, hinv, map_intCast, HahnSeries.coeff_add,
    ← hcoefImpl, valueEqZero_668 P z Y hY, zero_add,
    ← map_intCast (HahnSeries.C : k →+* HahnSeries ℤ k), HahnSeries.C_apply,
    HahnSeries.single_mul_single]
  simp

end Arithmetic.FunctionFieldCurves
