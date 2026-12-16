import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem zNeZero_2 (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) : z ≠ 0 := by
  intro h
  rw [h, P.valuationEqWithZero] at hz
  exact absurd hz (by norm_num)

private theorem powIdentity_983 (hU : PlaceValuationIdentityCondition_10) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1)
    (n i : ℤ) : P.aevalEqZero_4 z i (z ^ n) = if i = n then 1 else 0 := by
  have h := hU k F P z (z ^ n) 0 n (max i n + 1) (fun j => if j = n then 1 else 0) hz
    (P.inlInProof_5 0) (by omega) (by
      rw [mul_zero, add_zero, Finset.sum_eq_single n]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hn
        exact absurd (Finset.mem_Ico.mpr ⟨le_refl n, by omega⟩) hn)
  by_cases hi : i < n
  · rw [h.1 i hi, ite_eq_right (by omega)]
  · exact h.2 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private theorem valueEqZero_111 (hU : PlaceValuationIdentityCondition_10) (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1)
    (i : ℤ) : P.aevalEqZero_4 z i 0 = 0 :=
  (hU k F P z 0 0 (i + 1) (i + 1) (fun _ => 0) hz (P.inlInProof_5 0) le_rfl
    (by simp)).1 i (lt_add_one i)

private theorem valueEqZero_1423 (hU : PlaceValuationIdentityCondition_10) (hO : PlaceValuationIdentityCondition_9) (P : PlaceImpl k F)
    {z : F} (hz : P.valuationIdentity z = 1) (f : F) : ∃ m : ℤ, ∀ i < m, P.aevalEqZero_4 z i f = 0 := by
  by_cases hf : f = 0
  · exact ⟨0, fun i _ => hf ▸ valueEqZero_111 hU P hz i⟩
  · exact ⟨P.valuationIdentity f, (hO k F P z f hz hf).1⟩

private theorem coeffIdentity_168 (hU : PlaceValuationIdentityCondition_10) (hO : PlaceValuationIdentityCondition_9) (P : PlaceImpl k F) {z : F}
    (hz : P.valuationIdentity z = 1) {φ : F →ₐ[k] LaurentSeries k} (hφ : ∀ f, φ f = P.powerSeriesExpand z f) (f : F)
    (i : ℤ) : P.aevalEqZero_4 z i f = (φ f).coeff i := by
  obtain ⟨m, hm⟩ := valueEqZero_1423 hU hO P hz f
  have hSupportEqIsWF : (Function.support fun i => P.aevalEqZero_4 z i f).IsPWO := by
    refine Set.IsWF.isPWO (BddBelow.isWF ⟨m, fun j hj => ?_⟩)
    by_contra h
    exact hj (hm j (not_le.mp h))
  rw [hφ, PlaceImpl.powerSeriesExpand, dite_eq_left hSupportEqIsWF]

private theorem addIdentity_890 (hH : PlaceValuationIdentityCondition_7) (hU : PlaceValuationIdentityCondition_10) (hO : PlaceValuationIdentityCondition_9) (P : PlaceImpl k F)
    {z : F} (hz : P.valuationIdentity z = 1) (i : ℤ) (a b : F) :
    P.aevalEqZero_4 z i (a + b) = P.aevalEqZero_4 z i a + P.aevalEqZero_4 z i b := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [coeffIdentity_168 hU hO P hz hφ, map_add, HahnSeries.coeff_add]

private theorem subIdentity_117 (hH : PlaceValuationIdentityCondition_7) (hU : PlaceValuationIdentityCondition_10) (hO : PlaceValuationIdentityCondition_9) (P : PlaceImpl k F)
    {z : F} (hz : P.valuationIdentity z = 1) (i : ℤ) (a b : F) :
    P.aevalEqZero_4 z i (a - b) = P.aevalEqZero_4 z i a - P.aevalEqZero_4 z i b := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [coeffIdentity_168 hU hO P hz hφ, map_sub, HahnSeries.coeff_sub]

private theorem algebraMapEqMul_11 (hH : PlaceValuationIdentityCondition_7) (hU : PlaceValuationIdentityCondition_10) (hO : PlaceValuationIdentityCondition_9)
    (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) (i : ℤ) (c : k) (a : F) :
    P.aevalEqZero_4 z i (algebraMap k F c * a) = c * P.aevalEqZero_4 z i a := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [coeffIdentity_168 hU hO P hz hφ]
  rw [map_mul, AlgHom.commutes]
  rw [LaurentSeries.algebraMap_apply]
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem algebraMapEqSum_7 (hH : PlaceValuationIdentityCondition_7) (hU : PlaceValuationIdentityCondition_10) (hO : PlaceValuationIdentityCondition_9)
    (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) (s : Finset ℤ) (c : ℤ → k) (w : ℤ → F) (i : ℤ) :
    P.aevalEqZero_4 z i (∑ j ∈ s, algebraMap k F (c j) * w j) = ∑ j ∈ s, c j * P.aevalEqZero_4 z i (w j) := by
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_111 hU P hz]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, addIdentity_890 hH hU hO P hz,
      algebraMapEqMul_11 hH hU hO P hz, ih]

private theorem valueEqZero_976 (hU : PlaceValuationIdentityCondition_10) (hO : PlaceValuationIdentityCondition_9) (P : PlaceImpl k F)
    {z : F} (hz : P.valuationIdentity z = 1) {g : F} (hg : P.oneLeFinrank 0 g) : P.aevalEqZero_4 z (-1) g = 0 := by
  by_cases hg0 : g = 0
  · rw [hg0]
    exact valueEqZero_111 hU P hz (-1)
  · exact (hO k F P z g hz hg0).1 (-1) (by have := (P.valuationIdentityIff hg0).mp hg; omega)

private theorem hcoordHderivMem (hD : PlaceDerivationCondition) (P : PlaceImpl k F) {z' : F} (hz' : P.valuationIdentity z' = 1)
    {D' : Derivation k F F} (hD' : D' z' = 1) {f : F} (hf : f ∈ P.R) : D' f ∈ P.R :=
  (hD k F P z' (D'.restrictScalars ℤ) 0 hz' (fun c => by
      rw [Derivation.coe_restrictScalars, D'.map_algebraMap, Derivation.zero_apply,
        map_zero])).1.mpr
    (by rw [Derivation.coe_restrictScalars, hD']; exact P.R.one_mem) f hf

private theorem valueEqZero_1279 (hU : PlaceValuationIdentityCondition_10) (hD : PlaceDerivationCondition) (P : PlaceImpl k F)
    {z' : F} (hz' : P.valuationIdentity z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1) (y : F) :
    P.aevalEqZero_4 z' (-1) (D' y) = 0 := by
  have h := (hD k F P z' (D'.restrictScalars ℤ) 0 hz' (fun c => by
      rw [Derivation.coe_restrictScalars, D'.map_algebraMap, Derivation.zero_apply,
        map_zero])).2 y (-1)
  simp only [Derivation.coe_restrictScalars, hD', Derivation.zero_apply,
    zero_add] at h
  rw [h]
  apply Finset.sum_eq_zero
  intro j _
  rw [← zpow_zero z', powIdentity_983 hU P hz']
  by_cases hj : j = 0
  · subst hj
    simp
  · simp [hj]

private theorem powEqZero_31 (hU : PlaceValuationIdentityCondition_10) (hD : PlaceDerivationCondition) (P : PlaceImpl k F)
    {z' : F} (hz' : P.valuationIdentity z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1) (z : F) {i : ℤ}
    (hi : i ≠ -1) : P.aevalEqZero_4 z' (-1) (z ^ i * D' z) = 0 := by
  have : CharZero k := (inferInstance : IrreducibleSubmoduleCondition k F).charZeroInProof
  have hNeInProof : ((i + 1 : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hAddDistinct_9 : ((i + 1 : ℤ) : F) ≠ 0 := by
    rw [← map_intCast (algebraMap k F)]
    exact (map_ne_zero _).mpr hNeInProof
  have key : z ^ i * D' z = D' ((((i + 1 : ℤ) : k)⁻¹) • z ^ (i + 1)) := by
    rw [D'.map_smul, Derivation.leibniz_zpow, add_sub_cancel_right, Algebra.smul_def, map_inv₀,
      map_intCast, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hAddDistinct_9, one_mul]
  rw [key]
  exact valueEqZero_1279 hU hD P hz' hD' _

private theorem powEqOne_54 (hH : PlaceValuationIdentityCondition_7) (hU : PlaceValuationIdentityCondition_10) (hO : PlaceValuationIdentityCondition_9)
    (hD : PlaceDerivationCondition) (hM : PlaceValuationIdentityCondition_2) (naturalInProof_41 : PlaceCondition_3) (P : PlaceImpl k F) {z' u : F}
    (hz' : P.valuationIdentity z' = 1) (hu0 : u ≠ 0) (hu : P.valuationIdentity u = 0) {D' : Derivation k F F}
    (hD' : D' z' = 1) : P.aevalEqZero_4 z' (-1) ((z' * u) ^ (-1 : ℤ) * D' (z' * u)) = 1 := by
  have hz0Impl := zNeZero_2 P hz'
  have hSpecEqFromSpec : u ∈ P.R := (naturalInProof_41 k F P u).mpr (Or.inr hu.ge)
  have hdu : P.oneLeFinrank 0 (D' u) := (naturalInProof_41 k F P _).mp (hcoordHderivMem hD P hz' hD' hSpecEqFromSpec)
  have hiu : P.oneLeFinrank 0 u⁻¹ := Or.inr (by rw [P.orderIdentity hM hu0, hu]; norm_num)
  have hreg : P.oneLeFinrank 0 (D' u * u⁻¹) := by
    have := P.algebraMapInProof_3 hM hdu hiu
    rwa [zero_add] at this
  have heq : (z' * u) ^ (-1 : ℤ) * D' (z' * u) = z' ^ (-1 : ℤ) + D' u * u⁻¹ := by
    rw [Derivation.leibniz, hD', smul_eq_mul, smul_eq_mul, mul_one, zpow_neg_one, zpow_neg_one]
    field_simp
    ring
  rw [heq, addIdentity_890 hH hU hO P hz', powIdentity_983 hU P hz', ite_eq_left rfl,
    valueEqZero_976 hU hO P hz' hreg, add_zero]

private theorem mulIdentity_1166 (hH : PlaceValuationIdentityCondition_7) (hU : PlaceValuationIdentityCondition_10) (hO : PlaceValuationIdentityCondition_9)
    (hD : PlaceDerivationCondition) (hM : PlaceValuationIdentityCondition_2) (naturalInProof_41 : PlaceCondition_3) (P : PlaceImpl k F) {z z' : F}
    (hz : P.valuationIdentity z = 1) (hz' : P.valuationIdentity z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1)
    (g : F) : P.aevalEqZero_4 z (-1) g = P.aevalEqZero_4 z' (-1) (g * D' z) := by
  obtain ⟨m, hm⟩ := valueEqZero_1423 hU hO P hz g
  obtain ⟨m', hHmIdentity_2, hCoeRestrictScalars⟩ : ∃ m' : ℤ, m' ≤ m ∧ m' ≤ -1 :=
    ⟨min m (-1), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : F, s = ∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.aevalEqZero_4 z i g) * z ^ i :=
    ⟨_, rfl⟩
  have hscImpl : ∀ i, P.aevalEqZero_4 z i s = if i ∈ Finset.Ico m' 0 then P.aevalEqZero_4 z i g else 0 := by
    intro i
    rw [hs, algebraMapEqSum_7 hH hU hO P hz]
    simp only [powIdentity_983 hU P hz, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  have hh : P.oneLeFinrank 0 (g - s) := by
    by_cases h0 : g - s = 0
    · exact Or.inl h0
    right
    by_contra hlt
    push Not at hlt
    apply (hO k F P z (g - s) hz h0).2
    rw [subIdentity_117 hH hU hO P hz, hscImpl]
    by_cases hle : m' ≤ P.valuationIdentity (g - s)
    · rw [ite_eq_left (Finset.mem_Ico.mpr ⟨hle, hlt⟩), sub_self]
    · rw [ite_eq_right (fun hmem => hle (Finset.mem_Ico.mp hmem).1), hm _ (by omega), sub_zero]
  have hLogLeR_2 : z ∈ P.R := (naturalInProof_41 k F P z).mpr (Or.inr (by rw [hz]; norm_num))
  have hDz : P.oneLeFinrank 0 (D' z) := (naturalInProof_41 k F P _).mp (hcoordHderivMem hD P hz' hD' hLogLeR_2)
  have hreg : P.oneLeFinrank 0 ((g - s) * D' z) := by
    have := P.algebraMapInProof_3 hM hh hDz
    rwa [zero_add] at this
  have htermImpl : ∀ i, P.aevalEqZero_4 z' (-1) (z ^ i * D' z) = if (-1 : ℤ) = i then 1 else 0 := by
    intro i
    by_cases hi : i = -1
    · subst hi
      rw [ite_eq_left rfl]
      have hLogEqBy_6 := zNeZero_2 P hz'
      have hz0Impl := zNeZero_2 P hz
      have hu0 : z / z' ≠ 0 := div_ne_zero hz0Impl hLogEqBy_6
      have hu : P.valuationIdentity (z / z') = 0 := by rw [P.valuationIdentityIdentity_2 hM hz0Impl hLogEqBy_6, hz, hz', sub_self]
      have hzu : z' * (z / z') = z := by field_simp
      have := powEqOne_54 hH hU hO hD hM naturalInProof_41 P hz' hu0 hu hD'
      rwa [hzu] at this
    · rw [ite_eq_right (Ne.symm hi)]
      exact powEqZero_31 hU hD P hz' hD' z hi
  have hR : g * D' z =
      (∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.aevalEqZero_4 z i g) * (z ^ i * D' z)) +
        (g - s) * D' z := by
    have hsum : (∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.aevalEqZero_4 z i g) * (z ^ i * D' z)) =
        s * D' z := by
      rw [hs, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    rw [hsum]
    ring
  rw [hR, addIdentity_890 hH hU hO P hz', algebraMapEqSum_7 hH hU hO P hz',
    valueEqZero_976 hU hO P hz' hreg, add_zero]
  simp only [htermImpl, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_Ico.mpr ⟨hCoeRestrictScalars, by norm_num⟩)]

theorem hzAlgebraMap : DerivationConditionFrameCondition_2 := by
  intro hH hU hO hD hMem_2 hFE hM _ hC naturalInProof_41 _ k F _ _ _ _ Φ P z z' f hz hz'
  have hnc : ∀ c : k, z' ≠ algebraMap k F c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, P.valuationEqWithZero] at hz'
      exact absurd hz' (by norm_num)
    · rw [hc, hC k F P c h0] at hz'
      exact absurd hz' (by norm_num)
  obtain ⟨D', hD'⟩ := hFE k F z' hnc
  have hΦ := hMem_2 k F D' Φ.D z' hD'
  have hz0Impl : Φ.D z ≠ 0 := Φ.valueNeZero_19 hC hFE hMem_2 P hz
  have hmul : Φ.D z = Φ.D z' * D' z := by
    conv_lhs => rw [hΦ]
    rw [Derivation.smul_apply, smul_eq_mul]
  have hDz : D' z ≠ 0 := by
    intro h
    apply hz0Impl
    rw [hmul, h, mul_zero]
  rw [mulIdentity_1166 hH hU hO hD hM naturalInProof_41 P hz hz' hD' (f / Φ.D z), hmul,
    div_mul_eq_mul_div, mul_div_mul_right _ _ hDz]

end Arithmetic.FunctionFieldCurves
