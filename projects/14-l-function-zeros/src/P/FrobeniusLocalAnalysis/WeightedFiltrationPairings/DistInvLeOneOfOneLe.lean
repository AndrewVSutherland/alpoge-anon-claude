module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.AevalEqRange
import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixBound3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace InvNonnegLeAddOfNonnegRightTheory

def wt {M : ℕ} (j : Fin M) (a b : ℝ≥0) : Fin M → ℝ≥0 := fun i => if i = j then a else b

theorem oneBound_449 {M : ℕ} (j : Fin M) {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) : wt j a b ≤ 1 := by
  intro i
  unfold wt
  split_ifs
  · exact ha
  · exact hb

theorem singleEqInr {M : ℕ} (j : Fin M) : wt j 1 1 = 1 := by
  funext i
  simp [wt]

theorem finsuppIdentity_30 {M : ℕ} (j : Fin M) : wt j 1 0 = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h
    simp [wt]
  · simp [wt, h]

theorem sumEqAdd_12 {M : ℕ} (j : Fin M) (a b a' b' : ℝ≥0) :
    ∑ i, (wt j a b i : ℝ) * wt j a' b' i = M * ((b : ℝ) * b') + ((a : ℝ) * a' - (b : ℝ) * b') := by
  have h : ∀ i, (wt j a b i : ℝ) * wt j a' b' i =
      (b : ℝ) * b' + if i = j then (a : ℝ) * a' - (b : ℝ) * b' else 0 := by
    intro i
    unfold wt
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem sumEqPow_17 {M : ℕ} (j : Fin M) (a b : ℝ≥0) :
    ∑ i, (wt j a b i : ℝ) ^ 2 = M * (b : ℝ) ^ 2 + ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) := by
  have h : ∀ i, (wt j a b i : ℝ) ^ 2 = (b : ℝ) ^ 2 + if i = j then (a : ℝ) ^ 2 - (b : ℝ) ^ 2 else 0 := by
    intro i
    unfold wt
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem xLeSqrt {d a : ℝ} (ha : 0 ≤ a) (h : d ^ 2 ≤ a ^ 2) : d ≤ a := by
  nlinarith

theorem powBoundInProof_1504 {Z x : ℝ} (hZImpl : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ (κ + 2)) (k : ℕ) :
    x * (Z ^ (k + κ + 2))⁻¹ ≤ (Z ^ k)⁻¹ := by
  have hZ0 : 0 < Z := lt_of_lt_of_le one_pos hZImpl
  have hZNeNe : Z ≠ 0 := hZ0.ne'
  calc x * (Z ^ (k + κ + 2))⁻¹ ≤ Z ^ (κ + 2) * (Z ^ (k + κ + 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos hZ0 _).le)
    _ = (Z ^ k)⁻¹ := by
        rw [show Z ^ (k + κ + 2) = Z ^ k * Z ^ (κ + 2) by ring]
        field_simp

theorem addLeM {Z : ℝ} (hZImpl : 100 ≤ Z) (κ : ℕ) : 6 * Z ^ κ ≤ Z ^ (κ + 2) := by
  have hZ0 : 0 ≤ Z := by linarith
  have hZZ : 6 ≤ Z * Z := by nlinarith
  calc 6 * Z ^ κ ≤ (Z * Z) * Z ^ κ := mul_le_mul_of_nonneg_right hZZ (pow_nonneg hZ0 κ)
    _ = Z ^ (κ + 2) := by ring

end InvNonnegLeAddOfNonnegRightTheory

theorem matrixBound_134 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ j : Fin F.M, conePairing (E.S.polynomialIdentity F.C) (E.S.polynomialIdentity (F.matrixInProof_23 j)) ≤ F.distBound_5 ^ 2 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := matrixIdentity_377 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₂, h₂⟩ := distBoundBound_2 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₃, h₃⟩ := powLeDistBound hH κ ((k + κ + 2) * 2)
  obtain ⟨c₄, h₄⟩ := matrixEqDistBound (L := L)
  obtain ⟨diagonalInProof_6, h₅⟩ := valuationPrimesEqPow (L := L) κ
  refine ⟨c₁ + c₂ + c₃ + c₄ + diagonalInProof_6, fun E hE F hM j => ?_⟩
  have hE1 : E.SubringLamCondition c₁ := hE.mono (by omega)
  have hE2Impl : E.SubringLamCondition c₂ := hE.mono (by omega)
  have hMap_3 : E.SubringLamCondition c₃ := hE.mono (by omega)
  have hMap_7 : E.SubringLamCondition c₄ := hE.mono (by omega)
  have fullCondition : E.SubringLamCondition diagonalInProof_6 := hE.mono (by omega)
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have he : (E.Z ^ ((k + κ + 2) * 2))⁻¹ = r ^ 2 := by rw [hr, pow_mul, inv_pow]
  have hC : F.C = F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 1 1) := by rw [InvNonnegLeAddOfNonnegRightTheory.singleEqInr, F.unfoldSpanIdentityEq_3]
  have hx : F.matrixInProof_23 j = F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 1 0) := by rw [InvNonnegLeAddOfNonnegRightTheory.finsuppIdentity_30, F.singleEqMatrix_2]
  have hOneBoundIdentity_10 : InvNonnegLeAddOfNonnegRightTheory.wt j 1 1 ≤ 1 := InvNonnegLeAddOfNonnegRightTheory.oneBound_449 j le_rfl le_rfl
  have hLeRflIdentity_13 : InvNonnegLeAddOfNonnegRightTheory.wt j 1 0 ≤ 1 := InvNonnegLeAddOfNonnegRightTheory.oneBound_449 j le_rfl zero_le_one
  have hw01 : InvNonnegLeAddOfNonnegRightTheory.wt j 0 1 ≤ 1 := InvNonnegLeAddOfNonnegRightTheory.oneBound_449 j zero_le_one le_rfl
  have hnx : radius (F.matrixInProof_23 j) = F.distBound_5 := h₄ E hMap_7 F j
  have hCnNonneg : 0 ≤ F.distBound_5 := by rw [← hnx]; exact dist_nonneg
  have hcnImpl : F.distBound_5 ≤ E.Z ^ (κ + 1) := by
    have := (h₅ E fullCondition F hM _ hLeRflIdentity_13).2.2
    rwa [← hx, hnx] at this
  have hnCImpl : radius F.C ^ 2 ≤ F.M * F.distBound_5 ^ 2 + r ^ 2 := by
    have := h₃ E hMap_3 F hM _ hOneBoundIdentity_10
    rw [InvNonnegLeAddOfNonnegRightTheory.sumEqPow_17, he, ← hC] at this
    push_cast at this
    linarith
  have hny : radius (F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1)) ^ 2 ≤ (F.M - 1) * F.distBound_5 ^ 2 + r ^ 2 := by
    have := h₃ E hMap_3 F hM _ hw01
    rw [InvNonnegLeAddOfNonnegRightTheory.sumEqPow_17, he] at this
    push_cast at this
    linarith
  have hG1Impl : F.distBound_5 ^ 2 - r ^ 2 ≤ conePairing F.C (F.matrixInProof_23 j) := by
    have := h₂ E hE2Impl F hM _ _ hOneBoundIdentity_10 hLeRflIdentity_13
    rw [InvNonnegLeAddOfNonnegRightTheory.sumEqAdd_12, he, ← hC, ← hx] at this
    push_cast at this
    linarith
  have hG2Impl : (F.M - 1) * F.distBound_5 ^ 2 - r ^ 2 ≤ conePairing F.C (F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1)) := by
    have := h₂ E hE2Impl F hM _ _ hOneBoundIdentity_10 hw01
    rw [InvNonnegLeAddOfNonnegRightTheory.sumEqAdd_12, he, ← hC] at this
    push_cast at this
    linarith
  have hO := h₁ E hE1 F hM (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1) j hw01 (by simp [InvNonnegLeAddOfNonnegRightTheory.wt])
  rw [he] at hO
  have hxy : conePairing (F.matrixInProof_23 j) (F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1)) ≤ r ^ 2 :=
    (IsGaloisTopTheory.matrixBound_97 E.S _ _).trans hO.1
  have hd1Impl : dist F.C (F.matrixInProof_23 j ⊞₂ F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1)) ≤ 3 * r := by
    apply InvNonnegLeAddOfNonnegRightTheory.xLeSqrt (by linarith)
    have hsq := integrableOnEqIoi F.C (F.matrixInProof_23 j ⊞₂ F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1))
    have prodMulDistribHprod := powEqMatrix (F.matrixInProof_23 j) (F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1))
    have hMatrixBoundIdentity_5 := matrixBound F.C (F.matrixInProof_23 j) (F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1))
    rw [hsq, prodMulDistribHprod, hnx]
    linarith
  have hd2Impl : dist (E.S.polynomialIdentity (F.matrixInProof_23 j ⊞₂ F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1)))
      (E.S.polynomialIdentity (F.matrixInProof_23 j) ⊞₂ E.S.polynomialIdentity (F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1))) ≤ 2 * r := by
    apply InvNonnegLeAddOfNonnegRightTheory.xLeSqrt (by linarith)
    have hsq := LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distLeMatrix E.S (F.matrixInProof_23 j) (F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1))
    linarith [hO.1, hO.2]
  have hD : dist (E.S.polynomialIdentity F.C) (E.S.polynomialIdentity (F.matrixInProof_23 j) ⊞₂ E.S.polynomialIdentity (F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1))) ≤ 5 * r := by
    have h1 := LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 E.S F.C (F.matrixInProof_23 j ⊞₂ F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1))
    have h2 := dist_triangle (E.S.polynomialIdentity F.C) (E.S.polynomialIdentity (F.matrixInProof_23 j ⊞₂ F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1)))
      (E.S.polynomialIdentity (F.matrixInProof_23 j) ⊞₂ E.S.polynomialIdentity (F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1)))
    linarith
  have hL := ArithmeticProofFramework.RadialMetricAction.matrixLeDist (E.S.polynomialIdentity (F.matrixInProof_23 j)) (E.S.polynomialIdentity F.C)
    (E.S.polynomialIdentity (F.matrixInProof_23 j) ⊞₂ E.S.polynomialIdentity (F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 0 1)))
  rw [ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.matrixIdentity_31, LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes, hnx] at hL
  have hComputableGt := mul_le_mul_of_nonneg_left hD hCnNonneg
  have hnum : (5 * F.distBound_5 + 1) * r ≤ (E.Z ^ k)⁻¹ := by
    rw [hr]
    apply InvNonnegLeAddOfNonnegRightTheory.powBoundInProof_1504 (by linarith)
    have hp1 : (1 : ℝ) ≤ E.Z ^ (κ + 1) := one_le_pow₀ (by linarith)
    have e3Impl : E.Z ^ (κ + 2) = E.Z ^ (κ + 1) * E.Z := by ring
    rw [e3Impl]
    nlinarith
  have hrrImpl : r ^ 2 ≤ r := by nlinarith
  rw [matrixIdentity]
  linarith [hO.1]

theorem distBound_250 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (j : Fin F.M) (t : ℝ≥0), 1 ≤ t → (t : ℝ) ≤ E.Z ^ κ →
      dist (E.S.polynomialIdentity F.C ⊞₂ t • E.S.polynomialIdentity (F.matrixInProof_23 j))
          ((1 + t) • E.S.polynomialIdentity (F.CastCharZeroIntegerData fun i => if i = j then 1 else (1 + t)⁻¹)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, h₀⟩ := matrixBound_134 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₂, h₂⟩ := distBoundBound_2 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₃, h₃⟩ := powLeDistBound hH κ ((k + κ + 2) * 2)
  obtain ⟨c₄, h₄⟩ := matrixEqDistBound (L := L)
  refine ⟨c₀ + c₂ + c₃ + c₄, fun E hE F hM j t ht1Impl hTMembership_3 => ?_⟩
  have hE0 : E.SubringLamCondition c₀ := hE.mono (by omega)
  have hE2Impl : E.SubringLamCondition c₂ := hE.mono (by omega)
  have hMap_3 : E.SubringLamCondition c₃ := hE.mono (by omega)
  have hMap_7 : E.SubringLamCondition c₄ := hE.mono (by omega)
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have he : (E.Z ^ ((k + κ + 2) * 2))⁻¹ = r ^ 2 := by rw [hr, pow_mul, inv_pow]
  have hCoeffEqAlgebraMap : (1 : ℝ) ≤ t := by exact_mod_cast ht1Impl
  have ht0Impl : (0 : ℝ) ≤ t := t.2
  have hsle : ((1 + t)⁻¹ : ℝ≥0) ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hs1 : (1 + (t : ℝ)) * (((1 + t)⁻¹ : ℝ≥0) : ℝ) = 1 := by
    have h1t : (0 : ℝ) < 1 + t := by positivity
    push_cast
    field_simp
  have hs0 : (0 : ℝ) ≤ (((1 + t)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  change dist _ ((1 + t) • E.S.polynomialIdentity (F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 1 (1 + t)⁻¹))) ≤ _
  have hC : F.C = F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 1 1) := by rw [InvNonnegLeAddOfNonnegRightTheory.singleEqInr, F.unfoldSpanIdentityEq_3]
  have hx : F.matrixInProof_23 j = F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 1 0) := by rw [InvNonnegLeAddOfNonnegRightTheory.finsuppIdentity_30, F.singleEqMatrix_2]
  have hOneBoundIdentity_10 : InvNonnegLeAddOfNonnegRightTheory.wt j 1 1 ≤ 1 := InvNonnegLeAddOfNonnegRightTheory.oneBound_449 j le_rfl le_rfl
  have hLeRflIdentity_13 : InvNonnegLeAddOfNonnegRightTheory.wt j 1 0 ≤ 1 := InvNonnegLeAddOfNonnegRightTheory.oneBound_449 j le_rfl zero_le_one
  have hAddNeValuation : InvNonnegLeAddOfNonnegRightTheory.wt j 1 (1 + t)⁻¹ ≤ 1 := InvNonnegLeAddOfNonnegRightTheory.oneBound_449 j le_rfl hsle
  have hnx : radius (F.matrixInProof_23 j) = F.distBound_5 := h₄ E hMap_7 F j
  have hIntegrableGt : conePairing (E.S.polynomialIdentity F.C) (E.S.polynomialIdentity (F.matrixInProof_23 j)) ≤ F.distBound_5 ^ 2 + r ^ 2 := by
    have := h₀ E hE0 F hM j
    rwa [he] at this
  have hIdealDistinct : conePairing F.C (F.matrixInProof_23 j) ≤ F.distBound_5 ^ 2 + r ^ 2 := (IsGaloisTopTheory.matrixBound_97 E.S _ _).trans hIntegrableGt
  have hnCImpl : radius F.C ^ 2 ≤ F.M * F.distBound_5 ^ 2 + r ^ 2 := by
    have := h₃ E hMap_3 F hM _ hOneBoundIdentity_10
    rw [InvNonnegLeAddOfNonnegRightTheory.sumEqPow_17, he, ← hC] at this
    push_cast at this
    linarith
  have hG1Impl : F.distBound_5 ^ 2 - r ^ 2 ≤ conePairing F.C (F.matrixInProof_23 j) := by
    have := h₂ E hE2Impl F hM _ _ hOneBoundIdentity_10 hLeRflIdentity_13
    rw [InvNonnegLeAddOfNonnegRightTheory.sumEqAdd_12, he, ← hC, ← hx] at this
    push_cast at this
    linarith
  generalize hY : F.CastCharZeroIntegerData (InvNonnegLeAddOfNonnegRightTheory.wt j 1 (1 + t)⁻¹) = Y
  have logInProof_151 : radius Y ^ 2 ≤ (F.M * (((1 + t)⁻¹ : ℝ≥0) : ℝ) ^ 2 + (1 - (((1 + t)⁻¹ : ℝ≥0) : ℝ) ^ 2)) * F.distBound_5 ^ 2 + r ^ 2 := by
    have := h₃ E hMap_3 F hM _ hAddNeValuation
    rw [InvNonnegLeAddOfNonnegRightTheory.sumEqPow_17, he, hY] at this
    simpa using this
  have hDistBoundEqBy : (F.M * (((1 + t)⁻¹ : ℝ≥0) : ℝ) + (1 - (((1 + t)⁻¹ : ℝ≥0) : ℝ))) * F.distBound_5 ^ 2 - r ^ 2 ≤ conePairing Y F.C := by
    have := h₂ E hE2Impl F hM _ _ hAddNeValuation hOneBoundIdentity_10
    rw [InvNonnegLeAddOfNonnegRightTheory.sumEqAdd_12, he, ← hC, hY] at this
    simpa using this
  have hDistBoundEqBy_3 : F.distBound_5 ^ 2 - r ^ 2 ≤ conePairing Y (F.matrixInProof_23 j) := by
    have := h₂ E hE2Impl F hM _ _ hAddNeValuation hLeRflIdentity_13
    rw [InvNonnegLeAddOfNonnegRightTheory.sumEqAdd_12, he, ← hx, hY] at this
    simpa using this
  generalize hs : (((1 + t)⁻¹ : ℝ≥0) : ℝ) = s at hs1 hs0 logInProof_151 hDistBoundEqBy
  have hd1Impl : dist (E.S.polynomialIdentity F.C ⊞₂ t • E.S.polynomialIdentity (F.matrixInProof_23 j)) (E.S.polynomialIdentity (F.C ⊞₂ t • F.matrixInProof_23 j)) ≤ 2 * t * r := by
    rw [dist_comm]
    apply InvNonnegLeAddOfNonnegRightTheory.xLeSqrt (mul_nonneg (by positivity) hr0)
    have hsq := LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distLeMatrix E.S F.C (t • F.matrixInProof_23 j)
    rw [LamDenseIsDenseLamData.SqrtDivSelfStripTheory.polynomialIdentityEqResidue, matrixIdentity_2, matrixIdentity_2] at hsq
    have h2 : (t : ℝ) * conePairing (E.S.polynomialIdentity F.C) (E.S.polynomialIdentity (F.matrixInProof_23 j)) - t * conePairing F.C (F.matrixInProof_23 j) ≤ t * (2 * r ^ 2) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) ht0Impl
    have h3 : (t : ℝ) * (2 * r ^ 2) ≤ t * t * (2 * r ^ 2) := by
      have : (t : ℝ) ≤ t * t := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have hd2Impl : dist (F.C ⊞₂ t • F.matrixInProof_23 j) ((1 + t) • Y) ≤ 2 * (1 + t) * r := by
    apply InvNonnegLeAddOfNonnegRightTheory.xLeSqrt (mul_nonneg (by positivity) hr0)
    have hsq := integrableOnEqIoi (F.C ⊞₂ t • F.matrixInProof_23 j) ((1 + t) • Y)
    have prodMulDistribHprod := powEqMatrix F.C (t • F.matrixInProof_23 j)
    rw [valuationIdentity_3, matrixIdentity_2, matrixIdentity (F.C ⊞₂ t • F.matrixInProof_23 j) Y] at hsq
    rw [valuationIdentity_3, matrixIdentity_2, hnx] at prodMulDistribHprod
    have hMatrixBoundIdentity_5 := matrixBound Y F.C (t • F.matrixInProof_23 j)
    rw [matrixIdentity_2] at hMatrixBoundIdentity_5
    rw [hsq, prodMulDistribHprod]
    push_cast at hMatrixBoundIdentity_5 ⊢
    have hA : (1 + (t : ℝ)) ^ 2 * radius Y ^ 2 ≤
        (1 + (t : ℝ)) ^ 2 * ((F.M * s ^ 2 + (1 - s ^ 2)) * F.distBound_5 ^ 2 + r ^ 2) :=
      mul_le_mul_of_nonneg_left logInProof_151 (by positivity)
    have hB0 : (F.M * s + (1 - s)) * F.distBound_5 ^ 2 - r ^ 2 + t * (F.distBound_5 ^ 2 - r ^ 2) ≤ conePairing Y (F.C ⊞₂ t • F.matrixInProof_23 j) := by
      have := mul_le_mul_of_nonneg_left hDistBoundEqBy_3 ht0Impl
      linarith
    have hB : (1 + (t : ℝ)) * ((F.M * s + (1 - s)) * F.distBound_5 ^ 2 - r ^ 2 + t * (F.distBound_5 ^ 2 - r ^ 2)) ≤
        (1 + t) * conePairing Y (F.C ⊞₂ t • F.matrixInProof_23 j) :=
      mul_le_mul_of_nonneg_left hB0 (by positivity)
    have hValueNonneg_34 : (t : ℝ) * conePairing F.C (F.matrixInProof_23 j) ≤ t * (F.distBound_5 ^ 2 + r ^ 2) := mul_le_mul_of_nonneg_left hIdealDistinct ht0Impl
    have SubDegCondition : (1 + (t : ℝ)) ^ 2 * ((F.M * s ^ 2 + (1 - s ^ 2)) * F.distBound_5 ^ 2 + r ^ 2) =
        (F.M + (1 + t) ^ 2 - 1) * F.distBound_5 ^ 2 + (1 + t) ^ 2 * r ^ 2 := by
      linear_combination (F.M - 1) * ((1 + t) * s + 1) * F.distBound_5 ^ 2 * hs1
    have countInProof : (1 + (t : ℝ)) * ((F.M * s + (1 - s)) * F.distBound_5 ^ 2 - r ^ 2 + t * (F.distBound_5 ^ 2 - r ^ 2)) =
        (F.M + t) * F.distBound_5 ^ 2 + t * (1 + t) * F.distBound_5 ^ 2 - (1 + t) ^ 2 * r ^ 2 := by
      linear_combination (F.M - 1) * F.distBound_5 ^ 2 * hs1
    have htrImpl : 0 ≤ (t : ℝ) ^ 2 * r ^ 2 := by positivity
    linarith only [hA, hB, hValueNonneg_34, SubDegCondition, countInProof, hnCImpl, htrImpl]
  have hD3EqAdd : dist (E.S.polynomialIdentity (F.C ⊞₂ t • F.matrixInProof_23 j)) ((1 + t) • E.S.polynomialIdentity Y) ≤ 2 * (1 + t) * r := by
    rw [← LamDenseIsDenseLamData.SqrtDivSelfStripTheory.polynomialIdentityEqResidue]
    exact (LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 E.S _ _).trans hd2Impl
  have hnum : (2 + 4 * (t : ℝ)) * r ≤ (E.Z ^ k)⁻¹ := by
    rw [hr]
    apply InvNonnegLeAddOfNonnegRightTheory.powBoundInProof_1504 (by linarith)
    have h6Impl := InvNonnegLeAddOfNonnegRightTheory.addLeM hZImpl κ
    linarith
  have htriImpl := dist_triangle (E.S.polynomialIdentity F.C ⊞₂ t • E.S.polynomialIdentity (F.matrixInProof_23 j)) (E.S.polynomialIdentity (F.C ⊞₂ t • F.matrixInProof_23 j))
    ((1 + t) • E.S.polynomialIdentity Y)
  linarith


end ArtinLSeries.LocalResolutionData

end
