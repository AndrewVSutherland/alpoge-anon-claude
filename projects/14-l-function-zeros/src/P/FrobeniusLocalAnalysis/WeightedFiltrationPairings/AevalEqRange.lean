module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixIdentity
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ZMemRange
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixBound3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PowMulCardInsertOfNotMemTheory

theorem powBoundInProof_108 {Z x : ℝ} (hZImpl : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ κ) (j : ℕ) :
    x * (Z ^ (j + κ))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have hZ0 : 0 < Z := lt_of_lt_of_le one_pos hZImpl
  have hp : 0 < Z ^ κ := pow_pos hZ0 κ
  have hq : 0 < Z ^ j := pow_pos hZ0 j
  calc x * (Z ^ (j + κ))⁻¹ ≤ Z ^ κ * (Z ^ (j + κ))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos hZ0 _).le)
    _ = (Z ^ j)⁻¹ := by rw [pow_add]; field_simp

theorem powBoundInProof_453 {Z : ℝ} (hZImpl : 2 ≤ Z) (j : ℕ) : 2 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have hZ0 : 0 < Z := by linarith
  have hq : 0 < Z ^ j := pow_pos hZ0 j
  rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  have : 2 * Z⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hZ0]; exact hZImpl
  calc (Z ^ j)⁻¹ * (2 * Z⁻¹) ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hq.le)
    _ = (Z ^ j)⁻¹ := mul_one _

def aevalEqRange {M : ℕ} (w : Fin M → ℝ≥0) (A : Finset (Fin M)) : Fin M → ℝ≥0 := fun j => if j ∈ A then w j else 0

theorem oneBound_357 {M : ℕ} {w : Fin M → ℝ≥0} (hw : w ≤ 1) (A : Finset (Fin M)) : aevalEqRange w A ≤ 1 := by
  intro j
  unfold aevalEqRange
  split_ifs
  · exact hw j
  · exact zero_le_one

theorem singleDep {M : ℕ} (i : Fin M) : (Pi.single i 1 : Fin M → ℝ≥0) ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem valueEqZero_1079 {M : ℕ} (w : Fin M → ℝ≥0) {A : Finset (Fin M)} {k : Fin M} (hk : k ∉ A) : aevalEqRange w A k = 0 := by
  simp [aevalEqRange, hk]

theorem univIdentity_55 {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) (w : Fin F.M → ℝ≥0) (A : Finset (Fin F.M)) :
    LimTendstoAtTopAntiData.zMemRange Finset.univ (fun j => w j • F.matrixInProof_23 j) A = F.CastCharZeroIntegerData (aevalEqRange w A) := by
  unfold LimTendstoAtTopAntiData.zMemRange NeZeroSubmoduleExpIdentityMLeNData.CastCharZeroIntegerData aevalEqRange
  congr 1
  funext j
  split_ifs <;> simp

end PowMulCardInsertOfNotMemTheory

theorem distBoundBound_2 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w w' : Fin F.M → ℝ≥0, w ≤ 1 → w' ≤ 1 →
      (∑ j, (w j : ℝ) * w' j) * F.distBound_5 ^ 2 - (E.Z ^ k)⁻¹ ≤ conePairing (F.CastCharZeroIntegerData w) (F.CastCharZeroIntegerData w') := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := matrixIdentity_377 hH κ (k + κ + κ)
  obtain ⟨c₂, h₂⟩ := matrixEqDistBound (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM w w' hw hw' => ?_⟩
  have hE1 : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have hE2Impl : E.SubringLamCondition c₂ := hE.mono (le_max_right _ _)
  have hZImpl : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  set e : ℝ := (E.Z ^ (k + κ + κ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hM0Impl : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have hoff : ∀ i j : Fin F.M, i ≠ j → -e ≤ conePairing (F.matrixInProof_23 j) (F.matrixInProof_23 i) := by
    intro i j hij
    have h := (h₁ E hE1 F hM (Pi.single i 1) j (PowMulCardInsertOfNotMemTheory.singleDep i)
      (by simp [hij.symm])).2
    rwa [F.singleEqMatrix_2] at h
  have mulLeAdd : ∀ j : Fin F.M, (w j : ℝ) * F.distBound_5 ^ 2 - F.M * e ≤ conePairing (F.matrixInProof_23 j) (F.CastCharZeroIntegerData w) := by
    intro j
    have hsum := LimTendstoAtTopAntiData.matrixBound_30 Finset.univ (fun i => w i • F.matrixInProof_23 i) (F.matrixInProof_23 j)
    have htermImpl : ∀ i : Fin F.M, (if i = j then (w j : ℝ) * F.distBound_5 ^ 2 else 0) - e ≤ conePairing (F.matrixInProof_23 j) (w i • F.matrixInProof_23 i) := by
      intro i
      rw [matrixIdentity_2]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, matrixEqPow, h₂ E hE2Impl F i]
        linarith
      · rw [if_neg hij]
        have h1 := hoff i j hij
        have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw i
        have hDivSelfIdentity : (0 : ℝ) ≤ w i := (w i).2
        nlinarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htermImpl i
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact hs.trans hsum
  have hcol := LimTendstoAtTopAntiData.matrixBound_30 Finset.univ (fun j => w' j • F.matrixInProof_23 j) (F.CastCharZeroIntegerData w)
  have hMonomialIdentity_2 : ∀ j : Fin F.M, (w j : ℝ) * w' j * F.distBound_5 ^ 2 - F.M * e ≤ conePairing (F.CastCharZeroIntegerData w) (w' j • F.matrixInProof_23 j) := by
    intro j
    rw [matrixIdentity_2, matrixIdentity]
    have hwjImpl : (w' j : ℝ) ≤ 1 := by exact_mod_cast hw' j
    have hAlgebraMapDistinct_13 : (0 : ℝ) ≤ w' j := (w' j).2
    have := mulLeAdd j
    have hMatrixDistinct : 0 ≤ (F.M : ℝ) * e := mul_nonneg hM0Impl he0
    nlinarith
  have hs2Impl := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hMonomialIdentity_2 j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul] at hs2Impl
  have hnum : (F.M : ℝ) * (F.M * e) ≤ (E.Z ^ k)⁻¹ :=
    (mul_le_mul_of_nonneg_left (PowMulCardInsertOfNotMemTheory.powBoundInProof_108 (by linarith) hM (k + κ)) hM0Impl).trans
      (PowMulCardInsertOfNotMemTheory.powBoundInProof_108 (by linarith) hM k)
  calc (∑ j, (w j : ℝ) * w' j) * F.distBound_5 ^ 2 - (E.Z ^ k)⁻¹
      ≤ (∑ j, (w j : ℝ) * w' j) * F.distBound_5 ^ 2 - F.M * (F.M * e) := by linarith
    _ ≤ conePairing (F.CastCharZeroIntegerData w) (F.CastCharZeroIntegerData w') := hs2Impl.trans hcol

theorem powLeDistBound (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → radius (F.CastCharZeroIntegerData w) ^ 2 ≤ (∑ j, (w j : ℝ) ^ 2) * F.distBound_5 ^ 2 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := matrixIdentity_377 hH κ (k + 1 + κ)
  obtain ⟨c₂, h₂⟩ := matrixEqDistBound (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM w hw => ?_⟩
  have hE1 : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have hE2Impl : E.SubringLamCondition c₂ := hE.mono (le_max_right _ _)
  have hZImpl : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  set e : ℝ := (E.Z ^ (k + 1 + κ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hM0Impl : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have key : radius (LimTendstoAtTopAntiData.zMemRange Finset.univ (fun j => w j • F.matrixInProof_23 j) Finset.univ) ^ 2 ≤
      (∑ j ∈ Finset.univ, (w j : ℝ) ^ 2 * F.distBound_5 ^ 2) + ((Finset.univ : Finset (Fin F.M)).card : ℝ) * (2 * e) := by
    refine LimTendstoAtTopAntiData.toListNodup Finset.univ (fun A => radius (LimTendstoAtTopAntiData.zMemRange Finset.univ (fun j => w j • F.matrixInProof_23 j) A) ^ 2 ≤
      (∑ j ∈ A, (w j : ℝ) ^ 2 * F.distBound_5 ^ 2) + (A.card : ℝ) * (2 * e)) ?_ ?_
    · simp [LimTendstoAtTopAntiData.depEqValuationDistinct]
    · intro A k' _ _ hkA hidImpl hQ
      show radius (LimTendstoAtTopAntiData.zMemRange Finset.univ (fun j => w j • F.matrixInProof_23 j) (insert k' A)) ^ 2 ≤
        (∑ j ∈ insert k' A, (w j : ℝ) ^ 2 * F.distBound_5 ^ 2) + ((insert k' A).card : ℝ) * (2 * e)
      rw [hidImpl _ (fun j => w j • F.matrixInProof_23 j), powEqMatrix, Finset.sum_insert hkA, Finset.card_insert_of_notMem hkA,
        valuationIdentity_3, h₂ E hE2Impl F k', matrixIdentity_4, PowMulCardInsertOfNotMemTheory.univIdentity_55]
      have ho := (h₁ E hE1 F hM (PowMulCardInsertOfNotMemTheory.aevalEqRange w A) k' (PowMulCardInsertOfNotMemTheory.oneBound_357 hw A)
        (PowMulCardInsertOfNotMemTheory.valueEqZero_1079 w hkA)).1
      have hr := IsGaloisTopTheory.matrixBound_97 E.S (F.matrixInProof_23 k') (F.CastCharZeroIntegerData (PowMulCardInsertOfNotMemTheory.aevalEqRange w A))
      rw [PowMulCardInsertOfNotMemTheory.univIdentity_55] at hQ
      have hwk : (w k' : ℝ) ≤ 1 := by exact_mod_cast hw k'
      have hInvNonneg : (0 : ℝ) ≤ w k' := (w k').2
      have hip : (w k' : ℝ) * conePairing (F.matrixInProof_23 k') (F.CastCharZeroIntegerData (PowMulCardInsertOfNotMemTheory.aevalEqRange w A)) ≤ e := by
        have := hr.trans ho
        nlinarith
      push_cast
      nlinarith
  rw [LimTendstoAtTopAntiData.spanIdentity_87] at key
  have hnum : (F.M : ℝ) * (2 * e) ≤ (E.Z ^ k)⁻¹ := by
    have h1 := PowMulCardInsertOfNotMemTheory.powBoundInProof_108 (by linarith) hM (k + 1)
    have h2 := PowMulCardInsertOfNotMemTheory.powBoundInProof_453 hZImpl k
    nlinarith
  rw [Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul] at key
  exact key.trans (by linarith)

theorem distGe_5 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 →
      dist (E.S.polynomialIdentity (F.CastCharZeroIntegerData w)) (boxSum Finset.univ fun j => w j • E.S.polynomialIdentity (F.matrixInProof_23 j)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := matrixIdentity_377 hH κ (2 * (k + 1 + κ))
  refine ⟨c₁, fun E hE F hM w hw => ?_⟩
  have hZImpl : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  set t : ℝ := (E.Z ^ (k + 1 + κ))⁻¹ with ht
  have ht0Impl : 0 ≤ t := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have he : (E.Z ^ (2 * (k + 1 + κ)))⁻¹ = t ^ 2 := by rw [ht, pow_mul', inv_pow]
  have hM0Impl : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have key : dist (E.S.polynomialIdentity (LimTendstoAtTopAntiData.zMemRange Finset.univ (fun j => w j • F.matrixInProof_23 j) Finset.univ))
      (LimTendstoAtTopAntiData.zMemRange Finset.univ (fun j => w j • E.S.polynomialIdentity (F.matrixInProof_23 j)) Finset.univ) ≤
      ((Finset.univ : Finset (Fin F.M)).card : ℝ) * (2 * t) := by
    refine LimTendstoAtTopAntiData.toListNodup Finset.univ (fun A => dist (E.S.polynomialIdentity (LimTendstoAtTopAntiData.zMemRange Finset.univ (fun j => w j • F.matrixInProof_23 j) A))
      (LimTendstoAtTopAntiData.zMemRange Finset.univ (fun j => w j • E.S.polynomialIdentity (F.matrixInProof_23 j)) A) ≤ (A.card : ℝ) * (2 * t)) ?_ ?_
    · have hr0 : E.S.polynomialIdentity 0 = 0 := by
        have h0 := LamDenseIsDenseLamData.SqrtDivSelfStripTheory.polynomialIdentityEqResidue E.S 0 0
        simpa using h0
      simp [LimTendstoAtTopAntiData.depEqValuationDistinct, hr0]
    · intro A k' _ _ hkA hidImpl hQ
      show dist (E.S.polynomialIdentity (LimTendstoAtTopAntiData.zMemRange Finset.univ (fun j => w j • F.matrixInProof_23 j) (insert k' A)))
        (LimTendstoAtTopAntiData.zMemRange Finset.univ (fun j => w j • E.S.polynomialIdentity (F.matrixInProof_23 j)) (insert k' A)) ≤ ((insert k' A).card : ℝ) * (2 * t)
      rw [hidImpl _ (fun j => w j • F.matrixInProof_23 j), hidImpl _ (fun j => w j • E.S.polynomialIdentity (F.matrixInProof_23 j)), Finset.card_insert_of_notMem hkA]
      rw [PowMulCardInsertOfNotMemTheory.univIdentity_55] at hQ ⊢
      set P := F.CastCharZeroIntegerData (PowMulCardInsertOfNotMemTheory.aevalEqRange w A)
      set Q := LimTendstoAtTopAntiData.zMemRange Finset.univ (fun j => w j • E.S.polynomialIdentity (F.matrixInProof_23 j)) A
      have ho := (h₁ E hE F hM (PowMulCardInsertOfNotMemTheory.aevalEqRange w A) k' (PowMulCardInsertOfNotMemTheory.oneBound_357 hw A)
        (PowMulCardInsertOfNotMemTheory.valueEqZero_1079 w hkA))
      rw [he] at ho
      have hwk : (w k' : ℝ) ≤ 1 := by exact_mod_cast hw k'
      have hInvNonneg : (0 : ℝ) ≤ w k' := (w k').2
      have hsq := LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distLeMatrix E.S (w k' • F.matrixInProof_23 k') P
      rw [LamDenseIsDenseLamData.SqrtDivSelfStripTheory.polynomialIdentityEqResidue, matrixIdentity_4, matrixIdentity_4] at hsq
      have hd1Impl : dist (E.S.polynomialIdentity (w k' • F.matrixInProof_23 k' ⊞₂ P)) (w k' • E.S.polynomialIdentity (F.matrixInProof_23 k') ⊞₂ E.S.polynomialIdentity P) ≤ 2 * t := by
        have hd0Impl := dist_nonneg (x := E.S.polynomialIdentity (w k' • F.matrixInProof_23 k' ⊞₂ P)) (y := w k' • E.S.polynomialIdentity (F.matrixInProof_23 k') ⊞₂ E.S.polynomialIdentity P)
        have hb : dist (E.S.polynomialIdentity (w k' • F.matrixInProof_23 k' ⊞₂ P)) (w k' • E.S.polynomialIdentity (F.matrixInProof_23 k') ⊞₂ E.S.polynomialIdentity P) ^ 2 ≤ (2 * t) ^ 2 := by
          have h3 : (w k' : ℝ) * conePairing (E.S.polynomialIdentity (F.matrixInProof_23 k')) (E.S.polynomialIdentity P) - (w k') * conePairing (F.matrixInProof_23 k') P ≤ 2 * t ^ 2 := by
            nlinarith [ho.1, ho.2]
          nlinarith
        nlinarith
      have hd2Impl := distBound (w k' • E.S.polynomialIdentity (F.matrixInProof_23 k')) (E.S.polynomialIdentity P) (w k' • E.S.polynomialIdentity (F.matrixInProof_23 k')) Q
      rw [dist_self, zero_add] at hd2Impl
      have := dist_triangle (E.S.polynomialIdentity (w k' • F.matrixInProof_23 k' ⊞₂ P)) (w k' • E.S.polynomialIdentity (F.matrixInProof_23 k') ⊞₂ E.S.polynomialIdentity P)
        (w k' • E.S.polynomialIdentity (F.matrixInProof_23 k') ⊞₂ Q)
      push_cast
      linarith
  rw [LimTendstoAtTopAntiData.spanIdentity_87, LimTendstoAtTopAntiData.spanIdentity_87, Finset.card_univ, Fintype.card_fin] at key
  have hnum : (F.M : ℝ) * (2 * t) ≤ (E.Z ^ k)⁻¹ := by
    have h1 := PowMulCardInsertOfNotMemTheory.powBoundInProof_108 (by linarith) hM (k + 1)
    have h2 := PowMulCardInsertOfNotMemTheory.powBoundInProof_453 hZImpl k
    nlinarith
  exact key.trans hnum

end ArtinLSeries.LocalResolutionData

end
