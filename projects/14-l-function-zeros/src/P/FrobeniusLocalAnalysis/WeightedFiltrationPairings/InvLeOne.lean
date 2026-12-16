module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MLeNNeZero
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ZMemRange
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.CastCharZeroIntegerData
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.AevalEqRange
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PowLeSqrt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace InvLeOneCoeInvTheory

theorem powBoundInProof_108 {Z x : ℝ} (hZImpl : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ κ) (j : ℕ) :
    x * (Z ^ (j + κ))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have hZ0 : 0 < Z := lt_of_lt_of_le one_pos hZImpl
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

def adjoinEqTop {M : ℕ} (A : Finset (Fin M)) : Fin M → ℝ≥0 := fun j => if j ∈ A then 1 else 0

theorem oneBound_130 {M : ℕ} (A : Finset (Fin M)) : adjoinEqTop A ≤ 1 := by
  intro j
  unfold adjoinEqTop
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem singleDep {M : ℕ} (i : Fin M) : (Pi.single i 1 : Fin M → ℝ≥0) ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem inv_le_one' {M : ℕ} : (fun _ : Fin M => (M : ℝ≥0)⁻¹) ≤ 1 := by
  intro j
  exact inv_le_one_of_one_le₀ (by exact_mod_cast j.pos)

theorem univIdentity_55 {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) (A : Finset (Fin F.M)) :
    LimTendstoAtTopAntiData.zMemRange Finset.univ F.matrixInProof_23 A = F.CastCharZeroIntegerData (adjoinEqTop A) := by
  unfold LimTendstoAtTopAntiData.zMemRange NeZeroSubmoduleExpIdentityMLeNData.CastCharZeroIntegerData adjoinEqTop
  congr 1
  funext j
  split_ifs <;> simp

theorem sumIdentity_639 {M : ℕ} (x : ℝ) : (∑ _j : Fin M, (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2) * x = x / M := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_inv,
    NNReal.coe_natCast]
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · simp [h0]
  · have : (M : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp

theorem mulIdentity_1169 {M : ℕ} (j : Fin M) :
    (∑ i : Fin M, ((Pi.single j 1 : Fin M → ℝ≥0) i : ℝ) * (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) = (M : ℝ)⁻¹ := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

end InvLeOneCoeInvTheory

theorem distLeMatrix_17 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ n : E.S.X, E.S.integralIdentity n = 0 → dist n L2Point.o ≤ E.A * E.Z ^ κ →
        ∑ j, E.S.b (F.matrixInProof_23 j) n ≤ E.S.b F.C n + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h₁⟩ := distLePow_26 (L := L) (κ + 1) (k + κ)
  obtain ⟨c₂, h₂⟩ := matrixIdentity_377 hH κ (k' + 1)
  obtain ⟨c₃, h₃⟩ := valuationPrimesEqPow (L := L) κ
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM n hn0Impl hnd => ?_⟩
  have hE1 : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have hE2Impl : E.SubringLamCondition c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hMap_3 : E.SubringLamCondition c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have hZImpl : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hM0Impl : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have hβ : 0 ≤ E.g.β := E.g.hValuePos.le
  set δ : ℝ := E.g.β * (E.Z ^ (k + κ))⁻¹ with hδ
  have hToListEqSublist : dist n L2Point.o ≤ E.A * E.Z ^ (κ + 1) :=
    hnd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ1 (Nat.le_succ κ)) (E.A).2)
  have hb0Impl : E.S.b 0 n = 0 := by
    have e := E.S.surjectiveIffValuation.natAbsEqMul 0 0 (0 : E.w.W.M.F) n
    rw [RadialMetricAction.valueEqZero_10, L2Filtration.natAbsEqX, NNReal.coe_zero, zero_mul] at e
    exact e
  have key : ∑ j ∈ Finset.univ, E.S.b (F.matrixInProof_23 j) n ≤
      E.S.b (LimTendstoAtTopAntiData.zMemRange Finset.univ F.matrixInProof_23 Finset.univ) n + ((Finset.univ : Finset (Fin F.M)).card : ℝ) * δ := by
    refine LimTendstoAtTopAntiData.toListNodup Finset.univ (fun A => ∑ j ∈ A, E.S.b (F.matrixInProof_23 j) n ≤
      E.S.b (LimTendstoAtTopAntiData.zMemRange Finset.univ F.matrixInProof_23 A) n + (A.card : ℝ) * δ) ?_ ?_
    · simp [LimTendstoAtTopAntiData.depEqValuationDistinct, hb0Impl]
    · intro A k₀ _ _ hkA hidImpl hQ
      show ∑ j ∈ insert k₀ A, E.S.b (F.matrixInProof_23 j) n ≤
        E.S.b (LimTendstoAtTopAntiData.zMemRange Finset.univ F.matrixInProof_23 (insert k₀ A)) n + ((insert k₀ A).card : ℝ) * δ
      rw [hidImpl _ F.matrixInProof_23, Finset.sum_insert hkA, Finset.card_insert_of_notMem hkA, InvLeOneCoeInvTheory.univIdentity_55]
      rw [InvLeOneCoeInvTheory.univIdentity_55] at hQ
      obtain ⟨-, hymImpl, hynImpl⟩ := h₃ E hMap_3 F hM (Pi.single k₀ 1) (InvLeOneCoeInvTheory.singleDep k₀)
      rw [F.singleEqMatrix_2] at hymImpl hynImpl
      obtain ⟨-, hzmImpl, hznImpl⟩ := h₃ E hMap_3 F hM (InvLeOneCoeInvTheory.adjoinEqTop A) (InvLeOneCoeInvTheory.oneBound_130 A)
      have ho := h₂ E hE2Impl F hM (InvLeOneCoeInvTheory.adjoinEqTop A) k₀ (InvLeOneCoeInvTheory.oneBound_130 A) (by simp [InvLeOneCoeInvTheory.adjoinEqTop, hkA])
      have hred : conePairing (E.S.polynomialIdentity (F.matrixInProof_23 k₀)) (E.S.polynomialIdentity (F.CastCharZeroIntegerData (InvLeOneCoeInvTheory.adjoinEqTop A))) - conePairing (F.matrixInProof_23 k₀) (F.CastCharZeroIntegerData (InvLeOneCoeInvTheory.adjoinEqTop A)) ≤
          (E.Z ^ k')⁻¹ := by
        have := InvLeOneCoeInvTheory.powBoundInProof_453 hZImpl k'
        linarith [ho.1, ho.2]
      have hs := h₁ E hE1 (F.matrixInProof_23 k₀) (F.CastCharZeroIntegerData (InvLeOneCoeInvTheory.adjoinEqTop A)) n hymImpl hzmImpl hynImpl hznImpl hred hn0Impl hToListEqSublist
      push_cast
      linarith
  rw [LimTendstoAtTopAntiData.spanIdentity_87, Finset.card_univ, Fintype.card_fin] at key
  have hC : boxSum Finset.univ F.matrixInProof_23 = F.C := rfl
  rw [hC] at key
  have hnum : (F.M : ℝ) * δ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hδ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (InvLeOneCoeInvTheory.powBoundInProof_108 hZ1 hM k) hβ
  linarith

theorem distBound_185 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, dist (F.matrixInProof_23 j) F.subgroupEquiv_3 ^ 2 ≤ F.distBound_89 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := powLeDistBound hH κ (k + 2)
  obtain ⟨c₂, h₂⟩ := distBoundBound_2 hH κ (k + 2)
  obtain ⟨c₃, h₃⟩ := matrixEqDistBound (L := L)
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM j => ?_⟩
  have hE1 : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have hE2Impl : E.SubringLamCondition c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hMap_3 : E.SubringLamCondition c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have hZImpl : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hn := h₁ E hE1 F hM _ InvLeOneCoeInvTheory.inv_le_one'
  rw [F.subgroupEquivIdentity_4, InvLeOneCoeInvTheory.sumIdentity_639] at hn
  have hi := h₂ E hE2Impl F hM (Pi.single j 1) _ (InvLeOneCoeInvTheory.singleDep j) InvLeOneCoeInvTheory.inv_le_one'
  rw [F.singleEqMatrix_2, F.subgroupEquivIdentity_4, InvLeOneCoeInvTheory.mulIdentity_1169] at hi
  have hd := integrableOnEqIoi (F.matrixInProof_23 j) F.subgroupEquiv_3
  rw [h₃ E hMap_3 F j] at hd
  have he : 3 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have a := InvLeOneCoeInvTheory.powBoundInProof_453 hZImpl (k + 1)
    have b := InvLeOneCoeInvTheory.powBoundInProof_453 hZImpl k
    have c0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
    linarith
  have hρ : F.distBound_89 = F.distBound_5 ^ 2 * (1 - (F.M : ℝ)⁻¹) := rfl
  rw [hρ]
  have hdivImpl : F.distBound_5 ^ 2 / F.M = (F.M : ℝ)⁻¹ * F.distBound_5 ^ 2 := by rw [div_eq_inv_mul]
  rw [hdivImpl] at hn
  nlinarith

theorem subgroupEquivBound_2 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
      radius F.subgroupEquiv_3 ^ 2 ≤ F.distBound_5 ^ 2 / F.M + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := powLeDistBound hH κ k
  refine ⟨c₁, fun E hE F hM => ?_⟩
  have hn := h₁ E hE F hM _ InvLeOneCoeInvTheory.inv_le_one'
  rwa [F.subgroupEquivIdentity_4, InvLeOneCoeInvTheory.sumIdentity_639] at hn

end ArtinLSeries.LocalResolutionData

end
