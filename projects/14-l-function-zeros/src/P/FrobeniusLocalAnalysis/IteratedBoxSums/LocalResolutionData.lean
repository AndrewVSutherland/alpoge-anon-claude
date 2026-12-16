module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.MulPosCoeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLeSum
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqRLeTheory.IsGaloisREqTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem localResolutionData_7 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ (F : E.LocalLogConditionRLeTopLeData) (j : ℕ),
    E.NeZeroSubmoduleCondition F.m' F.r (E.Z ^ k)⁻¹ (F.e j) := by
  intro k
  obtain ⟨c, hc⟩ := LocalResolutionData.localResolutionDataSubring hH k
  refine ⟨c, fun E hE F j => ?_⟩
  let v : LocalResolutionData.PrimesResLargeErrData L := fun τ' i' k' =>
    if τ' = F.τ ∧ i' = F.i then (F.α (k' + j) / (E.A : ℝ)).toNNReal else 0
  let f : LocalResolutionData.MvPolynomialSubringCondition L := fun τ' i' => if τ' = F.τ ∧ i' = F.i then F.r else 0
  have hZImpl : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hβ : 0 < E.g.β := E.g.hValuePos
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    simp only [LocalResolutionData.A]
    exact Real.coe_toNNReal _ (mul_pos hβ (lt_of_lt_of_le one_pos hZImpl)).le
  have hToRealEqENNReal : 0 < (E.A : ℝ) := by rw [hA]; exact mul_pos hβ (lt_of_lt_of_le one_pos hZImpl)
  have hvImpl : E.coneAckMembershipNe v = F.e j := by
    funext τ' k' μ
    simp only [LocalResolutionData.coneAckMembershipNe, LocalResolutionData.LocalLogConditionRLeTopLeData.e, LocalResolutionData.toNNRealFramePre, v]
    by_cases hτ : τ' = F.τ
    · subst hτ
      rw [if_pos rfl, Finset.sum_eq_single_of_mem F.i (Finset.mem_range.2 F.fderivIdentityLtPow)]
      · simp
      · intro b _ hb
        simp [hb]
    · simp [hτ]
  have hm' : 1 ≤ F.m' := le_trans F.hOneLeM F.natAbsLeSubgroup
  rw [← hvImpl]
  refine hc E hE F.m' F.r v f hm' F.realInProof_11 F.hLe_17 ?_ ?_ ?_ ?_ ?_
  · have h1 : (F.r : ℝ) ≤ F.m' := by exact_mod_cast F.r_le
    have h2 : E.Z ≤ E.Z ^ 3 := by
      calc E.Z = E.Z ^ 1 := (pow_one _).symm
        _ ≤ E.Z ^ 3 := pow_le_pow_right₀ hZImpl (by norm_num)
    linarith [F.realInProof_11]
  · intro τ' i'
    simp only [f]
    split_ifs
    · exact F.r_le
    · exact Nat.zero_le _
  · rw [hvImpl]
    exact REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F j
  · rw [hvImpl]
    intro τ' k' μ
    simp only [LocalResolutionData.LocalLogConditionRLeTopLeData.e, LocalResolutionData.toNNRealFramePre, LocalResolutionData.idealInclusion]
    by_cases hτ : τ' = F.τ
    · subst hτ
      rw [if_pos rfl]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j' => if k' < f F.τ j' then
        (E.framePre_2 j').indicator 1 μ else 0) (fun _ _ => zero_le) (Finset.mem_range.2 F.fderivIdentityLtPow))
      simp only [f, and_self, if_true]
      by_cases hk : k' < F.r
      · rw [if_pos hk]
        refine mul_le_of_le_one_left zero_le ?_
        rw [Real.toNNReal_le_one, div_le_one hToRealEqENNReal, hA]
        exact le_trans (F.oneBound_32 _) (F.hMulBound _)
      · rw [F.hValueEqZero_8 (k' + j) (by omega)]
        simp
    · rw [if_neg hτ]
      exact zero_le
  · intro V
    unfold LocalResolutionData.univRange
    have hf : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, f x.1 x.2 = if x = (F.τ, F.i) then F.r else 0 := by
      intro x
      simp only [f, Prod.ext_iff]
    simp only [hf]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqRLeTheory.IsGaloisREqTheory

end
