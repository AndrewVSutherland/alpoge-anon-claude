module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData.OneDivLeOneDivOfLeUnivEqEmptyTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private theorem unfoldMeasureRealMonoLe_9 {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact measureReal_mono fun ω hω => h ω hω

private theorem addBound_551 (A B : MixedSampleSpace → Prop) : eventProbability (fun ω => A ω ∨ B ω) ≤ eventProbability A + eventProbability B := by
  unfold eventProbability
  have h : {ω | A ω ∨ B ω} = {ω | A ω} ∪ {ω | B ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union]
  rw [h]
  exact measureReal_union_le _ _

private theorem sumBound_218 {ι : Type} (s : Finset ι) (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, eventProbability (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : eventProbability (fun ω => ∃ i ∈ (∅ : Finset ι), A i ω) ≤ eventProbability (fun _ => False) :=
      unfoldMeasureRealMonoLe_9 fun ω ⟨i, hi, _⟩ => absurd hi (Finset.notMem_empty i)
    refine h.trans (le_of_eq ?_)
    simp [eventProbability]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h : eventProbability (fun ω => ∃ j ∈ insert i s, A j ω) ≤ eventProbability (fun ω => A i ω ∨ ∃ j ∈ s, A j ω) := by
      refine unfoldMeasureRealMonoLe_9 fun ω ⟨j, hj, hA⟩ => ?_
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Or.inl hA
      · exact Or.inr ⟨j, hj, hA⟩
    have h2 := addBound_551 (A i) fun ω => ∃ j ∈ s, A j ω
    linarith

variable {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem zModNeSubmodule {sc : UltrafilterTendstoAtTopRepData} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (g : Matrix σ σ ℤ) {P : Nat.Primes} (hP : P ∈ sc.ω.S) {X : ∀ α, MixedSampleSpace → ZMod (q α)}
    {X' : ∀ α, MixedSampleSpace → ZMod (q' α)} (hX : IsUniformLocal fun ω α => X α ω)
    (ecInProof_2 : ∀ α, eventProbability (fun ω => lieLeNorm (X' α) ω ≠ ∑ β, g α β * lieLeNorm (X β) ω) ≤ sc.τ / 4)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4) :
    ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun ω α => E α ω) ∧
      (∀ α, eventProbability (fun ω => E α ω ≠ submoduleInProof_2 _ (lieLeNorm (X α)) ω) ≤ sc.τ / 40) ∧
      ∀ α, eventProbability (fun ω => (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => E β ω) α ≠
        submoduleInProof_2 _ (lieLeNorm (X' α)) ω) ≤ sc.τ := by
  classical
  set N := Fintype.card σ with denInProof_14
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have he : 0 < sc.e := sc.valuePos
  have hEBound : sc.e ≤ 1 / sc.T := sc.addLeLog
  have he1 : sc.e ≤ 1 / 100 := hEBound.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have inlInProof_57 : 0 < sc.τ := sc.valuePos_2
  have hτ1 : sc.τ ≤ 1 := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    exact sc.hPowBound_2.trans (pow_le_one₀ h0 h1)
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hSumMemRange : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) hPY _
  have hq0Impl : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have finsuppSingle_53 : ∀ α, (N : ℝ) * ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α) ≤ sc.τ / 40 := fun α => by
    have h1 := hq α
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ sc.Y ^ sc.n / q α :=
      div_le_div_of_nonneg_right hSumMemRange (hq0Impl α).le
    have h3 : (N : ℝ) * (10 * sc.Y ^ sc.n / q α) = 10 * ((N : ℝ) * (sc.Y ^ sc.n / q α)) := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    rw [h3] at h1
    linarith
  have hN1 : ∀ α : σ, (1 : ℝ) ≤ N := fun α => by
    haveI : Nonempty σ := ⟨α⟩
    exact_mod_cast Fintype.card_pos
  have honeImpl : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ sc.τ / 40 := fun α => by
    have h0 : 0 ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α := by positivity
    have h1 := finsuppSingle_53 α
    have h2 := hN1 α
    nlinarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
    have h2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ 1 := (honeImpl α).trans (by linarith)
    rw [div_le_one (hq0Impl α)] at h2
    exact_mod_cast h2
  obtain ⟨E, squarefreeInProof_10, hOneLeMul_5⟩ := zModLePow_2 hX hm
  refine ⟨E, squarefreeInProof_10, fun α => (hOneLeMul_5 α).trans (honeImpl α), fun α => ?_⟩
  have hUnivGtGood : ∀ ω, (g.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ sc.n)) *ᵥ fun β => E β ω) α ≠
      submoduleInProof_2 _ (lieLeNorm (X' α)) ω →
      lieLeNorm (X' α) ω ≠ ∑ β, g α β * lieLeNorm (X β) ω ∨ ∃ β ∈ Finset.univ, E β ω ≠ submoduleInProof_2 _ (lieLeNorm (X β)) ω := by
    intro ω hNeInProof
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply hNeInProof
    simp only [submoduleInProof_2, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [h1]
    push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    exact congrArg _ (h2 β (Finset.mem_univ β))
  have hsum : ∑ β, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q β ≤ sc.τ / 40 := by
    have h1 : ∑ β, (N : ℝ) * ((((P : ℕ) ^ sc.n : ℕ) : ℝ) / q β) ≤ ∑ _β : σ, sc.τ / 40 :=
      Finset.sum_le_sum fun β _ => finsuppSingle_53 β
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← denInProof_14] at h1
    exact le_of_mul_le_mul_left h1 (by linarith [hN1 α])
  have s1 := (unfoldMeasureRealMonoLe_9 hUnivGtGood).trans (addBound_551 _ _)
  have s2 : eventProbability (fun ω => ∃ β ∈ Finset.univ, E β ω ≠ submoduleInProof_2 _ (lieLeNorm (X β)) ω) ≤
      ∑ β, eventProbability (fun ω => E β ω ≠ submoduleInProof_2 _ (lieLeNorm (X β)) ω) :=
    sumBound_218 Finset.univ fun β ω => E β ω ≠ submoduleInProof_2 _ (lieLeNorm (X β)) ω
  have s3Impl : ∑ β, eventProbability (fun ω => E β ω ≠ submoduleInProof_2 _ (lieLeNorm (X β)) ω) ≤ sc.τ / 40 :=
    (Finset.sum_le_sum fun β _ => hOneLeMul_5 β).trans hsum
  linarith [ecInProof_2 α]

end ArtinLSeries.MatrixDimDimData.OneDivLeOneDivOfLeUnivEqEmptyTheory
