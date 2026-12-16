module
public import P.GaloisReductionEstimates.UniformModularVariables.IndepSnocLast
public import P.GaloisReductionEstimates.UniformModularVariables.LastHlast

@[expose] public section

open scoped BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem zModLeSum (n k m : ℕ) [NeZero m] (hk : k ≤ n) (a c : ℤ) (ℓ H : ℕ → MixedSampleSpace → ℤ) (ε : ℕ → ℝ)
    {w : ℝ} (hw : 0 ≤ w)
    (hY : ∀ j < n + 1, ∃ (Q : ℕ) (_ : NeZero Q) (Y : MixedSampleSpace → ZMod Q), IsUniformLocal Y ∧ ℓ j = lieLeNorm Y ∧ (m : ℝ) / Q ≤ ε j)
    (hI : ∀ j < n + 1, Indep (ℓ j) (submoduleInProof_330 (n + 1) ℓ (j + 1)))
    (hlowImpl : ∀ j < k, H j = ℓ j) (htop : k < n → H n = ℓ n)
    (hchain : ∀ j, k < j → j < n →
      eventProbability (fun ω => H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) ≤ w) :
    ∃ E : MixedSampleSpace → (Fin (n + 1) → ZMod m), IsUniformLocal E ∧
      eventProbability (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ submoduleInProof_2 m (H j) ω) ≤
        ∑ j : Fin (n + 1), ε j + n * w := by
  obtain ⟨G, hIdealIdentityNotMem, logSc⟩ := zModBound_24 (n + 1) m ℓ ε hY hI
  refine ⟨fun ω => triImpl n k m a c (G ω), triGt hIdealIdentityNotMem, ?_⟩
  have hsub : ∀ ω, (∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ triImpl n k m a c (G ω) j ≠ submoduleInProof_2 m (H j) ω) →
      (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ submoduleInProof_2 m (ℓ j) ω) ∨
        (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) := by
    intro ω ⟨j, hjk, hNeInProof⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply hNeInProof
    have hjl := j.isLt
    by_cases hjn : (j : ℕ) = n
    · have hknImpl : k < n := by omega
      have hH : H j = ℓ j := by   rw [hjn]; exact htop hknImpl
      simp only [triImpl]
      rw [if_pos (Or.inr hjn),    h1 j (Finset.mem_univ _), hH]
    · by_cases hEquivEqBy_2 : (j : ℕ) < k
      · simp only [triImpl]
        rw [if_pos (Or.inl (by omega)), h1 j (Finset.mem_univ _), hlowImpl j hEquivEqBy_2]
      · have hkj : k < j := by omega
        have hJBound_2 : (j : ℕ) < n := by omega
        simp only [triImpl]
        rw [if_neg (by omega)]
        refine zModIdentity_191          (G ω) (fun i => ℓ i ω) (fun i => H i ω) ?_ ?_ ?_ hkj hJBound_2
        · rw [h1 (Fin.last n) (Finset.mem_univ _)]
          simp only [submoduleInProof_2, Fin.val_last]
          rw [htop (by omega)]
        · intro i hi hki
          rw [h1 ⟨i, by omega⟩ (Finset.mem_univ _)]
          rfl
        · intro i hki hinImpl
          exact h2 i (Finset.mem_Ioo.mpr ⟨hki, hinImpl⟩)
  calc eventProbability (fun ω => ∃ j : Fin (n + 1), (j : ℕ) ≠ k ∧ triImpl n k m a c (G ω) j ≠ submoduleInProof_2 m (H j) ω)
      ≤ eventProbability (fun ω => (∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ submoduleInProof_2 m (ℓ j) ω) ∨
          (∃ j ∈ Finset.Ioo k n, H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω))) :=
        AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe hsub
    _ ≤ eventProbability (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin (n + 1))), G ω j ≠ submoduleInProof_2 m (ℓ j) ω) +
          eventProbability (fun ω => ∃ j ∈ Finset.Ioo k n,
            H j ω ≠ ℓ j ω + a * (if j + 1 = n then c * H n ω else H (j + 1) ω)) :=
        AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun ω h1 h2 h => h.elim h1 h2
    _ ≤ ∑ j : Fin (n + 1), ε j + ∑ j ∈ Finset.Ioo k n, w :=
        add_le_add (le_trans (sumBound_3 _ _) (Finset.sum_le_sum fun j _ => logSc j))
          (le_trans (sumBound_3 _ _) (Finset.sum_le_sum fun j hj =>
            hchain j (Finset.mem_Ioo.mp hj).1 (Finset.mem_Ioo.mp hj).2))
    _ ≤ ∑ j : Fin (n + 1), ε j + n * w := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
        gcongr
        exact_mod_cast (by omega : n - k - 1 ≤ n)

end ZeroFreeHalfPlane
