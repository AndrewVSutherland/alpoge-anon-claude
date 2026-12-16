import P.SpecialClosureComplexity.AdicRootDecompositions.Erase
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
open Polynomial
section icc_29
variable {K : Type} [Field K] (v : Val K)
variable {n : ℕ} (L : LieLattice n)
variable [CharZero K]
end icc_29
theorem matrixAeval_9 [PureShimuraBounds.T.Sc] : PureShimura.AdicIndexBounds.T.FinrankValuationConditionCondition := by
  intro c
  refine ⟨4 * c, fun n L K _ _ v b ok h hz hb S => ?_⟩
  classical
  obtain ⟨b1Impl, hinv⟩ := oneLeMul_3 v L ok
  have b0Impl : (0 : ℝ) ≤ b := by linarith
  have hA : matrixInProof_25 v b (ad L K h) := matrixInProof_487 v L b0Impl hb
  refine ⟨aeval (ad L K h) (eraseInProof_14 (Finset.Icc (-(c : ℤ)) c) ((Finset.Icc (-(c : ℤ)) c).filter (· ∈ S))),
    Polynomial.aeval_mem_adjoin_singleton ℚ _, ?_, ?_⟩
  · rw [eraseInProof_14, map_sum]
    refine Finset.sum_induction _ (matrixInProof_25 v (b ^ (4 * c))) (fun _ _ p q => p.add q) (fun _ _ => by simp [pow_nonneg b0Impl])
      fun i hi => ?_
    have hRangeEqMemInsertOfMem : i ∈ Finset.Icc (-(c : ℤ)) c := (Finset.mem_filter.1 hi).1
    have card : ((Finset.Icc (-(c : ℤ)) c).erase i).card = 2 * c := by
      rw [Finset.card_erase_of_mem hRangeEqMemInsertOfMem, Int.card_Icc]; omega
    have := matrixMembership_37 v (mul_nonneg b0Impl b0Impl) (ad L K h) ((Finset.Icc (-(c : ℤ)) c).erase i) _ fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      have hCardLeCardIdentity := Finset.mem_Icc.1 (Finset.mem_erase.1 hj).2
      have hMemIccIdentity_2 := Finset.mem_Icc.1 hRangeEqMemInsertOfMem
      exact matrixAeval_8 v b1Impl hA (hinv (i - j) (sub_ne_zero.2 (Ne.symm hji)) (by omega))
    rwa [card, ← sq, ← pow_mul, show 2 * (2 * c) = 4 * c by ring] at this
  · intro i y hy
    by_cases hI : i ∈ Finset.Icc (-(c : ℤ)) c
    · have hy' : ad L K h *ᵥ y = ((i : ℤ) : K) • y := by simpa using Module.End.mem_eigenspace_iff.1 hy
      rw [aevalIdentity_219 hy', aevalIdentity_259 _ _ (Finset.filter_subset  _ _) hI]
      constructor
      · intro hs; rw [if_pos (Finset.mem_filter.2 ⟨hI, hs⟩), one_smul]
      · intro hs; rw [if_neg (fun m => hs (Finset.mem_filter.1 m).2), zero_smul]
    · have : y = 0 := yEqZero_9 L hz (by simpa using hI) hy
      subst this; simp
end PureShimura.AdicIndexBounds
