import P.SpecialClosureComplexity.AdicRootDecompositions.ToFunMapOne
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
section isNilpotentInProof_25
variable {K : Type} [Field K] (v : Val K)
variable {n : ℕ} (L : LieLattice n)
variable [CharZero K]
end isNilpotentInProof_25
section isNilpotentInProof_23
variable {n : ℕ} (L : LieLattice n) (K : Type) [Field K] [CharZero K]
variable {L K}
end isNilpotentInProof_23
section isNilpotentInProof_24
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]
end isNilpotentInProof_24
theorem subgroupClosureLe_2 [PureShimuraBounds.T.Sc] : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_2 := by
  intro c
  refine ⟨c, fun n L K _ _ v b ok => ?_⟩
  obtain ⟨b1Impl, hf⟩ := oneLeFactorial_3 v L ok
  have b0Impl : (0 : ℝ) ≤ b := by linarith
  refine ⟨(Subgroup.closure_le _).2 ?_, ?_, ?_⟩
  · rintro g ⟨y, hn, hg⟩
    exact gMembership_15 hn hg
  · rintro y g k ⟨hn, hg⟩ hk
    have sumBound : ad L K (k.1 *ᵥ y) = toFunMapOne_3 k (ad L K y) := hk.singleIdentity_3 k.mul_inv y
    refine ⟨by rw [sumBound]; exact hn.map (toFunMapOne_3 k), ?_⟩
    rw [sumBound, ← IsNilpotent.map_exp hn (toFunMapOne_3 k), ← hg]
    rfl
  · intro y hy
    refine ⟨isNilpotentExp_2 hy, ⟨hy, rfl⟩, ⟨by rw [PureShimura.L.matrixMapNegEq]; exact hy.neg, ?_⟩, ?_⟩
    · show IsNilpotent.exp (-ad L K y) = _
      rw [PureShimura.L.matrixMapNegEq]
    intro r tendstoGtAtTop normLeC hr
    have hA := matrixInProof_368 v L tendstoGtAtTop hr
    show matrixInProof_25 v (b ^ c * r) (IsNilpotent.exp (ad L K y) - 1)
    rw [IsNilpotent.exp_eq_sum (powEqZero_18 hy)]
    have hn2 := ok.1
    rcases n with _ | m
    · intro i; exact i.elim0
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    refine Finset.sum_induction _ (matrixInProof_25 v (b ^ c * r)) (fun _ _ p q => p.add q)
      (fun _ _ => by simpa using mul_nonneg (pow_nonneg b0Impl c) tendstoGtAtTop) fun i hi => ?_
    have hi' : i + 1 ≤ c := by have := Finset.mem_range.1 hi; omega
    have hq : v.ν ((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K) ≤ b := by
      rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀]
      have h1 := hf (i + 1) (by omega)
      have hp : 0 < v.ν ((i + 1).factorial : K) := by
        by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg ((i + 1).factorial : K)]
      calc (v.ν ((i + 1).factorial : K))⁻¹ = (v.ν ((i + 1).factorial : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν ((i + 1).factorial : K))⁻¹ * (b * v.ν ((i + 1).factorial : K)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    refine matrixInProof_549 (matrixInProof_573 hq b0Impl (matrixInProof_599 tendstoGtAtTop hA (i + 1))) ?_
    calc b * r ^ (i + 1) = b * r ^ i * r := by ring
      _ ≤ b * b ^ i * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tendstoGtAtTop normLeC i) b0Impl) tendstoGtAtTop
      _ = b ^ (i + 1) * r := by ring
      _ ≤ b ^ c * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b1Impl hi') tendstoGtAtTop
end PureShimura.AdicIndexBounds
