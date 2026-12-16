module
public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition3

@[expose] public section

namespace Corollaries

open WeierstrassCurve

private lemma powIdentity_617 {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (x : K) :
    6 * ((C.u : K) ^ 2 * x + C.r) ^ 2 + W.b₂ * ((C.u : K) ^ 2 * x + C.r) + W.b₄ =
      (C.u : K) ^ 4 * (6 * x ^ 2 + (C • W).b₂ * x + (C • W).b₄) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rw [variableChange_b₂, variableChange_b₄, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma twoCubicIdentity {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (x : K) :
    twoCubic W ((C.u : K) ^ 2 * x + C.r) = (C.u : K) ^ 6 * twoCubic (C • W) x := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [twoCubic]
  rw [variableChange_b₂, variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem neZeroIco : WeierstrassCurveVariableChange_3 := by
  classical
  intro K _ W C ε p T _ hε _ hT
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hx : ∀ k ∈ Finset.Ico 1 p,
      (k • ε T).xRep 0 = (C.u : K) ^ 2 * (k • T).xRep 0 + C.r := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [← map_nsmul]
    refine hε _ fun h0 => ?_
    have := addOrderOf_le_of_nsmul_eq_zero (by omega) h0
    omega
  have hsum : ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • ε T).xRep 0 ^ 2 + W.b₂ * (k • ε T).xRep 0 + W.b₄) =
      (C.u : K) ^ 4 * ∑ k ∈ Finset.Ico 1 p,
        (6 * (k • T).xRep 0 ^ 2 + (C • W).b₂ * (k • T).xRep 0 + (C • W).b₄) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [hx k hk, powIdentity_617]
  have hprodImpl : ∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • ε T).xRep 0) =
      (C.u : K) ^ (6 * (p - 1)) * ∏ k ∈ Finset.Ico 1 p, twoCubic (C • W) ((k • T).xRep 0) := by
    rw [Finset.prod_congr rfl fun k hk => by rw [hx k hk, twoCubicIdentity],
      Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, pow_mul]
  simp only [icoXRep, icoTwoCubic]
  rw [hsum, hprodImpl, variableChange_c₄, variableChange_Δ, Units.val_inv_eq_inv_val]
  generalize ∑ k ∈ Finset.Ico 1 p,
    (6 * (k • T).xRep 0 ^ 2 + (C • W).b₂ * (k • T).xRep 0 + (C • W).b₄) = S
  generalize ∏ k ∈ Finset.Ico 1 p, twoCubic (C • W) ((k • T).xRep 0) = P
  have key : ((C.u : K)⁻¹ ^ 12) ^ (p - 1) = ((C.u : K) ^ (6 * (p - 1)))⁻¹ ^ 2 := by
    rw [← pow_mul, ← inv_pow, ← pow_mul]
    ring_nf
  have hm : (C.u : K) ^ (6 * (p - 1)) ≠ 0 := pow_ne_zero _ hu
  rw [mul_pow, key]
  generalize (C.u : K) ^ (6 * (p - 1)) = m at hm ⊢
  field_simp

end Corollaries
