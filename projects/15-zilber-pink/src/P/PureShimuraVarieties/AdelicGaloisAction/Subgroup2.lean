import P.PureShimuraVarieties.LieLattices.LieTop

set_option autoImplicit false
noncomputable section
namespace PureShimura.Top.GraphEqRangeProdTopTheory

theorem subgroupInProof_83 : subgroupInProof_44 := fun matrixIdentityDec dg leRflSubMembership S evalMemMul D => by
  obtain ⟨D', α, z, U, natDegreeEqQ, selImpl, im⟩ := matrixIdentityDec D
  obtain ⟨a, ha⟩ := evalMemMul D' U selImpl
  obtain ⟨b, hb⟩ := dg D D' (S.C D) (S.C D') α z natDegreeEqQ
  obtain ⟨c, hc⟩ := leRflSubMembership D D' α z natDegreeEqQ
  refine ⟨((b + 1) * a + 2) * c, fun y k η i h => ?_⟩
  obtain ⟨k', -, d, i', h'⟩ := hb y k η i h
  obtain ⟨N', x', n'⟩ := ha _ (im y i.1) k' _ i' h'
  obtain ⟨N, x, n⟩ := hc y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have e := h.1
  replace d : (Module.finrank ℚ k' : ℝ) ≤ b * Module.finrank ℚ k := by exact_mod_cast d
  replace n : (N : ℝ) ≤ (N' + 2) ^ c := by exact_mod_cast n
  have b0Impl : (0 : ℝ) ≤ b := b.cast_nonneg
  have mvPolynomialInProof : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have l : (Module.finrank ℚ k' : ℝ) + b * (η + 1) + 2 ≤ (b + 1) * (Module.finrank ℚ k + η + 2) := by nlinarith
  have t : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := by linarith
  replace n' := n'.trans (pow_le_pow_left₀ (by positivity) l a)
  generalize (Module.finrank ℚ k : ℝ) + η + 2 = T at t n'
  have u : (b + 1 : ℝ) ≤ T ^ b :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self (n := b)) (pow_le_pow_left₀ zero_le_two t b)
  have v : (N' : ℝ) ≤ T ^ ((b + 1) * a) := n'.trans (by rw [pow_mul, pow_succ]; gcongr)
  have w : 1 ≤ T ^ ((b + 1) * a) := one_le_pow₀ (by linarith)
  have s : 4 ≤ T ^ 2 := by nlinarith
  refine n.trans ?_
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end PureShimura.Top.GraphEqRangeProdTopTheory
