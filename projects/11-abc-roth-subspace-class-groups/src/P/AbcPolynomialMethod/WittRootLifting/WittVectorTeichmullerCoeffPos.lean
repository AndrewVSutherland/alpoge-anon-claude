import P.AbcPolynomialMethod.WittRootLifting.WittVectorCharP

section

noncomputable section

namespace ExplicitBounds.elimIdentity_128

open Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  {x : η → WittVector p S}

theorem CoeffSubmoduleCondition_2.mono {c c' : ℝ} {a : WittVector p S} (h : CoeffSubmoduleCondition_2 p K n x c a) (hc : c ≤ c') :
    CoeffSubmoduleCondition_2 p K n x c' a :=
  fun j hj => monotoneInProof_3 p K n x (by gcongr) (h j hj)

variable (K n x) in
theorem wittVectorZeroCoeff (c : ℝ) : CoeffSubmoduleCondition_2 p K n x c 0 := by
  intro j _
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem CoeffSubmoduleCondition_2.wittVectorTeichmuller_5 {c : ℝ} {a : WittVector p S} (h : CoeffSubmoduleCondition_2 p K n x c a) :
    CoeffSubmoduleCondition_2 p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
    exact zero_mem _

variable [CharP K p]

theorem sumMembership_45 {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, CoeffSubmoduleCondition_2 p K n x c (f i)) : CoeffSubmoduleCondition_2 p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (CoeffSubmoduleCondition_2 p K n x c) (fun _ _ => CoeffSubmoduleCondition_2.add) (wittVectorZeroCoeff K n x _) h

theorem CoeffSubmoduleCondition_2.pow {c : ℕ} {a : WittVector p S} (ha : CoeffSubmoduleCondition_2 p K n x c a) (m : ℕ) :
    CoeffSubmoduleCondition_2 p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using wittVector_76 K n x 1
  | succ m ih =>
    rw [pow_succ, add_one_mul]
    exact ih.mul ha

theorem CoeffSubmoduleCondition_2.eval {c D : ℕ} (q : (WittVector p S)[X]) {θ : WittVector p S}
    (hq : ∀ m, CoeffSubmoduleCondition_2 p K n x c (q.coeff m)) (hθ : CoeffSubmoduleCondition_2 p K n x c θ)
    (hD : q.natDegree ≤ D) :
    CoeffSubmoduleCondition_2 p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine sumMembership_45 _ _ fun m hm => ((hq m).mul (hθ.pow m)).mono (Nat.cast_le.2 ?_)
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ (Finset.mem_range.1 hm)

end ExplicitBounds.elimIdentity_128
