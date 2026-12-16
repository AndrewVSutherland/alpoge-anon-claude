module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Real.Archimedean

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.DisjointUnionRightRenamingTheory

theorem distBound_167 {X : Type*} [PseudoMetricSpace X] (C : Set X) (f : X → ℝ)
    (hf : ∀ u ∈ C, 0 ≤ f u) {S₀ : X} (hCardIdentity_4 : S₀ ∈ C) {B s : ℝ} (hB : f S₀ ≤ B) (hs : 0 < s) :
    ∃ subringMvPolynomial ∈ C, f subringMvPolynomial ≤ B + 1 ∧ s * dist subringMvPolynomial S₀ ≤ B + 1 ∧ ∀ u ∈ C, f subringMvPolynomial - 1 - s * dist u subringMvPolynomial ≤ f u := by
  have hNeInProof : ((fun u => f u + s * dist u S₀) '' C).Nonempty := ⟨_, S₀, hCardIdentity_4, rfl⟩
  have hbdd : BddBelow ((fun u => f u + s * dist u S₀) '' C) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact add_nonneg (hf u hu) (mul_nonneg hs.le dist_nonneg)
  obtain ⟨_, ⟨subringMvPolynomial, hAddIdentity_10, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hNeInProof (lt_add_one _)
  beta_reduce at hlt
  have hinf : ∀ u ∈ C, sInf ((fun u => f u + s * dist u S₀) '' C) ≤ f u + s * dist u S₀ :=
    fun u hu => csInf_le hbdd ⟨u, hu, rfl⟩
  have h0 := hinf S₀ hCardIdentity_4
  rw [dist_self, mul_zero, add_zero] at h0
  have hd : 0 ≤ s * dist subringMvPolynomial S₀ := mul_nonneg hs.le dist_nonneg
  have hfSImpl := hf subringMvPolynomial hAddIdentity_10
  refine ⟨subringMvPolynomial, hAddIdentity_10, by linarith, by linarith, fun u hu => ?_⟩
  have hu' := hinf u hu
  have triImpl : dist u S₀ ≤ dist u subringMvPolynomial + dist subringMvPolynomial S₀ := dist_triangle u subringMvPolynomial S₀
  have := mul_le_mul_of_nonneg_left triImpl hs.le
  linarith

end ZeroFreeHalfPlane.Field.DisjointUnionRightRenamingTheory
