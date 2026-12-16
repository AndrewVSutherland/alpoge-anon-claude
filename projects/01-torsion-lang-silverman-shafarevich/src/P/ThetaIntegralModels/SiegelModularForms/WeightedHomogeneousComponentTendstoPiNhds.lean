module
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

namespace Arithmetic.AbelianHeights.SpecialLinearGroupData

open MvPolynomial Filter Topology

def elimInProof_67 (α β : Type) : α ⊕ β → ℕ := Sum.elim (fun _ => 0) fun _ => 1

private lemma aevalIdentity_486 {α β : Type} [Fintype α] [Fintype β] {F : MvPolynomial (α ⊕ β) ℤ}
    {i : ℕ} (hF : IsWeightedHomogeneous (elimInProof_67 α β) F i) (x : α → ℂ) (y : β → ℂ) (s : ℂ) :
    aeval (Sum.elim x (s • y)) F = s ^ i * aeval (Sum.elim x y) F := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight (elimInProof_67 α β) d = i := hF (mem_support_iff.1 hd)
  have hsum : Finsupp.weight (elimInProof_67 α β) d = ∑ b, d (Sum.inr b) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype d (fun v n => n • elimInProof_67 α β v) (fun _ => zero_smul _ _), Fintype.sum_sum_type]
    simp [elimInProof_67]
  rw [← hw, hsum, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

private lemma tendstoGtAeval_2 {α β : Type} (F : MvPolynomial (α ⊕ β) ℤ) {x : ℝ → α → ℂ}
    {y : ℝ → β → ℂ} {x₀ : α → ℂ} {y₀ : β → ℂ} (hx : Tendsto x atTop (𝓝 x₀))
    (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun t => aeval (Sum.elim (x t) (y t)) F) atTop (𝓝 (aeval (Sum.elim x₀ y₀) F)) := by
  have hc : Continuous fun f : α ⊕ β → ℂ => aeval f F := by
    simp only [aeval_def, ← eval_map]
    exact continuous_eval _
  refine (hc.tendsto _).comp (tendsto_pi_nhds.2 fun v => ?_)
  cases v with
  | inl a => exact tendsto_pi_nhds.1 hx a
  | inr b => exact tendsto_pi_nhds.1 hy b

theorem aevalEqZero_52 {α β : Type} [Fintype α] [Fintype β] {P : MvPolynomial (α ⊕ β) ℤ}
    {j : ℕ} (hlowImpl : ∀ i < j, weightedHomogeneousComponent (elimInProof_67 α β) i P = 0) (a : ℝ → α → ℂ)
    (b : ℝ → β → ℂ) (q : ℝ → ℂ) (a₀ : α → ℂ) (b₀ : β → ℂ)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto (fun t => (q t)⁻¹ • b t) atTop (𝓝 b₀))
    (hq : Tendsto q atTop (𝓝 0)) (hq0Impl : ∀ᶠ t in atTop, q t ≠ 0)
    (hzeroImpl : ∀ᶠ t in atTop, aeval (Sum.elim (a t) (b t)) P = 0) :
    aeval (Sum.elim a₀ b₀) (weightedHomogeneousComponent (elimInProof_67 α β) j P) = 0 := by
  classical
  set c : ℝ → β → ℂ := fun t => (q t)⁻¹ • b t
  set E : ℕ → ℝ → ℂ := fun i t => aeval (Sum.elim (a t) (c t)) (weightedHomogeneousComponent (elimInProof_67 α β) i P)
  set s : Finset ℕ := P.support.image (Finsupp.weight (elimInProof_67 α β)) ∪ Finset.range (j + 1)
  have hdec : P = ∑ i ∈ s, weightedHomogeneousComponent (elimInProof_67 α β) i P := by
    conv_lhs => rw [← sum_weightedHomogeneousComponent (elimInProof_67 α β) P]
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    by_contra hms
    refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => hms ?_)
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨d, hd, hdm⟩)
  have hj : j ∈ s := Finset.mem_union_right _ (Finset.mem_range.2 (Nat.lt_succ_self j))
  set g : ℝ → ℂ := fun t => ∑ i ∈ s, q t ^ (i - j) * E i t
  have hg0 : ∀ᶠ t in atTop, g t = 0 := by
    filter_upwards [hq0Impl, hzeroImpl] with t ht hz
    have hb : b t = q t • c t := by simp [c, smul_smul, mul_inv_cancel₀ ht]
    have hsum : q t ^ j * g t = aeval (Sum.elim (a t) (b t)) P := by
      conv_rhs => rw [hdec, hb, map_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [aevalIdentity_486 (weightedHomogeneousComponent_isWeightedHomogeneous i P)]
      rcases lt_or_ge i j with hij | hij
      · simp [E, hlowImpl i hij]
      · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hij]
    rw [hz] at hsum
    exact (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ ht)
  have hlim : Tendsto g atTop (𝓝 (∑ i ∈ s, (0 : ℂ) ^ (i - j) *
      aeval (Sum.elim a₀ b₀) (weightedHomogeneousComponent (elimInProof_67 α β) i P))) :=
    tendsto_finsetSum _ fun i _ =>
      (hq.pow _).mul (tendstoGtAeval_2 _ ha hb)
  have hvalImpl : (∑ i ∈ s, (0 : ℂ) ^ (i - j) * aeval (Sum.elim a₀ b₀) (weightedHomogeneousComponent (elimInProof_67 α β) i P)) =
      aeval (Sum.elim a₀ b₀) (weightedHomogeneousComponent (elimInProof_67 α β) j P) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with h | h
      · simp [hlowImpl i h]
      · simp [zero_pow (Nat.sub_ne_zero_of_lt h)]
    · exact fun h => absurd hj h
  rw [← hvalImpl]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hg0.mono fun t ht => ht.symm))

end Arithmetic.AbelianHeights.SpecialLinearGroupData
