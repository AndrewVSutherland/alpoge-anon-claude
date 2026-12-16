import P.ShafarevichVarieties.ModuliHyperbolicity.Frames
set_option autoImplicit false

noncomputable section
open MvPolynomial
namespace SmoothHypersurfaces.Hodge
namespace IntermediateFieldSubgroupEquiv
variable {R ι : Type} [Ring R] [Fintype ι] {s f : ι → R} {t x : R}
theorem sq0Impl [Algebra ℂ R] (a : ∀ i j, s i * s j + s j * s i = 0) (c : ∀ i j, Commute (s i) (f j)) (k : ∀ i j, Commute (f i) (f j)) :
    (∑ i, s i * f i) * ∑ i, s i * f i = 0 := by
  refine smul_right_injective R (two_ne_zero (α := ℂ)) (((two_smul ℂ _).trans ?_).trans (smul_zero _).symm)
  rw [Finset.sum_mul_sum]
  nth_rw 2 [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [(c j i).symm.mul_mul_mul_comm, (c i j).symm.mul_mul_mul_comm, (k j i).eq, ← add_mul, a, zero_mul]
theorem comapIffValuation_2 (a : ∀ i, Commute (s i) x) (b : ∀ i, Commute (f i) x) : Commute (∑ i, s i * f i) x := .sum_left _ _ _ fun i _ => (a i).mul_left (b i)
theorem colIdentity (a : ∀ i, Commute (s i) x) : (∑ i, s i * f i) * x - x * ∑ i, s i * f i = ∑ i, s i * (f i * x - x * f i) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_sub, mul_assoc, ← mul_assoc x, ← (a i).eq, mul_assoc]
theorem analyticAtGtPolynomial (a : ∀ i, Commute t (f i)) : (∑ i, s i * f i) * t + t * ∑ i, s i * f i = ∑ i, (s i * t + t * s i) * f i := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [add_mul, mul_assoc, mul_assoc, mul_assoc, (a i).eq]
end IntermediateFieldSubgroupEquiv
open IntermediateFieldSubgroupEquiv

theorem eMembershipSubLeftMap : ModelCondition → AddSubmonoidPderivCondition := by
  intro h n S _ _ M F ζ
  have L := h n S M
  refine ⟨⟨M.eMembership ζ, (L.mm ζ ζ).2.1, fun u v => ?_, (comapIffValuation_2 (fun _ => (L.em _ ζ).1) fun _ => (L.mm _ ζ).1).sub_left (comapIffValuation_2 (fun _ => (L.em _ ζ).1) fun i => (L.pm i ζ).2.1),
    (comapIffValuation_2 (fun _ => (L.em _ ζ).2.2.2) fun _ => (L.mm _ ζ).2.2).sub_left (comapIffValuation_2 (fun _ => (L.em _ ζ).2.2.2) fun i => (L.pm i ζ).2.2.1),
    (comapIffValuation_2 (fun _ => (L.em _ ζ).2.2.1) fun i => (L.pm i ζ).2.1).add_left (comapIffValuation_2 (fun _ => (L.em _ ζ).2.2.1) fun _ => (L.mm _ ζ).1),
    (comapIffValuation_2 (fun _ => (L.em _ ζ).2.1) fun i => (L.pm i ζ).2.2.1).add_left (comapIffValuation_2 (fun _ => (L.em _ ζ).2.1) fun _ => (L.mm _ ζ).2.2), ?_, ?_,
    sq0Impl (fun _ _ => M.aevalIff_3.anti _ _) (fun _ _ => (L.em _ _).1) fun _ _ => (L.mm _ _).1,
    sq0Impl (fun _ _ => M.aevalIff_3.hAddEqZero _ _) (fun _ _ => (L.em _ _).2.2.2) fun _ _ => (L.mm _ _).2.2⟩, ?_, ?_, fun i => ?_, fun u => ?_⟩
  · rw [ModelInProof.A, ModelInProof.A', LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(L.em _ _).1.eq]; exact (M.eMembership _ _ _).trans (M.aevalIff_3.adj _ _ _)
  · rw [ModelInProof.P, add_mul, mul_add, (comapIffValuation_2 (fun _ => (L.em _ ζ).1) fun _ => (L.mm ζ _).2.1.symm).eq, add_sub_add_right_eq_sub, colIdentity fun _ => (L.em _ ζ).1]
    exact Finset.sum_congr rfl fun i _ => by rw [(L.pm i ζ).1]
  · rw [ModelInProof.P', add_mul, mul_add, (comapIffValuation_2 (fun _ => (L.em _ ζ).2.2.2) fun _ => (L.mm _ ζ).2.1).eq, add_sub_add_right_eq_sub, ← neg_sub, colIdentity fun _ => (L.em _ ζ).2.2.2,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← (L.pm i ζ).2.2.2, ← mul_neg, neg_sub]
  · simp only [ModelInProof.D, ModelInProof.A, map_add, mul_add, Finset.sum_add_distrib, add_sub_right_comm]
  · simp only [ModelInProof.D', ModelInProof.A', map_add, L.add', mul_add, Finset.sum_add_distrib, add_sub_right_comm]
  · rw [ModelInProof.D, ModelInProof.A, sub_mul, mul_sub, ← add_sub_add_comm, analyticAtGtPolynomial fun _ => (L.em _ _).2.2.1, analyticAtGtPolynomial fun _ => (L.epImpl _ _).2.2.2]
    simp [M.aevalIff_3.aevalIff_3]
  · rw [ModelInProof.D, ModelInProof.A, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_sub, map_sum, map_sum]
    refine sub_eq_zero.2 ((Finset.sum_eq_zero fun i _ => M.hInlEqZero i _).trans (Finset.sum_eq_zero fun i _ => ?_).symm)
    rw [(L.epImpl _ _).2.1.eq]
    simp [ModelInProof.p', M.hInrEqInl]

end SmoothHypersurfaces.Hodge
