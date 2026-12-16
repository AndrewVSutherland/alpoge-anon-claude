import P.ShafarevichVarieties.ModuliHyperbolicity.Frames
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace

namespace SmoothHypersurfaces.Hodge
namespace submoduleMatrix_9
variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {U U' V V' W W' : Module.End ℂ S}

theorem toPIdentity (h : InrInlCondition_2 U V) (h' : InrInlCondition_2 U V') : V = V' :=
  LinearMap.ext fun v => ext_inner_left ℂ fun u => (h u v).symm.trans (h' u v)

theorem add (h : InrInlCondition_2 U U') (h' : InrInlCondition_2 V V') : InrInlCondition_2 (U + V) (U' + V') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h, h']

theorem intermediateFieldGt (h : InrInlCondition_2 U U') (h' : InrInlCondition_2 V V') : InrInlCondition_2 (U - V) (U' - V') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h, h']

theorem smul (a : ℂ) (h : InrInlCondition_2 U U') : InrInlCondition_2 (a • U) (starRingEnd ℂ a • U') := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, h]

theorem mul (h : InrInlCondition_2 U U') (h' : InrInlCondition_2 V V') : InrInlCondition_2 (U * V) (V' * U') := fun u v => (h (V u) v).trans (h' u (U' v))

theorem colIdentity (h : InrInlCondition_2 U U') (h' : InrInlCondition_2 V V') (h'' : InrInlCondition_2 W W') (e : U * V - V * U = W) : V' * U' - U' * V' = W' :=
  toPIdentity (e ▸ intermediateFieldGt (mul h h') (mul h' h)) h''

theorem specIdentity_2 (h : InrInlCondition_2 U U') (h' : InrInlCondition_2 V V') (c : Commute U V) : Commute U' V' :=
  toPIdentity (mul h' h) (c.eq ▸ mul h h')

theorem detIdentity (h : InrInlCondition_2 U U') (u : S) : ((‖U u‖ ^ 2 : ℝ) : ℂ) = ⟪u, (U' * U) u⟫_ℂ := by
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (U u)).symm.trans (h u (U u))

theorem subEqSubmoduleSystem (h : InrInlCondition_2 U U') (c : Commute U U') (u : S) : ‖U' u‖ = ‖U u‖ := by
  have e := detIdentity h.symm u
  rw [c.eq, ← detIdentity h u, Complex.ofReal_inj] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e

theorem zMemRange (h : InrInlCondition_2 U U') (e : U * U' + U' * U = 1) (u : S) : ‖U u‖ ≤ ‖u‖ ∧ ‖U' u‖ ≤ ‖u‖ := by
  have a : ‖U' u‖ ^ 2 + ‖U u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_add, detIdentity h u, detIdentity h.symm u, ← inner_add_right, ← LinearMap.add_apply, e, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖U' u‖]) (norm_nonneg u) |>.2, abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖U u‖]) (norm_nonneg u) |>.2⟩

theorem aevalEqPolynomial (m : addSubmonoidInProof n →ₐ[ℂ] Module.End ℂ S) (i : Fin n) (h : ∀ j, U * m (X j) - m (X j) * U = if i = j then 1 else 0) (g : addSubmonoidInProof n) :
    U * m g - m g * U = m (pderiv i g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, algHom_C, Algebra.commutes, sub_self]
  | add p q hp hq => rw [map_add, map_add, map_add, ← hp, ← hq]; noncomm_ring
  | mul_X p j hp =>
    have e : m (pderiv i (X j)) = U * m (X j) - m (X j) * U := by
      rw [h]
      split_ifs with q
      · rw [q, pderiv_X_self, map_one]
      · rw [pderiv_X_of_ne (Ne.symm q), map_zero]
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, ← hp, e]
    noncomm_ring

theorem mvPolynomialNeAeval (m : addSubmonoidInProof n →ₐ[ℂ] Module.End ℂ S) (h : ∀ j, Commute U (m (X j))) (g : addSubmonoidInProof n) : Commute U (m g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [algHom_C]; exact (Algebra.commutes a U).symm
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | mul_X p j hp => rw [map_mul]; exact hp.mul_right (h j)
end submoduleMatrix_9

open submoduleMatrix_9 in
theorem addBoundEtaleCoordinatesMap : ModelCondition := by
  intro n S _ _ M
  have ad := M.alg.adj
  have measureInProof_2 := M.eMembership
  have mulMemToSubmodule : ∀ i j, Commute (M.c (.inl i)) (M.c' (.inr j)) := fun i j => sub_eq_zero.1 ((M.alg.hMulIdentity_5 _ _).trans (by simp))
  have pderivGt : ∀ i j, Commute (M.c (.inr i)) (M.c' (.inl j)) := fun i j => sub_eq_zero.1 ((M.alg.hMulIdentity_5 _ _).trans (by simp))
  have instNoIndexOfNat : ∀ i j, M.c (.inl i) * M.c' (.inl j) - M.c' (.inl j) * M.c (.inl i) = if i = j then 1 else 0 := fun i j => (M.alg.hMulIdentity_5 _ _).trans (by simp)
  have rr : ∀ i j, M.c (.inr j) * M.c' (.inr i) - M.c' (.inr i) * M.c (.inr j) = if i = j then 1 else 0 := fun i j => (M.alg.hMulIdentity_5 _ _).trans (by simp [eq_comm])
  have pa : ∀ i, InrInlCondition_2 (M.p i) (M.p' i) := fun i => by
    have := smul (1 / 2 : ℂ) (intermediateFieldGt (ad (.inl i)) (ad (.inr i)).symm)
    rwa [map_div₀, map_one, map_ofNat] at this
  have mm : ∀ g h, Commute (M.m g) (M.m h) := fun g h => (Commute.all g h).map M.m
  have c1 : ∀ i g, M.c (.inl i) * M.m g - M.m g * M.c (.inl i) = M.m (pderiv i g) := fun i => aevalEqPolynomial M.m i fun j => by
    rw [M.hInlIdentity_2, ← instNoIndexOfNat, mul_add, add_mul, (M.alg.comm _ _).eq]
    abel
  have c2 : ∀ i g, Commute (M.c (.inr i)) (M.m g) := fun i => mvPolynomialNeAeval M.m fun j => M.hInlIdentity_2 j ▸ (pderivGt i j).add_right (M.alg.comm _ _)
  have c3Impl : ∀ i g, Commute (M.c' (.inl i)) (M.m g) := fun i => mvPolynomialNeAeval M.m fun j => M.hInlIdentity_2 j ▸ (M.alg.comm' _ _).add_right (pderivGt j i).symm
  have ofNatCond : ∀ i g, M.m g * M.c' (.inr i) - M.c' (.inr i) * M.m g = M.m (pderiv i g) := fun i g => by
    rw [← aevalEqPolynomial (U := -M.c' (.inr i)) M.m i (fun j => by
      rw [M.hInlIdentity_2, ← rr, neg_mul, mul_neg, mul_add, add_mul, (M.alg.comm' _ _).eq]
      abel) g]
    noncomm_ring
  have d1 := fun i g => colIdentity (measureInProof_2 g) (ad (.inr i)).symm (measureInProof_2 _) (ofNatCond i g)
  have mulLePow := fun i g => colIdentity (ad (.inl i)) (measureInProof_2 g) (measureInProof_2 _) (c1 i g)
  have prodEqMul : ∀ g h, Commute (M.m g) (M.m' h) := fun g h => (mvPolynomialNeAeval M.m (fun j => sub_eq_zero.1 (by
    rw [M.hInlIdentity_2, ← sub_self (M.m' (pderiv j h))]
    nth_rw 1 [← mulLePow j h]
    rw [← d1 j h]
    noncomm_ring)) g).symm
  have p1 : ∀ i g, M.p i * M.m g - M.m g * M.p i = M.m (pderiv i g) := fun i g => by
    have e : (M.c (.inl i) - M.c' (.inr i)) * M.m g - M.m g * (M.c (.inl i) - M.c' (.inr i)) = M.m (pderiv i g) + M.m (pderiv i g) := by
      nth_rw 1 [← c1 i g]
      rw [← ofNatCond i g]
      noncomm_ring
    rw [ModelInProof.p, smul_mul_assoc, mul_smul_comm, ← smul_sub, e, smul_add, ← add_smul, add_halves, one_smul]
  have p2 : ∀ i g, Commute (M.p' i) (M.m g) := fun i g => ((c3Impl i g).sub_left (c2 i g)).smul_left _
  have q1Impl : ∀ i j, Commute (M.p i) (M.p j) := fun i j =>
    ((((M.alg.comm _ _).sub_right (mulMemToSubmodule i j)).sub_left ((mulMemToSubmodule j i).symm.sub_right (M.alg.comm' _ _))).smul_left _).smul_right _
  have q2Impl : ∀ i j, Commute (M.p i) (M.p' j) := fun i j => by
    have e : Commute (M.c (.inl i) - M.c' (.inr i)) (M.c' (.inl j) - M.c (.inr j)) := sub_eq_zero.1 (by
      rw [← sub_eq_zero.2 ((instNoIndexOfNat i j).trans (rr i j).symm), mul_sub, sub_mul, sub_mul, mul_sub, sub_mul, sub_mul, (M.alg.comm (.inl i) (.inr j)).eq, (M.alg.comm' (.inr i) (.inl j)).eq]
      abel)
    exact (e.smul_left _).smul_right _
  have e1 : ∀ s g, Commute (M.e s) (M.m g) := fun s => mvPolynomialNeAeval M.m fun j => M.hInlIdentity_2 j ▸ (M.polynomialEqMvPolynomial s _).2.1.add_right (M.polynomialEqMvPolynomial s _).1
  have e3Impl : ∀ s g, Commute (M.e' s) (M.m g) := fun s => mvPolynomialNeAeval M.m fun j => M.hInlIdentity_2 j ▸ (M.polynomialEqMvPolynomial s _).2.2.2.add_right (M.polynomialEqMvPolynomial s _).2.2.1
  exact
    { commuteInProof_20 := pa
      add' := fun g h => toPIdentity (measureInProof_2 _) (map_add M.m g h ▸ add (measureInProof_2 g) (measureInProof_2 h))
      isRatInProof := fun a g => toPIdentity (measureInProof_2 _) (map_smul M.m a g ▸ smul a (measureInProof_2 g))
      mul' := fun g h => toPIdentity (measureInProof_2 _) (by rw [mul_comm g, map_mul]; exact mul (measureInProof_2 h) (measureInProof_2 g))
      one' := toPIdentity (measureInProof_2 _) (by rw [map_one]; exact fun _ _ => rfl)
      X' := fun i => toPIdentity (measureInProof_2 _) (M.hInlIdentity_2 i ▸ add (ad _).symm (ad _))
      mm := fun g h => ⟨mm g h, prodEqMul g h, specIdentity_2 (measureInProof_2 g) (measureInProof_2 h) (mm g h)⟩
      cm := fun i g => ⟨c1 i g, c2 i g, c3Impl i g, ofNatCond i g⟩
      valuationBound_23 := fun i g => ⟨d1 i g, specIdentity_2 (ad _).symm (measureInProof_2 g) (c3Impl i g), specIdentity_2 (ad _) (measureInProof_2 g) (c2 i g), mulLePow i g⟩
      pm := fun i g => ⟨p1 i g, p2 i g, specIdentity_2 (pa i).symm (measureInProof_2 g) (p2 i g), colIdentity (pa i) (measureInProof_2 g) (measureInProof_2 _) (p1 i g)⟩
      pp := fun i j => ⟨q1Impl i j, q2Impl i j, specIdentity_2 (pa i) (pa j) (q1Impl i j)⟩
      em := fun s g => ⟨e1 s g, specIdentity_2 (M.aevalIff_3.adj s).symm (measureInProof_2 g) (e3Impl s g), e3Impl s g, specIdentity_2 (M.aevalIff_3.adj s) (measureInProof_2 g) (e1 s g)⟩
      epImpl := fun s i => ⟨((M.polynomialEqMvPolynomial s _).1.sub_right (M.polynomialEqMvPolynomial s _).2.1).smul_right _, ((M.polynomialEqMvPolynomial s _).2.1.sub_right (M.polynomialEqMvPolynomial s _).1).smul_right _,
        ((M.polynomialEqMvPolynomial s _).2.2.1.sub_right (M.polynomialEqMvPolynomial s _).2.2.2).smul_right _, ((M.polynomialEqMvPolynomial s _).2.2.2.sub_right (M.polynomialEqMvPolynomial s _).2.2.1).smul_right _⟩
      enorm := fun s => zMemRange (M.aevalIff_3.adj s) ((M.aevalIff_3.aevalIff_3 s s).trans (by simp))
      univSup_3 := fun g => subEqSubmoduleSystem (measureInProof_2 g) (prodEqMul g g)
      expLenTagIdentity := fun i => subEqSubmoduleSystem (pa i) (q2Impl i i) }

end SmoothHypersurfaces.Hodge
