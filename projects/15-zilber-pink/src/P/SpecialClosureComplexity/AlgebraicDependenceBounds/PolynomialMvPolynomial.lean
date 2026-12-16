import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SubringMvPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.W.DerivDivConstIsClosedMapTheory
open Topology Filter

variable {n : ℕ}
def isUnitMemMaximalIdeal (a : Fin n → ℂ) (v : ℂ) : ℂ := v ^ n + ∑ i, a i * v ^ (i : ℕ)
def polynomialMvPolynomial_6 (p : (Fin n → ℂ) × ℂ) : (Fin n → ℂ) × ℂ := (p.1, isUnitMemMaximalIdeal p.1 p.2)
theorem algebraMapLocalization : ContDiff ℂ 1 fun p : (Fin n → ℂ) × ℂ => isUnitMemMaximalIdeal p.1 p.2 := by
  unfold isUnitMemMaximalIdeal
  fun_prop
theorem detLog (p : (Fin n → ℂ) × ℂ) (h : deriv (isUnitMemMaximalIdeal p.1) p.2 ≠ 0) :
    ∃ D : ((Fin n → ℂ) × ℂ) ≃L[ℂ] (Fin n → ℂ) × ℂ, HasStrictFDerivAt polynomialMvPolynomial_6 D.toContinuousLinearMap p := by
  obtain ⟨D, hD⟩ : ∃ D : ((Fin n → ℂ) × ℂ) →L[ℂ] ℂ, HasStrictFDerivAt (fun p => isUnitMemMaximalIdeal p.1 p.2) D p :=
    ⟨_, (algebraMapLocalization (n := n)).contDiffAt.hasStrictFDerivAt one_ne_zero⟩
  have hc : deriv (isUnitMemMaximalIdeal p.1) p.2 = D (0, 1) :=
    (HasFDerivAt.comp_hasDerivAt (l := fun p : (Fin n → ℂ) × ℂ => isUnitMemMaximalIdeal p.1 p.2) (f := fun v => (p.1, v)) p.2 hD.hasFDerivAt
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  refine ⟨(ContinuousLinearEquiv.refl ℂ _).skewProd (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h))
    (D.comp (ContinuousLinearMap.inl ℂ _ _)), (hasStrictFDerivAt_fst.prodMk hD).congr_fderiv
      (ContinuousLinearMap.ext fun q => Prod.ext rfl ?_)⟩
  show D q = q.2 * deriv (isUnitMemMaximalIdeal p.1) p.2 + D (q.1, 0)
  rw [hc, ← smul_eq_mul, ← map_smul, ← map_add]
  simp
theorem nontrivialTensorProduct (n0 : 0 < n) : IsClosedMap (polynomialMvPolynomial_6 (n := n)) := by
  have hc : Continuous (polynomialMvPolynomial_6 (n := n)) := continuous_fst.prodMk algebraMapLocalization.continuous
  refine (isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩).isClosedMap
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hc)
    (isBounded_iff_forall_norm_le.2 ⟨(n + 2) * (C + 1), fun p hp => ?_⟩)
  obtain ⟨h1, h2⟩ := norm_prod_le_iff.1 (hC _ hp)
  have c0 : 0 ≤ C := (norm_nonneg _).trans h1
  have hm : ∀ o : Option (Fin n), o.elim 0 Fin.val < n := fun o => by cases o <;> simp [n0]
  refine norm_prod_le_iff.2 ⟨h1.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) c0]), ?_⟩
  refine (NsmulLeNsmulLeftAddNsmulTheory.pNeNatDegree Finset.univ (fun o : Option (Fin n) => o.elim 0 Fin.val) (fun o => o.elim (-isUnitMemMaximalIdeal p.1 p.2) p.1) n (C + 1) p.2
    (by linarith) (fun o _ => hm o) (fun o _ => le_trans ?_ (le_self_pow₀ (by linarith) (Nat.sub_ne_zero_of_lt (hm o))))
    (by simp [Fintype.sum_option, isUnitMemMaximalIdeal])).trans (le_of_eq (by simp; left; ring))
  cases o with
  | none => exact (norm_neg _).le.trans (h2.trans (by linarith))
  | some i => exact (norm_le_pi_norm p.1 i).trans (h1.trans (by linarith))
theorem evalEqFderiv (n0 : 0 < n) : IsCoveringMapOn (polynomialMvPolynomial_6 (n := n)) {q | ∀ v, isUnitMemMaximalIdeal q.1 v = q.2 → deriv (isUnitMemMaximalIdeal q.1) v ≠ 0} := by
  refine (nontrivialTensorProduct n0).isCoveringMapOn_of_isLocalHomeomorphOn (fun q hq => ?_) fun p hp => ?_
  · let P : Polynomial ℂ := Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial (i : ℕ) (q.1 i) - Polynomial.C q.2
    have ev : ∀ v, P.eval v = isUnitMemMaximalIdeal q.1 v - q.2 := fun v => by simp [P, isUnitMemMaximalIdeal, Polynomial.eval_finsetSum]
    have P0 : P ≠ 0 := fun h => by
      have : isUnitMemMaximalIdeal q.1 = fun _ => q.2 := funext fun v => sub_eq_zero.1 ((ev v).symm.trans (by rw [h, Polynomial.eval_zero]))
      exact hq 0 (by rw [this]) (by rw [this]; simp)
    refine ((Polynomial.finite_setOf_isRoot P0).image (Prod.mk q.1)).subset fun p hp => ?_
    obtain rfl : polynomialMvPolynomial_6 p = q := hp
    exact ⟨p.2, (ev _).trans (sub_self _), rfl⟩
  · obtain ⟨D, hD⟩ := detLog p (hp p.2 rfl)
    exact ⟨_, hD.mem_toOpenPartialHomeomorph_source, rfl⟩

theorem existsDifferentiableOnEval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U)
    (n : ℕ) (G : E → Polynomial ℂ) (h0 : ∀ m, DifferentiableOn ℂ (fun u => (G u).coeff m) U)
    (h1 : ∀ u ∈ U, (G u).natDegree ≤ n ∧ (G u).coeff n ≠ 0)
    (h2 : ∀ u ∈ U, ∀ v, (G u).eval v = 0 → (G u).derivative.eval v ≠ 0) {u₀ : E} (hu : u₀ ∈ U) {v₀ : ℂ} (hvImpl : (G u₀).eval v₀ = 0) :
    ∃ g : E → ℂ, DifferentiableOn ℂ g U ∧ g u₀ = v₀ ∧ (∀ u ∈ U, (G u).eval (g u) = 0) ∧ ∀ g' : E → ℂ, ContinuousOn g' U →
      (∀ u ∈ U, (G u).eval (g' u) = 0) → ∀ u ∈ U, g u = g' u → Set.EqOn g g' U := by
  classical
  let a : E → Fin n → ℂ := fun u i => (G u).coeff i / (G u).coeff n
  have ad : DifferentiableOn ℂ a U := differentiableOn_pi.2 fun i =>
    ((h0 i).mul ((h0 n).inv fun u hu => (h1 u hu).2)).congr fun _ _ => div_eq_mul_inv _ _
  have arithmeticActionDistBound : ∀ u ∈ U, isUnitMemMaximalIdeal (a u) = fun v => (G u).eval v / (G u).coeff n := fun u hu => funext fun v => by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (h1 u hu).1), Finset.sum_range_succ, Finset.sum_range, add_div,
      mul_div_cancel_left₀ _ (h1 u hu).2, Finset.sum_div, add_comm]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _)
  have rtImpl : ∀ u ∈ U, ∀ v, isUnitMemMaximalIdeal (a u) v = 0 ↔ (G u).eval v = 0 := fun u hu v => by simp [arithmeticActionDistBound u hu, (h1 u hu).2]
  have natDegreeBound : ∀ u ∈ U, ∀ v, isUnitMemMaximalIdeal (a u) v = 0 → deriv (isUnitMemMaximalIdeal (a u)) v ≠ 0 := fun u hu v h => by
    rw [arithmeticActionDistBound u hu, deriv_div_const, Polynomial.deriv]
    exact div_ne_zero (h2 u hu v ((rtImpl u hu v).1 h)) (h1 u hu).2
  have n0 : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    simpa [isUnitMemMaximalIdeal] using (rtImpl _ hu _).2 hvImpl)
  have := hc.contractibleSpace ⟨_, hu⟩
  have := hU.locallyPathConnectedSpace
  have ac : Continuous fun u : U => a u := ad.continuousOn.restrict
  have L := fun (u : U) v (h : (G u).eval v = 0) => (evalEqFderiv n0).existsUnique_continuousMap_lifts
    (⟨fun u : U => (a u, 0), ac.prodMk continuous_const⟩ : C(U, _)) (a₀ := u) (e₀ := (a u, v))
    (Prod.ext rfl ((rtImpl _ u.2 _).2 h)) fun u => natDegreeBound u u.2
  have un : ∀ g g' : E → ℂ, ContinuousOn g U → ContinuousOn g' U → (∀ u ∈ U, (G u).eval (g u) = 0) →
      (∀ u ∈ U, (G u).eval (g' u) = 0) → ∀ u ∈ U, g u = g' u → Set.EqOn g g' U := fun g g' c c' r r' u hu e x hx => by
    have := (L ⟨u, hu⟩ _ (r u hu)).unique (y₁ := ⟨fun u : U => (a u, g u), ac.prodMk c.restrict⟩)
      (y₂ := ⟨fun u : U => (a u, g' u), ac.prodMk c'.restrict⟩) ⟨rfl, funext fun y => Prod.ext rfl ((rtImpl _ y.2 _).2 (r _ y.2))⟩
      ⟨Prod.ext rfl e.symm, funext fun y => Prod.ext rfl ((rtImpl _ y.2 _).2 (r' _ y.2))⟩
    exact congrArg Prod.snd (DFunLike.congr_fun this ⟨x, hx⟩)
  obtain ⟨F, ⟨f1, f2⟩, -⟩ := L ⟨u₀, hu⟩ v₀ hvImpl
  let g : E → ℂ := fun u => if h : u ∈ U then (F ⟨u, h⟩).2 else 0
  have gc : ContinuousOn g U := continuousOn_iff_continuous_restrict.2
    ((continuous_snd.comp F.continuous).congr fun u => (show g u = _ from dif_pos u.2).symm)
  have grImpl : ∀ u ∈ U, isUnitMemMaximalIdeal (a u) (g u) = 0 := fun u hu => by
    have h := congrFun f2 ⟨u, hu⟩
    rw [show g u = _ from dif_pos hu, ← show (F ⟨u, hu⟩).1 = a u from congrArg Prod.fst h]
    exact congrArg Prod.snd h
  refine ⟨g, fun u hu => DifferentiableAt.differentiableWithinAt ?_, (dif_pos hu).trans (congrArg Prod.snd f1),
    fun u hu => (rtImpl u hu _).1 (grImpl u hu), fun g' c r => un g g' gc c (fun u hu => (rtImpl u hu _).1 (grImpl u hu)) r⟩
  obtain ⟨D, hD⟩ := detLog (a u, g u) (natDegreeBound u hu _ (grImpl u hu))
  have a1 := ad.differentiableAt (hU.mem_nhds hu)
  have h3 := hD.to_localInverse.hasFDerivAt.differentiableAt
  rw [show polynomialMvPolynomial_6 (a u, g u) = (a u, 0) from Prod.ext rfl (grImpl u hu)] at h3
  refine (h3.comp u (a1.prodMk (differentiableAt_const (0 : ℂ)))).snd.congr_of_eventuallyEq ?_
  filter_upwards [(a1.continuousAt.prodMk (gc.continuousAt (hU.mem_nhds hu))).tendsto.eventually hD.eventually_left_inverse,
    hU.mem_nhds hu] with x hx hx'
  rw [show polynomialMvPolynomial_6 (a x, g x) = (a x, 0) from Prod.ext rfl (grImpl x hx')] at hx
  exact (congrArg Prod.snd hx).symm

end PureShimura.W.DerivDivConstIsClosedMapTheory
