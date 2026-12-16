import P.TranscendenceValuations.CurveOrbitPoints.ScalarColumnImage
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ProjectiveDynamics.submoduleBinaryPolynomial
open MvPolynomial IntermediateField FunctionFieldHeights Matrix ProjectiveDynamics.CurveOrbitUltraproduct
noncomputable section
variable {κ W R : Type} [Field κ] [Field W] [Algebra κ W] [CommRing R] [Algebra κ R]

theorem aevalIdentity_10 {σ : Type} [Fintype σ] (ev : R →ₐ[κ] W) {u v : σ → R} (h : ev ∘ u = ev ∘ v) (P : MvPolynomial σ κ) :
    ∃ g : σ → R, aeval u P - aeval v P = ∑ j, g j * (u j - v j) ∧ ∀ j, ev (g j) = aeval (ev ∘ u) (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨g, a, b⟩ := hp
    obtain ⟨g', a', b'⟩ := hq
    exact ⟨g + g', by simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← a, ← a']; ring,
      fun j => by simp only [map_add, Pi.add_apply, b, b']⟩
  | mul_X p i hp =>
    obtain ⟨g, a, b⟩ := hp
    refine ⟨fun j => u i * g j + if j = i then aeval v p else 0, ?_, fun j => ?_⟩
    · simp only [map_mul, aeval_X, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, mul_assoc, ← Finset.mul_sum, ← a]
      ring
    · have : ev (aeval v p) = aeval (ev ∘ u) p := h ▸ comp_aeval_apply _ _ _
      rw [pderiv_mul, map_add, map_add, map_mul, map_mul, map_mul, aeval_X, b, mul_comm]
      congr 1
      split_ifs with e
      · rw [e, pderiv_X_self, map_one, mul_one, this]
      · rw [pderiv_X_of_ne (Ne.symm e), map_zero, map_zero, mul_zero]
theorem formsImpl [Infinite W] {S : Set (Fin 3 → W)} (hS : ∀ c : W, ∀ y ∈ S, c • y ∈ S) : ∃ Z : Finset (addSubmonoidInProof κ 2),
    (∀ G ∈ Z, SubfieldWittVectorCondition G ∧ ∀ y ∈ S, aeval y G = 0) ∧ ∀ z : Fin 3 → κ, (∀ G ∈ Z, eval z G = 0) →
      ∀ H, (∀ y ∈ S, aeval y H = 0) → eval z H = 0 := by
  obtain ⟨Z, a, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := addSubmonoidInProof κ 2)
    {G : addSubmonoidInProof κ 2 | SubfieldWittVectorCondition G ∧ ∀ y ∈ S, aeval y G = 0}).1 (IsNoetherian.noetherian _)
  refine ⟨Z, a, fun z hz H h => ?_⟩
  rw [← sum_homogeneousComponent H, map_sum]
  refine Finset.sum_eq_zero fun n _ => by_contra fun c => c ((Submodule.span_le (p := RingHom.ker (eval z))).2 hz
    (e.le (Submodule.subset_span ⟨(SubfieldWittVectorCondition.totalDegreeEqM (homogeneousComponent_isHomogeneous n H)
      fun q => c (by rw [q, map_zero])).1, fun y hy => ?_⟩)))
  have k : ∀ (c : W) (H : addSubmonoidInProof κ 2), ((mvPolynomialPolynomial_8 H).map (aeval y : addSubmonoidInProof κ 2 →ₐ[κ] W).toRingHom).eval c = aeval (c • y) H :=
    fun c H => by
      induction H using MvPolynomial.induction_on with
      | C a => simp [mvPolynomialPolynomial_8]
      | add p q hp hq => rw [map_add, map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
      | mul_X p i hp => rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]; simp [mvPolynomialPolynomial_8, mul_comm c]
  have := congrArg (·.coeff n) (Polynomial.funext (q := 0) fun c =>
    (k c H).trans ((h _ (hS c y hy)).trans Polynomial.eval_zero.symm))
  rw [← coeffEqHomogeneousComponent]
  exact (Polynomial.coeff_map _ _).symm.trans this

variable [IsDomain R]
theorem detLog (f : EncPrimrecCondition κ 2) (ev : R →ₐ[κ] W) {u v : Fin 3 → R} (h : ev ∘ u = ev ∘ v) (e : f.eNNRealIdentity u = f.eNNRealIdentity v) (n : u ≠ v) :
    aeval (ev ∘ u) f.arithmeticEqMvPolynomial = 0 := by
  choose g a b using fun i => aevalIdentity_10 ev h (f.F i)
  have d : (Matrix.of g).det = 0 := by_contra fun d => n (sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero d
    (funext fun i => (a i).symm.trans (sub_eq_zero.2 (congrFun e i)))))
  rw [EncPrimrecCondition.arithmeticEqMvPolynomial, AlgHom.map_det, ← map_zero ev, ← d, AlgHom.map_det]
  exact congrArg det (Matrix.ext fun i j => (b i j).symm)
theorem pNeNatDegree_2 [IsAlgClosed κ] [CharZero κ] [IsAlgClosed W] (g : EncPrimrecCondition κ 2) (π : R →ₐ[κ] W) (ξ : Fin 3 → R) {x₀ : Fin 3 → W}
    (h0 : AlgebraicIndependent κ x₀) (e0 : g.eNNRealIdentity x₀ = π ∘ ξ) (T : Set (R →ₐ[κ] W)) (H : addSubmonoidInProof κ 2)
    (h : ∀ x' : Fin 3 → W, AlgebraicIndependent κ x' → g.eNNRealIdentity x' = π ∘ ξ →
      ∃ j : Fin 3 → R, g.eNNRealIdentity j = ξ ∧ π ∘ j = x' ∧ ∀ ev ∈ T, ev (aeval j H) = 0)
    (y : Fin 3 → κ) (hy : ∀ G : addSubmonoidInProof κ 2, (∀ ev ∈ T, ev (aeval ξ G) = 0) → eval (g.eNNRealIdentity y) G = 0) : eval y H = 0 := by
  classical
  have key : ∀ (L : Type) [CommRing L] [Algebra κ L] (z : Fin 3 → L) (p : Polynomial (addSubmonoidInProof κ 2)),
      aeval z (p.eval₂ g.pull.toRingHom H) = p.eval₂ (aeval (g.eNNRealIdentity z) : addSubmonoidInProof κ 2 →ₐ[κ] L).toRingHom (aeval z H) :=
    fun L _ _ z p => (Polynomial.hom_eval₂ p _ (aeval z : addSubmonoidInProof κ 2 →ₐ[κ] L).toRingHom H).trans
      (congrArg (p.eval₂ · _) (RingHom.ext (g.aevalIdentity_22 z)))
  letI : Algebra (addSubmonoidInProof κ 2) W := (aeval (g.eNNRealIdentity x₀) : addSubmonoidInProof κ 2 →ₐ[κ] W).toRingHom.toAlgebra
  haveI : FaithfulSMul (addSubmonoidInProof κ 2) W := (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2
    fun A z => (map_eq_zero_iff _ g.injectivePull).1 (h0.eq_zero_of_aeval_eq_zero _ ((g.aevalIdentity_22 x₀ A).trans z)))
  letI := FractionRing.liftAlgebra (addSubmonoidInProof κ 2) W
  haveI := FractionRing.isScalarTower_liftAlgebra (addSubmonoidInProof κ 2) W
  have hi : IsIntegral (addSubmonoidInProof κ 2) (aeval x₀ H) := (g.pullToRingHom H).imp fun p a =>
    ⟨a.1, (key W x₀ p).symm.trans (by rw [a.2, map_zero])⟩
  have hL : IsIntegral (FractionRing (addSubmonoidInProof κ 2)) (aeval x₀ H) := hi.tower_top
  have m := minpoly.monic hi
  have c0 := h0.eq_zero_of_aeval_eq_zero _ ((key W x₀ _).trans (minpoly.aeval (addSubmonoidInProof κ 2) (aeval x₀ H)))
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing (addSubmonoidInProof κ 2)) hi
  generalize minpoly (addSubmonoidInProof κ 2) (aeval x₀ H) = χ at m c0 e
  have : ∀ r ∈ (minpoly (FractionRing (addSubmonoidInProof κ 2)) (aeval x₀ H)).aroots W, ∃ a : R, π a = r ∧
      (χ.map (aeval ξ : addSubmonoidInProof κ 2 →ₐ[κ] R).toRingHom).eval a = 0 ∧ ∀ ev ∈ T, ev a = 0 := fun r hr => by
    obtain ⟨σ, rfl⟩ := ProjectiveDynamics.W.conj (κ := FractionRing (addSubmonoidInProof κ 2)) (a := aeval x₀ H) (b := r) fun p => by
      rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, ← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hL)
        (Polynomial.mem_aroots.1 hr).2 (minpoly.monic hL)]
    have fx : ∀ A : addSubmonoidInProof κ 2, σ (aeval (g.eNNRealIdentity x₀) A) = aeval (g.eNNRealIdentity x₀) A := (σ.restrictScalars (addSubmonoidInProof κ 2)).commutes
    let τ : W →ₐ[κ] W := { (σ : W →+* W) with commutes' := fun c => by simpa using fx (C c) }
    obtain ⟨j, a, b, c⟩ := h (τ ∘ x₀) (h0.map' σ.injective)
      ((rootCompAevalApplyEq g τ x₀).trans (.trans (funext fun i =>
        (by simpa using fx (X i) : σ (g.eNNRealIdentity x₀ i) = g.eNNRealIdentity x₀ i)) e0))
    exact ⟨_, (comp_aeval_apply _ _ _).trans ((congrArg (aeval · H) b).trans (comp_aeval_apply _ τ _).symm),
      by rw [Polynomial.eval_map, ← a, ← key, c0, map_zero], c⟩
  choose! a a1 a2 a3 using this
  have n := Polynomial.nodup_roots ((minpoly.irreducible hL).separable.map (f := algebraMap _ W))
  have c : Multiset.card ((minpoly (FractionRing (addSubmonoidInProof κ 2)) (aeval x₀ H)).aroots W) = χ.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_map, e, m.natDegree_map]
  have k := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Polynomial.monic_multisetProd_X_sub_C _) (m.map _)
    ((Multiset.prod_X_sub_C_dvd_iff_le_roots (m.map _).ne_zero _).2 ((Multiset.le_iff_subset (n.map_on (f := a)
      fun r u r' u' q => by rw [← a1 r u, q, a1 r' u'])).2 fun z hz => (Multiset.mem_map.1 hz).elim fun r q =>
        (Polynomial.mem_roots (m.map _).ne_zero).2 (q.2 ▸ a2 r q.1)))
    (by rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, m.natDegree_map]; exact c.ge)
  have k' : χ.map (aeval (g.eNNRealIdentity y) : addSubmonoidInProof κ 2 →ₐ[κ] κ).toRingHom = Polynomial.X ^ χ.natDegree := Polynomial.ext fun i => by
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    split_ifs with q
    · rw [q, m.coeff_natDegree, map_one]
    refine hy _ fun ev u => ?_
    have := congrArg (fun p => (p.map ev.toRingHom).coeff i) k
    beta_reduce at this
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.map_congr rfl
      (g := fun _ => Polynomial.X) fun r hr => by simp [a3 r hr ev u], Multiset.map_const', Multiset.prod_replicate,
      Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_X_pow, if_neg fun z => q (z.trans c)] at this
    exact this
  have := key κ y χ
  rw [c0, map_zero, ← Polynomial.eval_map, k', Polynomial.eval_pow, Polynomial.eval_X] at this
  exact eq_zero_of_pow_eq_zero this.symm

end
end ProjectiveDynamics.submoduleBinaryPolynomial
