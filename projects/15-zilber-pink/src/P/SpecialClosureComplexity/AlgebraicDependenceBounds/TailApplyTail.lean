import P.SpecialClosureComplexity.AlgebraicDependenceBounds.AutIsUnitIffAnd

set_option autoImplicit false
noncomputable section
namespace PureShimura.W.EqZeroOfDvdOfEvalExpandEvalTheory
open MvPolynomial MeasureTheory MonicScaleRootsIffCoeffScaleRootsTheory
open SiegelModularVarieties.F (AlgebraicNumbersImpl)

variable {e : ℕ} {R : Type} [CommRing R]
def aevalNeZero : MvPolynomial (Fin (e + 1)) R →ₐ[R] MvPolynomial (Fin e) R := aeval (Fin.cons 1 X)
theorem monomialIdentity_21 (ν : Fin (e + 1) →₀ ℕ) (c : R) : aevalNeZero (monomial ν c) = monomial ν.tail c := by
  rw [aevalNeZero, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_succ, monomial_eq, Finsupp.prod_pow]
  simp [Finsupp.tail_apply]
theorem evalIdentity_167 (φ : R →+* ℂ) (x : Fin e → ℂ) (p : MvPolynomial (Fin (e + 1)) R) :
    eval₂Hom φ x (aevalNeZero p) = eval₂Hom φ (Fin.cons 1 x) p := by
  refine DFunLike.congr_fun (ringHom_ext (f := (eval₂Hom φ x).comp aevalNeZero.toRingHom) (fun c => ?_) fun i => ?_) p
  · simp [aevalNeZero]
  · cases i using Fin.cases <;> simp [aevalNeZero]
theorem wt {p : MvPolynomial (Fin (e + 1)) R} {d : ℕ} (h : p.IsHomogeneous d) {ν : Fin (e + 1) →₀ ℕ} (hν : ν ∈ p.support) :
    ν 0 + ∑ i, ν.tail i = d := by
  simpa [Finsupp.weight_eq_sum, Fin.sum_univ_succ, Finsupp.tail_apply] using h (mem_support_iff.1 hν)
theorem totalDegreeLeD {p : MvPolynomial (Fin (e + 1)) R} {d : ℕ} (h : p.IsHomogeneous d) : (aevalNeZero p).totalDegree ≤ d := by
  rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun ν hν => ?_
  rw [monomialIdentity_21]
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, ← wt h hν]
  exact Nat.le_add_left _ _
theorem coeffEqSupport_4 {p : MvPolynomial (Fin (e + 1)) R} {d : ℕ} (h : p.IsHomogeneous d) {μ : Fin (e + 1) →₀ ℕ} (hμ : μ ∈ p.support) :
    (aevalNeZero p).coeff μ.tail = p.coeff μ := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
  rw [Finset.sum_eq_single_of_mem μ hμ fun ν hν hNeInProof => ?_, monomialIdentity_21, coeff_monomial, if_pos rfl]
  rw [monomialIdentity_21, coeff_monomial, if_neg fun ht => hNeInProof ?_]
  have h1 := wt h hν
  have h2 := wt h hμ
  rw [ht] at h1
  rw [← Finsupp.cons_tail ν, ← Finsupp.cons_tail μ, ht, show ν 0 = μ 0 by omega]

theorem isLocallyConstantInProof {p : MvPolynomial (Fin (e + 1)) ℂ} {d : ℕ} (h : p.IsHomogeneous d) {M : ℝ}
    (hM : ∀ x : Fin e → ℂ, ‖x‖ ≤ 1 → ‖eval (Fin.cons 1 x) p‖ ≤ M) (x : Fin (e + 1) → ℂ) : ‖eval x p‖ ≤ M * ‖x‖ ^ d := by
  have sc : ∀ (z : ℂ) (y : Fin e → ℂ), ‖y‖ ≤ 1 → ‖eval (fun i => z * (Fin.cons 1 y : Fin (e + 1) → ℂ) i) p‖ ≤ M * ‖z‖ ^ d := by
    intro z y hy
    rw [show eval _ p = z ^ d * eval _ p from NsmulLeNsmulLeftAddNsmulTheory.evalIdentity_28 (RingHom.id ℂ) h z _, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM y hy) (by positivity)
  by_cases x0 : x = 0
  · have := sc 0 0 (by simp)
    simp only [zero_mul, norm_zero] at this
    rw [x0, norm_zero]
    exact this
  have tendstoGtAtTop : 0 < ‖x‖ := norm_pos_iff.2 x0
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => eval (Fin.cons z (Fin.tail x)) p)
    (Metric.isBounded_ball (x := 0) (r := ‖x‖)) (Differentiable.diffContOnCl (by
      simp only [eval_eq_eval_mv_eval']; exact Polynomial.differentiable _)) (C := M * ‖x‖ ^ d) (z := x 0) (fun z hz => by
      rw [frontier_ball _ tendstoGtAtTop.ne', mem_sphere_zero_iff_norm] at hz
      have z0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ tendstoGtAtTop)
      have h1 := sc z (fun i => x i.succ / z) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
        rw [norm_div, hz, div_le_one tendstoGtAtTop]; exact norm_le_pi_norm x _)
      rw [hz] at h1
      refine le_of_eq_of_le (congrArg (fun y => ‖eval y p‖) (funext fun i => ?_)) h1
      cases i using Fin.cases <;> simp [Fin.tail, mul_div_cancel₀, z0])
    (by rw [closure_ball _ tendstoGtAtTop.ne', mem_closedBall_zero_iff]; exact norm_le_pi_norm x 0)
  simpa using this

theorem mvPolynomialIffHyperfilter {τ ρ K : ℝ} (tendstoGtAtTop : 0 ≤ ρ) (h : ∀ N : ℕ, τ ^ N ≤ K * ρ ^ N) : τ ≤ ρ := by
  rcases tendstoGtAtTop.eq_or_lt with rfl | tendstoGtAtTop
  · simpa using h 1
  by_contra hn
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt K ((one_lt_div tendstoGtAtTop).2 (not_le.1 hn))
  rw [div_pow, lt_div_iff₀ (pow_pos tendstoGtAtTop N)] at hN
  exact absurd (h N) (not_le.2 hN)

theorem fderivEqMul (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (algebraMapEqSingle : MvPolynomialVolumeCondition_2) (tb : MvPolynomialVolumeCondition) : InvariantKernel.AlgebraicIndependentUnivCondition := by
  intro e
  obtain ⟨c, hc⟩ := algebraMapEqSingle e
  refine ⟨|c|, fun t k B a ht hi hO hM => ?_⟩
  have ht' : AlgebraicIndependent AlgebraicNumbersImpl t := ht.algebraicClosure
  obtain ⟨n, P, hP⟩ := polynomialEqEval_11 aut t ht' k a hi
  have := countableAlgebraicNumbers
  have := countableMvPolynomial (Fin e) AlgebraicNumbersImpl
  obtain ⟨m1, -, prodEqMul, -, maxLeMaxRightMap, modelInProof⟩ := hP 1
  have ev : ∀ (σ : ℂ →+* ℂ) x τ, ((P 1).map (map AlgebraicNumbersImpl.subtype)).eval₂ (eval₂Hom σ x) τ =
      (P 1).eval₂ (eval₂Hom (σ.comp AlgebraicNumbersImpl.subtype) x) τ := fun σ x τ => by
    rw [Polynomial.eval₂_map]
    exact congrArg (fun f => (P 1).eval₂ f τ) (RingHom.ext fun p => eval₂_map _ _ _ p)
  refine ⟨(P 1).map (map AlgebraicNumbersImpl.subtype), m1.map _, fun m => ?_, fun _ _ => (ev (RingHom.id ℂ) _ _).trans (by simpa using maxLeMaxRightMap),
    fun σ x τ hτ => ?_⟩
  · rw [Polynomial.coeff_map, m1.natDegree_map]
    refine ⟨by simpa using (prodEqMul m).map AlgebraicNumbersImpl.subtype, fun μ => ?_⟩
    rw [coeff_map]
    by_cases hμ : μ ∈ ((P 1).coeff m).support
    swap
    · rw [notMem_support_iff.1 hμ, map_zero]; exact isIntegral_zero
    refine valuationBound_15 t ht' _ fun O hG => ?_
    have h1 := (IsAlgClosed.splits ((P 1).map (eval₂Hom AlgebraicNumbersImpl.subtype (Fin.cons 1 t)))).mem_lift_of_roots_mem_range (m1.map _)
      O.subtype fun z hz => by
        obtain ⟨ψ, p1, p2, p3Impl⟩ := modelInProof z ((Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots hz))
        exact ⟨⟨ψ a, hO _ (comapToRingHom_2 hG ψ p1 p2)⟩, (pow_one _).symm.trans p3Impl⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 h1 m
    rw [Polynomial.coeff_map, ← evalIdentity_167] at hy
    have h2 := (hG (map AlgebraicNumbersImpl.subtype (aevalNeZero ((P 1).coeff m))) (fun ν => by rw [coeff_map]; exact (_ : AlgebraicNumbersImpl).2) 1).1
      (by rw [one_mul, eval_map]; exact (show _ = eval₂ _ _ _ from hy) ▸ y.2) μ.tail
    rwa [one_mul, coeff_map, coeffEqSupport_4 (prodEqMul m) hμ] at h2
  obtain ⟨S, s1, s2⟩ := hM σ
  rw [ev] at hτ
  set σ' := σ.toRingHom.comp AlgebraicNumbersImpl.subtype with hσ
  have s3Impl : 2 * volume (S ∪ {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧ ¬Function.Injective (eval₂Hom σ' x)}) ≤ 1 :=
    le_trans (mul_le_mul' le_rfl ((measure_union_le _ _).trans (by rw [null tb σ', add_zero]))) (by simpa using s1)
  refine mvPolynomialIffHyperfilter (K := (n + 1) * n) (by positivity) fun N => ?_
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, -, addLePow⟩ := hP N
  have h1 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ powBoundInProof_3 hτ
  rw [← Polynomial.eval_map, Polynomial.map_expand, Polynomial.expand_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Finset.sum_range_succ, n1.coeff_natDegree, map_one, one_mul, add_comm] at h1
  have mulLePow_4 : ((P N).natDegree : ℝ) ≤ n := by exact_mod_cast n2Impl
  rw [← norm_pow, mul_assoc]
  refine (NsmulLeNsmulLeftAddNsmulTheory.pNeNatDegree _ id _ _ (n * (Real.exp (B + |c| * k) * ‖x‖ ^ k) ^ N) _ (by positivity) (fun m hm => Finset.mem_range.1 hm)
    (fun m hm => ?_) h1).trans (by rw [Finset.card_range]; gcongr)
  have h2 := hc (map σ' (aevalNeZero ((P N).coeff m))) _ ((Real.exp B ^ N) ^ ((P N).natDegree - m) * (P N).natDegree.choose m) s3Impl
    fun y y1Impl y2 => by
      obtain ⟨φ, hφ⟩ := rankIdentity aut (eval₂Hom AlgebraicNumbersImpl.subtype t) (eval₂Hom σ' y) ht' (by_contra fun h => y2 (Or.inr ⟨y1Impl, h⟩))
      rw [eval_map, ← coe_eval₂Hom, evalIdentity_167, ← Polynomial.coeff_map]
      refine Polynomial.coeff_le_of_roots_le m n1 (IsAlgClosed.splits _) fun z hz => ?_
      obtain ⟨z, rfl⟩ := φ.surjective z
      obtain ⟨ψ, p1, p2, p3Impl⟩ := addLePow z (φ.injective (by
        rw [map_zero, ← (Polynomial.isRoot_of_mem_roots hz).eq_zero, Polynomial.eval_map]
        refine (Polynomial.hom_eval₂ _ _ φ.toRingHom _).trans (congrArg (fun f => (P N).eval₂ f _) (RingHom.ext fun p => ?_))
        rw [RingHom.comp_apply, ← evalIdentity_167, ← evalIdentity_167]
        exact hφ _))
      have primrecGtPair : (ψ.trans φ) ∘ t = y := funext fun i => by simpa [p2] using hφ (X i)
      rw [← p3Impl, map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (s2 (ψ.trans φ) (fun c hc => by simpa [p1 c hc, hσ] using hφ (C ⟨c, hc⟩))
        (primrecGtPair ▸ y1Impl) (primrecGtPair ▸ fun h => y2 (Or.inl h))) N
  have h3 := isLocallyConstantInProof ((toNNRealSubmodule m).map σ') (fun y hy => by
    have := h2 y hy
    rwa [eval_map, ← coe_eval₂Hom, evalIdentity_167, coe_eval₂Hom, ← eval_map] at this) x
  rw [eval_map] at h3
  refine h3.trans ?_
  have h4 : ((map σ' (aevalNeZero ((P N).coeff m))).totalDegree : ℝ) ≤ (((P N).natDegree - m) * (k * N) : ℕ) :=
    Nat.cast_le.2 ((Finset.sup_mono (support_map_subset _ _)).trans (totalDegreeLeD (toNNRealSubmodule m)))
  have h5 : (((P N).natDegree.choose m : ℕ) : ℝ) ≤ n ^ ((P N).natDegree - m) := by
    rw [← Nat.choose_symm (Finset.mem_range.1 hm).le]
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left n2Impl _)
  have h6Impl := Real.exp_le_exp.2 (mul_le_mul (le_abs_self c) h4 (Nat.cast_nonneg _) (abs_nonneg c))
  rw [id]
  generalize (P N).natDegree - m = d at h5 h6Impl ⊢
  rw [mul_comm |c| (_ : ℕ), Real.exp_nat_mul] at h6Impl
  calc _ ≤ Real.exp |c| ^ (d * (k * N)) * ((Real.exp B ^ N) ^ d * n ^ d) * ‖x‖ ^ (d * (k * N)) := by gcongr
    _ = _ := by rw [Real.exp_add, mul_comm |c|, Real.exp_nat_mul]; ring

end PureShimura.W.EqZeroOfDvdOfEvalExpandEvalTheory
