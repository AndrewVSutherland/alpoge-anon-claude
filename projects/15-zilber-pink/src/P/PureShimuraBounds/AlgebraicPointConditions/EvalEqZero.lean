import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.PureShimuraBounds.PolydiscPointCounting.RelativeForm
import P.PureShimuraBounds.AlgebraicPointConditions.SubringMvPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AlgebraicNumbersMatrixIntermediate
open MvPolynomial Finsupp
variable {σ τ K : Type} [CommRing K] {b c R : ℕ} {ζ : ℂ}

theorem impOfNatLe {z : K} (h : IsAlgebraicSubringCondition b z) (l : b ≤ c) : IsAlgebraicSubringCondition c z :=
  let ⟨P, p, q, r, s⟩ := h; ⟨P, p, q.trans l, fun i => (r i).trans (Nat.cast_le.2 l), s⟩
theorem polynomialXSubCNeZero_2 {n : ℤ} {z : K} (l : 1 ≤ b) (h : |n| ≤ 1) (e : z = n) : IsAlgebraicSubringCondition b z := by
  refine ⟨Polynomial.X - Polynomial.C n, Polynomial.X_sub_C_ne_zero n, by rwa [Polynomial.natDegree_X_sub_C],
    fun i => le_trans ?_ (Nat.one_le_cast.2 l), by rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, e, eq_intCast, sub_self]⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs with p q q
  · omega
  · norm_num
  · rwa [zero_sub, abs_neg]
  · norm_num
theorem matrixInProof_151 {P : MvPolynomial σ K} (h : matrixInProof_9 b P) (l : b ≤ c) : matrixInProof_9 c P := ⟨h.1.trans l, fun m => impOfNatLe (h.2 m) l⟩
theorem matrixRename {P : MvPolynomial σ K} {f : σ → τ} (l : 1 ≤ b) (i : Function.Injective f) (h : matrixInProof_9 b P) : matrixInProof_9 b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases k : ∃ u, mapDomain f u = m
    · obtain ⟨u, rfl⟩ := k
      rw [coeff_rename_mapDomain f i]
      exact h.2 u
    · exact polynomialXSubCNeZero_2 (n := 0) l zero_le_one ((coeff_rename_eq_zero f P m fun u e => (k ⟨u, e⟩).elim).trans Int.cast_zero.symm)⟩
theorem matrixMvPolynomial_2 (l : 1 ≤ b) (i : σ) : matrixInProof_9 b (X i : MvPolynomial σ K) := ⟨(isHomogeneous_X K i).totalDegree_le.trans l, fun m => by
  classical
  rw [X, coeff_monomial]
  split_ifs
  exacts [polynomialXSubCNeZero_2 (n := 1) l le_rfl Int.cast_one.symm, polynomialXSubCNeZero_2 (n := 0) l zero_le_one Int.cast_zero.symm]⟩
theorem matrixMvPolynomial_20 (l : 2 ≤ b) (i j i' j' : σ) : matrixInProof_9 b (X i * X j - X i' * X j' : MvPolynomial σ K) :=
  ⟨(((isHomogeneous_X K i).mul (isHomogeneous_X K j)).sub ((isHomogeneous_X K i').mul (isHomogeneous_X K j'))).totalDegree_le.trans l,
    fun m => by
    classical
    have l := one_le_two.trans l
    simp only [X, monomial_mul, coeff_sub, coeff_monomial, mul_one]
    split_ifs
    exacts [polynomialXSubCNeZero_2 (n := 0) l zero_le_one (by simp), polynomialXSubCNeZero_2 (n := 1) l le_rfl (by simp), polynomialXSubCNeZero_2 (n := -1) l le_rfl (by simp),
      polynomialXSubCNeZero_2 (n := 0) l zero_le_one (by simp)]⟩
theorem sumMemProd {s : Finset τ} {f : τ → σ →₀ ℕ} {a : τ → ℤ} (i : Function.Injective f) (h : ∀ t ∈ s, ((f t).sum fun _ e => e) ≤ R)
    (h' : ∀ t, |a t| ≤ R) : TotalDegreeCondition R (∑ t ∈ s, monomial (f t) (a t)) := by
  classical
  refine ⟨totalDegree_finsetSum_le fun t u => (totalDegree_monomial_le _ _).trans (h t u), fun m => ?_⟩
  simp only [coeff_sum, coeff_monomial]
  by_cases k : ∃ t, f t = m
  · obtain ⟨t, rfl⟩ := k
    simp only [i.eq_iff, Finset.sum_ite_eq']
    split_ifs
    exacts [h' t, Nat.cast_nonneg R]
  · rw [Finset.sum_eq_zero fun t _ => if_neg fun e => k ⟨t, e⟩]
    exact Nat.cast_nonneg R
theorem algebraMapEqZero_3 (a : IsAlgebraicSubringCondition R ζ) : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ TotalDegreeCondition R P ∧ aeval (fun _ => ζ) P = 0 := by
  obtain ⟨p, p0, d, s, e⟩ := a
  refine ⟨p.toMvPolynomial (), fun z => p0 (Polynomial.toMvPolynomial_injective () (z.trans (map_zero _).symm)), ?_,
    (aeval_toMvPolynomial _ _ _).trans e⟩
  rw [show p.toMvPolynomial () = ∑ i ∈ Finset.range (p.natDegree + 1), monomial (single () i) (p.coeff i) from
    (Polynomial.aeval_eq_sum_range _).trans (Finset.sum_congr rfl fun i _ => by
      rw [X_pow_eq_monomial, smul_monomial, smul_eq_mul, mul_one])]
  exact sumMemProd (single_injective ()) (fun i u => (sum_single_index rfl).le.trans ((Finset.mem_range_succ_iff.1 u).trans d)) s
theorem valuationEqAeval (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) {x : ℚ} (h : IsAlgebraicSubringCondition c x) : ∃ w : ℤ, |w| ≤ (c.factorial * c : ℕ) ∧ (w : ℂ) = c.factorial * x := by
  obtain ⟨P, p, q, r, s⟩ := h
  obtain ⟨u, v⟩ := (denIsIntegral c x ⟨P, p, q, r, (Polynomial.aeval_algebraMap_apply ℂ x P).trans (by rw [s, map_zero])⟩).2.2.2.2.2.2 x rfl
  obtain ⟨d, e⟩ := Nat.dvd_factorial x.pos u
  refine ⟨d * x.num, ?_, ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (e ▸ Nat.le_mul_of_pos_left d x.pos)) v (abs_nonneg _) (Nat.cast_nonneg _)
  · have : (x.num : ℂ) = x.den * x := by exact_mod_cast (Rat.den_mul_eq_num x).symm
    rw [e, Int.cast_mul, this]
    push_cast
    ring
theorem finrankIdentity_2 (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) (q : ∀ z : ℂ, IsAlgebraicSubringCondition b z → ∃ q : Polynomial ℚ, q.natDegree ≤ c ∧ (∀ i, IsAlgebraicSubringCondition c (q.coeff i)) ∧ Polynomial.aeval ζ q = z)
    (l : c + b ≤ R) (l' : c.factorial * c ≤ R) {G : MvPolynomial σ ℂ} (h : matrixInProof_9 b G) :
    ∃ H : MvPolynomial (Option σ) ℤ, TotalDegreeCondition R H ∧ ∀ x, aeval (fun o => o.elim ζ x) H = 0 ↔ eval x G = 0 := by
  choose Q q1Impl q2Impl q3Impl using fun m => q _ (h.2 m)
  choose w w1Impl w2Impl using fun t : (σ →₀ ℕ) × ℕ => valuationEqAeval denIsIntegral (q2Impl t.1 t.2)
  refine ⟨∑ t ∈ G.support ×ˢ Finset.range (c + 1), monomial (single none t.2 + mapDomain some t.1) (w t),
    sumMemProd (fun t t' e => ?_) (fun t u => ?_) fun t => (w1Impl t).trans (Nat.cast_le.2 l'), fun x => ?_⟩
  · have n : ∀ m : σ →₀ ℕ, mapDomain some m none = 0 := fun m => mapDomain_notin_range _ _ (by simp)
    have e2 : t.2 = t'.2 := by simpa [n] using DFunLike.congr_fun e none
    simp only [e2, add_right_inj] at e
    exact Prod.ext (mapDomain_injective (Option.some_injective σ) e) e2
  · rw [sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sum_single_index rfl, sum_mapDomain_index_inj (Option.some_injective σ)]
    exact (add_le_add (Finset.mem_range_succ_iff.1 (Finset.mem_product.1 u).2)
      ((le_totalDegree (Finset.mem_product.1 u).1).trans h.1)).trans l
  refine Iff.trans (Eq.congr_left ?_) (mul_eq_zero_iff_left (Nat.cast_ne_zero.2 c.factorial_ne_zero))
  rw [map_sum, Finset.sum_product, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← q3Impl m, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (q1Impl m)), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_monomial, prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), prod_single_index (by exact pow_zero _),
    prod_mapDomain_index_inj (Option.some_injective σ), eq_intCast, w2Impl, Rat.smul_def, mul_assoc, mul_assoc]
  rfl
theorem evalEqZero_33 {P : MvPolynomial σ ℂ} {x : σ → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0) (s : ℂ) : eval (s • x) P = 0 :=
  (congrArg _ (sum_homogeneousComponent P).symm).trans ((map_sum _ _ _).trans (Finset.sum_eq_zero fun n l =>
    (OptimalSubvarieties.mvPolynomialIdentity_2 (homogeneousComponent_isHomogeneous n P) s x).trans
      (mul_eq_zero_of_right _ ((aevalNeIdeal P x).1 h n (Finset.mem_range_succ_iff.1 l)))))
end PureShimuraBounds.AlgebraicNumbersMatrixIntermediate
