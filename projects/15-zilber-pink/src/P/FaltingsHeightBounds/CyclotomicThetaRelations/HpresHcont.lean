module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition6

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {d : ℕ}

private lemma polynomialIdentity_52 (r : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : mvPolynomialInProof_21 r s y = Polynomial.eval₂ (MvPolynomial.eval s) y r := by
  unfold mvPolynomialInProof_21
  rw [Polynomial.eval_map]

private lemma continuousInProof_4 (r : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 r p.1 p.2 := by
  have h : ∀ p : (Fin d → ℂ) × ℂ, mvPolynomialInProof_21 r p.1 p.2 =
      ∑ i ∈ Finset.range (r.natDegree + 1), eval p.1 (r.coeff i) * p.2 ^ i := by
    intro p
    rw [polynomialIdentity_52, Polynomial.eval₂_eq_sum_range]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma evalIdentity_71 {ι : Type} (t : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval t R) = eval (fun j => eval x (t j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, aeval_X, eval_X]

private lemma evalIdentity_229 {ι : Type} (t : Fin d → MvPolynomial ι ℂ) (l : MvPolynomial ι ℂ)
    (x : ι → ℂ) (A : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (Polynomial.eval₂ (aeval t).toRingHom l A) =
      mvPolynomialInProof_21 A (fun j => eval x (t j)) (eval x l) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq, polynomialIdentity_52]
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, polynomialIdentity_52, map_mul, map_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalIdentity_71]

private def polynomialMvPolynomial_35 {ι : Type} [Fintype ι] (D : MvPolynomial (Fin d) ℂ)
    (G : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : ℕ) (r : MvPolynomial ι ℂ) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  ∑ m ∈ r.support, Polynomial.C (MvPolynomial.C (r.coeff m) * D ^ (N - ∑ i, m i)) *
    ∏ i, G i ^ m i

private lemma evalIdentity_316 {ι : Type} [Fintype ι] (D : MvPolynomial (Fin d) ℂ)
    (G : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : ℕ) (r : MvPolynomial ι ℂ)
    (hr : r.totalDegree ≤ N) (s : Fin d → ℂ) (y : ℂ) (hD : eval s D ≠ 0) :
    mvPolynomialInProof_21 (polynomialMvPolynomial_35 D G N r) s y =
      eval s D ^ N * eval (fun i => mvPolynomialInProof_21 (G i) s y / eval s D) r := by
  rw [polynomialIdentity_52, MvPolynomial.eval_eq' _ r, Finset.mul_sum]
  simp only [polynomialMvPolynomial_35, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow, ← polynomialIdentity_52]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdegImpl : (∑ i, m i) ≤ N := by
    have := (le_totalDegree hm).trans hr
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hdegImpl
  rw [hj, Nat.add_sub_cancel_left]
  simp only [map_mul, MvPolynomial.eval_C, map_pow, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, pow_add]
  field_simp

theorem hpresHcont : ArithmeticAbelianHeightsCondition_289 := by
  intro hcov ι _ P h d 𝒢 hP hpres q w hq oneLeExpExp hcont
  obtain ⟨monicInProof_34, hFi, hD0, hind, -, hFMemDep, hnum, hsurj, hsep⟩ := hpres
  set appendInProof : (Fin d → ℂ) × ℂ → ι → ℂ :=
    fun p i => mvPolynomialInProof_21 (𝒢.polynomialMvPolynomial_4 i) p.1 p.2 / eval p.1 𝒢.metricStrictBound with mvPolynomialEval_53
  have hlift : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 𝒢.metricStrictBound ≠ 0 → mvPolynomialInProof_21 𝒢.eqn p.1 p.2 = 0 →
      appendInProof p ∈ zeroLocus ℂ P ∧ 𝒢.imLmEqReLm (appendInProof p) = p.1 := by
    intro p hD hF
    obtain ⟨x, hx, hxs, hxy⟩ := hsurj p.1 p.2 hD hF
    have hxe : appendInProof p = x := by
      funext i
      have := (hnum x hx (by rw [hxs]; exact hD)).2 i
      rw [hxs, hxy] at this
      simp only [mvPolynomialEval_53]
      rw [← this]
      field_simp
    exact hxe ▸ ⟨hx, hxs⟩
  have hback : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 →
      appendInProof (𝒢.imLmEqReLm x, eval x 𝒢.sep) = x := by
    intro x hx hD
    funext i
    simp only [mvPolynomialEval_53]
    rw [← (hnum x hx hD).2 i]
    field_simp
  have hmaps : Set.MapsTo appendInProof {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.metricStrictBound ≠ 0 ∧
      mvPolynomialInProof_21 𝒢.eqn p.1 p.2 = 0} {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0} :=
    fun p hp => by
      obtain ⟨h1, h2⟩ := hlift p hp.1 hp.2
      exact ⟨h1, by rw [h2]; exact hp.1⟩
  have hEvalDistinct_17 : ContinuousOn appendInProof {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.metricStrictBound ≠ 0 ∧
      mvPolynomialInProof_21 𝒢.eqn p.1 p.2 = 0} := by
    refine continuousOn_pi.2 fun i => ?_
    exact (continuousInProof_4 _).continuousOn.div
      ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1
  set n := q.natDegree
  set N := (Finset.range n).sup fun k => (q.coeff k).totalDegree
  set a : ℕ → Polynomial (MvPolynomial (Fin d) ℂ) := fun k =>
    Polynomial.C 𝒢.metricStrictBound ^ (N * (n - 1 - k)) * polynomialMvPolynomial_35 𝒢.metricStrictBound 𝒢.polynomialMvPolynomial_4 N (q.coeff k) with ha
  set Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ)) :=
    Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (a k) * Polynomial.X ^ k with hQ
  have isMaximalInProof_12 : Q.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k hk => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hk))
  set v : (Fin d → ℂ) × ℂ → ℂ := fun p => eval p.1 𝒢.metricStrictBound ^ N * w (appendInProof p) with hvImpl
  have hvcont : ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.metricStrictBound ≠ 0 ∧
      mvPolynomialInProof_21 𝒢.eqn p.1 p.2 = 0} :=
    (((MvPolynomial.continuous_eval _).comp continuous_fst).pow N).continuousOn.mul
      (hcont.comp hEvalDistinct_17 hmaps)
  have hIsRootEqBy : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 𝒢.metricStrictBound ≠ 0 → mvPolynomialInProof_21 𝒢.eqn p.1 p.2 = 0 →
      (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0 := by
    intro p hD hF
    have hr := oneLeExpExp (appendInProof p) (hmaps ⟨hD, hF⟩).1 (hmaps ⟨hD, hF⟩).2
    rw [hq.as_sum] at hr
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C] at hr
    simp only [hQ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have htermImpl : ∀ k ∈ Finset.range n,
        Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2 (a k) * v p ^ k =
          eval p.1 𝒢.metricStrictBound ^ (N * n) * (eval (appendInProof p) (q.coeff k) * w (appendInProof p) ^ k) := by
      intro k hk
      have hknImpl := Finset.mem_range.1 hk
      have hMapRingHomEqNatDegree : (q.coeff k).totalDegree ≤ N :=
        Finset.le_sup (f := fun k => (q.coeff k).totalDegree) hk
      simp only [ha, hvImpl, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        ← polynomialIdentity_52]
      rw [evalIdentity_316 _ _ _ _ hMapRingHomEqNatDegree _ _ hD]
      have hexpImpl : N * n = N * (n - 1 - k) + N + N * k := by
        have : n = (n - 1 - k) + 1 + k := by omega
        conv_lhs => rw [this]
        ring
      rw [hexpImpl, pow_add, pow_add, mul_pow, ← pow_mul]
      simp only [mvPolynomialEval_53]
      ring
    rw [Finset.sum_congr rfl htermImpl, ← Finset.mul_sum]
    have hlead : v p ^ n = eval p.1 𝒢.metricStrictBound ^ (N * n) * w (appendInProof p) ^ n := by
      simp only [hvImpl, mul_pow, ← pow_mul]
    rw [hlead, ← mul_add]
    exact mul_eq_zero_of_right _ hr
  obtain ⟨B, A, hB, hBA⟩ := hcov d 𝒢.eqn 𝒢.metricStrictBound monicInProof_34 hFi hD0 hsep Q v isMaximalInProof_12 hIsRootEqBy hvcont
  refine ⟨Polynomial.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep A, aeval 𝒢.coord (B * 𝒢.metricStrictBound ^ N),
    hind _ (mul_ne_zero hB (pow_ne_zero _ hD0)), fun x hx hD => ?_⟩
  have hF : mvPolynomialInProof_21 𝒢.eqn (𝒢.imLmEqReLm x) (eval x 𝒢.sep) = 0 := hFMemDep x hx
  have := hBA (𝒢.imLmEqReLm x, eval x 𝒢.sep) hD hF
  simp only [hvImpl, hback x hx hD] at this
  rw [evalIdentity_71, evalIdentity_229, map_mul, map_pow]
  change eval (𝒢.imLmEqReLm x) B * eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ^ N * w x = _
  rw [mul_assoc, this]
  rfl

end Arithmetic.AbelianHeights
