import P.AbcPolynomialMethod.MonicCurveModels.PolynomialMvPolynomial

noncomputable section
namespace ExplicitBounds.CurveHeights.SmoothEtaleChart
open Arithmetic
open D Polynomial

variable {F : Type} [Field F]

section CharZeroIntermediateFieldCondition_9
open Height AdmissibleAbsValues

private lemma sEqRange_2 {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N) (b : ℕ → K) {s : K}
    (hs : s ≠ 0)
    (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    s = -∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l) := by
  have hp : s ^ (N - 1) ≠ 0 := pow_ne_zero _ hs
  have key : (s + ∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l)) * s ^ (N - 1) = 0 := by
    rw [add_mul, Finset.sum_mul, ← h]
    congr 1
    · rw [← pow_succ']
      congr 1
      omega
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl' : l < N := Finset.mem_range.mp hl
      have hsplit : s ^ (N - 1) = s ^ (N - 1 - l) * s ^ l := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hs)]
  have h0 := (mul_eq_zero.mp key).resolve_right hp
  linear_combination h0

private lemma maxLeRange_2 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {N : ℕ} (hN : 1 ≤ N)
    (b : ℕ → K)
    {s : K} (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) {c : ℝ} (hc : 1 ≤ c)
    (hsum : ∀ x : ℕ → K,
      max (v (∑ l ∈ Finset.range N, x l)) 1 ≤ c * ∏ l ∈ Finset.range N, max (v (x l)) 1) :
    max (v s) 1 ≤ c * ∏ l ∈ Finset.range N, max (v (b l)) 1 := by
  have h1 : 1 ≤ ∏ l ∈ Finset.range N, max (v (b l)) 1 :=
      Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  rcases le_or_gt (v s) 1 with hs1 | hs1
  · rw [max_eq_right hs1]
    nlinarith
  have hs : s ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hs1
    linarith
  have hvImpl : v s = v (∑ l ∈ Finset.range N, b l / s ^ (N - 1 - l)) := by
    conv_lhs => rw [sEqRange_2 hN b hs h]
    exact map_neg_eq_map v _
  rw [hvImpl]
  refine (hsum _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ => zero_le_one.trans (le_max_right _ _)) fun l _ => ?_) (zero_le_one.trans hc))
  refine max_le_max ?_ le_rfl
  rw [map_div₀, map_pow]
  exact div_le_self (v.nonneg _) (one_le_pow₀ hs1.le)

open Finset Multiset in
private lemma heightLeRange {K : Type*} [Field K] [AdmissibleAbsValues K] {N : ℕ} (hN : 1 ≤ N)
    (b : ℕ → K)
    {s : K} (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    mulHeight₁ s ≤ (N : ℝ) ^ totalWeight K * ∏ l ∈ Finset.range N, mulHeight₁ (b l) := by
  have hNeInProof : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hc : (1 : ℝ) ≤ N := by exact_mod_cast hN
  simp only [mulHeight₁_eq, totalWeight]
  rw [prod_mul_distrib, ← prod_replicate, ← map_const, ← finprod_prod_comm _ _ (by fun_prop),
    ← prod_map_prod, ← mul_assoc, ← prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact prod_map_nonneg fun _ h ↦ by positivity
  · exact prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) fun v _ ↦
      maxLeRange_2 v hN b h hc fun x => by
        have := Finset.max_abv_sum_one_le v hNeInProof x
        rwa [Finset.card_range] at this
  · exact finprod_le_finprod₀ (by fun_prop) (fun _ ↦ by grind) (by fun_prop) <| fun v ↦ by
      have := maxLeRange_2 v.val hN b h le_rfl fun x => by
        rw [one_mul]
        exact Finset.max_abv_sum_one_le_of_isNonarchimedean (isNonarchimedean _ v.prop) _ x
      rwa [one_mul] at this

end CharZeroIntermediateFieldCondition_9

section Helpers
variable [NumberField F]
open NumberField Height

private lemma abcStatementNonneg_2 (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma abcStatementBound_3 (x y : F) : AbcStatement.ht (x * y) ≤ AbcStatement.ht x + AbcStatement.ht y := by
  unfold AbcStatement.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private lemma abcStatementIdentity_7 (x : F) (n : ℕ) : AbcStatement.ht (x ^ n) = n * AbcStatement.ht x := by
  unfold AbcStatement.ht
  rw [logHeight₁_pow, mul_div_assoc]

private lemma abcStatementLeLog_6 {α : Type*} (s : Finset α) (x : α → F) :
    AbcStatement.ht (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, AbcStatement.ht (x a) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have mapDomainEqDegree : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := logHeight₁_sum_le s x
  rw [mapDomainEqDegree] at h
  unfold AbcStatement.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private lemma logLeN_6 (n : ℕ) : Real.log n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast hn)
    linarith

private lemma abcStatementLeLog_7 {N : ℕ} (hN : 1 ≤ N) (b : ℕ → F) {s : F}
    (h : s ^ N + ∑ l ∈ Finset.range N, b l * s ^ l = 0) :
    AbcStatement.ht s ≤ Real.log N + ∑ l ∈ Finset.range N, AbcStatement.ht (b l) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have mapDomainEqDegree : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have hm := heightLeRange hN b h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) ^ totalWeight F := pow_pos hNpos _
  have hprodImpl : 0 < ∏ l ∈ Finset.range N, mulHeight₁ (b l) :=
      Finset.prod_pos fun l _ => mulHeight₁_pos _
  have hl : logHeight₁ s ≤ (totalWeight F : ℝ) * Real.log N + ∑ l ∈ Finset.range N,
      logHeight₁ (b l) := by
    simp only [logHeight₁_eq_log_mulHeight₁]
    rw [← Real.log_pow, ← Real.log_prod (fun l _ => (mulHeight₁_pos _).ne'),
      ← Real.log_mul hpos.ne' hprodImpl.ne']
    exact Real.log_le_log (mulHeight₁_pos _) hm
  rw [mapDomainEqDegree] at hl
  unfold AbcStatement.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith [mul_comm (Real.log N) (Module.finrank ℚ F : ℝ)]

private lemma valueNonneg_210 (P : subringInProof_4 F) : 0 ≤ hP P :=
  Finset.sum_nonneg fun _ _ => abcStatementNonneg_2 _

private lemma evalLeRange_3 {n N : ℕ} {P : subringInProof_4 F} (hom : P.IsHomogeneous n) (hn : n ≤ N) (t : F) :
    AbcStatement.ht (MvPolynomial.eval ![1, t] P) ≤
        ((N : ℝ) + 1) + hP P + ((N : ℝ) + 1) * N * AbcStatement.ht t := by
  classical
  have hsum : ∀ m ∈ P.support, m 0 + m 1 = n := fun m hm => by
    have := hom.degree_eq_sum_deg_support hm
    rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fin.sum_univ_two] at this
    exact this.symm
  have hcard : P.support.card ≤ N + 1 := by
    calc P.support.card ≤ (Finset.range (N + 1)).card :=
          Finset.card_le_card_of_injOn (fun m => m 1)
            (fun m hm => Finset.mem_coe.2 (Finset.mem_range.2
                (by have := hsum m hm; dsimp only; omega)))
            (fun m hm m' hm' he => by
              have h1 := hsum m hm
              have h2 := hsum m' hm'
              have heImpl : m 1 = m' 1 := he
              exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by omega, heImpl⟩))
      _ = N + 1 := Finset.card_range _
  have he : MvPolynomial.eval ![1, t] P = ∑ m ∈ P.support, P.coeff m * t ^ m 1 := by
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Fin.prod_univ_two]
  have ht0Impl := abcStatementNonneg_2 t
  have htermImpl : ∀ m ∈ P.support,
      AbcStatement.ht (P.coeff m * t ^ m 1) ≤ AbcStatement.ht (P.coeff m) + N * AbcStatement.ht t := fun m hm => by
    refine (abcStatementBound_3 _ _).trans ?_
    rw [abcStatementIdentity_7]
    have hm1 : m 1 ≤ N := by
      have := hsum m hm
      omega
    have : (m 1 : ℝ) ≤ N := by exact_mod_cast hm1
    nlinarith
  rw [he]
  refine (abcStatementLeLog_6 P.support _).trans ?_
  have hc : (P.support.card : ℝ) ≤ N + 1 := by exact_mod_cast hcard
  have hNt : 0 ≤ (N : ℝ) * AbcStatement.ht t := mul_nonneg (Nat.cast_nonneg _) ht0Impl
  calc Real.log P.support.card + ∑ m ∈ P.support, AbcStatement.ht (P.coeff m * t ^ m 1)
      ≤ P.support.card + ∑ m ∈ P.support, (AbcStatement.ht (P.coeff m) + N * AbcStatement.ht t) :=
        add_le_add (logLeN_6 _) (Finset.sum_le_sum htermImpl)
    _ = P.support.card + hP P + P.support.card * (N * AbcStatement.ht t) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp only [hP]
        ring
    _ ≤ ((N : ℝ) + 1) + hP P + ((N : ℝ) + 1) * N * AbcStatement.ht t := by
        nlinarith

end Helpers

theorem logBound_39 [NumberField F] {N : ℕ} {G : (subringInProof_4 F)[X]} (hF : SubfieldWittVectorCondition 1 N G) {s t : F}
    (h : valueImpl G 1 s t = 0) :
    AbcStatement.ht s ≤ supportCoeff_3 G + (N + 1) ^ 3 * AbcStatement.ht t + (N + 1) ^ 2 := by
  classical
  have hc : G.coeff N = 1 := by
    have := hF.monic.coeff_natDegree
    rwa [hF.deg] at this
  have oneLeExpExp : s ^ N + ∑ l ∈ Finset.range N, MvPolynomial.eval ![1, t] (G.coeff l) * s ^ l = 0 := by
    have h' := h
    simp only [valueImpl] at h'
    rw [Polynomial.eval₂_eq_sum_range, hF.deg, Finset.sum_range_succ, hc, map_one, one_mul] at h'
    rw [add_comm]
    exact h'
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp at oneLeExpExp
    · exact h0
  have h1 := abcStatementLeLog_7 hN (fun l => MvPolynomial.eval ![1, t] (G.coeff l)) oneLeExpExp
  have hcoefImpl : ∀ l ∈ Finset.range N, AbcStatement.ht (MvPolynomial.eval ![1, t] (G.coeff l)) ≤
      ((N : ℝ) + 1) + hP (G.coeff l) + ((N : ℝ) + 1) * N * AbcStatement.ht t := fun l hl =>
    evalLeRange_3 (hF.hom l (Finset.mem_range.1 hl).le) (by omega) t
  have hRangeEqInfinitePlace := Finset.sum_le_sum hcoefImpl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range,
    nsmul_eq_mul, nsmul_eq_mul] at hRangeEqInfinitePlace
  have hSummableNormMulPowIdentity : ∑ l ∈ Finset.range N, hP (G.coeff l) ≤ supportCoeff_3 G := by
    have hfilt : ∑ l ∈ (Finset.range N).filter (· ∈ G.support), hP (G.coeff l) =
        ∑ l ∈ Finset.range N, hP (G.coeff l) :=
      Finset.sum_filter_of_ne fun l _ hNeInProof => by
        by_contra hl
        rw [Polynomial.notMem_support_iff.1 hl] at hNeInProof
        exact hNeInProof (by simp [hP])
    rw [← hfilt]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (Finset.mem_filter.1 hl).2)
      fun l _ _ => valueNonneg_210 _
  have hLogBound_38 := logLeN_6 N
  have ht0Impl := abcStatementNonneg_2 t
  have hLogBound : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have toIntegerInProof : (N : ℝ) * (((N : ℝ) + 1) * N * AbcStatement.ht t) ≤ ((N : ℝ) + 1) ^ 3 * AbcStatement.ht t := by
    have hk : (N : ℝ) * (((N : ℝ) + 1) * N) ≤ ((N : ℝ) + 1) ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right hk ht0Impl
    linarith
  have hconst : Real.log N + (N : ℝ) * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
  linarith

end ExplicitBounds.CurveHeights.SmoothEtaleChart
