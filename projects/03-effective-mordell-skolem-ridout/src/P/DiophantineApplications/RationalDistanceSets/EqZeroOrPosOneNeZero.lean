module
public import P.DiophantineApplications.RationalDistanceSets.LiftCondition3
public import P.DiophantineApplications.RationalDistanceSets.MulHeightEqExp

public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open NumberField Module Real AbcStatement Height MvPolynomial Finset

attribute [local instance] Matrix.seminormedAddCommGroup

variable {K : Type} [Field K] [NumberField K]

private theorem wEqZero_11 (h2 : finrank ℚ K = 2) {e w : K}
    (logHeightLeNum : (∃ q : ℚ, e = algebraMap ℚ K q) → ∃ r : ℚ, w = algebraMap ℚ K r)
    (h0 : Algebra.trace ℚ K w = 0) (h1 : Algebra.trace ℚ K (e * w) = 0) : w = 0 := by
  by_cases he : ∃ q : ℚ, e = algebraMap ℚ K q
  · obtain ⟨r, rfl⟩ := logHeightLeNum he
    rw [Algebra.trace_algebraMap, h2] at h0
    simp_all
  simp only [not_exists] at he
  by_contra hw
  have hli : LinearIndependent ℚ ![1, e] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    by_cases ht : t = 0
    · subst ht
      simpa using hst
    refine absurd ?_ (he (-s / t))
    have ht' : algebraMap ℚ K t ≠ 0 := by simpa using ht
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
    rw [map_div₀, map_neg, eq_div_iff ht']
    linear_combination hst
  have hmem : w⁻¹ ∈ Submodule.span ℚ (Set.range ![1, e]) := by
    rw [hli.span_eq_top_of_card_eq_finrank' (by simp [h2])]
    exact Submodule.mem_top
  rw [Matrix.range_cons_cons_empty] at hmem
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hmem
  have h1Impl : (1 : K) = s • w + t • (e * w) := by
    rw [← mul_inv_cancel₀ hw, ← hst, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      Algebra.smul_def]
    ring
  have := congrArg (Algebra.trace ℚ K) h1Impl
  rw [map_add, map_smul, map_smul, h0, h1, smul_zero, smul_zero, add_zero,
    ← map_one (algebraMap ℚ K), Algebra.trace_algebraMap, h2] at this
  norm_num at this

private theorem traceIdentity_82 {y : K} (hy : IsIntegral ℤ y) :
    ∃ t : ℤ, (t : ℚ) = Algebra.trace ℚ K y := by
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) hy)
  exact ⟨t, by simpa using ht⟩

private theorem traceEqSumEmbeddingsNormIntCast (h2 : finrank ℚ K = 2) {y : K} {t : ℤ} {B : ℝ}
    (ht : (t : ℚ) = Algebra.trace ℚ K y) (hB : ∀ φ : K →ₐ[ℚ] ℂ, ‖φ y‖ ≤ B) :
    |(t : ℝ)| ≤ 2 * B := by
  have hsum : (t : ℂ) = ∑ φ : K →ₐ[ℚ] ℂ, φ y := by
    rw [← trace_eq_sum_embeddings (E := ℂ), ← ht]
    simp
  rw [← Complex.norm_intCast, hsum]
  calc ‖∑ φ : K →ₐ[ℚ] ℂ, φ y‖ ≤ ∑ φ : K →ₐ[ℚ] ℂ, ‖φ y‖ := norm_sum_le _ _
    _ ≤ ∑ _φ : K →ₐ[ℚ] ℂ, B := sum_le_sum fun φ _ => hB φ
    _ = 2 * B := by rw [sum_const, card_univ, AlgHom.card, h2, nsmul_eq_mul]; norm_num

private theorem normLePow_65 (σ : K ≃ₐ[ℚ] K) (φ : K →ₐ[ℚ] ℂ) {x : K} {D : ℕ}
    {X : ℝ} {a j k : ℕ} (hX : 1 ≤ X) (hD : (D : ℝ) ≤ X) (hx : house x ≤ X)
    (hjk : j + k ≤ 2 * a + 1) :
    ‖φ ((D : K) ^ (2 * a + 1) * x ^ j * σ x ^ k)‖ ≤ X ^ (4 * a + 2) := by
  have h1 : ‖φ x‖ ≤ X := (norm_embedding_le_house x (φ : K →+* ℂ)).trans hx
  have h2 : ‖φ (σ x)‖ ≤ X :=
    (norm_embedding_le_house x ((φ : K →+* ℂ).comp (σ : K →+* K))).trans hx
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow,
    norm_pow, norm_pow, Complex.norm_natCast]
  calc (D : ℝ) ^ (2 * a + 1) * ‖φ x‖ ^ j * ‖φ (σ x)‖ ^ k ≤ X ^ (2 * a + 1) * X ^ j * X ^ k := by
        gcongr
    _ = X ^ (2 * a + 1 + (j + k)) := by ring
    _ ≤ X ^ (4 * a + 2) := pow_le_pow_right₀ hX (by omega)

theorem eqZeroOrPosOneNeZero : CorollariesCondition_486 := by
  intro hsdImpl hph a M hM K _ _ σ e J h2 hJImpl he
  rcases Nat.eq_zero_or_pos M with rfl | hM0Impl
  · refine ⟨1, one_ne_zero, fun i => by simp, fun i => i.elim0, fun z => ?_⟩
    rw [map_one, singleIdentity_7]
    exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (valueNonneg_2 z) hJImpl)) (by positivity)
  have ha : 1 ≤ a := by nlinarith
  obtain ⟨X, hAlgebraMapEqEval⟩ : ∃ X : ℝ, X = exp (2 * J) := ⟨_, rfl⟩
  have hX : 1 ≤ X := hAlgebraMapEqEval ▸ one_le_exp (by linarith)
  have hH : ∀ i, mulHeight₁ (e i) ≤ X := fun i => by
    rw [mulHeightEqExp, h2, hAlgebraMapEqEval]
    exact exp_le_exp.2 (by push_cast; linarith [he i])
  choose D hD0 hIntervalIntegrableIdentity hDle using fun i => (hsdImpl K (e i)).2
  have hex : ∀ (p : Fin M × Fin 2) (q : Fin (a + 1) × Fin (a + 1)), ∃ t : ℤ,
      (t : ℚ) = Algebra.trace ℚ K ((D p.1 : K) ^ (2 * a + 1) * e p.1 ^ ((q.1 : ℕ) + p.2) *
        σ (e p.1) ^ (q.2 : ℕ)) ∧ |(t : ℝ)| ≤ 2 * X ^ (4 * a + 2) := by
    rintro ⟨i, ε⟩ ⟨j, k⟩
    have hjk : (j : ℕ) + ε + k ≤ 2 * a + 1 := by omega
    have hint :
        IsIntegral ℤ ((D i : K) ^ (2 * a + 1) * e i ^ ((j : ℕ) + ε) * σ (e i) ^ (k : ℕ)) := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hjk
      have hy : (D i : K) ^ (2 * a + 1) * e i ^ ((j : ℕ) + ε) * σ (e i) ^ (k : ℕ) =
          (D i : K) ^ r * ((D i : K) * e i) ^ ((j : ℕ) + ε) * σ ((D i : K) * e i) ^ (k : ℕ) := by
        rw [hr, map_mul, map_natCast]
        ring
      rw [hy]
      exact ((isIntegral_natCast (D i)).pow _ |>.mul ((hIntervalIntegrableIdentity i).pow _)).mul
        ((map_isIntegral_int σ (hIntervalIntegrableIdentity i)).pow _)
    obtain ⟨t, ht⟩ := traceIdentity_82 hint
    exact ⟨t, ht, traceEqSumEmbeddingsNormIntCast h2 ht fun φ => normLePow_65 σ φ hX
      ((hDle i).trans (hH i)) ((hsdImpl K (e i)).1.trans (hH i)) hjk⟩
  choose A univSupValuePos hAle using hex
  have hcard : Fintype.card (Fin M × Fin 2) < Fintype.card (Fin (a + 1) × Fin (a + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨x, hx0, hAx, hLamIdentity_2⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le (Matrix.of A) hcard (by simp; omega)
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = ((a : ℝ) + 1) ^ 2 * (2 * X ^ (4 * a + 2)) := ⟨_, rfl⟩
  have hB1 : 1 ≤ 2 * X ^ (4 * a + 2) := by nlinarith [one_le_pow₀ (n := 4 * a + 2) hX]
  have hL1Impl : 1 ≤ L := by
    rw [hLdef]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(a.cast_nonneg : (0 : ℝ) ≤ a)]))
      hB1
  have hxL : ∀ q, |(x q : ℝ)| ≤ L := by
    intro q
    have hnorm : ‖Matrix.of A‖ ≤ 2 * X ^ (4 * a + 2) :=
      (Matrix.norm_le_iff (by positivity)).2 fun p q => by
        simpa [Int.norm_eq_abs] using hAle p q
    have hbase : (1 : ℝ) ≤ Fintype.card (Fin (a + 1) × Fin (a + 1)) * max 1 ‖Matrix.of A‖ :=
      one_le_mul_of_one_le_of_one_le (by simp; nlinarith) (le_max_left _ _)
    have hexpImpl : (Fintype.card (Fin M × Fin 2) : ℝ) /
        (Fintype.card (Fin (a + 1) × Fin (a + 1)) - Fintype.card (Fin M × Fin 2)) ≤ 1 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have hM' : ((4 * M : ℕ) : ℝ) ≤ ((a + 1) ^ 2 : ℕ) := by exact_mod_cast hM
      push_cast at hM' ⊢
      have hpos : (0 : ℝ) < M := by exact_mod_cast hM0Impl
      rw [div_le_one (by nlinarith)]
      nlinarith
    calc |(x q : ℝ)| = ‖x q‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖x‖ := norm_le_pi_norm x q
      _ ≤ _ := hLamIdentity_2
      _ ≤ _ := rpow_le_rpow_of_exponent_le hbase hexpImpl
      _ = Fintype.card (Fin (a + 1) × Fin (a + 1)) * max 1 ‖Matrix.of A‖ := rpow_one _
      _ ≤ L := by
        rw [hLdef, Fintype.card_prod, Fintype.card_fin]
        push_cast
        rw [sq]
        gcongr
        exact max_le hB1 hnorm
  let mono : Fin (a + 1) × Fin (a + 1) → Fin 2 →₀ ℕ := fun q =>
    Finsupp.single 0 (q.1 : ℕ) + Finsupp.single 1 (q.2 : ℕ)
  have hmono : Function.Injective mono := by
    intro q q' h
    exact Prod.ext (Fin.ext (by simpa [mono] using DFunLike.congr_fun h 0))
      (Fin.ext (by simpa [mono] using DFunLike.congr_fun h 1))
  obtain ⟨P, hPdef⟩ : ∃ P : MvPolynomial (Fin 2) ℤ, P = ∑ q, monomial (mono q) (x q) :=
    ⟨_, rfl⟩
  have hcoeff : ∀ q, P.coeff (mono q) = x q := by
    intro q
    rw [hPdef, coeff_sum, Finset.sum_eq_single q
      (fun q' _ hq' => by simp [coeff_monomial, hmono.ne hq']) (by simp)]
    simp [coeff_monomial]
  have hCoeffIdentity_40 : ∀ μ, (∀ q, mono q ≠ μ) → P.coeff μ = 0 := by
    intro μ hμ
    simp [hPdef, coeff_monomial, hμ]
  have hsupp : ∀ μ ∈ P.support, ∃ q, mono q = μ := by
    intro μ hμ
    by_contra h
    exact mem_support_iff.1 hμ (hCoeffIdentity_40 μ (by simpa using h))
  have hP0 : P ≠ 0 := by
    obtain ⟨q, hq⟩ := Function.ne_iff.1 hx0
    intro hP
    apply hq
    rw [← hcoeff q, hP]
    simp
  have hdegImpl : ∀ i, P.degreeOf i ≤ a := by
    intro i
    rw [degreeOf_le_iff]
    intro μ hμ
    obtain ⟨q, rfl⟩ := hsupp μ hμ
    fin_cases i
    · simpa [mono] using Nat.le_of_lt_succ q.1.isLt
    · simpa [mono] using Nat.le_of_lt_succ q.2.isLt
  have hCoeffEqBy_12 : ∀ μ, |(P.coeff μ : ℝ)| ≤ L := by
    intro μ
    by_cases h : ∃ q, mono q = μ
    · obtain ⟨q, rfl⟩ := h
      rw [hcoeff]
      exact hxL q
    · rw [hCoeffIdentity_40 μ (by simpa using h)]
      simpa using zero_le_one.trans hL1Impl
  have heval : ∀ z w : K, aeval ![z, w] P = ∑ q, (x q : K) * z ^ (q.1 : ℕ) * w ^ (q.2 : ℕ) := by
    intro z w
    rw [hPdef, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [mono, aeval_monomial, Finsupp.prod_add_index', pow_add]
    ring
  have hvan : ∀ i, aeval ![e i, σ (e i)] P = 0 := by
    intro i
    have htrImpl : ∀ ε : Fin 2, Algebra.trace ℚ K
        ((D i : K) ^ (2 * a + 1) * e i ^ (ε : ℕ) * aeval ![e i, σ (e i)] P) = 0 := by
      intro ε
      have h := congrArg (Int.cast : ℤ → ℚ) (congrFun hAx (i, ε))
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Int.cast_sum,
        Int.cast_mul, Int.cast_zero, univSupValuePos] at h
      rw [← h, heval, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_comm _ ((x q : ℤ) : ℚ), ← smul_eq_mul ((x q : ℤ) : ℚ), ← map_smul, Algebra.smul_def,
        map_intCast]
      congr 1
      ring
    have hw : (D i : K) ^ (2 * a + 1) * aeval ![e i, σ (e i)] P = 0 := by
      refine wEqZero_11 h2 ?_ (by simpa using htrImpl 0)
        (by simpa [mul_assoc, mul_left_comm] using htrImpl 1)
      rintro ⟨q0, hq0Impl⟩
      refine ⟨(D i : ℚ) ^ (2 * a + 1) * ∑ q, (x q : ℚ) * q0 ^ (q.1 : ℕ) * q0 ^ (q.2 : ℕ), ?_⟩
      have hσ : σ (e i) = e i := by rw [hq0Impl, AlgEquiv.commutes]
      rw [heval, hσ, hq0Impl]
      simp
    exact (mul_eq_zero.1 hw).resolve_left (pow_ne_zero _ (by exact_mod_cast (hD0 i).ne'))
  refine ⟨P, hP0, hdegImpl, hvan, fun z => ?_⟩
  have h := hph K P a L z (σ z) hL1Impl hdegImpl hCoeffEqBy_12
  rw [corollariesEq] at h
  have differentiableOnEqExp : log (((a : ℝ) + 1) ^ 2 * L) = 4 * log ((a : ℝ) + 1) + log 2 + (8 * a + 4) * J := by
    have hUnderIdentity : X ^ (4 * a + 2) = exp (((4 * a + 2 : ℕ) : ℝ) * (2 * J)) := by
      rw [exp_nat_mul, hAlgebraMapEqEval]
    rw [hLdef, hUnderIdentity, log_mul, log_mul, log_mul, log_pow, log_exp]
    · push_cast
      ring
    all_goals positivity
  have h1 := log_le_sub_one_of_pos (show (0 : ℝ) < a + 1 by positivity)
  have h2' := log_two_lt_d9
  have h3 := valueNonneg_2 z
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  nlinarith [mul_nonneg (sub_nonneg.2 ha') hJImpl, mul_nonneg (by positivity : (0 : ℝ) ≤ a) h3]

end Corollaries.RationalDistanceSets
