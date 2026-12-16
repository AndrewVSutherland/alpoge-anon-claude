module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

namespace XMulMonomialDerivativeXSubCPowTheory

theorem cardGtEqLam (g : BinaryPolynomial) (lam ν : ℚ) (s : Finset (Fin 2 →₀ ℕ)) (hs : g.support ⊆ s) :
    cardGt_3 g lam ν = ∑ m ∈ s, if wt lam m = ν then Polynomial.monomial (m 0) (g.coeff m) else 0 := by
  unfold cardGt_3
  rw [Finset.sum_filter]
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  simp

theorem cardGtIdentity (g h : BinaryPolynomial) (lam ν : ℚ) : cardGt_3 (g + h) lam ν = cardGt_3 g lam ν + cardGt_3 h lam ν := by
  classical
  rw [cardGtEqLam (g + h) lam ν _ support_add, cardGtEqLam g lam ν _ Finset.subset_union_left,
    cardGtEqLam h lam ν _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

theorem cardGtEqLam_3 (n : Fin 2 →₀ ℕ) (c lam ν : ℚ) :
    cardGt_3 (monomial n c) lam ν = if wt lam n = ν then Polynomial.monomial (n 0) c else 0 := by
  rw [cardGtEqLam _ lam ν {n} support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem cardGtNeZero (f : BinaryPolynomial) (lam ν : ℚ) (h : ∃ m ∈ f.support, wt lam m = ν) :
    cardGt_3 f lam ν ≠ 0 := by
  intro hE
  obtain ⟨m, hm, hw⟩ := h
  have hc := congrArg (fun p => Polynomial.coeff p (m 0)) hE
  simp only [Polynomial.coeff_zero] at hc
  rw [cardGtEqLam f lam ν f.support subset_rfl, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single m] at hc
  · simp only [hw, ↓reduceIte, Polynomial.coeff_monomial_same] at hc
    exact (mem_support_iff.mp hm) hc
  · intro m' _ hNeInProof
    split_ifs with hw'
    · rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro h0
      exfalso
      apply hNeInProof
      have h1 : (m' 1 : ℚ) = m 1 := by
        unfold wt at hw hw'
        rw [h0] at hw'
        linarith
      ext i
      fin_cases i
      · exact h0
      · exact_mod_cast h1
    · simp
  · intro h
    exact absurd hm h

theorem finsuppIdentity_118 (i : Fin 2) (g : BinaryPolynomial) (m : Fin 2 →₀ ℕ) (h : m ∈ (pderiv i g).support) :
    ∃ n ∈ g.support, 1 ≤ n i ∧ m = n - Finsupp.single i 1 := by
  classical
  rw [g.as_sum, map_sum] at h
  obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp (support_sum h)
  rw [pderiv_monomial, support_monomial] at hmn
  split_ifs at hmn with h0
  · simp at hmn
  · refine ⟨n, hn, ?_, Finset.mem_singleton.mp hmn⟩
    have h0Impl := mul_ne_zero_iff.mp h0
    exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h0Impl.2)

theorem lamIdentity_96 (lam : ℚ) (n : Fin 2 →₀ ℕ) (h : 1 ≤ n 0) :
    wt lam (n - Finsupp.single 0 1) = wt lam n - lam := by
  simp [wt, Nat.cast_sub h]
  ring

theorem lamIdentity_125 (lam : ℚ) (n : Fin 2 →₀ ℕ) (h : 1 ≤ n 1) :
    wt lam (n - Finsupp.single 1 1) = wt lam n - 1 := by
  simp [wt, Nat.cast_sub h]
  ring

theorem cardGtEqPolynomial_3 (g : BinaryPolynomial) (lam ν : ℚ) :
    cardGt_3 (pderiv 0 g) lam (ν - lam) = Polynomial.derivative (cardGt_3 g lam ν) := by
  induction g using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [pderiv_monomial, cardGtEqLam_3, cardGtEqLam_3]
    rcases Nat.eq_zero_or_pos (n 0) with h0 | h0
    · split_ifs <;> simp [h0]
    · rw [lamIdentity_96 lam n h0]
      by_cases hw : wt lam n = ν
      · simp [hw, Polynomial.derivative_monomial]
      · have hw' : wt lam n - lam ≠ ν - lam := fun h => hw (by linarith)
        simp [hw, hw']
  | add p q hp hq => rw [map_add, cardGtIdentity, cardGtIdentity, hp, hq, map_add]

theorem polynomialIdentity_136 (j : ℕ) (b : ℚ) :
    Polynomial.X * Polynomial.derivative (Polynomial.monomial j b) =
      Polynomial.monomial j (b * j) := by
  cases j with
  | zero => simp
  | succ j => rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.X_mul_monomial]

theorem cardGtEqLam_2 (n : Fin 2 →₀ ℕ) (c lam ν : ℚ) :
    cardGt_3 (pderiv 1 (monomial n c)) lam (ν - 1) =
      if wt lam n = ν then Polynomial.monomial (n 0) (c * n 1) else 0 := by
  rw [pderiv_monomial, cardGtEqLam_3]
  rcases Nat.eq_zero_or_pos (n 1) with h1 | h1
  · split_ifs <;> simp [h1]
  · rw [lamIdentity_125 lam n h1]
    by_cases hw : wt lam n = ν
    · simp [hw]
    · have hw' : wt lam n - 1 ≠ ν - 1 := fun h => hw (by linarith)
      simp [hw, hw']

theorem cardGtEqPolynomial_2 (g : BinaryPolynomial) (lam ν : ℚ) :
    cardGt_3 (pderiv 1 g) lam (ν - 1) = Polynomial.C ν * cardGt_3 g lam ν -
      Polynomial.C lam * (Polynomial.X * Polynomial.derivative (cardGt_3 g lam ν)) := by
  induction g using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [cardGtEqLam_2, cardGtEqLam_3]
    split_ifs with hw
    · rw [polynomialIdentity_136, Polynomial.C_mul_monomial, Polynomial.C_mul_monomial,
        ← map_sub]
      congr 1
      unfold wt at hw
      linear_combination c * hw
    · simp
  | add p q hp hq =>
    rw [map_add, cardGtIdentity, cardGtIdentity, hp, hq, Polynomial.derivative_add]
    ring

theorem polynomialIdentity_2 (a α : ℝ) (β G : ℝ[X]) (r : ℕ) (hβ : β.eval a ≠ 0) (hG : G.eval a ≠ 0) :
    ∃ G' : ℝ[X], Polynomial.C α * ((Polynomial.X - Polynomial.C a) ^ (r + 1) * G) +
        β * Polynomial.derivative ((Polynomial.X - Polynomial.C a) ^ (r + 1) * G) =
        (Polynomial.X - Polynomial.C a) ^ r * G' ∧ G'.eval a ≠ 0 := by
  refine ⟨Polynomial.C α * (Polynomial.X - Polynomial.C a) * G +
    β * (Polynomial.C (((r + 1 : ℕ) : ℝ)) * G +
      (Polynomial.X - Polynomial.C a) * Polynomial.derivative G),
    ?_, ?_⟩
  · rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C_pow, Nat.add_sub_cancel]
    ring
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, mul_zero, zero_add, add_zero]
    exact mul_ne_zero hβ (mul_ne_zero (by positivity) hG)

theorem lamBound_63 (f : BinaryPolynomial) (lam μ : ℚ) (h : ∀ m ∈ f.support, wt lam m ≤ μ) (i : ℕ) :
    ∀ m ∈ ((pderiv 0)^[i] f).support, wt lam m ≤ μ - i * lam := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro m hm
    rw [Function.iterate_succ_apply'] at hm
    obtain ⟨n, hn, h1, rfl⟩ := finsuppIdentity_118 0 _ m hm
    rw [lamIdentity_96 lam n h1]
    have := ih n hn
    push_cast
    linarith

theorem lamLeSub (f : BinaryPolynomial) (lam μ : ℚ) (h : ∀ m ∈ f.support, wt lam m ≤ μ) (i : ℕ) :
    ∀ m ∈ ((pderiv 1)^[i] f).support, wt lam m ≤ μ - i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro m hm
    rw [Function.iterate_succ_apply'] at hm
    obtain ⟨n, hn, h1, rfl⟩ := finsuppIdentity_118 1 _ m hm
    rw [lamIdentity_125 lam n h1]
    have := ih n hn
    push_cast
    linarith

theorem pderivEqPolynomial_3 (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ) (k : ℕ) (G : ℝ[X])
    (hE : (cardGt_3 f lam μ).map (algebraMap ℚ ℝ) = (Polynomial.X - Polynomial.C a) ^ k * G)
    (hG : G.eval a ≠ 0) (i : ℕ) (hi : i ≤ k) :
    ∃ G' : ℝ[X], (cardGt_3 ((pderiv 0)^[i] f) lam (μ - i * lam)).map (algebraMap ℚ ℝ) =
      (Polynomial.X - Polynomial.C a) ^ (k - i) * G' ∧ G'.eval a ≠ 0 := by
  induction i with
  | zero => exact ⟨G, by simpa using hE, hG⟩
  | succ i ih =>
    obtain ⟨G', h1, h2⟩ := ih (by omega)
    have hki : k - i = (k - (i + 1)) + 1 := by omega
    obtain ⟨G'', h3, h4⟩ := polynomialIdentity_2 a 0 1 G' (k - (i + 1)) (by simp) h2
    refine ⟨G'', ?_, h4⟩
    rw [Function.iterate_succ_apply', show μ - ((i + 1 : ℕ) : ℚ) * lam = (μ - i * lam) - lam by
      push_cast; ring, cardGtEqPolynomial_3, ← Polynomial.derivative_map, h1, hki, ← h3]
    simp

theorem cardGtEqPolynomial_4 (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ) (hlam : 0 < lam) (ha : 0 < a) (k : ℕ) (G : ℝ[X])
    (hE : (cardGt_3 f lam μ).map (algebraMap ℚ ℝ) = (Polynomial.X - Polynomial.C a) ^ k * G)
    (hG : G.eval a ≠ 0) (i : ℕ) (hi : i ≤ k) :
    ∃ G' : ℝ[X], (cardGt_3 ((pderiv 1)^[i] f) lam (μ - i)).map (algebraMap ℚ ℝ) =
      (Polynomial.X - Polynomial.C a) ^ (k - i) * G' ∧ G'.eval a ≠ 0 := by
  induction i with
  | zero => exact ⟨G, by simpa using hE, hG⟩
  | succ i ih =>
    obtain ⟨G', h1, h2⟩ := ih (by omega)
    have hki : k - i = (k - (i + 1)) + 1 := by omega
    have hβ : (-(Polynomial.C (algebraMap ℚ ℝ lam) * Polynomial.X)).eval a ≠ 0 := by
      have : (algebraMap ℚ ℝ lam) ≠ 0 := by simpa using hlam.ne'
      simpa using mul_ne_zero this ha.ne'
    obtain ⟨G'', h3, h4⟩ := polynomialIdentity_2 a (algebraMap ℚ ℝ (μ - i)) _ G' (k - (i + 1)) hβ h2
    refine ⟨G'', ?_, h4⟩
    rw [Function.iterate_succ_apply', show μ - ((i + 1 : ℕ) : ℚ) = (μ - i) - 1 by push_cast; ring,
      cardGtEqPolynomial_2, ← h3, ← hki, ← h1]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.derivative_map]
    ring

theorem finitePlaceLeInfinitePlace (ContainsSpecialLinearCharZero : BinaryPolynomialLamCondition) (g : BinaryPolynomial) (lam ν : ℚ) (a : ℝ) (ha : 0 < a)
    (hw : ∀ m ∈ g.support, wt lam m ≤ ν)
    (hP : ((cardGt_3 g lam ν).map (algebraMap ℚ ℝ)).eval a ≠ 0) :
    ∃ κ c e : ℝ, 0 < κ ∧ κ < a / 2 ∧ 1 ≤ c ∧ 0 < e ∧ ∀ u v : ℝ,
      |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
        e * v ^ (ν : ℝ) ≤ |aeval ![u, v] g| := by
  set P := (cardGt_3 g lam ν).map (algebraMap ℚ ℝ)
  have hPa : 0 < |P.eval a| := abs_pos.mpr hP
  obtain ⟨δ, hδ, hInvAntiIdentity⟩ := Metric.continuous_iff.mp P.continuous a (|P.eval a| / 2) (by linarith)
  set κ := min (δ / 2) (a / 4)
  have hValueNonneg_22 : 0 < κ := lt_min (by linarith) (by linarith)
  have sideInProof_6 : κ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hLtInProof_12 : κ < a / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨c, hc1, hc⟩ := ContainsSpecialLinearCharZero g lam ν (a + κ) (|P.eval a| / 4) hw (by linarith)
  refine ⟨κ, c, |P.eval a| / 4, hValueNonneg_22, hLtInProof_12, hc1, by linarith, fun u v huv hvImpl => ?_⟩
  have hv0Impl : 0 < v := by linarith
  have hs : 0 < v ^ (lam : ℝ) := Real.rpow_pos_of_pos hv0Impl _
  have hV : 0 < v ^ (ν : ℝ) := Real.rpow_pos_of_pos hv0Impl _
  have hu : |u| ≤ (a + κ) * v ^ (lam : ℝ) := by
    have := abs_sub_abs_le_abs_sub u (a * v ^ (lam : ℝ))
    rw [abs_of_pos (mul_pos ha hs)] at this
    nlinarith
  have key := hc u v hu hvImpl
  have hwa : dist (u / v ^ (lam : ℝ)) a < δ := by
    rw [Real.dist_eq]
    have : u / v ^ (lam : ℝ) - a = (u - a * v ^ (lam : ℝ)) / v ^ (lam : ℝ) := by
      field_simp
    rw [this, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
    nlinarith
  have hMvPolynomialEqZero_2 := hInvAntiIdentity _ hwa
  rw [Real.dist_eq] at hMvPolynomialEqZero_2
  have hEvalEqBy_6 : |P.eval a| / 2 ≤ |P.eval (u / v ^ (lam : ℝ))| := by
    have := abs_sub_abs_le_abs_sub (P.eval a) (P.eval (u / v ^ (lam : ℝ)))
    rw [abs_sub_comm] at hMvPolynomialEqZero_2
    linarith
  have hFilterGtMvPolynomial : Polynomial.aeval (u / v ^ (lam : ℝ)) (cardGt_3 g lam ν) = P.eval (u / v ^ (lam : ℝ)) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [hFilterGtMvPolynomial] at key
  have h1 := abs_sub_abs_le_abs_sub (v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ))) (aeval ![u, v] g)
  have h2 : |v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ)) - aeval ![u, v] g| =
      |aeval ![u, v] g - v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ))| := abs_sub_comm _ _
  rw [abs_mul, abs_of_pos hV] at h1
  nlinarith [mul_le_mul_of_nonneg_left hEvalEqBy_6 hV.le]

end XMulMonomialDerivativeXSubCPowTheory

open XMulMonomialDerivativeXSubCPowTheory in
theorem lamFinInf : ArithmeticDeductionCondition_7 := by
  intro ContainsSpecialLinearCharZero f lam μ a hTop hlam ha
  set k := finInf f lam μ a
  have hE : (cardGt_3 f lam μ).map (algebraMap ℚ ℝ) ≠ 0 :=
    Polynomial.map_ne_zero (cardGtNeZero f lam μ hTop.2)
  obtain ⟨G, hG, hPrimeNatAbs⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hE a
  have hPolynomialEqZero_2 : G.eval a ≠ 0 := fun h => hPrimeNatAbs (Polynomial.dvd_iff_isRoot.mpr h)
  obtain ⟨EvalEvalCondition, hG0Impl, hLamLeRfl⟩ := pderivEqPolynomial_3 f lam μ a k G hG hPolynomialEqZero_2 k le_rfl
  obtain ⟨submonoidInProof, hG1Impl, wInProof_3⟩ := cardGtEqPolynomial_4 f lam μ a hlam ha k G hG hPolynomialEqZero_2 k le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at hG0Impl hG1Impl
  obtain ⟨padicAlgCl_21, c0, e0, hValueNonneg_22, hLam_62, hc0, he0, h0⟩ :=
    finitePlaceLeInfinitePlace ContainsSpecialLinearCharZero _ lam _ a ha (lamBound_63 f lam μ hTop.1 k) (by rw [hG0Impl]; exact hLamLeRfl)
  obtain ⟨realInProof_50, c1, e1, hOneStrictBound_3, -, -, he1, h1⟩ :=
    finitePlaceLeInfinitePlace ContainsSpecialLinearCharZero _ lam _ a ha (lamLeSub f lam μ hTop.1 k) (by rw [hG1Impl]; exact wInProof_3)
  refine ⟨min padicAlgCl_21 realInProof_50, max c0 c1, min e0 e1, lt_min hValueNonneg_22 hOneStrictBound_3, lt_of_le_of_lt (min_le_left _ _) hLam_62,
    le_max_of_le_left hc0, lt_min he0 he1, fun u v huv hvImpl => ⟨?_, ?_⟩⟩
  · have hv0Impl : 0 < v := by linarith [le_max_left c0 c1]
    have hs := Real.rpow_pos_of_pos hv0Impl (lam : ℝ)
    have := h0 u v (huv.trans   (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le))
      (lt_of_le_of_lt (le_max_left _ _) hvImpl)
    have hcast : (((μ - k *     lam : ℚ)) : ℝ) = (μ : ℝ) - k * lam := by push_cast; ring
    rw [hcast] at this
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_pos_of_pos hv0Impl _).le) this
  · have hv0Impl : 0 < v := by linarith [le_max_left c0 c1]
    have hs := Real.rpow_pos_of_pos hv0Impl (lam : ℝ)
    have := h1 u v (huv.trans   (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le))
      (lt_of_le_of_lt (le_max_right _ _) hvImpl)
    have hcast : (((μ - k :     ℚ)) : ℝ) = (μ : ℝ) - k := by push_cast; ring
    rw [hcast] at this
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos hv0Impl _).le) this

end Arithmetic.Deduction.BinaryValues
