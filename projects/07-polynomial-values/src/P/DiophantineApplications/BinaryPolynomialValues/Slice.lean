module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section

namespace Arithmetic.Deduction.BinaryValues

open MvPolynomial
open scoped Polynomial

namespace ToNatEqMaxDivRpowTheory

theorem aevalIdentity_876 (f : BinaryPolynomial) (z : ℤ × ℤ) :
    ((val f z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
  unfold val ev
  rw [← MvPolynomial.aeval_eq_eval]
  change algebraMap ℚ ℝ _ = _
  rw [← MvPolynomial.aeval_algebraMap_apply]
  congr 1; ext i; fin_cases i <;> simp

def slice (f : BinaryPolynomial) (u : ℝ) : ℝ[X] := aeval ![Polynomial.C u, Polynomial.X] f

theorem mvPolynomialIdentity_41 (f : BinaryPolynomial) (u t : ℝ) : (slice f u).eval t = aeval ![u, t] f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p i hp => fin_cases i <;> simp_all [slice]

theorem polynomialEqSlice_2 (f : BinaryPolynomial) (u : ℝ) :
    Polynomial.derivative (slice f u) = slice (pderiv 1 f) u := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p i hp => fin_cases i <;> simp_all [slice, Polynomial.derivative_mul, pderiv_X] <;> ring

theorem polynomialEqSlice (f : BinaryPolynomial) (u : ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (slice f u) = slice ((pderiv 1)^[k] f) u := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, polynomialEqSlice_2, ih]

theorem cardLeAdd_9 (T : Finset ℤ) (x y : ℝ) (hxy : x ≤ y)
    (h : ∀ n ∈ T, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y) : (T.card : ℝ) ≤ y - x + 1 := by
  have hsub : T ⊆ Finset.Icc ⌈x⌉ ⌊y⌋ := by
    intro n hn
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.2 (h n hn).1, Int.le_floor.2 (h n hn).2⟩
  have h1 : (T.card : ℤ) ≤ max (⌊y⌋ + 1 - ⌈x⌉) 0 := by
    rw [← Int.toNat_eq_max, ← Int.card_Icc]
    exact_mod_cast Finset.card_le_card hsub
  have h2 : ((max (⌊y⌋ + 1 - ⌈x⌉) 0 : ℤ) : ℝ) ≤ y - x + 1 := by
    push_cast
    refine max_le ?_ (by linarith)
    have := Int.floor_le y
    have := Int.le_ceil x
    linarith
  calc (T.card : ℝ) = ((T.card : ℤ) : ℝ) := by norm_cast
    _ ≤ _ := by exact_mod_cast h1
    _ ≤ _ := h2

theorem cardLeAdd_28 (T : Finset (ℤ × ℤ)) (x y M : ℝ) (hxy : x ≤ y)
    (hu : ∀ z ∈ T, x ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ y)
    (hM : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤ M) :
    (T.card : ℝ) ≤ (y - x + 1) * M := by
  classical
  have hM0Impl : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hM 0)
  rw [Finset.card_eq_sum_card_image Prod.fst T]
  push_cast
  have hSLeUniv : ∀ u ∈ T.image Prod.fst, ((T.filter fun z => z.1 = u).card : ℝ) ≤ M := by
    intro u _
    rw [← Finset.card_image_of_injOn (f := Prod.snd)]
    · exact hM u
    · intro p hp q hq h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
  have himgImpl : ((T.image Prod.fst).card : ℝ) ≤ y - x + 1 := by
    refine cardLeAdd_9 _ x y hxy ?_
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
    exact hu z hz
  calc ∑ u ∈ T.image Prod.fst, ((T.filter fun z => z.1 = u).card : ℝ)
      ≤ (T.image Prod.fst).card • M := Finset.sum_le_card_nsmul _ _ _ hSLeUniv
    _ = (T.image Prod.fst).card * M := nsmul_eq_mul _ _
    _ ≤ (y - x + 1) * M := mul_le_mul_of_nonneg_right himgImpl hM0Impl

theorem absSubLeIff {a κ l u v : ℝ} :
    |u - a * v ^ l| ≤ κ * v ^ l ↔ (a - κ) * v ^ l ≤ u ∧ u ≤ (a + κ) * v ^ l := by
  rw [abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem powBoundInProof_1120 (v C K e ε m F G : ℝ) (k : ℕ) (hvImpl : 1 ≤ v) (hK : 0 ≤ K)
    (he : 0 < e) (hlowImpl : e * v ^ m ≤ G) (hupImpl : G ≤ (C * (K * v) ^ ε) ^ k * (2 * v) ^ k * F) :
    v ^ (m - ε * k - k) ≤ C ^ k * K ^ (ε * k) * 2 ^ k / e * F := by
  have hv0Impl : 0 < v := by linarith
  have hw : 0 < v ^ (ε * k + k : ℝ) := Real.rpow_pos_of_pos hv0Impl _
  have key : (C * (K * v) ^ ε) ^ k * (2 * v) ^ k =
      C ^ k * K ^ (ε * k) * 2 ^ k * v ^ (ε * k + k : ℝ) := by
    rw [Real.mul_rpow hK hv0Impl.le, mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hK,
      ← Real.rpow_mul_natCast hv0Impl.le, Real.rpow_add hv0Impl, Real.rpow_natCast]
    ring
  have hsplit : v ^ m = v ^ (m - ε * k - k) * v ^ (ε * k + k : ℝ) := by
    rw [← Real.rpow_add hv0Impl]
    ring_nf
  have h3 : (e * v ^ (m - ε * k - k)) * v ^ (ε * k + k : ℝ) ≤
      (C ^ k * K ^ (ε * k) * 2 ^ k * F) * v ^ (ε * k + k : ℝ) := by
    have := hlowImpl.trans (hupImpl.trans_eq (by rw [key]))
    rw [hsplit] at this
    linarith
  have h4 := le_of_mul_le_mul_right h3 hw
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  linarith


theorem sqrtBound_3 (l μ ρ e CsImpl C1 sqrtBoundCard B N card : ℝ) (k : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hμ : l + k * (1 + l) < μ) (hρ : l < ρ) (he : 0 < e) (hCs : 0 ≤ CsImpl) (hcomapImpl : 0 < C1)
    (hKu : 0 ≤ sqrtBoundCard) (hB : 1 ≤ B) (hN : 1 ≤ N) (hBN : B ^ ρ ≤ C1 * N)
    (h1 : card ≤ sqrtBoundCard * B ^ l * (B + 1))
    (h2 : card ≤ sqrtBoundCard * B ^ l * (CsImpl * (1 + (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ)))) :
    card ≤ (2 * sqrtBoundCard + sqrtBoundCard * CsImpl * (C1 ^ (l / ρ) + e ^ (-(1 / k : ℝ)))) *
      N ^ (1 - min (1 - l / ρ) (1 - (1 + l) / μ)) := by
  have hMulNonneg : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have kInProof : 0 < ρ := by linarith
  have hμ0 : 0 < μ := by nlinarith
  have hB0 : 0 < B := by linarith
  have inlInr : 0 < N := by linarith
  set δ := min (1 - l / ρ) (1 - (1 + l) / μ) with hδ
  have hA : N ^ ((1 + l) / μ) ≤ N ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_right (1 - l / ρ) (1 - (1 + l) / μ)])
  have hA' : N ^ (l / ρ) ≤ N ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_left (1 - l / ρ) (1 - (1 + l) / μ)])
  have hNdImpl : 0 ≤ N ^ (1 - δ) := Real.rpow_nonneg inlInr.le _
  have hbasisInl : 1 ≤ B ^ l := Real.one_le_rpow hB hl.le
  have hAbsNonnegIdentity : 0 ≤ C1 ^ (l / ρ) := Real.rpow_nonneg hcomapImpl.le _
  have heImpl : 0 ≤ e ^ (-(1 / k : ℝ)) := Real.rpow_nonneg he.le _
  have hrestImpl : 0 ≤ sqrtBoundCard * CsImpl * (C1 ^ (l / ρ) + e ^ (-(1 / k : ℝ))) * N ^ (1 - δ) := by positivity
  by_cases hcaseImpl : B ^ μ ≤ N
  · have e1 : B ^ l * B = (B ^ μ) ^ ((1 + l) / μ) := by
      rw [← Real.rpow_mul hB0.le, mul_div_cancel₀ _ hμ0.ne', Real.rpow_add hB0, Real.rpow_one]
      ring
    have e2 : (B ^ μ) ^ ((1 + l) / μ) ≤ N ^ ((1 + l) / μ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hcaseImpl (by positivity)
    have e3Impl : B ^ l * (B + 1) ≤ 2 * N ^ (1 - δ) := by nlinarith
    calc card ≤ sqrtBoundCard * B ^ l * (B + 1) := h1
      _ = sqrtBoundCard * (B ^ l * (B + 1)) := by ring
      _ ≤ sqrtBoundCard * (2 * N ^ (1 - δ)) := mul_le_mul_of_nonneg_left e3Impl hKu
      _ ≤ _ := by nlinarith
  · rw [not_le] at hcaseImpl
    have f1 : B ^ l ≤ C1 ^ (l / ρ) * N ^ (1 - δ) := by
      have : B ^ l = (B ^ ρ) ^ (l / ρ) := by
        rw [← Real.rpow_mul hB0.le, mul_div_cancel₀ _ kInProof.ne']
      rw [this]
      calc (B ^ ρ) ^ (l / ρ) ≤ (C1 * N) ^ (l / ρ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hBN (by positivity)
        _ = C1 ^ (l / ρ) * N ^ (l / ρ) := Real.mul_rpow hcomapImpl.le inlInr.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hA' hAbsNonnegIdentity
    have f2 : B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) ≤ e ^ (-(1 / k : ℝ)) * N ^ (1 - δ) := by
      have hk0Impl : (0 : ℝ) < k := by linarith
      set β : ℝ := l - (μ - k) * (1 / k) with hβ
      have filterInProof_54 : β ≤ 0 := by
        rw [hβ]
        have : (μ - k) * (1 / k) = (μ - k) / k := by ring
        rw [this, sub_nonpos, le_div_iff₀ hk0Impl]
        nlinarith
      have g1 : B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) =
          e ^ (-(1 / k : ℝ)) * (N ^ (1 / k : ℝ) * B ^ β) := by
        rw [Real.div_rpow inlInr.le (by positivity), Real.mul_rpow he.le (by positivity),
          ← Real.rpow_mul hB0.le, Real.rpow_neg he.le, hβ, Real.rpow_sub hB0]
        field_simp
      have hMulEqLeMulOfOneLeLeft_9 : N ^ (1 / μ) ≤ B := by
        calc N ^ (1 / μ) ≤ (B ^ μ) ^ (1 / μ) :=
              Real.rpow_le_rpow inlInr.le hcaseImpl.le (by positivity)
          _ = B := by rw [← Real.rpow_mul hB0.le, mul_one_div_cancel hμ0.ne', Real.rpow_one]
      have g2 : B ^ β ≤ (N ^ (1 / μ)) ^ β :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos inlInr _) hMulEqLeMulOfOneLeLeft_9 filterInProof_54
      have continuousLinearMapInProof : N ^ (1 / k : ℝ) * (N ^ (1 / μ)) ^ β = N ^ ((1 + l) / μ) := by
        rw [← Real.rpow_mul inlInr.le, ← Real.rpow_add inlInr, hβ]
        congr 1
        field_simp
        ring
      rw [g1]
      refine mul_le_mul_of_nonneg_left ?_ heImpl
      calc N ^ (1 / k : ℝ) * B ^ β ≤ N ^ (1 / k : ℝ) * (N ^ (1 / μ)) ^ β :=
            mul_le_mul_of_nonneg_left g2 (Real.rpow_nonneg inlInr.le _)
        _ = _ := continuousLinearMapInProof
        _ ≤ _ := hA
    have hX : 0 ≤ (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) := Real.rpow_nonneg (by positivity) _
    calc card ≤ sqrtBoundCard * B ^ l * (CsImpl * (1 + (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ))) := h2
      _ = sqrtBoundCard * CsImpl * (B ^ l + B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ)) := by ring
      _ ≤ sqrtBoundCard * CsImpl * (C1 ^ (l / ρ) * N ^ (1 - δ) + e ^ (-(1 / k : ℝ)) * N ^ (1 - δ)) := by
        gcongr
      _ ≤ _ := by nlinarith


theorem exceptionalLeLogHeight (f : BinaryPolynomial) (lam μ : ℚ) (a κ c e C ε : ℝ) (k : ℕ)
    (hl1Impl : (lam : ℝ) ≤ 1) (hκ : 0 < κ) (hLtInProof_12 : κ < a) (hc : 1 ≤ c) (he : 0 < e) (hC : 1 ≤ C)
    (hε : 0 < ε)
    (hlowImpl : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k * lam) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)|)
    (z : ℤ × ℤ) (hz : ((z.1 : ℚ), (z.2 : ℚ)) ∈ TopIdentitySignIdentityCondition lam a κ c)
    (hupImpl : |(val ((pderiv 0)^[k] f) z : ℝ)| ≤
      (C * logHeightLeFinrank_2 z ^ ε) ^ k * (1 + |(z.2 : ℝ)|) ^ k * |(val f z : ℝ)|) :
    (z.2 : ℝ) ^ ((μ : ℝ) - k * lam - ε * k - k) ≤
      C ^ k * (2 + a + κ) ^ (ε * k) * 2 ^ k / e * |(val f z : ℝ)| := by
  simp only [TopIdentitySignIdentityCondition, Set.mem_ofPred_eq, Rat.cast_intCast] at hz
  obtain ⟨hz1Impl, hz2⟩ := hz
  have hvImpl : 1 ≤ (z.2 : ℝ) := by linarith
  have hv0Impl : 0 < (z.2 : ℝ) := by linarith
  have hvl : (z.2 : ℝ) ^ (lam : ℝ) ≤ z.2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hvImpl hl1Impl
  have hValuationDistinct_15 : 0 < (z.2 : ℝ) ^ (lam : ℝ) := Real.rpow_pos_of_pos hv0Impl _
  obtain ⟨hu1, hu2⟩ := absSubLeIff.1 hz1Impl
  have hu0 : 0 < (z.1 : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) hValuationDistinct_15) hu1
  have hUnfoldIdentity_4 : 0 ≤ logHeightLeFinrank_2 z := by unfold logHeightLeFinrank_2; positivity
  have heightLeFinrank : logHeightLeFinrank_2 z ≤ (2 + a + κ) * z.2 := by
    unfold logHeightLeFinrank_2
    rw [abs_of_pos hu0, abs_of_pos hv0Impl]
    nlinarith
  refine powBoundInProof_1120 (z.2 : ℝ) C (2 + a + κ) e ε _ _ _ k hvImpl (by linarith) he
    (hlowImpl _ _ hz1Impl hz2) ?_
  rw [← aevalIdentity_876]
  refine hupImpl.trans ?_
  have hC0Impl : 0 ≤ C := by linarith
  have h2 : 1 + |(z.2 : ℝ)| ≤ 2 * z.2 := by rw [abs_of_pos hv0Impl]; linarith
  have h3 : logHeightLeFinrank_2 z ^ ε ≤ ((2 + a + κ) * z.2) ^ ε := Real.rpow_le_rpow hUnfoldIdentity_4 heightLeFinrank hε.le
  have h4 : 0 ≤ ((2 + a + κ) * (z.2 : ℝ)) ^ ε := Real.rpow_nonneg (by nlinarith) _
  have h5 : 0 ≤ (C * ((2 + a + κ) * (z.2 : ℝ)) ^ ε) ^ k := pow_nonneg (mul_nonneg hC0Impl h4) k
  gcongr


theorem underEqLog (f : BinaryPolynomial) (lam μ : ℚ) (a κ c e CsImpl B N : ℝ) (k : ℕ) (u : ℤ)
    (hl : 0 < (lam : ℝ)) (hκ : 0 < κ) (hLtInProof_12 : κ < a) (he : 0 < e) (hB : 1 ≤ B) (hN : 0 ≤ N)
    (realInProof_88 : (k : ℝ) < μ)
    (hlowImpl : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k) ≤ |aeval ![u, v] ((pderiv 1)^[k] f)|)
    (hCs : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
        (T.card : ℝ) ≤ CsImpl * (1 + (N / L) ^ (1 / k : ℝ)))
    (V : Finset ℤ)
    (hV : ∀ v ∈ V, |(u : ℝ) - a * (v : ℝ) ^ (lam : ℝ)| ≤ κ * (v : ℝ) ^ (lam : ℝ) ∧ c < v ∧
      B ≤ v ∧ |aeval ![(u : ℝ), (v : ℝ)] f| ≤ N) :
    (V.card : ℝ) ≤ CsImpl * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ)) := by
  have hL : 0 < e * B ^ ((μ : ℝ) - k) := mul_pos he (Real.rpow_pos_of_pos (by linarith) _)
  rcases V.eq_empty_or_nonempty with rfl | hNeInProof
  · have := hCs 0 1 0 (e * B ^ ((μ : ℝ) - k)) N ∅ hL hN
      (by intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1, ht.2]) (by simp)
    simpa using this
  · refine hCs (slice f u) (V.min' hNeInProof) (V.max' hNeInProof) _ N V hL hN ?_ ?_
    · intro t ht
      rw [polynomialEqSlice, mvPolynomialIdentity_41]
      obtain ⟨h1, h2⟩ := ht
      obtain ⟨hmin1, hEvalIdentity_42, hMin'Mem, -⟩ := hV _ (V.min'_mem hNeInProof)
      obtain ⟨hMaxEqLeTrans_2, -, -, -⟩ := hV _ (V.max'_mem hNeInProof)
      have htBImpl : B ≤ t := le_trans hMin'Mem h1
      have ht0Impl : 0 < t := by linarith
      have hm0 : (0 : ℝ) ≤ (V.min' hNeInProof : ℝ) := by linarith
      have hLamEqBy : |(u : ℝ) - a * t ^ (lam : ℝ)| ≤ κ * t ^ (lam : ℝ) := by
        rw [absSubLeIff] at hmin1 hMaxEqLeTrans_2 ⊢
        have m1 : ((V.min' hNeInProof : ℤ) : ℝ) ^ (lam : ℝ) ≤ t ^ (lam : ℝ) :=
          Real.rpow_le_rpow hm0 h1 hl.le
        have prodEqMul : t ^ (lam : ℝ) ≤ ((V.max' hNeInProof : ℤ) : ℝ) ^ (lam : ℝ) :=
          Real.rpow_le_rpow ht0Impl.le h2 hl.le
        have maxLeMaxRightMap := mul_le_mul_of_nonneg_left m1 (by linarith : (0 : ℝ) ≤ a + κ)
        have modelInProof := mul_le_mul_of_nonneg_left prodEqMul (by linarith : (0 : ℝ) ≤ a - κ)
        constructor <;> linarith [hmin1.2, hMaxEqLeTrans_2.1]
      calc e * B ^ ((μ : ℝ) - k) ≤ e * t ^ ((μ : ℝ) - k) := by
            gcongr
        _ ≤ _ := hlowImpl _ _ hLamEqBy (by linarith)
    · intro n hn
      refine ⟨⟨by exact_mod_cast V.min'_le n hn, by exact_mod_cast V.le_max' n hn⟩, ?_⟩
      rw [mvPolynomialIdentity_41]
      exact (hV n hn).2.2.2


theorem finsuppLeCard (f : BinaryPolynomial) (lam μ : ℚ) (a κ c e CsImpl B N : ℝ) (k : ℕ) (hl : 0 < (lam : ℝ))
    (hl1Impl : (lam : ℝ) ≤ 1) (hκ : 0 < κ) (hLtInProof_12 : κ < a) (he : 0 < e) (hB : 1 ≤ B) (hN : 0 ≤ N)
    (realInProof_88 : (k : ℝ) < μ)
    (hlowImpl : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k) ≤ |aeval ![u, v] ((pderiv 1)^[k] f)|)
    (hCs : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
        (T.card : ℝ) ≤ CsImpl * (1 + (N / L) ^ (1 / k : ℝ)))
    (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (lam : ℝ)| ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧
      c < z.2 ∧ B ≤ z.2 ∧ (z.2 : ℝ) ≤ 2 * B ∧ |aeval ![(z.1 : ℝ), (z.2 : ℝ)] f| ≤ N) :
    (T.card : ℝ) ≤ (a + 3 * κ + 1) * B ^ (lam : ℝ) * (B + 1) ∧
      (T.card : ℝ) ≤ (a + 3 * κ + 1) * B ^ (lam : ℝ) *
        (CsImpl * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ))) := by
  have hB0 : 0 < B := by linarith
  have hbasisInl : 1 ≤ B ^ (lam : ℝ) := Real.one_le_rpow hB hl.le
  have isUnitInProof_123 : (2 * B) ^ (lam : ℝ) ≤ 2 * B ^ (lam : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hB0.le]
    have : (2 : ℝ) ^ (lam : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hl1Impl
    nlinarith [Real.rpow_pos_of_pos hB0 (lam : ℝ)]
  have hxy : (a - κ) * B ^ (lam : ℝ) ≤ (a + κ) * (2 * B ^ (lam : ℝ)) := by nlinarith
  have hu : ∀ z ∈ T, (a - κ) * B ^ (lam : ℝ) ≤ (z.1 : ℝ) ∧
      (z.1 : ℝ) ≤ (a + κ) * (2 * B ^ (lam : ℝ)) := by
    intro z hz
    obtain ⟨h1, -, h3, h4, -⟩ := hT z hz
    obtain ⟨l1, l2Impl⟩ := absSubLeIff.1 h1
    have p1 : B ^ (lam : ℝ) ≤ (z.2 : ℝ) ^ (lam : ℝ) := Real.rpow_le_rpow hB0.le h3 hl.le
    have p2 : (z.2 : ℝ) ^ (lam : ℝ) ≤ (2 * B) ^ (lam : ℝ) :=
      Real.rpow_le_rpow (by linarith) h4 hl.le
    have q1Impl := mul_le_mul_of_nonneg_left p1 (by linarith : (0 : ℝ) ≤ a - κ)
    have q2Impl := mul_le_mul_of_nonneg_left (p2.trans isUnitInProof_123) (by linarith : (0 : ℝ) ≤ a + κ)
    constructor <;> linarith
  have hlen : (a + κ) * (2 * B ^ (lam : ℝ)) - (a - κ) * B ^ (lam : ℝ) + 1 ≤
      (a + 3 * κ + 1) * B ^ (lam : ℝ) := by nlinarith
  have hM1 : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤ B + 1 := by
    intro u
    have := cardLeAdd_9 ((T.filter fun z => z.1 = u).image Prod.snd) B (2 * B)
      (by linarith) (by
        intro n hn
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
        have := hT z (Finset.mem_filter.1 hz).1
        exact ⟨this.2.2.1, this.2.2.2.1⟩)
    linarith
  have hM2 : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤
      CsImpl * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ)) := by
    intro u
    refine underEqLog f lam μ a κ c e CsImpl B N k u hl hκ hLtInProof_12 he hB hN realInProof_88 hlowImpl hCs _ ?_
    intro v hvImpl
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hvImpl
    obtain ⟨hzT, hzu⟩ := Finset.mem_filter.1 hz
    obtain ⟨h1, h2, h3, -, h5⟩ := hT z hzT
    subst hzu
    exact ⟨h1, h2, h3, h5⟩
  have realInProof_76 := cardLeAdd_28 T _ _ _ hxy hu hM1
  have hLeOfDvdIdentity_3 := cardLeAdd_28 T _ _ _ hxy hu hM2
  constructor
  · exact realInProof_76.trans (mul_le_mul_of_nonneg_right hlen (by linarith))
  · exact hLeOfDvdIdentity_3.trans (mul_le_mul_of_nonneg_right hlen (le_trans (Nat.cast_nonneg _) (hM2 0)))

end ToNatEqMaxDivRpowTheory

open ToNatEqMaxDivRpowTheory in
theorem hEvenHdense : FilterConditionCondition_3 := by
  intro pderivInProof_11 hDy hSub conjInProof_3 f lam μ a hTop hlam hLamLeOne ha hk hμ
  obtain ⟨κ, c, e, hκ, hLtInProof_12, hc, he, hT⟩ := conjInProof_3 f lam μ a hTop hlam ha
  set k := finInf f lam μ a with hLogHeight_12
  have hk0Impl : 0 < k := hk
  have hl : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hl1Impl : (lam : ℝ) ≤ 1 := by exact_mod_cast hLamLeOne
  have hMulLeD : (lam : ℝ) + k * (1 + lam) < μ := by exact_mod_cast hμ
  have hMulNonneg : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hSlice_5 : κ < a := by linarith
  have realInProof_88 : (k : ℝ) < μ := by nlinarith
  set ε : ℝ := (μ - k * (1 + lam) - lam) / (2 * k) with univErase_21
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨H, C, hH, hC, hAlgebraMapIdentity_52⟩ := pderivInProof_11 f ε hε
  obtain ⟨CsImpl, hCs⟩ := hSub k hk0Impl
  have hValueNonneg_74 : 0 ≤ CsImpl := by
    have := hCs 0 1 0 1 0 ∅ one_pos le_rfl
      (by intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1, ht.2]) (by simp)
    rw [zero_div, Real.zero_rpow (by positivity), add_zero, mul_one, Finset.card_empty,
      Nat.cast_zero] at this
    exact this
  set ρ : ℝ := (μ : ℝ) - k * lam - ε * k - k with hMaxSqrtEqMax
  have hρ : (lam : ℝ) < ρ := by
    have : ε * k = (μ - k * (1 + lam) - lam) / 2 := by
      rw [univErase_21]
      field_simp
    rw [hMaxSqrtEqMax, this]
    linarith
  have kInProof : 0 < ρ := by linarith
  set C1 : ℝ := C ^ k * (2 + a + κ) ^ (ε * k) * 2 ^ k / e with sliceInProof_20
  have hcomapImpl : 0 < C1 := by
    have : 0 < 2 + a + κ := by linarith
    positivity
  have carrierInProof_15 : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ TopIdentitySignIdentityCondition lam a κ c → val H z ≠ 0 →
      (z.2 : ℝ) ^ ρ ≤ C1 * |(val f z : ℝ)| := by
    intro z hz cardFinset
    have hupImpl := hAlgebraMapIdentity_52 z cardFinset k 0
    simp only [Function.iterate_zero_apply, add_zero, pow_zero, mul_one] at hupImpl
    exact exceptionalLeLogHeight f lam μ a κ c e C ε k hl1Impl hκ hSlice_5 hc he hC hε
      (fun u v h1 h2 => (hT u v h1 h2).1) z hz hupImpl
  set δ : ℝ := min (1 - lam / ρ) (1 - (1 + lam) / μ) with hAddIdentity_8
  have hδ : 0 < δ := lt_min (by rw [sub_pos, div_lt_one kInProof]; exact hρ)
    (by rw [sub_pos, div_lt_one (by linarith)]; nlinarith)
  set sqrtBoundCard : ℝ := a + 3 * κ + 1 with hKu
  set K2 : ℝ := 2 * sqrtBoundCard + sqrtBoundCard * CsImpl * (C1 ^ ((lam : ℝ) / ρ) + e ^ (-(1 / k : ℝ))) with hK2
  refine ⟨κ, c, hκ, by linarith, ?_⟩
  refine hDy f H (TopIdentitySignIdentityCondition lam a κ c) δ (max K2 (C1 ^ (1 / ρ))) (1 / ρ) hH hδ ?_ ?_ ?_
  · intro z hz
    simp only [TopIdentitySignIdentityCondition, Set.mem_ofPred_eq] at hz
    have : (1 : ℝ) < z.2 := by linarith [hz.2]
    exact_mod_cast this.le
  · intro z hz cardFinset
    have h1 := carrierInProof_15 z hz cardFinset
    simp only [TopIdentitySignIdentityCondition, Set.mem_ofPred_eq, Rat.cast_intCast] at hz
    have hv0Impl : 0 < (z.2 : ℝ) := by linarith [hz.2]
    have hF : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
    calc (z.2 : ℝ) = ((z.2 : ℝ) ^ ρ) ^ (1 / ρ) := by
          rw [← Real.rpow_mul hv0Impl.le, mul_one_div_cancel kInProof.ne', Real.rpow_one]
      _ ≤ (C1 * (1 + |(val f z : ℝ)|)) ^ (1 / ρ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hv0Impl.le _) (h1.trans (by nlinarith)) (by positivity)
      _ = C1 ^ (1 / ρ) * (1 + |(val f z : ℝ)|) ^ (1 / ρ) := Real.mul_rpow hcomapImpl.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  · intro N B hN hB T hTm
    have hcnt := finsuppLeCard f lam μ a κ c e CsImpl B N k hl hl1Impl hκ hSlice_5 he hB (by linarith) realInProof_88
      (fun u v h1 h2 => (hT u v h1 h2).2) hCs T (by
        intro z hz
        obtain ⟨hCoeffMemS, -, integerInProof_16, hSlice_6, hSlice_7⟩ := hTm z hz
        simp only [TopIdentitySignIdentityCondition, Set.mem_ofPred_eq, Rat.cast_intCast] at hCoeffMemS
        rw [aevalIdentity_876] at integerInProof_16
        exact ⟨hCoeffMemS.1, hCoeffMemS.2, hSlice_6, hSlice_7, integerInProof_16⟩)
    have hNdImpl : 0 ≤ N ^ (1 - δ) := Real.rpow_nonneg (by linarith) _
    rcases T.eq_empty_or_nonempty with hTe | ⟨z, hz⟩
    · rw [hTe, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (le_max_of_le_right (Real.rpow_nonneg hcomapImpl.le _)) hNdImpl
    · obtain ⟨hCoeffMemS, hHsizeIdentity_2, integerInProof_16, hBBound_8, -⟩ := hTm z hz
      have hBN : B ^ ρ ≤ C1 * N := by
        calc B ^ ρ ≤ (z.2 : ℝ) ^ ρ := Real.rpow_le_rpow (by linarith) hBBound_8 kInProof.le
          _ ≤ C1 * |(val f z : ℝ)| := carrierInProof_15 z hCoeffMemS hHsizeIdentity_2
          _ ≤ C1 * N := mul_le_mul_of_nonneg_left integerInProof_16 hcomapImpl.le
      have := sqrtBound_3 lam μ ρ e CsImpl C1 sqrtBoundCard B N T.card k hk0Impl hl hMulLeD hρ he hValueNonneg_74 hcomapImpl
        (by linarith) hB hN hBN hcnt.1 hcnt.2
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNdImpl)

end Arithmetic.Deduction.BinaryValues
