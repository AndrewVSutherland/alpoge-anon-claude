import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

theorem taylorLeNorm (p : ℂ[X]) (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (j : ℕ) :
    ‖(taylor c p).coeff j‖ * ρ ^ j ≤ algebraicIndependentIdentity (fun z : ℂ => ‖z‖) p c ρ := by
  show ‖(taylor c p).coeff j‖ * ρ ^ j ≤ ⨆ k, ‖(taylor c p).coeff k‖ * ρ ^ k
  refine le_ciSup (f := fun k => ‖(taylor c p).coeff k‖ * ρ ^ k) ?_ j
  refine ⟨∑ k ∈ Finset.range ((taylor c p).natDegree + 1), ‖(taylor c p).coeff k‖ * ρ ^ k, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k ≤ (taylor c p).natDegree
  · exact Finset.single_le_sum (f := fun k => ‖(taylor c p).coeff k‖ * ρ ^ k)
      (fun k _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · simp only [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hk), norm_zero, zero_mul]
    exact Finset.sum_nonneg fun k _ => by positivity

theorem maxBound_78 {ι : Type*} (S : Finset ι) (d : ι → ℝ) {d0 ρ : ℝ} (hd0Impl : 0 < d0)
    (hρ : 0 ≤ ρ) (hP : ∀ l ∈ S, d l ≤ ρ → d l ≤ d0) (hnPImpl : ∀ l ∈ S, ¬ d l ≤ ρ → d0 ≤ d l) :
    (∏ l ∈ S, max d0 (d l)) * (ρ / d0) ^ (S.filter fun l => d l ≤ ρ).card ≤
      ∏ l ∈ S, max ρ (d l) := by
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro l _
    have h0 : 0 ≤ max d0 (d l) := le_max_of_le_left hd0Impl.le
    split_ifs
    · exact mul_nonneg h0 (div_nonneg hρ hd0Impl.le)
    · rw [mul_one]; exact h0
  · intro l hl
    split_ifs with h
    · rw [max_eq_left (hP l hl h), mul_div_cancel₀ _ hd0Impl.ne']
      exact le_max_left _ _
    · rw [mul_one, max_eq_right (hnPImpl l hl h)]
      exact le_max_right _ _

theorem powLeMax_75 {ι : Type*} (S : Finset ι) (d : ι → ℝ) (m j : ℕ) {c A r R ρ : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hd : ∀ l ∈ S, r ≤ d l ∧ d l ≤ R) (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hc : 0 ≤ c) (hj : 1 ≤ j) (hjSImpl : j ≤ (S.card - 1) * m)
    (hAnalyticAtLeMax : ∀ analyticAtInProof ∈ S, c * d analyticAtInProof ^ j ≤ A * (∏ l ∈ S, max (d analyticAtInProof) (d l)) ^ m) :
    c * ρ ^ j ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ / r) (R / ρ)) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (S.filter fun l => d l ≤ ρ).card = n := ⟨_, rfl⟩
  have hPi : 0 ≤ (∏ l ∈ S, max ρ (d l)) ^ m :=
    pow_nonneg (Finset.prod_nonneg fun l _ => le_max_of_le_left hρ.le) m
  have core : ∀ analyticAtInProof ∈ S, (∀ l ∈ S, d l ≤ ρ → d l ≤ d analyticAtInProof) → (∀ l ∈ S, ¬ d l ≤ ρ → d analyticAtInProof ≤ d l) →
      c * d analyticAtInProof ^ j * (ρ / d analyticAtInProof) ^ (m * n) ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
    intro analyticAtInProof hAlgebraMapNeZero hP hnPImpl
    have hd0Impl : 0 < d analyticAtInProof := hr.trans_le (hd analyticAtInProof hAlgebraMapNeZero).1
    have key := maxBound_78 S d hd0Impl hρ.le hP hnPImpl
    rw [hn] at key
    have h1 : 0 ≤ (ρ / d analyticAtInProof) ^ (m * n) := by positivity
    calc c * d analyticAtInProof ^ j * (ρ / d analyticAtInProof) ^ (m * n)
        ≤ A * (∏ l ∈ S, max (d analyticAtInProof) (d l)) ^ m * (ρ / d analyticAtInProof) ^ (m * n) :=
          mul_le_mul_of_nonneg_right (hAnalyticAtLeMax analyticAtInProof hAlgebraMapNeZero) h1
      _ = A * ((∏ l ∈ S, max (d analyticAtInProof) (d l)) * (ρ / d analyticAtInProof) ^ n) ^ m := by
          rw [mul_pow, ← pow_mul, mul_comm n m, mul_assoc]
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
          apply mul_le_mul_of_nonneg_left _ hA
          apply pow_le_pow_left₀ _ key
          exact mul_nonneg (Finset.prod_nonneg fun l _ => le_max_of_le_left hd0Impl.le)
            (by positivity)
  have hsplit : ∀ analyticAtInProof : ι, d analyticAtInProof ≠ 0 → ρ ^ j = d analyticAtInProof ^ j * (ρ / d analyticAtInProof) ^ j := fun analyticAtInProof h => by
    rw [← mul_pow, mul_div_cancel₀ _ h]
  have hcard : 1 ≤ (S.card - 1) * m := hj.trans hjSImpl
  have isAbovePlace_4 : m * n ≤ j → ∃ l ∈ S, ρ < d l := by
    intro h
    by_contra hno
    have hValuationEqNotLt : ∀ l ∈ S, d l ≤ ρ := fun l hl => not_lt.1 fun h' => hno ⟨l, hl, h'⟩
    have hallImpl : (S.filter fun l => d l ≤ ρ) = S := Finset.filter_true_of_mem hValuationEqNotLt
    rw [hallImpl] at hn
    have hk : S.card - 1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hcard; omega
    have hk' : S.card = (S.card - 1) + 1 := by omega
    rw [← hn, hk'] at h
    have h2 := h.trans hjSImpl
    nlinarith
  rcases lt_or_ge (m * n) j with hlt | hgeImpl
  ·
    obtain ⟨l1, hl1Impl, hTaylor_2⟩ := isAbovePlace_4 hlt.le
    have hG : (S.filter fun l => ρ < d l).Nonempty := ⟨l1, Finset.mem_filter.2 ⟨hl1Impl, hTaylor_2⟩⟩
    obtain ⟨analyticAtInProof, hAnalyticAtExistsMinImage, hminImpl⟩ := Finset.exists_min_image _ d hG
    rw [Finset.mem_filter] at hAnalyticAtExistsMinImage
    have hd0Impl : 0 < d analyticAtInProof := hρ.trans hAnalyticAtExistsMinImage.2
    have hc0 := core analyticAtInProof hAnalyticAtExistsMinImage.1 (fun l _ h => h.trans hAnalyticAtExistsMinImage.2.le)
      (fun l hl h => hminImpl l (Finset.mem_filter.2 ⟨hl, not_le.1 h⟩))
    have ht0Impl : 0 ≤ ρ / d analyticAtInProof := by positivity
    have ht1Impl : ρ / d analyticAtInProof ≤ 1 := div_le_one_of_le₀ hAnalyticAtExistsMinImage.2.le hd0Impl.le
    have hR := (hd analyticAtInProof hAnalyticAtExistsMinImage.1).2
    have hM : ρ / d analyticAtInProof ≤ min 1 (min (ρ / r) (R / ρ)) :=
      le_min ht1Impl (le_min (div_le_div_of_nonneg_left hρ.le hr (hd analyticAtInProof hAnalyticAtExistsMinImage.1).1)
        ((div_le_div_iff₀ hd0Impl hρ).2 (by nlinarith [hAnalyticAtExistsMinImage.2, hR, hρ, hd0Impl])))
    calc c * ρ ^ j = c * d analyticAtInProof ^ j * (ρ / d analyticAtInProof) ^ j := by rw [hsplit analyticAtInProof hd0Impl.ne', mul_assoc]
      _ ≤ c * d analyticAtInProof ^ j * ((ρ / d analyticAtInProof) ^ (m * n) * (ρ / d analyticAtInProof)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← pow_succ]
          exact pow_le_pow_of_le_one ht0Impl ht1Impl hlt
      _ = c * d analyticAtInProof ^ j * (ρ / d analyticAtInProof) ^ (m * n) * (ρ / d analyticAtInProof) := by ring
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * (ρ / d analyticAtInProof) := mul_le_mul_of_nonneg_right hc0 ht0Impl
      _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ /          r) (R / ρ)) :=
          mul_le_mul_of_nonneg_left hM (mul_nonneg hA hPi)
  ·
    have hBall : (S.filter fun l => d l ≤ ρ).Nonempty := by
      rw [← Finset.card_pos, hn]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, mul_zero] at hgeImpl; omega
      · exact h0
    obtain ⟨analyticAtInProof, hAnalyticAtNeMapZero, hmax⟩ := Finset.exists_max_image _ d hBall
    have hAlgebraMapNeZero := Finset.mem_filter.1 hAnalyticAtNeMapZero
    have hd0Impl : 0 < d analyticAtInProof := hr.trans_le (hd analyticAtInProof hAlgebraMapNeZero.1).1
    have hc0 := core analyticAtInProof hAlgebraMapNeZero.1 (fun l hl h => hmax l (Finset.mem_filter.2 ⟨hl, h⟩))
      (fun l _ h => hAlgebraMapNeZero.2.trans (le_of_not_ge h))
    have ht1Impl : 1 ≤ ρ / d analyticAtInProof := (one_le_div₀ hd0Impl).2 hAlgebraMapNeZero.2
    have hrd := (hd analyticAtInProof hAlgebraMapNeZero.1).1
    rcases eq_or_lt_of_le hgeImpl with heq | hgt
    ·
      obtain ⟨l1, hl1Impl, hTaylor_2⟩ := isAbovePlace_4 heq.ge
      have hM : min 1 (min (ρ / r) (R / ρ)) = 1 :=
        min_eq_left (le_min ((one_le_div₀ hr).2 (hrd.trans hAlgebraMapNeZero.2))
          ((one_le_div₀ hρ).2 (hTaylor_2.le.trans (hd l1 hl1Impl).2)))
      calc c * ρ ^ j = c * d analyticAtInProof ^ j * (ρ / d analyticAtInProof) ^ (m * n) := by
            rw [hsplit analyticAtInProof hd0Impl.ne', mul_assoc, heq]
        _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := hc0
        _ = A * (∏ l ∈ S, max ρ (d l)) ^ m * min 1 (min (ρ / r) (R / ρ)) := by
            rw [hM, mul_one]
    ·
      have hM : d analyticAtInProof / ρ ≤ min 1 (min (ρ / r) (R / ρ)) :=
        le_min (div_le_one_of_le₀ hAlgebraMapNeZero.2 hρ.le)
          (le_min ((div_le_div_iff₀ hρ hr).2 (by nlinarith [hAlgebraMapNeZero.2, hrd, hr, hρ]))
            (div_le_div_of_nonneg_right (hd analyticAtInProof hAlgebraMapNeZero.1).2 hρ.le))
      have ht0Impl : 0 < ρ / d analyticAtInProof := by positivity
      have h2 : c * ρ ^ j * (ρ / d analyticAtInProof) ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := by
        calc c * ρ ^ j * (ρ / d analyticAtInProof) = c * d analyticAtInProof ^ j * (ρ / d analyticAtInProof) ^ (j + 1) := by
              rw [hsplit analyticAtInProof hd0Impl.ne', pow_succ]; ring
          _ ≤ c * d analyticAtInProof ^ j * (ρ / d analyticAtInProof) ^ (m * n) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1Impl hgt) (by positivity)
          _ ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m := hc0
      have h3 : c * ρ ^ j ≤ A * (∏ l ∈ S, max ρ (d l)) ^ m * (d analyticAtInProof / ρ) := by
        rw [← inv_div, ← div_eq_mul_inv, le_div_iff₀ ht0Impl]
        exact h2
      exact h3.trans (mul_le_mul_of_nonneg_left hM (mul_nonneg hA hPi))

theorem existsNeOfOneLtCardCardFin : ValuationConditionFilterCondition_2 := by
  intro s m b p A r R T i hs hm hLamMembership hdegImpl hpi hAnalyticAtLeMax valuationAlgebraMap_5
  have hr : 0 < r := hLamMembership.1
  obtain ⟨j0Impl, hj0⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
  have hd : ∀ l ∈ Finset.univ.erase i, r ≤ ‖b i - b l‖ ∧ ‖b i - b l‖ ≤ R :=
    fun l hl => hLamMembership.2 i l (Finset.ne_of_mem_erase hl)
  have hUnivEqMemErase : j0Impl ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hj0, Finset.mem_univ _⟩
  have hrR : r ≤ R := (hd j0Impl hUnivEqMemErase).1.trans (hd j0Impl hUnivEqMemErase).2
  have hAnalyticAtUniv : ∀ analyticAtInProof ∈ Finset.univ.erase i, ∀ k : ℕ,
      ‖(taylor (b i) p).coeff k‖ * ‖b i - b analyticAtInProof‖ ^ k ≤
        A * (∏ l ∈ Finset.univ.erase i, max ‖b i - b analyticAtInProof‖ ‖b i - b l‖) ^ m := by
    intro analyticAtInProof hAlgebraMapNeZero k
    have h := hAnalyticAtLeMax i analyticAtInProof (Finset.ne_of_mem_erase hAlgebraMapNeZero)
    simp only [one_mul] at h
    exact (taylorLeNorm p (b i) (norm_nonneg _) k).trans h
  have hA : 0 ≤ A := by
    have h := hAnalyticAtUniv j0Impl hUnivEqMemErase 0
    have hP : 0 < (∏ l ∈ Finset.univ.erase i, max ‖b i - b j0Impl‖ ‖b i - b l‖) ^ m :=
      pow_pos (Finset.prod_pos fun l _ => lt_max_of_lt_left (hr.trans_le (hd j0Impl hUnivEqMemErase).1)) m
    by_contra hneg
    have h2 := mul_neg_of_neg_of_pos (not_le.1 hneg) hP
    have h3 : 0 ≤ ‖(taylor (b i) p).coeff 0‖ * ‖b i - b j0Impl‖ ^ 0 := by positivity
    linarith
  have hNatDegreeEqCastNonneg : 0 ≤ min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) :=
    le_min zero_le_one (le_min (by positivity) (div_nonneg (hr.le.trans hrR) (norm_nonneg _)))
  have hprodImpl : (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m ≤
      2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
    have h1 : ∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖ ≤
        ∏ l ∈ Finset.univ.erase i, (2 * ‖T - b l‖) := by
      apply Finset.prod_le_prod₀ (fun l _ => le_max_of_le_left (norm_nonneg _))
      intro l _
      have h := valuationAlgebraMap_5 l
      have h' : ‖b i - b l‖ ≤ ‖b i - T‖ + ‖T - b l‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev (b i) T] at h'
      exact max_le (by linarith [norm_nonneg (T - b l)]) (by linarith)
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have h2 : (2 : ℝ) ^ (Finset.univ.erase i).card ≤ 2 ^ s := by
      apply pow_le_pow_right₀ one_le_two
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have hUnivIdentity_18 : 0 ≤ ∏ l ∈ Finset.univ.erase i, ‖T - b l‖ :=
      Finset.prod_nonneg fun l _ => by positivity
    calc (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m
        ≤ (2 ^ s * ∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
          apply pow_le_pow_left₀ (Finset.prod_nonneg fun l _ => le_max_of_le_left (norm_nonneg _))
          exact h1.trans (mul_le_mul_of_nonneg_right h2 hUnivIdentity_18)
      _ = 2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m := by
          rw [mul_pow, ← pow_mul]
  have hRHSImpl : 0 ≤ (s * m + 1) * 2 ^ (s * m) * A * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m *
      min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by
    have : 0 ≤ (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m :=
      pow_nonneg (Finset.prod_nonneg fun l _ => by positivity) m
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hA) this) hNatDegreeEqCastNonneg
  rcases eq_or_lt_of_le (norm_nonneg (T - b i)) with h0 | hρ
  · have hT : T = b i := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
    have : ‖p.eval T‖ = 0 := by rw [hT, hpi, norm_zero]
    rw [this]
    exact hRHSImpl
  have hPolynomialIntegral : (taylor (b i) p).natDegree ≤ (s - 2) * m := by
    rw [Polynomial.natDegree_taylor]; exact hdegImpl
  have heval : p.eval T = (taylor (b i) p).eval (T - b i) := by
    rw [Polynomial.taylor_eval, sub_add_cancel]
  have hB : 0 ≤ A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
      min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) :=
    mul_nonneg (mul_nonneg hA (pow_nonneg (Finset.prod_nonneg fun l _ =>
      le_max_of_le_left (norm_nonneg _)) m)) hNatDegreeEqCastNonneg
  have htermImpl : ∀ k ∈ Finset.range ((taylor (b i) p).natDegree + 1),
      ‖(taylor (b i) p).coeff k * (T - b i) ^ k‖ ≤
        A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
          min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by
    intro k hk
    rw [norm_mul, norm_pow]
    rcases Nat.eq_zero_or_pos k with hk0Impl | hk1Impl
    · rw [hk0Impl, Polynomial.taylor_coeff_zero, hpi, norm_zero, zero_mul]
      exact hB
    · have hkle : k ≤ ((Finset.univ.erase i).card - 1) * m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have h1 := Finset.mem_range.1 hk
        have h2 : s - 1 - 1 = s - 2 := by omega
        rw [h2]
        exact (Nat.le_of_lt_succ h1).trans hPolynomialIntegral
      exact powLeMax_75 (Finset.univ.erase i) (fun l => ‖b i - b l‖) m k hm hr hd hρ hA
        (norm_nonneg _) hk1Impl hkle (fun analyticAtInProof hAlgebraMapNeZero => hAnalyticAtUniv analyticAtInProof hAlgebraMapNeZero k)
  have hsum : ‖p.eval T‖ ≤ ((taylor (b i) p).natDegree + 1 : ℝ) *
      (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
        min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := by
    rw [heval, Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    have h := Finset.sum_le_card_nsmul _ _ _ htermImpl
    rw [Finset.card_range, nsmul_eq_mul] at h
    push_cast at h
    exact h
  have hcountImpl : ((taylor (b i) p).natDegree + 1 : ℝ) ≤ s * m + 1 := by
    have h1 : (taylor (b i) p).natDegree ≤ s * m :=
      hPolynomialIntegral.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    have h2 : ((taylor (b i) p).natDegree : ℝ) ≤ s * m := by exact_mod_cast h1
    linarith
  calc ‖p.eval T‖
      ≤ ((taylor (b i) p).natDegree + 1 : ℝ) *
          (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := hsum
    _ ≤ (s * m + 1) * (A * (∏ l ∈ Finset.univ.erase i, max ‖T - b i‖ ‖b i - b l‖) ^ m *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := mul_le_mul_of_nonneg_right hcountImpl hB
    _ ≤ (s * m + 1) * (A * (2 ^ (s * m) * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m) *
            min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodImpl hA) hNatDegreeEqCastNonneg
    _ = (s * m + 1) * 2 ^ (s * m) * A * (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m *
          min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖)) := by ring

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
