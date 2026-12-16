module
public import P.EffectiveHeightBounds.LinearRecurrences.ComputableCondition
public import P.EffectiveHeightBounds.LinearRecurrences.ConsInfinitePlace

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

private theorem univFilterIdentity_4 {n : ℕ} (e z : Fin n → ℂ) (R : ℝ) (m : ℕ) :
    arithmeticRoth_38 e z m = univFilter_7 e z R m +
      ∑ s ∈ Finset.univ.filter (fun s => ¬ ‖z s‖ = R), e s * z s ^ m := by
  unfold arithmeticRoth_38 univFilter_7
  rw [Finset.sum_filter_add_sum_filter_not]

private theorem hbConvLhsLt {a b : ℂ} (hb : b.im = 0) (hab : ‖a - b‖ < ‖b‖) :
    (0 < a.re ∧ 0 < b.re) ∨ (a.re < 0 ∧ b.re < 0) := by
  have hEigenvalues : b = (b.re : ℂ) := Complex.ext rfl (by simp [hb])
  have hb' : ‖b‖ = |b.re| := by
    conv_lhs => rw [hEigenvalues]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : |a.re - b.re| < |b.re| := by
    calc |a.re - b.re| = |(a - b).re| := by rw [Complex.sub_re]
      _ ≤ ‖a - b‖ := Complex.abs_re_le_norm _
      _ < ‖b‖ := hab
      _ = |b.re| := hb'
  rcases lt_trichotomy b.re 0 with h | h | h
  · rw [abs_of_neg h] at h1
    have := (abs_lt.mp h1).2
    exact Or.inr ⟨by linarith, h⟩
  · rw [h, abs_zero] at h1
    exact absurd h1 (not_lt.mpr (abs_nonneg _))
  · rw [abs_of_pos h] at h1
    have := (abs_lt.mp h1).1
    exact Or.inl ⟨by linarith, h⟩

private theorem unfoldOneLePowLe_2 (d h : ℕ) : 2 ≤ arithmeticRoth_25 d h := by
  unfold arithmeticRoth_25
  have := Nat.one_le_pow (d * (4 * h + 1)) 3 (by norm_num)
  omega

variable {K : Type} [Field K] [NumberField K]

private theorem univLeExp_2 (argumentInProof_4 : NumberFieldStarRingEndCondition_2) (placeCarrier_2 : NumberFieldCardCondition_7)
    (σ : K →+* ℂ) (τ : K →+* K) (hστ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) {n h : ℕ}
    (α e : Fin n → K) (hα0 : ∀ s, α s ≠ 0) (logHeightInProof_15 : ∀ s, formHeightInProof (α s) ≤ h)
    (formHeightInProof_11 : ∀ s, formHeightInProof (e s) ≤ h) {R : ℝ} (s₀ : Fin n) (hs₀ : ‖σ (α s₀)‖ = R)
    (hR : ∀ s, ‖σ (α s)‖ ≤ R) (m : ℕ) :
    ‖∑ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R), σ (e s) * σ (α s) ^ m‖ ≤
      n * (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
        ((1 - 1 / (arithmeticRoth_25 (Module.finrank ℚ K) h : ℝ)) * R) ^ m) := by
  have hG : (1 : ℝ) ≤ arithmeticRoth_25 (Module.finrank ℚ K) h := by
    exact_mod_cast Nat.le_of_succ_le (unfoldOneLePowLe_2 _ h)
  have hG0Impl : 0 ≤ 1 - 1 / (arithmeticRoth_25 (Module.finrank ℚ K) h : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hG
  have hR0Impl : 0 ≤ R := hs₀ ▸ norm_nonneg _
  have htermImpl : ∀ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R),
      ‖σ (e s) * σ (α s) ^ m‖ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * h) *
        ((1 - 1 / (arithmeticRoth_25 (Module.finrank ℚ K) h : ℝ)) * R) ^ m := by
    intro s hs
    have hs' : ¬ ‖σ (α s)‖ = R := (Finset.mem_filter.mp hs).2
    have hlt : ‖σ (α s)‖ < ‖σ (α s₀)‖ := hs₀ ▸ lt_of_le_of_ne (hR s) hs'
    have hMatrixBound := argumentInProof_4 K σ τ hστ (α s) (α s₀) h (hα0 s) (hα0 s₀) (logHeightInProof_15 s) (logHeightInProof_15 s₀) hlt
    rw [hs₀] at hMatrixBound
    rw [norm_mul, norm_pow]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) hMatrixBound m) (by positivity)
      (Real.exp_pos _).le
    exact ((placeCarrier_2 K).2.2.2.2.2 σ (e s)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (formHeightInProof_11 s) (Nat.cast_nonneg _)))
  have hcard : ((Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R)).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  calc _ ≤ ∑ s ∈ Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R), ‖σ (e s) * σ (α s) ^ m‖ :=
        norm_sum_le _ _
    _ ≤ (Finset.univ.filter (fun s => ¬ ‖σ (α s)‖ = R)).card •
          (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
            ((1 - 1 / (arithmeticRoth_25 (Module.finrank ℚ K) h : ℝ)) * R) ^ m) :=
        Finset.sum_le_card_nsmul _ _ _ htermImpl
    _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)

private theorem expLeUnivFilter (A : ℕ → ℕ → ℕ → ℕ → ℕ) (hunitInProof_7 : NumberFieldFormHeightCondition_2)
    (computableCondition_148 : ComputableCondition_9 A) (σ : K →+* ℂ) {n h D : ℕ} (α e : Fin n → K)
    (hα : ArithmeticRothCondition α) (he0 : ∀ s, e s ≠ 0) (logHeightInProof_15 : ∀ s, formHeightInProof (α s) ≤ h)
    (formHeightInProof_11 : ∀ s, formHeightInProof (e s) ≤ h) (hD : Real.log |(discr K : ℝ)| ≤ D) {R : ℝ}
    (s₀ : Fin n) (hs₀ : ‖σ (α s₀)‖ = R) (t A' : ℕ)
    (hA' : ∀ k ≤ n, A k 0 (Module.finrank ℚ K) t ≤ A') (m : ℕ)
    (hm : (A' : ℝ) * (1 + 2 * n * h + D) ≤ m) :
    R ^ m * Real.exp (-((Module.finrank ℚ K : ℝ) * h + m * ((n * h : ℝ) / (t + 1)))) ≤
      ‖univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R m‖ := by
  have hR0Impl : 0 ≤ R := hs₀ ▸ norm_nonneg _
  have hmem : s₀ ∈ Finset.univ.filter (fun s => ‖σ (α s)‖ = R) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩
  have hcard : 1 ≤ (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card :=
    Finset.card_pos.mpr ⟨s₀, hmem⟩
  have hCardEqCardLeUniv_3 : (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  rcases Nat.lt_or_ge 1 (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card with h2 | h1
  ·
    obtain ⟨ι, hι, hsum, i₀, hi₀⟩ : ∃ ι : Fin (Finset.univ.filter
        (fun s => ‖σ (α s)‖ = R)).card → Fin n, Function.Injective ι ∧
        (∀ f : Fin n → ℂ, ∑ j, f (ι j) = ∑ s ∈ Finset.univ.filter
          (fun s => ‖σ (α s)‖ = R), f s) ∧ ∃ i₀, ι i₀ = s₀ := by
      refine ⟨fun j => ((Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).equivFin.symm j : Fin n),
        fun i j hij => (Finset.equivFin _).symm.injective (Subtype.ext hij), fun f => ?_,
        (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).equivFin ⟨s₀, hmem⟩, by simp⟩
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)) f]
      exact Equiv.sum_comp (Finset.equivFin _).symm (fun x => f x.1)
    have hnr : ArithmeticRothCondition (fun j => α (ι j)) :=
      ⟨fun j => hα.1 _, fun i j hij => hα.2 _ _ (hι.ne hij)⟩
    have hdegImpl : ∀ j, (Polynomial.C (e (ι j))).natDegree ≤ 0 :=
      fun j => (Polynomial.natDegree_C _).le
    have hP : ∀ j, formHeight (fun i : Fin (0 + 1) => (Polynomial.C (e (ι j))).coeff i) =
        formHeightInProof (e (ι j)) := by
      intro j
      unfold formHeightInProof
      congr 1
      funext i
      fin_cases i
      simp
    have hUnivFilter_2 : ∀ x : Fin (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card → K,
        (∀ j, formHeightInProof (x j) ≤ h) → ∑ j, formHeightInProof (x j) ≤ n * h := by
      intro x hx
      calc ∑ j, formHeightInProof (x j) ≤ ∑ _j : Fin (Finset.univ.filter
            (fun s => ‖σ (α s)‖ = R)).card, (h : ℝ) := Finset.sum_le_sum fun j _ => hx j
        _ = (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card * h := by simp
        _ ≤ n * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hCardEqCardLeUniv_3) (Nat.cast_nonneg _)
    obtain ⟨hF, hg⟩ := hunitInProof_7 K _ (fun j => α (ι j))
    have hCoeffNeMemSupportIff_2 := hF.trans (hUnivFilter_2 _ fun j => logHeightInProof_15 _)
    have hrec : formHeightCoeff 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) =
        formHeight (fun j => α (ι j)) + ∑ j, formHeightInProof (e (ι j)) := by
      unfold formHeightCoeff
      congr 1
      exact Finset.sum_congr rfl fun j _ => hP j
    have hFieldTermLeMul : (A (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card 0
        (Module.finrank ℚ K) t : ℝ) *
          (1 + formHeightCoeff 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) +
            Real.log |(discr K : ℝ)|) ≤ m := by
      have hX : 1 + formHeightCoeff 0 (fun j => α (ι j)) (fun j => Polynomial.C (e (ι j))) +
          Real.log |(discr K : ℝ)| ≤ 1 + 2 * n * h + D := by
        rw [hrec]
        linarith [hUnivFilter_2 _ fun j => formHeightInProof_11 (ι j)]
      calc _ ≤ (A (Finset.univ.filter (fun s => ‖σ (α s)‖ = R)).card 0 (Module.finrank ℚ K) t : ℝ) *
            (1 + 2 * n * h + D) :=
            mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
        _ ≤ (A' : ℝ) * (1 + 2 * n * h + D) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hA' _ hCardEqCardLeUniv_3) (by positivity)
        _ ≤ m := hm
    have hOneLeMul_4 := computableCondition_148 _ 0 (Module.finrank ℚ K) t h2 K rfl (fun j => α (ι j))
      (fun j => Polynomial.C (e (ι j))) hnr hdegImpl m hFieldTermLeMul (InfinitePlace.mk σ) i₀
      (by rw [Polynomial.eval_C]; exact he0 _)
    have hV : ∑ j, σ (e (ι j)) * σ (α (ι j)) ^ m =
        univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R m := by
      unfold univFilter_7
      exact hsum fun s => σ (e s) * σ (α s) ^ m
    simp only [InfinitePlace.apply, Polynomial.eval_C, map_sum, map_mul, map_pow] at hOneLeMul_4
    rw [hV, hi₀, hs₀] at hOneLeMul_4
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hR0Impl _)) hOneLeMul_4
    have hgn : affineHeight (fun j => α (ι j)) ≤ n * h := hg.trans hCoeffNeMemSupportIff_2
    have h3 : 1 / ((t : ℝ) + 1) * m * affineHeight (fun j => α (ι j)) ≤ 1 / ((t : ℝ) + 1) * m * (n * h) :=
      mul_le_mul_of_nonneg_left hgn (by positivity)
    have h4 : 1 / ((t : ℝ) + 1) * m * (n * h) = m * ((n * h : ℝ) / (t + 1)) := by ring
    have h5 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * h := by positivity
    linarith
  ·
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (le_antisymm h1 hcard)
    have hasImpl : a = s₀ := by
      rw [ha] at hmem
      exact (Finset.mem_singleton.mp hmem).symm
    subst hasImpl
    have hV : univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R m = σ (e a) * σ (α a) ^ m := by
      unfold univFilter_7
      rw [ha, Finset.sum_singleton]
    rw [hV, norm_mul, norm_pow, hs₀, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR0Impl _)
    refine le_trans (Real.exp_le_exp.mpr ?_) (consInfinitePlace K σ (e a) (he0 a))
    have h3 : (Module.finrank ℚ K : ℝ) * formHeight ![e a] ≤ (Module.finrank ℚ K : ℝ) * h :=
      mul_le_mul_of_nonneg_left (formHeightInProof_11 a) (Nat.cast_nonneg _)
    have h4 : (0 : ℝ) ≤ m * ((n * h : ℝ) / (t + 1)) := by positivity
    linarith

theorem injectiveHij : ComputableConditionCondition_9 := by
  intro A argumentInProof_4 argumentInProof_20 placeCarrier_2 hunitInProof_7 computableCondition_148 K _ _ σ τ hστ n h D α e hα he0 logHeightInProof_15 formHeightInProof_11 hD hE R filterInProof_59 factorialInProof_189
    m hm
  obtain ⟨s₀, hs₀⟩ := filterInProof_59
  have hz : Function.Injective fun s => σ (α s) := by
    intro i j hij
    by_contra hNeInProof
    have hij' : α i = α j := σ.injective hij
    apply hα.2 i j hNeInProof 1 one_pos
    rw [hij', div_self (hα.1 j), one_pow]
  have hFilter_3 := argumentInProof_20 n _ _ hz hE R m
  refine ⟨hFilter_3, ?_⟩
  apply hbConvLhsLt hFilter_3
  rw [univFilterIdentity_4 _ _ R m, add_sub_cancel_left]
  have hR0Impl : 0 < R := hs₀ ▸ norm_pos_iff.mpr ((map_ne_zero σ).mpr (hα.1 s₀))
  have encodeInProof_9 := unfoldOneLePowLe_2 (Module.finrank ℚ K) h
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = arithmeticRoth_25 (Module.finrank ℚ K) h := ⟨_, rfl⟩
  have hG2Impl : 2 ≤ G := by rw [hGdef]; exact_mod_cast encodeInProof_9
  have hA' : ∀ k ≤ n, A k 0 (Module.finrank ℚ K)
      (2 * arithmeticRoth_25 (Module.finrank ℚ K) h * n * h) ≤ (Finset.range (n + 1)).sup
        (fun n' => A n' 0 (Module.finrank ℚ K)
          (2 * arithmeticRoth_25 (Module.finrank ℚ K) h * n * h)) :=
    fun k hk => Finset.le_sup (f := fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * arithmeticRoth_25 (Module.finrank ℚ K) h * n * h))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hm1 : (Finset.range (n + 1)).sup (fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * arithmeticRoth_25 (Module.finrank ℚ K) h * n * h)) * (1 + 2 * n * h + D) ≤ m :=
    le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hm
  have hm2Impl : 2 * arithmeticRoth_25 (Module.finrank ℚ K) h * (n + 2 * Module.finrank ℚ K * h) + 1
      ≤ m := le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 1) hm
  set S := (Finset.range (n + 1)).sup (fun n' => A n' 0 (Module.finrank ℚ K)
      (2 * arithmeticRoth_25 (Module.finrank ℚ K) h * n * h)) with hS
  clear_value S
  have hAddEqBy_165 : (S : ℝ) * (1 + 2 * n * h + D) ≤ m := by
    exact_mod_cast hm1
  have hFinrankEqBy_30 : 2 * G * (n + 2 * (Module.finrank ℚ K : ℝ) * h) + 1 ≤ m := by
    rw [hGdef]
    exact_mod_cast hm2Impl
  have hlowImpl := expLeUnivFilter A hunitInProof_7 computableCondition_148 σ α e hα he0 logHeightInProof_15 formHeightInProof_11 hD s₀ hs₀ _ _ hA' m hAddEqBy_165
  have hupImpl := univLeExp_2 argumentInProof_4 placeCarrier_2 σ τ hστ α e hα.1 logHeightInProof_15 formHeightInProof_11 s₀ hs₀ factorialInProof_189 m
  rw [← hGdef] at hupImpl
  have ht : (((2 * arithmeticRoth_25 (Module.finrank ℚ K) h * n * h : ℕ) : ℝ)) = 2 * G * n * h := by
    rw [hGdef]
    push_cast
    ring
  rw [ht] at hlowImpl
  refine lt_of_le_of_lt hupImpl (lt_of_lt_of_le ?_ hlowImpl)
  have hG0Impl : 0 < G := by linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := Fin.pos s₀
    exact_mod_cast this
  have hq : (n * h : ℝ) / (2 * G * n * h + 1) ≤ 1 / (2 * G) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hmqImpl : (m : ℝ) * ((n * h : ℝ) / (2 * G * n * h + 1)) ≤ m / (2 * G) := by
    calc (m : ℝ) * ((n * h : ℝ) / (2 * G * n * h + 1)) ≤ m * (1 / (2 * G)) :=
          mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
      _ = m / (2 * G) := by ring
  have realInProof_59 : (n : ℝ) + 2 * ((Module.finrank ℚ K : ℝ) * h) < m / (2 * G) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hExpBound_9 : (m : ℝ) / G = m / (2 * G) + m / (2 * G) := by
    field_simp
    ring
  have hkeyImpl : (n : ℝ) + (Module.finrank ℚ K : ℝ) * h - m / G <
      -((Module.finrank ℚ K : ℝ) * h + m * ((n * h : ℝ) / (2 * G * n * h + 1))) := by
    linarith
  have hLeTransIdentity_5 : 0 ≤ 1 - 1 / G := by
    rw [sub_nonneg, div_le_one hG0Impl]
    linarith
  have hpowImpl : (1 - 1 / G) ^ m ≤ Real.exp (-(m / G)) := by
    calc (1 - 1 / G) ^ m ≤ Real.exp (-(1 / G)) ^ m :=
          pow_le_pow_left₀ hLeTransIdentity_5 (Real.one_sub_le_exp_neg _) m
      _ = Real.exp (-(m / G)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  calc (n : ℝ) * (Real.exp ((Module.finrank ℚ K : ℝ) * h) * ((1 - 1 / G) * R) ^ m)
      ≤ Real.exp n * (Real.exp ((Module.finrank ℚ K : ℝ) * h) *
          (Real.exp (-(m / G)) * R ^ m)) := by
        rw [mul_pow]
        refine mul_le_mul hn (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpowImpl (pow_nonneg hR0Impl.le _)) (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
    _ = R ^ m * Real.exp (n + (Module.finrank ℚ K : ℝ) * h - m / G) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
        ring
    _ < R ^ m * Real.exp (-((Module.finrank ℚ K : ℝ) * h +
          m * ((n * h : ℝ) / (2 * G * n * h + 1)))) :=
        mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hkeyImpl) (pow_pos hR0Impl m)

end Arithmetic.Roth.Subspace
