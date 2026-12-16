module

public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology NumberField


theorem tendstoGtRexp_2 {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t * rexp (-a * t)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop ha)).const_mul a⁻¹
  rw [mul_zero] at h
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, id, pow_one, neg_mul]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

theorem tendstoGtRexp {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => rexp (-a * t)) atTop (𝓝 0) := by
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).congr
    fun t => ?_
  simp only [Function.comp_apply, id, neg_mul]

theorem atTopLeRexp_3 {𝒬 : Set ℕ} (h : AtTopIccCondition 𝒬) {A η σ : ℝ} (hA : 0 < A) (hη : 0 < η)
    (hσ : 0 < σ) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, ∃ q ∈ 𝒬, ∃ q' ∈ 𝒬,
      rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) ∧ rexp (A * t) ≤ q' ∧ (q' : ℝ) ≤ rexp (B * t) ∧
        rexp (-σ * t) ≤ Real.log ((q' : ℝ) / q) ∧ Real.log ((q' : ℝ) / q) ≤ η := by
  classical
  obtain ⟨B, c, hc, hab⟩ := h A hA
  refine ⟨B, ?_⟩
  have finsuppSingle_53 : ∀ᶠ t : ℝ in atTop,
      (|B| / η * t + 1) * (2 * rexp (-σ * t) + rexp (-A * t)) < c := by
    have hlim := (((tendstoGtRexp_2 hσ).const_mul 2).add
      (tendstoGtRexp_2 hA)).const_mul (|B| / η) |>.add
      (((tendstoGtRexp hσ).const_mul 2).add (tendstoGtRexp hA))
    simp only [mul_zero, add_zero] at hlim
    exact (hlim.congr fun t => by ring).eventually (gt_mem_nhds hc)
  filter_upwards [tendsto_exp_atTop.eventually hab, finsuppSingle_53, eventually_ge_atTop (0 : ℝ)]
    with t hsum hlt ht0Impl
  rw [← Real.exp_mul, ← Real.exp_mul] at hsum
  by_contra hno
  push Not at hno
  set ρ := rexp (-σ * t) with hρ
  have kInProof : 0 < ρ := Real.exp_pos _
  have algebraMapInProof_148 : ρ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set kf : ℕ → ℕ := fun q => ⌊Real.log q / η⌋₊ with hkf
  have hmem : ∀ q ∈ (Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬),
      rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) ∧ q ∈ 𝒬 := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    refine ⟨?_, ?_, hq.2⟩
    · rw [mul_comm]
      exact Nat.ceil_le.mp hq.1.1
    · rw [mul_comm]
      exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hq.1.2
  have hmaps : ∀ q ∈ (Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬),
      kf q ∈ Finset.range (⌊|B| * t / η⌋₊ + 1) := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := hmem q hq
    have hq0Impl : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) h1
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.floor_le_floor ?_
    have differentiableOnEqExp : Real.log q ≤ B * t := by
      rw [← Real.log_exp (B * t)]
      exact Real.log_le_log hq0Impl h2
    have hBt : B * t ≤ |B| * t := mul_le_mul_of_nonneg_right (le_abs_self B) ht0Impl
    exact div_le_div_of_nonneg_right (differentiableOnEqExp.trans hBt) hη.le
  have hSLeUniv : ∀ k : ℕ,
      ∑ q ∈ ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
          (fun q => kf q = k), (1 : ℝ) / q ≤ 2 * ρ + rexp (-A * t) := by
    intro k
    set G := ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
      (fun q => kf q = k) with hG
    rcases G.eq_empty_or_nonempty with hG0Impl | hNeInProof
    · rw [hG0Impl, Finset.sum_empty]
      positivity
    set m := G.min' hNeInProof with hm
    have realInProof_59 : m ∈ G := Finset.min'_mem G hNeInProof
    have isHomogeneousGt := (Finset.mem_filter.mp realInProof_59).1
    obtain ⟨hm1, -, hMLeIntermediateField⟩ := hmem m isHomogeneousGt
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (Real.exp_pos _) hm1
    have hle : ∀ q ∈ G, m ≤ q ∧ q ≤ ⌊(m : ℝ) * rexp ρ⌋₊ := by
      intro q hQBound_3
      have hCardIdentity_5 := (Finset.mem_filter.mp hQBound_3).1
      have hEquivIdentity_2 := (Finset.mem_filter.mp hQBound_3).2
      have hmkImpl := (Finset.mem_filter.mp realInProof_59).2
      obtain ⟨hq1Impl, hq2Impl, hqQ⟩ := hmem q hCardIdentity_5
      have hmqImpl : m ≤ q := Finset.min'_le G q hQBound_3
      refine ⟨hmqImpl, ?_⟩
      by_contra hgt
      push Not at hgt
      have hq0Impl : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) hq1Impl
      have hlt' : (m : ℝ) * rexp ρ < q := (Nat.floor_lt (by positivity)).mp hgt
      have logInProof_153 : 0 ≤ Real.log m := Real.log_nonneg (by
        have : (1 : ℝ) ≤ rexp (A * t) := Real.one_le_exp (by positivity)
        linarith)
      have logInProof_150 : 0 ≤ Real.log q := Real.log_nonneg (by
        have : (1 : ℝ) ≤ rexp (A * t) := Real.one_le_exp (by positivity)
        linarith)
      have hMinEqHalfLtSelf : ρ < Real.log ((q : ℝ) / m) := by
        rw [Real.lt_log_iff_exp_lt (div_pos hq0Impl hm0), lt_div_iff₀ hm0, mul_comm]
        exact hlt'
      have existsCongr : Real.log ((q : ℝ) / m) < η := by
        rw [Real.log_div hq0Impl.ne' hm0.ne']
        have e1 := (Nat.floor_eq_iff (div_nonneg logInProof_150 hη.le)).mp hEquivIdentity_2
        have e2 := (Nat.floor_eq_iff (div_nonneg logInProof_153 hη.le)).mp hmkImpl
        have : Real.log q / η - Real.log m / η < 1 := by linarith [e1.2, e2.1]
        rw [← sub_div, div_lt_one hη] at this
        exact this
      have := hno m hMLeIntermediateField q hqQ hm1 (by linarith [(hmem m isHomogeneousGt).2.1]) hq1Impl hq2Impl hMinEqHalfLtSelf.le
      linarith
    calc ∑ q ∈ G, (1 : ℝ) / q ≤ ∑ q ∈ G, (1 : ℝ) / m := by
          refine Finset.sum_le_sum fun q hq => ?_
          exact one_div_le_one_div_of_le hm0 (by exact_mod_cast (hle q hq).1)
      _ = G.card / m := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (Finset.Icc m ⌊(m : ℝ) * rexp ρ⌋₊).card / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          exact_mod_cast Finset.card_le_card fun q hq =>
            Finset.mem_Icc.mpr (hle q hq)
      _ ≤ ((m : ℝ) * rexp ρ + 1 - m) / m := by
          refine div_le_div_of_nonneg_right ?_ hm0.le
          have hRexpEqBy_6 : m ≤ ⌊(m : ℝ) * rexp ρ⌋₊ + 1 := by
            have := (hle m realInProof_59).2
            omega
          rw [Nat.card_Icc, Nat.cast_sub hRexpEqBy_6, Nat.cast_add, Nat.cast_one]
          have := Nat.floor_le (by positivity : (0 : ℝ) ≤ m * rexp ρ)
          linarith
      _ = (rexp ρ - 1) + 1 / m := by field_simp; ring
      _ ≤ 2 * ρ + rexp (-A * t) := by
          have h1 : rexp ρ - 1 ≤ 2 * ρ := by
            have := Real.abs_exp_sub_one_le (x := ρ) (by rw [abs_of_pos kInProof]; exact algebraMapInProof_148)
            rw [abs_of_pos kInProof] at this
            exact (le_abs_self _).trans this
          have h2 : 1 / (m : ℝ) ≤ rexp (-A * t) := by
            rw [neg_mul, Real.exp_neg, ← one_div]
            exact one_div_le_one_div_of_le (Real.exp_pos _) hm1
          linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at hsum
  have coeffInProof_52 : ∑ k ∈ Finset.range (⌊|B| * t / η⌋₊ + 1),
      ∑ q ∈ ((Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊).filter (· ∈ 𝒬)).filter
          (fun q => kf q = k), (1 : ℝ) / q ≤
      (|B| / η * t + 1) * (2 * ρ + rexp (-A * t)) := by
    refine (Finset.sum_le_sum fun k _ => hSLeUniv k).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ |B| * t / η)
    push_cast
    have e : |B| * t / η = |B| / η * t := by ring
    linarith
  linarith

theorem AtTopIccCondition.atTopLeRexp_2 {𝒬 : Set ℕ} (h : AtTopIccCondition 𝒬) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, ∀ᶠ t : ℝ in atTop, ∃ q ∈ 𝒬, rexp (A * t) ≤ q ∧ (q : ℝ) ≤ rexp (B * t) := by
  classical
  obtain ⟨B, c, hc, hab⟩ := h A hA
  refine ⟨B, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hab] with t hsum
  rw [← Real.exp_mul, ← Real.exp_mul] at hsum
  have hNeInProof : ∑ q ∈ Finset.Icc ⌈rexp (t * A)⌉₊ ⌊rexp (t * B)⌋₊ with q ∈ 𝒬, (1 : ℝ) / q ≠ 0 :=
    (lt_of_lt_of_le hc hsum).ne'
  obtain ⟨q, hq, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeInProof
  rw [Finset.mem_filter, Finset.mem_Icc] at hq
  refine ⟨q, hq.2, ?_, ?_⟩
  · rw [mul_comm]
    exact Nat.ceil_le.mp hq.1.1
  · rw [mul_comm]
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hq.1.2

end ZeroFreeHalfPlane
