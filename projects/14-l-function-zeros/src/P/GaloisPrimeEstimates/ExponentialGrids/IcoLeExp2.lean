module
public import P.GaloisPrimeEstimates.ExponentialGrids.MaxMin

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.IcoEqEmptyOfLeCompDivTheory

variable {e : ℝ → ℝ} {η h : ℝ}

theorem mulBoundInProof_510 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) : η / (50 * h) ≤ iccExp e η h := by
  set m : ℕ := ⌊η / (9 * h)⌋₊ with hm
  have hX : 500 ≤ η / h := by
    rw [le_div_iff₀ hh]
    nlinarith
  have hm1 : η / (9 * h) - 1 < m := by
    have := Nat.lt_floor_add_one (η / (9 * h))
    linarith
  have hm2Impl : (m : ℝ) ≤ η / (9 * h) := Nat.floor_le (by positivity)
  have hLogEqMulNonneg_7 : m ≤ icc_2 η h := by
    unfold icc_2
    have : η / (9 * h) ≤ η / h := by
      apply div_le_div_of_nonneg_left hη.le hh (by linarith)
    exact_mod_cast (hm2Impl.trans this).trans (Nat.le_ceil _)
  have hsub : Finset.Icc (-(m : ℤ)) m ⊆ Finset.Icc (-(icc_2 η h : ℤ)) (icc_2 η h) := by
    intro r hr
    simp only [Finset.mem_Icc] at hr ⊢
    have : (m : ℤ) ≤ icc_2 η h := by exact_mod_cast hLogEqMulNonneg_7
    constructor <;> linarith [hr.1, hr.2]
  have hlowImpl : ∀ r ∈ Finset.Icc (-(m : ℤ)) m, (1 / 8 : ℝ) ≤ expInProof_49 e h r := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hr' : |(r : ℝ) * h| ≤ η / 9 := by
      have h1 : |(r : ℝ)| ≤ m := by
        rw [abs_le]; constructor <;> [exact_mod_cast (by linarith [hr.1] : -(m : ℤ) ≤ r); exact_mod_cast hr.2]
      rw [abs_mul, abs_of_pos hh]
      calc |(r : ℝ)| * h ≤ m * h := by gcongr
        _ ≤ η / (9 * h) * h := by gcongr
        _ = η / 9 := by field_simp
    apply he.low
    have hq := Real.abs_exp_sub_one_sub_id_le (x := (r : ℝ) * h) (by linarith [hr'])
    have hx2 : ((r : ℝ) * h) ^ 2 ≤ (η / 9) ^ 2 := by
      rw [← sq_abs]; gcongr
    rw [abs_le] at hq hr'
    constructor
    · have := Real.add_one_le_exp ((r : ℝ) * h)
      linarith
    · nlinarith
  have hcard : ((Finset.Icc (-(m : ℤ)) m).card : ℝ) = 2 * m + 1 := by
    rw [Int.card_Icc]
    have : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rw [this]; push_cast; ring
  calc η / (50 * h) ≤ (1 / 8 : ℝ) * (2 * m + 1) := by
        have e1 : η / (50 * h) = (η / h) / 50 := by field_simp
        have e2 : η / (9 * h) = (η / h) / 9 := by field_simp
        rw [e1]; rw [e2] at hm1
        nlinarith
    _ = ∑ _r ∈ Finset.Icc (-(m : ℤ)) m, (1 / 8 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    _ ≤ ∑ r ∈ Finset.Icc (-(m : ℤ)) m, expInProof_49 e h r := Finset.sum_le_sum hlowImpl
    _ ≤ iccExp e η h := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => he.nonneg _

theorem icoLeExp_5 (hh : 0 < h) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, Real.exp (j * h) ≤ Real.exp (j₂ * h) / h := by
  rcases le_or_gt j₂ j₁ with hj | hj
  · rw [Finset.Ico_eq_empty_of_le hj, Finset.sum_empty]; positivity
  obtain ⟨n, hn⟩ : ∃ n : ℕ, j₂ = j₁ + n := ⟨(j₂ - j₁).toNat, by omega⟩
  have himgImpl : Finset.Ico j₁ j₂ = (Finset.range n).image fun i : ℕ => j₁ + (i : ℤ) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(j - j₁).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  have htermImpl : ∀ i : ℕ, Real.exp (((j₁ + (i : ℤ) : ℤ) : ℝ) * h) = Real.exp (j₁ * h) * Real.exp h ^ i := by
    intro i
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    push_cast; ring_nf
  rw [himgImpl, Finset.sum_image (fun a _ b _ hab => by simpa using hab)]
  simp_rw [htermImpl, ← Finset.mul_sum]
  have hr : 1 + h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
  have hr1 : Real.exp h ≠ 1 := by linarith
  rw [geom_sum_eq hr1]
  have htop : Real.exp (j₂ * h) = Real.exp (j₁ * h) * Real.exp h ^ n := by
    rw [hn, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  rw [htop, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hpowImpl : 0 ≤ Real.exp h ^ n := by positivity
  calc (Real.exp h ^ n - 1) / (Real.exp h - 1) ≤ Real.exp h ^ n / (Real.exp h - 1) := by
        gcongr; · linarith
        · linarith
    _ ≤ Real.exp h ^ n / h := by
        apply div_le_div_of_nonneg_left hpowImpl hh (by linarith)

theorem subLtAdd (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {x y : ℝ} (hxy : y ≤ x) (hyx : x ≤ y * Real.exp h) (hNeInProof : e x ≠ 0 ∨ e y ≠ 0) :
    1 - η / 4 < x ∧ x < 6 / 5 ∧ y < 1 + η / 2 := by
  have hh1Impl : h ≤ 1 / 2500 := by nlinarith
  have hexpImpl : Real.exp h ≤ 1 + 2 * h := by
    have := Real.abs_exp_sub_one_le (x := h) (by rw [abs_of_pos hh]; linarith)
    rw [abs_le, abs_of_pos hh] at this
    linarith [this.2]
  rcases hNeInProof with hx | hy
  · have := he.supp x hx
    exact ⟨this.1, by linarith [this.2], by linarith [this.2]⟩
  · have := he.supp y hy
    refine ⟨by linarith [this.1], ?_, this.2⟩
    have hy0 : 0 ≤ y := by linarith [this.1]
    calc x ≤ y * Real.exp h := hyx
      _ ≤ (1 + η / 2) * (1 + 2 * h) := mul_le_mul this.2.le hexpImpl (Real.exp_pos _).le (by linarith)
      _ < 6 / 5 := by nlinarith

theorem expBound_245 {β μ : ℝ} (hβ : 0 < β) {t j : ℤ}
    (hμ : μ ∈ Set.Icc (β * Real.exp (t * h)) (β * Real.exp ((t + 1) * h))) :
    Real.exp (((t - j : ℤ) : ℝ) * h) ≤ μ / (β * Real.exp (j * h)) ∧
      μ / (β * Real.exp (j * h)) ≤ Real.exp (((t - j : ℤ) : ℝ) * h) * Real.exp h := by
  have hc : 0 < β * Real.exp (j * h) := by positivity
  have e1 : Real.exp (((t - j : ℤ) : ℝ) * h) * (β * Real.exp (j * h)) = β * Real.exp (t * h) := by
    calc Real.exp (((t - j : ℤ) : ℝ) * h) * (β * Real.exp (j * h))
        = β * Real.exp (((t - j : ℤ) : ℝ) * h + j * h) := by rw [Real.exp_add]; ring
      _ = β * Real.exp (t * h) := by congr 2; push_cast; ring
  have e2 : Real.exp (((t - j : ℤ) : ℝ) * h) * Real.exp h * (β * Real.exp (j * h)) =
      β * Real.exp ((t + 1) * h) := by
    calc Real.exp (((t - j : ℤ) : ℝ) * h) * Real.exp h * (β * Real.exp (j * h))
        = β * Real.exp (((t - j : ℤ) : ℝ) * h + h + j * h) := by rw [Real.exp_add, Real.exp_add]; ring
      _ = β * Real.exp ((t + 1) * h) := by congr 2; push_cast; ring
  constructor
  · rw [le_div_iff₀ hc, e1]; exact hμ.1
  · rw [div_le_iff₀ hc, e2]; exact hμ.2

theorem expExpBound (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β μ : ℝ} (hβ : 0 < β) {t j : ℤ}
    (hμ : μ ∈ Set.Icc (β * Real.exp (t * h)) (β * Real.exp ((t + 1) * h))) :
    |e (μ / (β * Real.exp (j * h))) - expInProof_49 e h (t - j)| ≤ 5 * h / η := by
  obtain ⟨hxy, hyx⟩ := expBound_245 (h := h) hβ hμ
  unfold expInProof_49
  set x := μ / (β * Real.exp (j * h))
  set y := Real.exp (((t - j : ℤ) : ℝ) * h)
  have hy : 0 < y := Real.exp_pos _
  by_cases hNeInProof : e x ≠ 0 ∨ e y ≠ 0
  · obtain ⟨-, -, h3⟩ := subLtAdd he hη existsCongr hh hh' hxy hyx hNeInProof
    have hh1Impl : h ≤ 1 := by nlinarith
    have hexpImpl : Real.exp h - 1 ≤ 2 * h := by
      have := Real.abs_exp_sub_one_le (x := h) (by rw [abs_of_pos hh]; exact hh1Impl)
      rw [abs_le, abs_of_pos hh] at this
      exact this.2
    have hxy' : |x - y| ≤ y * (2 * h) := by
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    calc |e x - e y| ≤ (2 / η + 1) * |x - y| := he.evalBoundInProof x y
      _ ≤ (2 / η + 1) * (y * (2 * h)) := by gcongr
      _ ≤ 5 * h / η := by
          rw [show 2 / η + 1 = (2 + η) / η by field_simp, div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ hη.le
          have hy2 : y ≤ 11 / 10 := by linarith
          have hp : (2 + η) * y ≤ 11 / 5 * (11 / 10) := mul_le_mul (by linarith) hy2 hy.le (by norm_num)
          nlinarith
  · push_neg at hNeInProof
    rw [hNeInProof.1, hNeInProof.2, sub_self, abs_zero]
    positivity

theorem icoLeExp_3 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) / iccExp e η h ≤
      100 * (β * Real.exp ((j₂ + icc_2 η h) * h)) / η := by
  have hS := mulBoundInProof_510 he hη existsCongr hh hh'
  have hS0 : 0 < η / (50 * h) := by positivity
  rw [← Finset.sum_div, ← Finset.mul_sum]
  have hExpIdentity_4 := icoLeExp_5 hh j₁ j₂
  calc (β * ∑ j ∈ Finset.Ico j₁ j₂, Real.exp (j * h)) / iccExp e η h
      ≤ β * (Real.exp (j₂ * h) / h) / (η / (50 * h)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hExpIdentity_4 hβ.le) hS0 hS
    _ = 50 * (β * Real.exp (j₂ * h)) / η := by field_simp
    _ ≤ 100 * (β * Real.exp ((j₂ + icc_2 η h) * h)) / η := by
        apply div_le_div_of_nonneg_right _ hη.le
        have : Real.exp (j₂ * h) ≤ Real.exp ((j₂ + icc_2 η h) * h) := by
          apply Real.exp_le_exp.2
          have : (0 : ℝ) ≤ icc_2 η h := by positivity
          nlinarith
        have h0 : 0 ≤ β * Real.exp (j₂ * h) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left this hβ.le]

theorem integrableInProof_20 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) : Integrable e := by
  have hlip : LipschitzWith (Real.toNNReal (2 / η + 1)) e := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    exact he.evalBoundInProof x y
  apply hlip.continuous.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a := 0) (b := 2))
  intro x hx
  by_contra hNeInProof
  have := he.supp x hNeInProof
  exact hx ⟨by linarith [this.1], by linarith [this.2]⟩

theorem expIcc (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β μ : ℝ} (hβ : 0 < β) {t j : ℤ}
    (hμ : μ ∈ Set.Icc (β * Real.exp (t * h)) (β * Real.exp ((t + 1) * h))) :
    |e (μ / (β * Real.exp (j * h))) - expInProof_49 e h (t - j)| ≤
      5 * h / η * (Set.Icc (19 / 20 * (β * Real.exp (j * h))) (6 / 5 * (β * Real.exp (j * h)))).indicator 1 μ := by
  have hc : 0 < β * Real.exp (j * h) := by positivity
  obtain ⟨hxy, hyx⟩ := expBound_245 (h := h) hβ hμ
  by_cases hNeInProof : e (μ / (β * Real.exp (j * h))) ≠ 0 ∨ e (Real.exp (((t - j : ℤ) : ℝ) * h)) ≠ 0
  · obtain ⟨h1, h2, -⟩ := subLtAdd he hη existsCongr hh hh' hxy hyx hNeInProof
    have hmem : μ ∈ Set.Icc (19 / 20 * (β * Real.exp (j * h))) (6 / 5 * (β * Real.exp (j * h))) := by
      constructor
      · have : 19 / 20 ≤ μ / (β * Real.exp (j * h)) := by linarith
        rwa [le_div_iff₀ hc] at this
      · have : μ / (β * Real.exp (j * h)) ≤ 6 / 5 := h2.le
        rwa [div_le_iff₀ hc] at this
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    exact expExpBound he hη existsCongr hh hh' hβ hμ
  · push_neg at hNeInProof
    unfold expInProof_49
    rw [hNeInProof.1, hNeInProof.2, sub_self, abs_zero]
    have : (0 : ℝ) ≤ (Set.Icc (19 / 20 * (β * Real.exp (j * h))) (6 / 5 * (β * Real.exp (j * h)))).indicator 1 μ :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    positivity

theorem measurableInProof_34 (β : ℝ) (j₁ j₂ : ℤ) : Measurable (logInProof_12 e η h β j₁ j₂) := by
  unfold logInProof_12
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable (icoExp e η h j₁ j₂)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h))

theorem icoLeExp_4 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) * (∫ x, e x) / iccExp e η h ≤
      (∫ μ, logInProof_12 e η h β j₁ j₂ μ) + 500 * (β * Real.exp ((j₂ + icc_2 η h) * h)) * h / η ^ 2 := by
  set S := iccExp e η h with hSdef
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) (mulBoundInProof_510 he hη existsCongr hh hh')
  have hcpos : ∀ j : ℤ, 0 < β * Real.exp (j * h) := fun j => by positivity
  have hint : Integrable e := integrableInProof_20 he hη existsCongr
  set F : ℝ → ℝ := fun μ => ∑ j ∈ Finset.Ico j₁ j₂, e (μ / (β * Real.exp (j * h))) / S with hF
  set E : ℝ → ℝ := fun μ => ∑ j ∈ Finset.Ico j₁ j₂, 5 * h / η *
    (Set.Icc (19 / 20 * (β * Real.exp (j * h))) (6 / 5 * (β * Real.exp (j * h)))).indicator 1 μ / S with hE
  have subfieldInProof_128 : ∀ j : ℤ, Integrable fun μ => e (μ / (β * Real.exp (j * h))) / S := fun j =>
    (hint.comp_div (hcpos j).ne').div_const S
  have hFi : Integrable F := integrable_finset_sum _ fun j _ => subfieldInProof_128 j
  have hJi : ∀ j : ℤ, Integrable fun μ => 5 * h / η *
      (Set.Icc (19 / 20 * (β * Real.exp (j * h))) (6 / 5 * (β * Real.exp (j * h)))).indicator 1 μ / S := by
    intro j
    have : Integrable ((Set.Icc (19 / 20 * (β * Real.exp (j * h))) (6 / 5 * (β * Real.exp (j * h)))).indicator
        (1 : ℝ → ℝ)) := ((continuous_const (y := (1 : ℝ))).integrableOn_Icc).integrable_indicator measurableSet_Icc
    exact (this.const_mul _).div_const S
  have hEi : Integrable E := integrable_finset_sum _ fun j _ => hJi j
  have hLogEqBy_275 : ∀ μ, 0 ≤ logInProof_12 e η h β j₁ j₂ μ := by
    intro μ
    unfold logInProof_12 icoExp
    split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) hS0.le
    · exact le_rfl
  have hptImpl : ∀ μ, |F μ - logInProof_12 e η h β j₁ j₂ μ| ≤ E μ := by
    intro μ
    by_cases hμ : 0 < μ
    · set t : ℤ := ⌊Real.log (μ / β) / h⌋ with ht
      have hμβ : 0 < μ / β := div_pos hμ hβ
      have topInProof_65 : μ ∈ Set.Icc (β * Real.exp (t * h)) (β * Real.exp ((t + 1) * h)) := by
        have hl := Int.floor_le (Real.log (μ / β) / h)
        have hu := Int.lt_floor_add_one (Real.log (μ / β) / h)
        rw [← ht] at hl hu
        constructor
        · have h1 : (t : ℝ) * h ≤ Real.log (μ / β) := by rwa [le_div_iff₀ hh] at hl
          have h2 := Real.exp_le_exp.2 h1
          rw [Real.exp_log hμβ, le_div_iff₀ hβ] at h2
          linarith
        · have h1 : Real.log (μ / β) < ((t : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at hu
          have h2 := (Real.exp_lt_exp.2 h1).le
          rw [Real.exp_log hμβ, div_le_iff₀ hβ] at h2
          linarith
      have hmp : logInProof_12 e η h β j₁ j₂ μ = ∑ j ∈ Finset.Ico j₁ j₂, expInProof_49 e h (t - j) / S := by
        simp only [logInProof_12, if_pos hμ, icoExp, Finset.sum_div, ← ht, ← hSdef]
      rw [hmp, hF, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← sub_div, abs_div, abs_of_pos hS0]
      exact div_le_div_of_nonneg_right (expIcc he hη existsCongr hh hh' hβ topInProof_65) hS0.le
    · have hF0 : F μ = 0 := by
        rw [hF]
        apply Finset.sum_eq_zero
        intro j _
        have hz : e (μ / (β * Real.exp (j * h))) = 0 := by
          by_contra hNeInProof
          have h1 := (he.supp _ hNeInProof).1
          have h2 : μ / (β * Real.exp (j * h)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (not_lt.1 hμ) (hcpos j).le
          linarith
        rw [hz, zero_div]
      have hE0 : 0 ≤ E μ := by
        rw [hE]
        exact Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (by positivity)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) hS0.le
      rw [hF0]
      simp only [logInProof_12, if_neg hμ, sub_zero, abs_zero]
      exact hE0
  have hIntegrableEqBy_7 : Integrable (logInProof_12 e η h β j₁ j₂) := by
    refine Integrable.mono' (hFi.add hEi) (measurableInProof_34 β j₁ j₂).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hLogEqBy_275 μ)]
    have := hptImpl μ
    rw [abs_le] at this
    simp only [Pi.add_apply]
    linarith [this.1]
  have hLHS : ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) * (∫ x, e x) / S = ∫ μ, F μ := by
    rw [hF, integral_finset_sum _ fun j _ => subfieldInProof_128 j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_div, Measure.integral_comp_div, abs_of_pos (hcpos j), smul_eq_mul]
  have hIsIntegralEqBy_13 : ∫ μ, E μ = ∑ j ∈ Finset.Ico j₁ j₂, 5 * h / η * (β * Real.exp (j * h) / 4) / S := by
    rw [hE, integral_finset_sum _ fun j _ => hJi j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_div, integral_const_mul, integral_indicator_one measurableSet_Icc,
      Real.volume_real_Icc_of_le (by linarith [hcpos j])]
    ring
  have hsum := icoLeExp_3 he hη existsCongr hh hh' hβ j₁ j₂
  rw [← hSdef] at hsum
  set a := β * Real.exp ((j₂ + icc_2 η h) * h) with ha
  have ha0 : 0 ≤ a := by positivity
  calc ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) * (∫ x, e x) / S = ∫ μ, F μ := hLHS
    _ ≤ ∫ μ, (logInProof_12 e η h β j₁ j₂ μ + E μ) := by
        refine integral_mono hFi (hIntegrableEqBy_7.add hEi) fun μ => ?_
        have := hptImpl μ
        rw [abs_le] at this
        linarith [this.2]
    _ = (∫ μ, logInProof_12 e η h β j₁ j₂ μ) + ∫ μ, E μ := integral_add hIntegrableEqBy_7 hEi
    _ ≤ (∫ μ, logInProof_12 e η h β j₁ j₂ μ) + 500 * a * h / η ^ 2 := by
        gcongr
        rw [hIsIntegralEqBy_13]
        have hreImpl : ∑ j ∈ Finset.Ico j₁ j₂, 5 * h / η * (β * Real.exp (j * h) / 4) / S =
            5 * h / (4 * η) * ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) / S := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp
        rw [hreImpl]
        have hk : 0 ≤ 5 * h / (4 * η) := by positivity
        calc 5 * h / (4 * η) * ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) / S
            ≤ 5 * h / (4 * η) * (100 * a / η) := mul_le_mul_of_nonneg_left hsum hk
          _ = 125 * a * h / η ^ 2 := by field_simp; ring
          _ ≤ 500 * a * h / η ^ 2 := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              nlinarith [mul_nonneg ha0 hh.le]

end ZeroFreeHalfPlane.IcoEqEmptyOfLeCompDivTheory
