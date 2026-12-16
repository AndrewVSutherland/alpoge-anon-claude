module

public import Mathlib

@[expose] public section


open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework
namespace IntegrableConstIsFiniteMeasureTheory

private theorem ioiEqENNReal_7 {h : ℝ → ℝ} {I : ℝ} (nn : ∀ t, 0 ≤ h t)
    (ii : ∀ b, IntervalIntegrable h volume 0 b)
    (lim : Tendsto (fun b => ∫ t in (0:ℝ)..b, h t) atTop (𝓝 I)) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (h t) = ENNReal.ofReal I ∧ 0 ≤ I := by
  have hI : IntegrableOn h (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto I 0 (fun b => (ii b).1) tendsto_id
      (by simpa [Real.norm_eq_abs, abs_of_nonneg, nn] using lim)
  have e := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hI tendsto_id) lim
  refine ⟨?_, e ▸ setIntegral_nonneg measurableSet_Ioi fun t _ => nn t⟩
  rw [← e, ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ nn)]

private theorem integrableEqV {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    {v : ℝ} (measurableGtENNReal : Measurable f) (nn : ∀ a, 0 ≤ f a) (hvImpl : 0 ≤ v)
    (h : ∫⁻ a, ENNReal.ofReal (f a) ∂ν = ENNReal.ofReal v) :
    Integrable f ν ∧ ∫ a, f a ∂ν = v := by
  have hAeOfAllIdentity : 0 ≤ᵐ[ν] f := ae_of_all _ nn
  refine ⟨⟨measurableGtENNReal.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hAeOfAllIdentity).2 (by simp [h])⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hAeOfAllIdentity measurableGtENNReal.aestronglyMeasurable, h, ENNReal.toReal_ofReal hvImpl]

private theorem monotoneLeDerivWithin {φ : ℝ → ℝ} (convexOnIcc : ConvexOn ℝ univ φ) :
    Monotone (fun t => derivWithin φ (Ioi t) t) ∧
    (∀ a b, ∫ t in a..b, derivWithin φ (Ioi t) t = φ b - φ a) ∧
    ∀ t, φ t - φ (t - 1) ≤ derivWithin φ (Ioi t) t ∧
      derivWithin φ (Ioi t) t ≤ φ (t + 1) - φ t := by
  have withLpEqStar : ∀ x : ℝ, x ∈ interior (univ : Set ℝ) := fun x => by simp
  have mono : Monotone (fun t => derivWithin φ (Ioi t) t) :=
    fun x y => convexOnIcc.monotoneOn_rightDeriv (withLpEqStar x) (withLpEqStar y)
  refine ⟨mono, fun a b => intervalIntegral.integral_eq_sub_of_hasDeriv_right
    ((convexOnIcc.continuousOn isOpen_univ).mono (subset_univ _))
    (fun x _ => convexOnIcc.hasDerivWithinAt_rightDeriv_of_mem_interior (withLpEqStar x))
    mono.intervalIntegrable, fun t => ⟨?_, ?_⟩⟩
  · simpa [slope_def_field] using (convexOnIcc.slope_le_leftDeriv_of_mem_interior (mem_univ (t - 1))
      (withLpEqStar t) (sub_one_lt t)).trans (convexOnIcc.leftDeriv_le_rightDeriv_of_mem_interior (withLpEqStar t))
  · simpa [slope_def_field] using convexOnIcc.rightDeriv_le_slope (mem_univ t) (mem_univ (t + 1))
      (lt_add_one t) (convexOnIcc.differentiableWithinAt_Ioi_of_mem_interior (withLpEqStar t))

private theorem tendstoGtAtTop_17 {φ S : ℝ → ℝ} {l : Filter ℝ}
    (between : ∀ t, φ t - φ (t - 1) ≤ S t ∧ S t ≤ φ (t + 1) - φ t)
    (move : ∀ s, Tendsto (· + s) l l) {n c : ℝ}
    (lim : Tendsto (fun r => φ r + r * n) l (𝓝 c)) : Tendsto S l (𝓝 (-n)) := by
  have lo := ((lim.comp (move 0)).sub (lim.comp (move (-1)))).sub_const n
  have hi := ((lim.comp (move 1)).sub (lim.comp (move 0))).sub_const n
  rw [sub_self, zero_sub] at lo hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (lo.congr fun t => by simp; ring_nf)
    (hi.congr fun t => by simp; ring_nf) (fun t => (between t).1) (fun t => (between t).2)

theorem univEqENNReal_2 {φ : ℝ → ℝ} (convexOnIcc : ConvexOn ℝ univ φ) {n c : ℝ}
    (top : Tendsto φ atTop (𝓝 0))
    (bot : Tendsto (fun r => φ r + r * n) atBot (𝓝 c)) :
    ∃ μ : Measure ℝ, μ univ = ENNReal.ofReal n ∧
      Integrable (fun a => a) μ ∧ ∫ a, a ∂μ = c ∧ ∀ r, ∫ a, max (a - r) 0 ∂μ = φ r := by
  obtain ⟨mono, prim, between⟩ := monotoneLeDerivWithin convexOnIcc
  set S := fun t => derivWithin φ (Ioi t) t
  have hTendstoIdentity_6 : ∀ s : ℝ, Tendsto (fun t : ℝ => t + s) atTop atTop :=
    fun s => tendsto_atTop_add_const_right _ s tendsto_id
  have hTendstoIdentity_20 : ∀ s : ℝ, Tendsto (fun t : ℝ => t + s) atBot atBot :=
    fun s => tendsto_atBot_add_const_right _ s tendsto_id
  have hTendstoEqBy_4 : Tendsto S atTop (𝓝 0) := by
    simpa using tendstoGtAtTop_17 between hTendstoIdentity_6 (n := 0) (c := 0) (by simpa using top)
  have hTendstoEqBetween : Tendsto S atBot (𝓝 (-n)) := tendstoGtAtTop_17 between hTendstoIdentity_20 bot
  set F := mono.stieltjesFunction with hArgIdentity
  have repEqZero : ∀ t, S t ≤ F t ∧ F t ≤ S (t + 1) := fun t => by
    rw [hArgIdentity, mono.stieltjesFunction_eq]
    exact ⟨mono.le_rightLim le_rfl, mono.rightLim_le (lt_add_one t)⟩
  have hTendstoEqTendstoOfTendstoOfTendsto_2 : Tendsto F atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le hTendstoEqBy_4
    (hTendstoEqBy_4.comp (hTendstoIdentity_6 1)) (fun t => (repEqZero t).1) (fun t => (repEqZero t).2)
  have hTendstoEqTendstoOfTendstoOfTendsto : Tendsto F atBot (𝓝 (-n)) := tendsto_of_tendsto_of_tendsto_of_le_of_le hTendstoEqBetween
    (hTendstoEqBetween.comp (hTendstoIdentity_20 1)) (fun t => (repEqZero t).1) (fun t => (repEqZero t).2)
  have ae : ∀ᵐ t ∂(volume : Measure ℝ), F t = S t := by
    have hc := (mono.monotoneOn univ).countable_not_continuousWithinAt_Ioi
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hc.measure_zero volume)] with t ht
    simp only [mem_univ, univ_inter, true_and, not_not] at ht
    rw [hArgIdentity, mono.stieltjesFunction_eq]
    exact rightLim_eq_of_tendsto ht
  have hFi : ∀ a b, ∫ t in a..b, F t = φ b - φ a := fun a b => by
    rw [intervalIntegral.integral_congr_ae (ae.mono fun t h _ => h), prim]
  have hMonoIdentity_51 : ∀ t, F t ≤ 0 := F.mono.ge_of_tendsto hTendstoEqTendstoOfTendstoOfTendsto_2
  have hMonoIdentity_43 : ∀ t, -n ≤ F t := F.mono.le_of_tendsto hTendstoEqTendstoOfTendstoOfTendsto
  have upper : ∀ r, ∫⁻ a, ENNReal.ofReal (max (a - r) 0) ∂F.measure = ENNReal.ofReal (φ r) ∧
      0 ≤ φ r := by
    intro r
    have e : EqOn (fun t => F.measure {a | t < max (a - r) 0})
        (fun t => ENNReal.ofReal (-F (r + t))) (Ioi 0) := fun t (ht : 0 < t) => by
      simp only [show {a : ℝ | t < max (a - r) 0} = Ioi (r + t) by
        ext a; simp [lt_max_iff, ht.not_gt]; grind, F.measure_Ioi hTendstoEqTendstoOfTendstoOfTendsto_2, zero_sub]
    rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun a => le_max_right (a - r) 0)
      (by fun_prop), setLIntegral_congr_fun measurableSet_Ioi e]
    have eq : ∀ b, ∫ t in (0:ℝ)..b, -F (r + t) = φ r - φ (r + b) := fun b => by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_add_left, hFi, add_zero]
      ring
    refine ioiEqENNReal_7 (fun t => neg_nonneg.2 (hMonoIdentity_51 _))
      (fun b => Antitone.intervalIntegrable fun x y hxy => neg_le_neg (F.mono (by linarith)))
      (Tendsto.congr (fun b => (eq b).symm) ?_)
    simpa using tendsto_const_nhds.sub (top.comp (tendsto_atTop_add_const_left _ r tendsto_id))
  have lower : ∫⁻ a, ENNReal.ofReal (max (-a) 0) ∂F.measure = ENNReal.ofReal (φ 0 - c) ∧
      0 ≤ φ 0 - c := by
    have e : EqOn (fun t => F.measure {a | t ≤ max (-a) 0})
        (fun t => ENNReal.ofReal (F (-t) + n)) (Ioi 0) := fun t (ht : 0 < t) => by
      simp only [show {a : ℝ | t ≤ max (-a) 0} = Iic (-t) by
        ext a; simp [le_max_iff, ht.not_ge]; grind, F.measure_Iic hTendstoEqTendstoOfTendstoOfTendsto, sub_neg_eq_add]
    rw [lintegral_eq_lintegral_meas_le _ (ae_of_all _ fun a => le_max_right (-a) 0)
      (by fun_prop), setLIntegral_congr_fun measurableSet_Ioi e]
    have eq : ∀ b, ∫ t in (0:ℝ)..b, (F (-t) + n) = φ 0 - (φ (-b) + -b * n) := fun b => by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := b) (fun x => F x + n)
      rw [this, intervalIntegral.integral_add F.mono.intervalIntegrable intervalIntegrable_const,
        hFi, intervalIntegral.integral_const, neg_zero, smul_eq_mul]
      ring
    refine ioiEqENNReal_7 (fun t => by linarith [hMonoIdentity_43 (-t)])
      (fun b => Antitone.intervalIntegrable fun x y hxy => by linarith [F.mono (neg_le_neg hxy)])
      (Tendsto.congr (fun b => (eq b).symm) ?_)
    exact tendsto_const_nhds.sub (bot.comp tendsto_neg_atTop_atBot)
  have up := fun r => integrableEqV (by fun_prop) (fun a => le_max_right _ _) (upper r).2
    (upper r).1
  obtain ⟨i1Impl, e1⟩ := up 0
  obtain ⟨i2Impl, e2⟩ := integrableEqV (by fun_prop) (fun a => le_max_right _ _) lower.2 lower.1
  have id_eq : (fun a : ℝ => a) = fun a => max (a - 0) 0 - max (-a) 0 := by
    ext a; simp [max_zero_sub_max_neg_zero_eq_self]
  refine ⟨F.measure, by simp [F.measure_univ hTendstoEqTendstoOfTendstoOfTendsto hTendstoEqTendstoOfTendstoOfTendsto_2], by rw [id_eq]; exact i1Impl.sub i2Impl, ?_,
    fun r => (up r).2⟩
  rw [id_eq, integral_sub i1Impl i2Impl, e1, e2]; ring

private theorem ioiEqENNReal_8 {m : ℝ} (hm : 0 ≤ m) :
    ∫⁻ r in Ioi 0, ENNReal.ofReal (max (m - r) 0) = ENNReal.ofReal (m ^ 2 / 2) := by
  have hc : Continuous fun r : ℝ => max (m - r) 0 := by fun_prop
  refine (ioiEqENNReal_7 (fun r => le_max_right _ _) (fun b => hc.intervalIntegrable _ _)
    (tendsto_const_nhds.congr' ?_)).1
  filter_upwards [eventually_ge_atTop m] with b hb
  have h1 : ∫ r in (0:ℝ)..m, max (m - r) 0 = m ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun r => m - r) fun r hr => by
      grind [uIcc_of_le hm], intervalIntegral.integral_comp_sub_left (fun x => x)]
    simp
  have h2 : ∫ r in m..b, max (m - r) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun r hr => by
      grind [uIcc_of_le hb]]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 m)
    (hc.intervalIntegrable m b), h1, h2, add_zero]

private theorem maxIdentity_133 (y : ℝ) {r : ℝ} (hr : 0 < r) :
    max (y - r) 0 + max (-y - r) 0 = max (|y| - r) 0 := by
  grind [abs_of_nonneg, abs_of_nonpos]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ}

theorem integrableGtVolume (int : Integrable X μ) (r : ℝ) :
    Integrable (fun ω => max (X ω - r) 0) μ :=
  (int.sub (integrable_const r)).pos_part

theorem integrableEqIoi (measurableGtENNReal : Measurable X) (int : Integrable X μ)
    (conv : IntegrableOn
      (fun r => ∫ ω, max (X ω - r) 0 ∂μ + ∫ ω, max (-X ω - r) 0 ∂μ) (Ioi 0)) :
    Integrable (fun ω => X ω ^ 2) μ ∧
      ∫ ω, X ω ^ 2 ∂μ =
        2 * ∫ r in Ioi 0, (∫ ω, max (X ω - r) 0 ∂μ + ∫ ω, max (-X ω - r) 0 ∂μ) := by
  set J := ∫ r in Ioi 0, (∫ ω, max (X ω - r) 0 ∂μ + ∫ ω, max (-X ω - r) 0 ∂μ)
  have neg : ∀ r, Integrable (fun ω => max (-X ω - r) 0) μ := integrableGtVolume int.neg
  have nn : ∀ r, 0 ≤ ∫ ω, max (X ω - r) 0 ∂μ + ∫ ω, max (-X ω - r) 0 ∂μ := fun r => by
    positivity
  have inner : ∀ r, ∫⁻ ω, ENNReal.ofReal (max (X ω - r) 0 + max (-X ω - r) 0) ∂μ =
      ENNReal.ofReal (∫ ω, max (X ω - r) 0 ∂μ + ∫ ω, max (-X ω - r) 0 ∂μ) := fun r => by
    rw [← integral_add (integrableGtVolume int r) (neg r)]
    exact (ofReal_integral_eq_lintegral_ofReal ((integrableGtVolume int r).add (neg r))
      (ae_of_all _ fun ω => add_nonneg (le_max_right _ _) (le_max_right _ _))).symm
  have point : ∀ y : ℝ, ∫⁻ r in Ioi 0, ENNReal.ofReal (max (y - r) 0 + max (-y - r) 0) =
      ENNReal.ofReal (y ^ 2 / 2) := fun y => by
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (g := fun r => ENNReal.ofReal (max (|y| - r) 0))
      fun r (hr : 0 < r) => by rw [maxIdentity_133 y hr],
      ioiEqENNReal_8 (abs_nonneg y), sq_abs]
  have total : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2 / 2) ∂μ = ENNReal.ofReal J := by
    simp only [← point]
    rw [lintegral_lintegral_swap (by fun_prop)]
    simp only [inner]
    exact (ofReal_integral_eq_lintegral_ofReal conv (ae_of_all _ nn)).symm
  have hJImpl : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun r _ => nn r
  have mulMemOfReal := integrableEqV (by fun_prop) (fun ω => by positivity) hJImpl total
  rw [integral_div] at mulMemOfReal
  exact ⟨by simpa using mulMemOfReal.1.mul_const 2, by linarith [mulMemOfReal.2]⟩

theorem integralLeReal (int : Integrable X μ) (sq : Integrable (fun ω => X ω ^ 2) μ) :
    ∫ ω, |X ω| ∂μ ≤ √(μ.real univ) * √(∫ ω, X ω ^ 2 ∂μ) := by
  set A := ∫ ω, |X ω| ∂μ
  set B := ∫ ω, X ω ^ 2 ∂μ
  have key : ∀ t : ℝ, 0 ≤ μ.real univ * (t * t) + (-2 * A) * t + B := fun t => by
    have h := integral_mono (g := fun ω => X ω ^ 2 + t ^ 2) (int.abs.const_mul (2 * t))
      (sq.add (integrable_const (t ^ 2)))
      (fun ω => by nlinarith [sq_nonneg (|X ω| - t), sq_abs (X ω)])
    rw [integral_const_mul, integral_add sq (integrable_const _), integral_const,
      smul_eq_mul] at h
    nlinarith [h]
  have d := discrim_le_zero key
  rw [discrim] at d
  rw [← Real.sqrt_mul measureReal_nonneg]
  exact (le_abs_self A).trans (Real.abs_le_sqrt (by nlinarith))

end IntegrableConstIsFiniteMeasureTheory
end ArithmeticProofFramework
