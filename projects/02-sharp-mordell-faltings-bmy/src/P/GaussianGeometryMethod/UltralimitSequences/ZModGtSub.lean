module

public import P.GaussianGeometryMethod.UltralimitSequences.InfDepth
import P.GaussianGeometryMethod.UltralimitSequences.MultiplicityBound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.AsymptoticsMeasureRealNonnegTheory
open UltrafilterFilterAtTopUniformOnData
variable {R : UltrafilterFilterAtTopUniformOnData}

theorem xLeY_5 {x y : ℝ} (K : ℝ) (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ≥0 => y + ε * K) (𝓝[>] 0) (𝓝 y) :=
    ((by fun_prop : Continuous fun ε : ℝ≥0 => y + ε * K).tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with ε pos le
  exact h ε pos le

theorem filterInProof_36 {f g : ℕ → ℝ} {s t : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [hf.eventually_lt hg h, IndexOfDiscreteTheory.valuePos_18] with i hi hJImpl
  exact ((div_lt_div_iff_of_pos_right hJImpl).1 hi).le

theorem filterIsLittleOPowLogIdAtTop {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.FilterLogCondition f :=
  (tIdentity_2 (filterInProof_36 ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendstoFilter)
    hf h0) h2 hf).1

theorem belowGtExp {Y : submoduleProjectiveVarieties} (hY : R.MatrixDerivationCondition Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.BelowInProof Y fun i => Real.exp (f i) / R.J i := by
  refine FilterRealCondition.mono' (hY (s / 2) (half_pos h0)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [filterInProof_36 (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_18 (s / 2) 1) hf (half_lt_self h0), IndexOfDiscreteTheory.valuePos_18] with i hi hJImpl
  refine measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  rw [le_div_iff₀ hJImpl, ← Real.exp_log hJImpl, ← Real.exp_add, Real.exp_log hJImpl]
  exact Real.exp_le_exp.2 (by linarith)

theorem indMono {Z Y : submoduleProjectiveVarieties} {z} (hZImpl : R.MeasureUniformOnCondition Z z) (hz : 0 < R.logHeightLeFinrank_2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))))
    (hb : R.MatrixDerivationCondition Y) : R.MeasureUniformOnCondition (Z + Y) z := by
  have ind : R.ProdRealCondition Z fun _ : Unit => Y := by
    refine hi.mono (fun _ => valueNonneg_27 _ _) fun i => ?_
    have := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i)))
      (Prod.map id fun y (_ : Unit) => y)
    rwa [Measure.map_map Measurable.of_discrete ((measurableInProof (hZImpl.1 () i)).prodMk (measurableInProof (hY i))),
      ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
      Measure.map_map Measurable.of_discrete (measurableInProof (hY i))] at this
  refine (addGt_9 hZImpl (fun _ => hY) ind (fun _ y => y ()) ⟨1, ?_⟩).1
  simpa only [one_mul] using belowGtExp hb (hZImpl.2.1 ()).tendstoGtAtTop_5 hz

theorem valuationSubringEqS {s : ℝ} (hs : 0 < s) : ∃ u, (valuationSubringInProof.inf u).SubringLamCondition R ∧ (valuationSubringInProof.inf u).depth R = s := by
  let u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have low : ∀ i, Real.exp (s * R.J i) ≤ u i := fun i => Nat.le_ceil _
  have up : ∀ᶠ i in (R.U : Filter ℕ), (u i : ℝ) ≤ Real.exp (s * R.J i + 1 * Real.log (R.J i)) := by
    filter_upwards [tendstoFilter.eventually_ge_atTop 2] with i hJImpl
    have one : 1 ≤ Real.exp (s * R.J i) := Real.one_le_exp (by positivity)
    have ceil : (u i : ℝ) < Real.exp (s * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    rw [one_mul, Real.exp_add, Real.exp_log (by positivity)]
    nlinarith
  have depth : (valuationSubringInProof.inf u).depth R = s := by
    refine UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_18 s 0) (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_18 s 1) ?_ ?_)
    · filter_upwards [IndexOfDiscreteTheory.valuePos_18] with i hJImpl
      refine div_le_div_of_nonneg_right ?_ hJImpl.le
      rw [zero_mul, add_zero]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (low i))).2 (low i)
    · filter_upwards [up, IndexOfDiscreteTheory.valuePos_18] with i hi hJImpl
      exact div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le (low i))).2 hi) hJImpl.le
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => depth ▸ hs⟩, depth⟩
  · filter_upwards [IndexOfDiscreteTheory.valuePos_18] with i hJImpl
    exact Nat.lt_ceil.2 (by simpa using mul_pos hs hJImpl)
  · filter_upwards [up, IndexOfDiscreteTheory.valuePos_18] with i hi hJImpl
    rw [Int.cast_natCast, Nat.abs_cast]
    refine hi.trans (Real.exp_le_exp.2 ?_)
    linarith [Real.log_le_self hJImpl.le]

noncomputable def zModGtSub (R : UltrafilterFilterAtTopUniformOnData) (𝔭 : valuationSubringInProof) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : valuationSubringInProof} {z : ℕ → ℝ}

theorem zIdentity_31 : zModGtSub R 𝔭 z 0 = z := by
  funext i
  simp [zModGtSub]

private theorem tendstoGtLog_2 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := by
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero, valuationSubringInProof.depth] using
    hWeightedHomogeneousComponent.2.1.filterGtLog.1.add (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_16.const_mul k)

theorem tendstoGtFilter_2 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hz : R.FilterLogCondition z) (α : ℕ) :
    Tendsto (fun i => zModGtSub R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 z - α * 𝔭.depth R)) := by
  simpa only [zModGtSub, sub_div, mul_div_assoc] using hz.tendstoGtAtTop_5.sub ((tendstoGtLog_2 hWeightedHomogeneousComponent 5).const_mul (α : ℝ))

variable {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)

theorem univInProof (hn : 0 < R.n) (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) (hz : R.FilterLogCondition z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.logHeightLeFinrank_2 z) : W.toConeActMulActionDepthData.DepLamCondition 𝔭 Set.univ ρ (zModGtSub R 𝔭 z) := by
  have above : ∀ α ≤ ρ, 𝔭.depth R < R.logHeightLeFinrank_2 z - α * 𝔭.depth R := fun α hα => by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hα) hd.le
    linarith
  have size : ∀ α ≤ ρ, R.FilterLogCondition (zModGtSub R 𝔭 z α) := fun α hα =>
    filterIsLittleOPowLogIdAtTop (tendstoGtFilter_2 hWeightedHomogeneousComponent hz α) (hd.trans (above α hα))
      ((sub_le_self _ (by positivity)).trans_lt hz.valueNonneg_55.2)
  refine ⟨fun α hα => ⟨trivial, size α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.univInProof_8 hn hWeightedHomogeneousComponent hd (size α hα.le) (size _ hα) ?_ (Eventually.of_forall fun i => le_of_eq ?_)
    · simpa only [one_mul] using filterInProof_36 (tendstoGtLog_2 hWeightedHomogeneousComponent 1) (tendstoGtFilter_2 hWeightedHomogeneousComponent hz _) (above (α + 1) hα)
    · simp only [zModGtSub]
      push_cast
      ring
  · filter_upwards [AsymptoticsIsLittleOLogIdAtTopTheory.multiplicityBound hWeightedHomogeneousComponent, hWeightedHomogeneousComponent.1, tendstoFilter.eventually_ge_atTop 1] with i hm hu hJImpl
    have e : zModGtSub R 𝔭 z α i = Real.log (R.J i ^ 5 * 𝔭.u i) + zModGtSub R 𝔭 z (α + 1) i := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      simp only [zModGtSub]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_log (by positivity)]
    calc R.J i * 𝔭.finInf i * _ ≤ R.J i * 𝔭.u i * _ := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_self_pow₀ hJImpl (by norm_num)

end ArithmeticProofFramework.Ultralimits.AsymptoticsMeasureRealNonnegTheory
