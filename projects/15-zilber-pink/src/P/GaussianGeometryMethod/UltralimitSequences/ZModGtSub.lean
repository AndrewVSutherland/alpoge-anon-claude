module

public import P.GaussianGeometryMethod.UltralimitSequences.InfDepth
import P.GaussianGeometryMethod.UltralimitSequences.MultiplicityBound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.AsymptoticsMeasureRealNonnegTheory
open UltrafilterFilterAtTopUniformOnData
variable {R : UltrafilterFilterAtTopUniformOnData}

theorem xLeY_5 {x y : ℝ} (K : ℝ)
    (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  refine ge_of_tendsto (f := fun ε : ℝ≥0 => y + ε * K) (x := 𝓝[>] 0) ?_ ?_
  · simpa using (tendsto_const_nhds.add ((NNReal.continuous_coe.tendsto 0).mul_const K)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using h ε hε.1 hε.2

theorem filterInProof_36 {f g : ℕ → ℝ} {s t : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [tendstoFilter.eventually_gt_atTop 0,
    (hg.sub hf).eventually (lt_mem_nhds (sub_pos.2 h))] with i hJImpl hi
  rw [← sub_div] at hi
  linarith [(div_pos_iff_of_pos_right hJImpl).1 hi]

theorem filterIsLittleOPowLogIdAtTop {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.FilterLogCondition f := by
  have hm : Tendsto (fun i => R.logInProof_17 i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto tendstoFilter).tendsto_div_nhds_zero
  exact (tIdentity_2 (filterInProof_36 hm hf h0) h2 hf).1

theorem belowGtExp {Y : submoduleProjectiveVarieties} (hY : R.MatrixDerivationCondition Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.BelowInProof Y fun i => Real.exp (f i) / R.J i := by
  refine (hY (s / 2) (by positivity)).mono' (Eventually.of_forall fun i => measureReal_nonneg) ?_
  filter_upwards [filterInProof_36 (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_18 (s / 2) 1) hf (by linarith),
    tendstoFilter.eventually_gt_atTop 0] with i hi hJImpl
  have hle : Real.exp (s / 2 * R.J i) ≤ Real.exp (f i) / R.J i := calc
    _ = Real.exp (s / 2 * R.J i + Real.log (R.J i)) / R.J i := by
      rw [Real.exp_add, Real.exp_log hJImpl, mul_div_cancel_right₀ _ hJImpl.ne']
    _ ≤ _ := by gcongr; linarith
  exact measureReal_mono fun ω hω => lt_of_le_of_lt hle hω

theorem indMono {Z Y : submoduleProjectiveVarieties} {z} (hZImpl : R.MeasureUniformOnCondition Z z) (hz : 0 < R.logHeightLeFinrank_2 z)
    (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))))
    (hb : R.MatrixDerivationCondition Y) : R.MeasureUniformOnCondition (Z + Y) z := by
  have hs : R.FilterLogCondition z := hZImpl.2.1 ()
  have hn : R.ProdRealCondition Z fun _ : Unit => Y := by
    refine hi.mono (fun i => valueNonneg_27 _ _) fun i => ?_
    have mZ := measurableInProof (hZImpl.1 () i)
    have divisorsImageInr := measurableInProof (hY i)
    have matrixInProof_8 : Measurable fun y : ℤ => fun _ : Unit => y := by fun_prop
    have := MeasurableSingletonClass.toDiscreteMeasurableSpace (α := ℤ × ℤ)
    have := MeasurableSingletonClass.toDiscreteMeasurableSpace (α := ℤ × (Unit → ℤ))
    convert ciSupLeMapMeasureRealApplyLe _ _ (Prod.map id fun y : ℤ => fun _ : Unit => y) using 2
    · rw [Measure.map_map (measurable_id.prodMap matrixInProof_8) (mZ.prodMk divisorsImageInr)]; rfl
    · rw [← Measure.map_prod_map _ _ measurable_id matrixInProof_8, Measure.map_id, Measure.map_map matrixInProof_8 divisorsImageInr]; rfl
    all_goals infer_instance
  exact (addGt_9 hZImpl (fun _ => hY) hn (fun _ v => v ())
    ⟨1, by simpa using belowGtExp hb hs.tendstoGtAtTop_5 hz⟩).1

theorem valuationSubringEqS {s : ℝ} (hs : 0 < s) : ∃ u, (valuationSubringInProof.inf u).SubringLamCondition R ∧ (valuationSubringInProof.inf u).depth R = s := by
  set u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ 1 < (u i : ℝ) ∧ s * R.J i ≤ Real.log (u i) ∧
      Real.log (u i) ≤ s * R.J i + Real.log 2 := by
    filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hi
    have h1 : 1 < Real.exp (s * R.J i) := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
    have hu : Real.exp (s * R.J i) ≤ u i := Nat.le_ceil _
    have hu' : (u i : ℝ) ≤ 2 * Real.exp (s * R.J i) := by
      linarith [Nat.ceil_lt_add_one (Real.exp_pos (s * R.J i)).le]
    refine ⟨hi, by linarith, (Real.le_log_iff_exp_le (by linarith)).2 hu, ?_⟩
    calc Real.log (u i) ≤ Real.log (2 * Real.exp (s * R.J i)) := Real.log_le_log (by linarith) hu'
      _ = _ := by rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
  have hupImpl := (tendsto_const_nhds (x := s)).add
    ((tendsto_const_nhds (x := Real.log 2)).div_atTop (tendstoFilter (R := R)))
  rw [add_zero] at hupImpl
  have ht : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupImpl ?_ ?_ <;>
      filter_upwards [hb] with i ⟨hJImpl, _, h2, h3⟩
    · exact (le_div_iff₀ (by linarith)).2 h2
    · rw [div_le_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]; linarith
  have hd : (valuationSubringInProof.inf u).depth R = s := UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity ht
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => (by rw [hd]; exact hs)⟩, hd⟩ <;>
    filter_upwards [hb] with i ⟨hJImpl, h1, _, h3⟩
  · exact_mod_cast h1
  · simp only [coeffEqSupport, Int.cast_natCast, Nat.abs_cast]
    change (u i : ℝ) ≤ _
    rw [← Real.exp_log (by linarith : (0 : ℝ) < u i)]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9])

noncomputable def zModGtSub (R : UltrafilterFilterAtTopUniformOnData) (𝔭 : valuationSubringInProof) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : valuationSubringInProof} {z : ℕ → ℝ}

theorem zIdentity_31 : zModGtSub R 𝔭 z 0 = z := by
  funext i; simp [zModGtSub]

private theorem tendstoGtLog_2 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ)
    (𝓝 (𝔭.depth R)) := by
  have := hWeightedHomogeneousComponent.2.1.filterGtLog.1.add ((AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_16 (R := R)).const_mul k)
  rw [mul_zero, add_zero] at this
  exact this.congr fun i => by ring

theorem tendstoGtFilter_2 (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hz : R.FilterLogCondition z) (α : ℕ) :
    Tendsto (fun i => zModGtSub R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 z - α * 𝔭.depth R)) :=
  (hz.tendstoGtAtTop_5.sub ((tendstoGtLog_2 hWeightedHomogeneousComponent 5).const_mul (α : ℝ))).congr fun i => by simp only [zModGtSub]; ring

variable {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)

theorem univInProof (hn : 0 < R.n) (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) (hz : R.FilterLogCondition z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.logHeightLeFinrank_2 z) : W.toConeActMulActionDepthData.DepLamCondition 𝔭 Set.univ ρ (zModGtSub R 𝔭 z) := by
  have hle : ∀ α ≤ ρ, (α : ℝ) * 𝔭.depth R ≤ ρ * 𝔭.depth R := fun α hα => by gcongr
  have hsize : ∀ α ≤ ρ, R.FilterLogCondition (zModGtSub R 𝔭 z α) := fun α hα =>
    filterIsLittleOPowLogIdAtTop (tendstoGtFilter_2 hWeightedHomogeneousComponent hz α) (by linarith [hle α hα])
      (by linarith [hz.valueNonneg_55.2, mul_nonneg (Nat.cast_nonneg α) hd.le])
  have hstepImpl : ∀ α i, zModGtSub R 𝔭 z α i =
      zModGtSub R 𝔭 z (α + 1) i + (Real.log (𝔭.u i) + 5 * Real.log (R.J i)) :=
    fun α i => by simp only [zModGtSub]; push_cast; ring
  refine ⟨fun α hα => ⟨trivial, hsize α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.univInProof_8 hn hWeightedHomogeneousComponent hd (hsize α hα.le) (hsize _ hα) ?_
      (Eventually.of_forall fun i => le_of_eq (by rw [hstepImpl α i, add_assoc]))
    refine (filterInProof_36 (tendstoGtLog_2 hWeightedHomogeneousComponent 1) (tendstoGtFilter_2 hWeightedHomogeneousComponent hz (α + 1)) ?_).mono
      fun i h => by linarith
    have := hle (α + 1) hα
    push_cast at this ⊢; linarith
  · filter_upwards [AsymptoticsIsLittleOLogIdAtTopTheory.multiplicityBound hWeightedHomogeneousComponent, tendstoFilter.eventually_ge_atTop 1, hWeightedHomogeneousComponent.1]
      with i hm hJImpl hu
    have hu0 : (0 : ℝ) < 𝔭.u i := by exact_mod_cast (by omega : 0 < 𝔭.u i)
    have h5 : Real.exp (5 * Real.log (R.J i)) = R.J i ^ 5 := by
      rw [show (5 : ℝ) * _ = ((5 : ℕ) : ℝ) * Real.log (R.J i) by norm_num, ← Real.log_pow,
        Real.exp_log (by positivity)]
    rw [hstepImpl α, Real.exp_add, Real.exp_add, Real.exp_log hu0, h5]
    have hm' : R.J i * 𝔭.finInf i ≤ R.J i ^ 5 * 𝔭.u i := calc
      R.J i * 𝔭.finInf i ≤ R.J i * 𝔭.u i := mul_le_mul_of_nonneg_left hm (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ hJImpl (by norm_num)) hu0.le
    calc _ ≤ R.J i ^ 5 * 𝔭.u i * Real.exp (zModGtSub R 𝔭 z (α + 1) i) :=
          mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le
      _ = _ := by ring

end ArithmeticProofFramework.Ultralimits.AsymptoticsMeasureRealNonnegTheory
