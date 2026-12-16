module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.ResidueGeometry.FiltrationSystems.WittVectorLow
public import P.WittLinearExtension.ProjectiveLineCones.GamEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.OfIsCompactIsCompactSeparatedNhdsTheory

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

def filterRange (a : FinSignTypeAttributeData r) (μ : ℝ) : Fin (r + 1) → ℕ → ℝ≥0 := fun i j => a i j μ / μ.toNNReal

set_option maxHeartbeats 800000 in
theorem tendstoIdentity (hW : ZeroFreeHalfPlane.IooCondition) {J : Type} [Fintype J] (a : J → FinSignTypeAttributeData r)
    (ha : ∀ j, MeasurableConditionCondition n (a j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ) (μ : ι → ℝ),
      (∀ k, IsOpen (U k) ∧ U k ⊆ windowRange p ∧ ∃ lam : ℝ≥0, SubringLamCondition p (gam (U k)) lam) ∧ Pairwise (Function.onFun Disjoint U) ∧
      (∀ k, ∃ lo : ℝ, 0 < lo ∧ U k ⊆ Set.Icc lo ((1 + δ) * lo)) ∧ (∀ k, μ k ∈ U k) ∧
      ∀ j, ∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n (a j i) (∑ k, gam_2 (filterRange (a j) (μ k)) (U k) i) ≤ δ := by
  classical
  have hIooIdentity_4 : windowRange p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hMeasurableSetEqMeasurableSetIoo : MeasurableSet (windowRange p) := by rw [hIooIdentity_4]; exact measurableSet_Ioo
  have hb : ∀ q : J × Fin (r + 1), ∃ B : ℝ≥0, ∀ m μ, a q.1 q.2 m μ ≤ B := fun q => (ha q.1 q.2).2.1
  choose rulesImpl hQExpansionIdentity using hb
  set B : ℝ≥0 := ∑ q, rulesImpl q with hBdefImpl
  have hB : ∀ j i m μ, a j i m μ ≤ B := fun j i m μ =>
    (hQExpansionIdentity (j, i) m μ).trans (Finset.single_le_sum (fun q _ => zero_le) (Finset.mem_univ (j, i)))
  set C : ℝ := (B : ℝ) * (1 + p) with hC
  set ε0 : ℝ := δ / ((r + 1) * n + 1) with realInProof_185
  have hε0 : 0 < ε0 := by positivity
  set hMulLeftCancelIdentity : ℝ := min (1 / p) (ε0 / (2 * p ^ 2)) with minInProof_43
  have hSubMemPow : 0 < hMulLeftCancelIdentity := lt_min (by positivity) (by positivity)
  set h : ℝ := δ / 3 with isLocalInProof
  have hh : 0 < h := by positivity
  let g : Option (J × Fin (r + 1) × Fin n) → ℝ → ℝ := fun o μ =>
    o.elim (μ / h) fun t => (a t.1 t.2.1 t.2.2 μ : ℝ) / μ / hMulLeftCancelIdentity
  have hgm : ∀ o, Measurable (g o) := by
    intro o
    cases o with
    | none => exact measurable_id.div_const _
    | some t => exact (((ha t.1 t.2.1).1 t.2.2).coe_nnreal_real.div measurable_id).div_const _
  have hgb : ∀ o, ∃ B' : ℝ, ∀ μ ∈ windowRange p, |g o μ| ≤ B' := by
    intro o
    cases o with
    | none =>
      refine ⟨p / h, fun μ hμ => ?_⟩
      rw [hIooIdentity_4] at hμ
      change |μ / h| ≤ p / h
      rw [abs_of_pos (div_pos (by linarith [hμ.1]) hh)]
      exact div_le_div_of_nonneg_right hμ.2.le hh.le
    | some t =>
      refine ⟨B / hMulLeftCancelIdentity, fun μ hμ => ?_⟩
      rw [hIooIdentity_4] at hμ
      change |(a t.1 t.2.1 t.2.2 μ : ℝ) / μ / hMulLeftCancelIdentity| ≤ B / hMulLeftCancelIdentity
      have h0 : 0 ≤ (a t.1 t.2.1 t.2.2 μ : ℝ) / μ / hMulLeftCancelIdentity :=
        div_nonneg (div_nonneg (NNReal.coe_nonneg _) (by linarith [hμ.1])) hSubMemPow.le
      rw [abs_of_nonneg h0]
      refine div_le_div_of_nonneg_right ?_ hSubMemPow.le
      exact (div_le_self (NNReal.coe_nonneg _) hμ.1.le).trans (NNReal.coe_le_coe.2 (hB _ _ _ _))
  obtain ⟨dualNumber_37, _, V, hMonotoneEqMono, hDerivBound, hVU, hfl⟩ := measurableSetIdentity hMeasurableSetEqMeasurableSetIoo g hgm hgb
  choose valuationSubringValuation hzf using hfl
  set hLeMulOfOneLeRightIdentity : ℝ := ε0 / (2 * (C ^ 2 + 1) * (Fintype.card dualNumber_37 + 1)) with cardInProof_155
  have hε2 : 0 < hLeMulOfOneLeRightIdentity := by positivity
  have hVsub : ∀ σ, V σ ⊆ windowRange p := fun σ => hVU ▸ Set.subset_iUnion V σ
  have hK : ∀ σ, ∃ K ⊆ V σ, IsCompact K ∧ volume (V σ \ K) < ENNReal.ofReal hLeMulOfOneLeRightIdentity := by
    intro σ
    refine (hMonotoneEqMono σ).exists_isCompact_sdiff_lt ?_ (by simpa using hε2)
    refine ne_top_of_le_ne_top (b := volume (Set.Ioo 1 (p : ℝ))) ?_
      (measure_mono ((hVsub σ).trans hIooIdentity_4.le))
    simp [Real.volume_Ioo]
  choose K hKV hKc hValueNonneg_77 using hK
  have hIntermediateFieldNonneg : Pairwise (Function.onFun Disjoint K) := fun σ τ hNeInProof => (hDerivBound hNeInProof).mono (hKV σ) (hKV τ)
  obtain ⟨Wo, isOpenInProof_31, hWEqPolynomial⟩ := isOpenSubsetPairwise K hKc hIntermediateFieldNonneg
  let ι := {σ : dualNumber_37 // (K σ).Nonempty}
  let hSubalgebraEqForallFinTwo : ι → ℝ := fun k => k.2.some
  let U : ι → Set ℝ := fun k =>
    Wo k.1 ∩ windowRange p ∩ Set.Ioo (h * (valuationSubringValuation none k.1 - 1)) (h * (valuationSubringValuation none k.1 + 2))
  have hmemU : ∀ (σ : dualNumber_37) (μ : ℝ) (hμ : μ ∈ K σ), μ ∈ U ⟨σ, ⟨μ, hμ⟩⟩ := by
    intro σ μ hμ
    have hV := hKV σ hμ
    have hfl := hzf none σ μ hV
    have h1 := Int.floor_le (μ / h)
    have h2 := Int.lt_floor_add_one (μ / h)
    change ⌊μ / h⌋ = _ at hfl
    rw [hfl] at h1 h2
    have e1 : h * valuationSubringValuation none σ ≤ μ := by rw [le_div_iff₀ hh] at h1; linarith
    have e2 : μ < h * (valuationSubringValuation none σ + 1) := by rw [div_lt_iff₀ hh] at h2; linarith
    exact ⟨⟨((isOpenInProof_31 σ).2 hμ), hVsub σ hV⟩, by nlinarith, by nlinarith⟩
  have hHmemUIdentity : ∀ k, hSubalgebraEqForallFinTwo k ∈ U k := fun k => hmemU k.1 _ k.2.some_mem
  have hUI : ∀ k, U k ⊆ Set.Ioo 1 (p : ℝ) := fun k μ hμ => hIooIdentity_4 ▸ hμ.1.2
  have hUdImpl : Pairwise (Function.onFun Disjoint U) := by
    intro k l existsDenCast
    have : k.1 ≠ l.1 := fun e => existsDenCast (Subtype.ext e)
    exact (hWEqPolynomial this).mono (fun μ hμ => hμ.1.1) (fun μ hμ => hμ.1.1)
  have hCBound_2 : ∀ j i m k, filterRange (a j) (hSubalgebraEqForallFinTwo k) i m ≤ B := by
    intro j i m k
    have h1 : 1 < hSubalgebraEqForallFinTwo k := (hUI k (hHmemUIdentity k)).1
    have h1Impl : (1 : ℝ≥0) ≤ (hSubalgebraEqForallFinTwo k).toNNReal := by simpa using Real.toNNReal_le_toNNReal h1.le
    exact (div_le_self zero_le h1Impl).trans (hB _ _ _ _)

  refine ⟨ι, inferInstance, U, hSubalgebraEqForallFinTwo, fun k => ?_, hUdImpl, fun k => ?_, hHmemUIdentity, fun j => ?_⟩
  · have hUo : IsOpen (U k) := ((isOpenInProof_31 k.1).1.inter (by rw [hIooIdentity_4]; exact isOpen_Ioo)).inter isOpen_Ioo
    have hUInclusion_2 : U k ⊆ windowRange p := fun μ hμ => hμ.1.2
    exact ⟨hUo, hUInclusion_2, (p : ℝ).toNNReal,
      ⟨filterGam hUo.measurableSet hUInclusion_2, multiplicativeIff (hUI k), measurePrimePos hUo ⟨hSubalgebraEqForallFinTwo k, hHmemUIdentity k⟩ (hUI k)⟩⟩
  · refine ⟨max (h * (valuationSubringValuation none k.1 - 1)) 1, by positivity, fun μ hμ => ⟨?_, ?_⟩⟩
    · exact max_le hμ.2.1.le (hUI k hμ).1.le
    · have hm1 : (1 : ℝ) ≤ max (h * (valuationSubringValuation none k.1 - 1)) 1 := le_max_right _ _
      have hm2Impl : h * (valuationSubringValuation none k.1 - 1) ≤ max (h * (valuationSubringValuation none k.1 - 1)) 1 := le_max_left _ _
      have hMBound := mul_le_mul_of_nonneg_left hm1 hδ.le
      have coeffFinsupp_4 := hμ.2.2
      nlinarith
  · have hG : ∀ i m μ, (∑ k, gam_2 (filterRange (a j) (hSubalgebraEqForallFinTwo k)) (U k) i) m μ =
        ∑ k, filterRange (a j) (hSubalgebraEqForallFinTwo k) i m * gam (U k) μ := by
      intro i m μ
      simp only [Finset.sum_apply, gam_2, Pi.smul_apply, smul_eq_mul]
    let Z : Set ℝ := windowRange p \ ⋃ σ, K σ
    have complexInProof_15 : MeasurableSet Z := hMeasurableSetEqMeasurableSetIoo.diff (MeasurableSet.iUnion fun σ => (hKc σ).isClosed.measurableSet)
    have hfin := isFiniteMeasureMeasure_2 (p := p)
    have hZLePow : (logMeasure p).real Z ≤ ε0 / (2 * (C ^ 2 + 1)) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      have hsub : Z ∩ Set.Ico 1 (p : ℝ) ⊆ ⋃ σ, V σ \ K σ := by
        intro μ hμ
        have hSubmoduleSpan : μ ∈ ⋃ σ, V σ := hVU ▸ hμ.1.1
        obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 hSubmoduleSpan
        exact Set.mem_iUnion.2 ⟨σ, hσ, fun hK => hμ.1.2 (Set.mem_iUnion.2 ⟨σ, hK⟩)⟩
      calc logMeasure p Z ≤ volume (Z ∩ Set.Ico 1 (p : ℝ)) := measureLeVolume Z complexInProof_15
        _ ≤ volume (⋃ σ, V σ \ K σ) := measure_mono hsub
        _ ≤ ∑ σ, volume (V σ \ K σ) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _σ : dualNumber_37, ENNReal.ofReal hLeMulOfOneLeRightIdentity := Finset.sum_le_sum fun σ _ => (hValueNonneg_77 σ).le
        _ = ENNReal.ofReal (Fintype.card dualNumber_37 * hLeMulOfOneLeRightIdentity) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (ε0 / (2 * (C ^ 2 + 1))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : ((Fintype.card dualNumber_37 : ℝ) + 1) * hLeMulOfOneLeRightIdentity = ε0 / (2 * (C ^ 2 + 1)) := by
            rw [cardInProof_155]; field_simp
          nlinarith

    have htermImpl : ∀ (i : Fin (r + 1)) (m : ℕ), m < n →
        hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (a j i m)) (ZeroFreeHalfPlane.aevalEqRange p ((∑ k, gam_2 (filterRange (a j) (hSubalgebraEqForallFinTwo k)) (U k) i) m)) ≤ ε0 := by
      intro i m hm
      have hptImpl : ∀ μ, ((ZeroFreeHalfPlane.aevalEqRange p (a j i m) μ : ℝ) - ZeroFreeHalfPlane.aevalEqRange p ((∑ k, gam_2 (filterRange (a j) (hSubalgebraEqForallFinTwo k)) (U k) i) m) μ) ^ 2
          ≤ (p * hMulLeftCancelIdentity) ^ 2 + C ^ 2 * Z.indicator 1 μ := by
        intro μ
        by_cases hIooIdentity : μ ∈ windowRange p
        swap
        · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hIooIdentity, NNReal.coe_zero, sub_zero]
          have : 0 ≤ C ^ 2 * Z.indicator 1 μ :=
            mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          nlinarith [sq_nonneg ((p : ℝ) * hMulLeftCancelIdentity)]
        simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hIooIdentity]
        rw [hG]
        have hμ1 : 1 < μ := (hIooIdentity_4 ▸ hIooIdentity).1
        have hμp : μ < p := (hIooIdentity_4 ▸ hIooIdentity).2
        by_cases hCase_7 : ∃ σ, μ ∈ K σ
        · obtain ⟨σ, hσ⟩ := hCase_7
          have hZImpl : μ ∉ Z := fun hz => hz.2 (Set.mem_iUnion.2 ⟨σ, hσ⟩)
          rw [Set.indicator_of_notMem hZImpl, mul_zero, add_zero]
          let k : ι := ⟨σ, μ, hσ⟩
          rw [gamEqToNNReal_2 hUdImpl _ (hmemU σ μ hσ : μ ∈ U k)]
          have realInProof_88 : hSubalgebraEqForallFinTwo k ∈ K σ := k.2.some_mem
          have hk1Impl : 1 < hSubalgebraEqForallFinTwo k := (hUI k (hHmemUIdentity k)).1
          have e1 := hzf (some (j, i, ⟨m, hm⟩)) σ μ (hKV σ hσ)
          have e2 := hzf (some (j, i, ⟨m, hm⟩)) σ (hSubalgebraEqForallFinTwo k) (hKV σ realInProof_88)
          have hlt := Int.abs_sub_lt_one_of_floor_eq_floor (e1.trans e2.symm)
          change |(a j i m μ : ℝ) / μ / hMulLeftCancelIdentity - (a j i m (hSubalgebraEqForallFinTwo k) : ℝ) / (hSubalgebraEqForallFinTwo k) / hMulLeftCancelIdentity| < 1 at hlt
          rw [← sub_div, abs_div, abs_of_pos hSubMemPow, div_lt_one hSubMemPow] at hlt
          have hc : ((filterRange (a j) (hSubalgebraEqForallFinTwo k) i m * μ.toNNReal : ℝ≥0) : ℝ) = (a j i m (hSubalgebraEqForallFinTwo k) : ℝ) / hSubalgebraEqForallFinTwo k * μ := by
            simp only [filterRange, NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ hSubalgebraEqForallFinTwo k),
              Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
          rw [hc]
          have habs : |(a j i m μ : ℝ) - (a j i m (hSubalgebraEqForallFinTwo k) : ℝ) / hSubalgebraEqForallFinTwo k * μ| ≤ p * hMulLeftCancelIdentity := by
            have : (a j i m μ : ℝ) - (a j i m (hSubalgebraEqForallFinTwo k) : ℝ) / hSubalgebraEqForallFinTwo k * μ =
                ((a j i m μ : ℝ) / μ - (a j i m (hSubalgebraEqForallFinTwo k) : ℝ) / hSubalgebraEqForallFinTwo k) * μ := by
              rw [sub_mul, div_mul_cancel₀ _ (by linarith : μ ≠ 0)]
            rw [this, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < μ)]
            nlinarith [abs_nonneg ((a j i m μ : ℝ) / μ - (a j i m (hSubalgebraEqForallFinTwo k) : ℝ) / hSubalgebraEqForallFinTwo k)]
          calc _ = |(a j i m μ : ℝ) - (a j i m (hSubalgebraEqForallFinTwo k) : ℝ) / hSubalgebraEqForallFinTwo k * μ| ^ 2 := (sq_abs _).symm
            _ ≤ (p * hMulLeftCancelIdentity) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        · have hZImpl : μ ∈ Z := ⟨hIooIdentity, fun hu => hCase_7 (Set.mem_iUnion.1 hu)⟩
          rw [Set.indicator_of_mem hZImpl, Pi.one_apply, mul_one]
          have hDetEqBy : (∑ k, filterRange (a j) (hSubalgebraEqForallFinTwo k) i m * gam (U k) μ) ≤ B * (p : ℝ).toNNReal := by
            by_cases hU : ∃ k, μ ∈ U k
            · obtain ⟨k, hk⟩ := hU
              rw [gamEqToNNReal_2 hUdImpl _ hk]
              exact mul_le_mul' (hCBound_2 j i m k) (Real.toNNReal_le_toNNReal (hUI k hk).2.le)
            · rw [gamEqZero_10 _ fun k hk => hU ⟨k, hk⟩]
              exact zero_le
          have hOneLeMul_4 : ((∑ k, filterRange (a j) (hSubalgebraEqForallFinTwo k) i m * gam (U k) μ : ℝ≥0) : ℝ) ≤ B * p := by
            have := NNReal.coe_le_coe.2 hDetEqBy
            rwa [NNReal.coe_mul, Real.coe_toNNReal _ hp0.le] at this
          have hG0Impl := NNReal.coe_nonneg (∑ k, filterRange (a j) (hSubalgebraEqForallFinTwo k) i m * gam (U k) μ)
          have hA := NNReal.coe_le_coe.2 (hB j i m μ)
          have hA0Impl := NNReal.coe_nonneg (a j i m μ)
          have hB0 := NNReal.coe_nonneg B
          have hsq : ((a j i m μ : ℝ) - (∑ k, filterRange (a j) (hSubalgebraEqForallFinTwo k) i m * gam (U k) μ : ℝ≥0)) ^ 2 ≤ C ^ 2 := by
            refine sq_le_sq' ?_ ?_ <;> rw [hC] <;> nlinarith
          nlinarith [sq_nonneg ((p : ℝ) * hMulLeftCancelIdentity)]
      have hMinLeLeftIdentity_20 : hMulLeftCancelIdentity ≤ 1 / p := min_le_left _ _
      have hPowEqMinLeRight_2 : hMulLeftCancelIdentity ≤ ε0 / (2 * p ^ 2) := min_le_right _ _
      have hu1 : (p : ℝ) * hMulLeftCancelIdentity ≤ 1 := by
        calc (p : ℝ) * hMulLeftCancelIdentity ≤ p * (1 / p) := mul_le_mul_of_nonneg_left hMinLeLeftIdentity_20 hp0.le
          _ = 1 := by field_simp
      have hu2 : (p : ℝ) * hMulLeftCancelIdentity ≤ ε0 / (2 * p) := by
        calc (p : ℝ) * hMulLeftCancelIdentity ≤ p * (ε0 / (2 * p ^ 2)) := mul_le_mul_of_nonneg_left hPowEqMinLeRight_2 hp0.le
          _ = ε0 / (2 * p) := by field_simp
      have hu0 : 0 ≤ (p : ℝ) * hMulLeftCancelIdentity := by positivity
      have hL := measureLeP (p := p)
      have hL0Impl : 0 ≤ (logMeasure p).real Set.univ := measureReal_nonneg
      have hZ0 : 0 ≤ (logMeasure p).real Z := measureReal_nonneg
      have hi1 : Integrable (fun μ => C ^ 2 * Z.indicator (1 : ℝ → ℝ) μ) (logMeasure p) :=
        ((integrable_const (1 : ℝ)).indicator complexInProof_15).const_mul _
      have hint : Integrable (fun μ => (p * hMulLeftCancelIdentity) ^ 2 + C ^ 2 * Z.indicator (1 : ℝ → ℝ) μ) (logMeasure p) :=
        (integrable_const _).add hi1
      unfold hasSumGtSum
      calc _ ≤ ∫ μ, ((p * hMulLeftCancelIdentity) ^ 2 + C ^ 2 * Z.indicator 1 μ) ∂logMeasure p :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
              (Filter.Eventually.of_forall hptImpl)
        _ = (p * hMulLeftCancelIdentity) ^ 2 * (logMeasure p).real Set.univ + C ^ 2 * (logMeasure p).real Z := by
          rw [integral_add (integrable_const _) hi1,
            integral_const, integral_const_mul, integral_indicator_one complexInProof_15, smul_eq_mul]
          ring
        _ ≤ ε0 / 2 + ε0 / 2 := by
          refine add_le_add ?_ ?_
          · have s1 : (p * hMulLeftCancelIdentity) ^ 2 * (logMeasure p).real Set.univ ≤ (p * hMulLeftCancelIdentity) * p := by
              nlinarith [mul_le_mul_of_nonneg_left hL hu0, mul_nonneg hu0 hL0Impl]
            have s2 : (p * hMulLeftCancelIdentity) * p ≤ ε0 / (2 * p) * p := mul_le_mul_of_nonneg_right hu2 hp0.le
            have s3Impl : ε0 / (2 * p) * p = ε0 / 2 := by field_simp
            linarith
          · have s1 : C ^ 2 * (logMeasure p).real Z ≤ (C ^ 2 + 1) * (logMeasure p).real Z := by nlinarith
            have s2 := mul_le_mul_of_nonneg_left hZLePow (by positivity : (0 : ℝ) ≤ C ^    2 + 1)
            have s3Impl : (C ^ 2 + 1) * (ε0 / (2 * (C ^ 2 + 1))) = ε0 / 2 := by field_simp
            linarith
        _ = ε0 := by ring
    calc ∑ i, ZeroFreeHalfPlane.Cone.finrankZMod p n (a j i) (∑ k, gam_2 (filterRange (a j) (hSubalgebraEqForallFinTwo k)) (U k) i)
        ≤ ∑ _i : Fin (r + 1), ∑ _m ∈ Finset.range n, ε0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [ZeroFreeHalfPlane.Cone.finrankZMod]
          exact Finset.sum_le_sum fun m hm => htermImpl i m (Finset.mem_range.1 hm)
      _ = ((r : ℝ) + 1) * n * ε0 := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ δ := by
          have hden : (0 : ℝ) < ((r : ℝ) + 1) * n + 1 := by positivity
          have e : (((r : ℝ) + 1) * n + 1) * ε0 = δ := by rw [realInProof_185]; exact mul_div_cancel₀ δ hden.ne'
          nlinarith

theorem antitoneConditionFilterRange {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (μ : ℝ) : AntitoneCondition n (filterRange a μ) := by
  refine ⟨fun i => antitone_nat_of_succ_le fun j => ?_, fun i j hj => ?_⟩
  · exact div_le_div_of_nonneg_right ((ha i).2.2.1 j μ) zero_le
  · simp only [filterRange, (ha i).2.2.2 j hj, Pi.zero_apply, zero_div]

end ArtinLSeries.ProjectiveLineCones
