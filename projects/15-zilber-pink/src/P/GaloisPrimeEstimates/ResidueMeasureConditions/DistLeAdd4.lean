module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd3
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.NegLeNegTransLt2
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L}


private theorem coneIdentity_8 {p : ℕ} [Fact p.Prime] (hW : IooCondition) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.cardEqT p n a b = rangeIoi n a b := by
  unfold Cone.cardEqT rangeIoi
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [unfoldIndicatorOfMemEq_2 hW hlo (ha m), unfoldIndicatorOfMemEq_2 hW hlo (hb m)]
  unfold ArithmeticProofFramework.PrimePowerModules.weightInner
  refine measureEqIoi fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

private theorem rangeIoiLeLog {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (hm : ∀ m, Measurable (a m)) (h1 : ∀ m μ, a m μ ≤ 1)
    {Y : ℝ} (hY : 1 ≤ Y) (hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Y) : rangeIoi n a a ≤ n * Real.log Y := by
  unfold rangeIoi
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ Real.log Y := by
    intro m
    have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
      exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    calc ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioo (1 : ℝ) Y).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (a m μ).2 (a m μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a m μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
            · dsimp only
              rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs m μ h)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have ha1Impl : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
              rw [div_eq_mul_inv]
              calc (a m μ : ℝ) * a m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
                    gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log Y := by
          rw [setIntegral_indicator measurableSet_Ioo, Set.Ioi_inter_Ioo]
          rw [show max (0 : ℝ) 1 = 1 by norm_num, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hY, integral_inv_of_pos one_pos (by linarith), div_one]
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ _m ∈ Finset.range n, Real.log Y := Finset.sum_le_sum fun m _ => key m
    _ = n * Real.log Y := by simp

theorem PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc β q a)
    {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) : |radius (J.Y X) ^ 2 - rangeIoi sc.n a a| ≤ 100 * sc.e * sc.T := by
  obtain ⟨P, errInProof_14, hP⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω (J.names X hX) sc.oneStrictBound_3
  obtain ⟨E, hE⟩ := J.existsSubmoduleZMod_2 w hX P errInProof_14
  have hd := hP E (hE.mono (by linarith [sc.valuePos_2]))
  have h7 := sc.ω.naturalInProof P errInProof_14
  have hlo : sc.lo ≤ (P : ℝ) := (sc.existsComputableEffectiveCase P errInProof_14).1
  have hc : radius (w.derivationInProof.coneImpl P sc.n a E) ^ 2 = rangeIoi sc.n a a := by
    rw [← matrixEqPow, w.matrixEqCone P h7 J.of_applyInProof J.of_applyInProof hE.1, coneIdentity_8 w.fueterPolyaConjectureStatement hlo J.supp J.supp]
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast h7
    linarith [(sc.existsComputableEffectiveCase P errInProof_14).2]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, by linarith [(J.supp m μ h).2, (sc.existsComputableEffectiveCase P errInProof_14).1, (sc.existsComputableEffectiveCase P errInProof_14).2]⟩
  have hgT : rangeIoi sc.n a a ≤ sc.T := (rangeIoiLeLog J.of_applyInProof.1 J.le_one hHahnSeriesIdentity hs).trans sc.hLogLeT
  have hxc : |radius (J.Y X) - radius (w.derivationInProof.coneImpl P sc.n a E)| ≤ sc.e := by
    rw [← (w.polynomialIdentityIdentity_4 (J.subalgebraInProof_10 errInProof_14) (J.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans hd
  have hcTImpl : radius (w.derivationInProof.coneImpl P sc.n a E) ≤ √sc.T := by
    rw [← Real.sqrt_sq (valueNonneg _)]
    exact Real.sqrt_le_sqrt (hc ▸ hgT)
  have he1 : sc.e ≤ 1 := sc.oneStrictBound_3.le
  rw [← hc]
  exact powLeMul_3 (valueNonneg _) (valueNonneg _) hxc hcTImpl sc.valuePos he1 sc.tEqLeSelfPowLe

theorem PairMemDomUpperData.AtTopMeasureCondition.filterLeB {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc β q a) {X : MixedSampleSpace → expIdentity w.D q}
    (hX : IsUniformLocal X) : radius (J.Y X) ≤ 2 * √sc.T := by
  have h := J.rangeIoiLeMul w hX
  obtain ⟨P, errInProof_14, -⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω (J.names X hX) sc.oneStrictBound_3
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.naturalInProof P errInProof_14
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by linarith [(sc.existsComputableEffectiveCase P errInProof_14).2]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
    ⟨(J.supp m μ h').1, by linarith [(J.supp m μ h').2, (sc.existsComputableEffectiveCase P errInProof_14).1, (sc.existsComputableEffectiveCase P errInProof_14).2]⟩
  have hgT : rangeIoi sc.n a a ≤ sc.T := (rangeIoiLeLog J.of_applyInProof.1 J.le_one hHahnSeriesIdentity hs).trans sc.hLogLeT
  have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hsq : radius (J.Y X) ^ 2 ≤ (2 * √sc.T) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hT0Impl.le]
    have hEBound : sc.e * sc.T ≤ 1 := by
      have := mul_le_mul_of_nonneg_right sc.addLeLog hT0Impl.le
      rwa [div_mul_cancel₀ 1 hT0Impl.ne'] at this
    linarith [le_abs_self (radius (J.Y X) ^ 2 - rangeIoi sc.n a a), sc.tEqLeSelfPowLe]
  exact (pow_le_pow_iff_left₀ (valueNonneg _) (by positivity) (by norm_num)).1 hsq

theorem PairMemDomUpperData.AtTopMeasureCondition.matrixLeDist_2 {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc β q a)
    (hc : w.algebraMapInProof ≤ sc.T) (J' : w.AtTopMeasureCondition sc β q a') {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    |conePairing (J.Y X) (J'.Y X) - rangeIoi sc.n a a'| ≤ 100 * sc.e * sc.T := by
  have he := sc.valuePos
  have he1 := sc.oneDivLeOneDivOfLeLe
  have hT := sc.tEqLeSelfPowLe
  have hτ := sc.valuePos_2
  have good : ∀ P ∈ sc.ω.S, ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.DigitsCondition P sc.n (sc.τ / 10) E (w.submoduleInProof_5 β X) →
      radius (w.derivationInProof.coneImpl P sc.n a E) ^ 2 = rangeIoi sc.n a a ∧
        radius (w.derivationInProof.coneImpl P sc.n a' E) ^ 2 = rangeIoi sc.n a' a' ∧
        dist (w.derivationInProof.coneImpl P sc.n a E) (w.derivationInProof.coneImpl P sc.n a' E) ^ 2 =
          rangeIoi sc.n a a + rangeIoi sc.n a' a' - 2 * rangeIoi sc.n a a' := by
    intro P hP E hE
    have h7 := sc.ω.naturalInProof P hP
    have hlo : sc.lo ≤ (P : ℝ) := (sc.existsComputableEffectiveCase P hP).1
    have hu := hE.1
    have e1 : radius (w.derivationInProof.coneImpl P sc.n a E) ^ 2 = rangeIoi sc.n a a := by
      rw [← matrixEqPow, w.matrixEqCone P h7 J.of_applyInProof J.of_applyInProof hu, coneIdentity_8 w.fueterPolyaConjectureStatement hlo J.supp J.supp]
    have e2 : radius (w.derivationInProof.coneImpl P sc.n a' E) ^ 2 = rangeIoi sc.n a' a' := by
      rw [← matrixEqPow, w.matrixEqCone P h7 J'.of_applyInProof J'.of_applyInProof hu, coneIdentity_8 w.fueterPolyaConjectureStatement hlo J'.supp J'.supp]
    have e3Impl : conePairing (w.derivationInProof.coneImpl P sc.n a E) (w.derivationInProof.coneImpl P sc.n a' E) = rangeIoi sc.n a a' := by
      rw [w.matrixEqCone P h7 J.of_applyInProof J'.of_applyInProof hu, coneIdentity_8 w.fueterPolyaConjectureStatement hlo J.supp J'.supp]
    refine ⟨e1, e2, ?_⟩
    rw [integrableOnEqIoi, e1, e2, e3Impl]
  have hM := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (J.names X hX) (J'.names X hX)
  obtain ⟨P0, hP0, inlInr⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω hM (by linarith)
  obtain ⟨subalgebraInProof_4, hE0⟩ := J.existsSubmoduleZMod_2 w hX P0 hP0
  obtain ⟨g1, g2, continuousLinearMapInProof⟩ := good P0 hP0 subalgebraInProof_4 hE0
  have hQ : sc.ω.EvalGtNcardCondition (sc.e + sc.e) fun P => dist (w.polynomialIdentity P (J.Y X)) (w.polynomialIdentity P (J'.Y X)) ≤
      dist (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4) (w.derivationInProof.coneImpl P0 sc.n a' subalgebraInProof_4) + 2 * sc.e := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.existsSubmoduleZMod_2 w hX P hP
    obtain ⟨-, -, f3Impl⟩ := good P hP E hE
    have polynomialInProof_117 : dist (w.derivationInProof.coneImpl P sc.n a E) (w.derivationInProof.coneImpl P sc.n a' E) =
        dist (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4) (w.derivationInProof.coneImpl P0 sc.n a' subalgebraInProof_4) := by
      rw [← Real.sqrt_sq dist_nonneg, f3Impl, ← continuousLinearMapInProof, Real.sqrt_sq dist_nonneg]
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E (hE.mono (by linarith))
    have t1 := dist_triangle_right (w.polynomialIdentity P (J.Y X)) (w.polynomialIdentity P (J'.Y X)) (w.derivationInProof.coneImpl P sc.n a' E)
    have t2 := dist_triangle (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n a E) (w.derivationInProof.coneImpl P sc.n a' E)
    calc dist (w.polynomialIdentity P (J.Y X)) (w.polynomialIdentity P (J'.Y X))
        ≤ dist (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n a' E) + dist (w.polynomialIdentity P (J'.Y X)) (w.derivationInProof.coneImpl P sc.n a' E) := t1
      _ ≤ (dist (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n a E) +
            dist (w.derivationInProof.coneImpl P sc.n a E) (w.derivationInProof.coneImpl P sc.n a' E)) +
            dist (w.polynomialIdentity P (J'.Y X)) (w.derivationInProof.coneImpl P sc.n a' E) := add_le_add_left t2 _
      _ ≤ (sc.e + dist (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4) (w.derivationInProof.coneImpl P0 sc.n a' subalgebraInProof_4)) + sc.e :=
          add_le_add (add_le_add d1 polynomialInProof_117.le) d2
      _ = dist (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4) (w.derivationInProof.coneImpl P0 sc.n a' subalgebraInProof_4) + 2 * sc.e := by ring
  have hupImpl := w.distLeAdd_5 sc (J.approx X hX) (J'.approx X hX) J.subalgebraInProof_10 hc (by linarith) hQ
  have d1 := inlInr.1 subalgebraInProof_4 (hE0.mono (by linarith))
  have d2 := inlInr.2 subalgebraInProof_4 (hE0.mono (by linarith))
  have hred := w.distBound_24 P0 (J.Y X) (J'.Y X)
  have hlowImpl : dist (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4) (w.derivationInProof.coneImpl P0 sc.n a' subalgebraInProof_4) - 2 * sc.e ≤ dist (J.Y X) (J'.Y X) := by
    have t3Impl : dist (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4) (w.derivationInProof.coneImpl P0 sc.n a' subalgebraInProof_4) ≤
        dist (w.polynomialIdentity P0 (J.Y X)) (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4) + dist (w.polynomialIdentity P0 (J.Y X)) (w.polynomialIdentity P0 (J'.Y X)) +
          dist (w.polynomialIdentity P0 (J'.Y X)) (w.derivationInProof.coneImpl P0 sc.n a' subalgebraInProof_4) := by
      have := dist_triangle4 (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4) (w.polynomialIdentity P0 (J.Y X)) (w.polynomialIdentity P0 (J'.Y X))
        (w.derivationInProof.coneImpl P0 sc.n a' subalgebraInProof_4)
      rwa [dist_comm (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4) (w.polynomialIdentity P0 (J.Y X))] at this
    linarith
  have hx : |radius (J.Y X) - radius (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4)| ≤ sc.e := by
    rw [← (w.polynomialIdentityIdentity_4 (J.subalgebraInProof_10 hP0) (J.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans d1
  have hy : |radius (J'.Y X) - radius (w.derivationInProof.coneImpl P0 sc.n a' subalgebraInProof_4)| ≤ sc.e := by
    rw [← (w.polynomialIdentityIdentity_4 (J.subalgebraInProof_10 hP0) (J'.Y X)).2]
    exact (abs_dist_sub_le _ _ 0).trans d2
  have h7 : (7 : ℝ) ≤ P0 := by exact_mod_cast sc.ω.naturalInProof P0 hP0
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by linarith [(sc.existsComputableEffectiveCase P0 hP0).2]
  have hgT : ∀ {b : ℕ → ℝ → ℝ≥0}, w.AtTopMeasureCondition sc β q b → rangeIoi sc.n b b ≤ sc.T := fun {b} K =>
    (rangeIoiLeLog K.of_applyInProof.1 K.le_one hHahnSeriesIdentity fun m μ h' =>
      ⟨(K.supp m μ h').1, by linarith [(K.supp m μ h').2, (sc.existsComputableEffectiveCase P0 hP0).1, (sc.existsComputableEffectiveCase P0 hP0).2]⟩).trans
      sc.hLogLeT
  have hValueNeZero_23 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √(10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsTImpl : √sc.T ≤ sc.T / 10 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ sc.T by linarith)]
  have hcs : ∀ {c : ℝ}, 0 ≤ c → c ^ 2 ≤ sc.T → c ≤ √sc.T := fun {c} hc h => by
    rw [← Real.sqrt_sq hc]; exact Real.sqrt_le_sqrt h
  have hcx := hcs (valueNonneg _) (g1 ▸ hgT J)
  have hcyImpl := hcs (valueNonneg _) (g2 ▸ hgT J')
  have hD : dist (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4) (w.derivationInProof.coneImpl P0 sc.n a' subalgebraInProof_4) ≤ 2 * √sc.T := by
    have := dist_triangle (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4) 0 (w.derivationInProof.coneImpl P0 sc.n a' subalgebraInProof_4)
    rw [dist_comm 0] at this
    exact this.trans (by unfold radius at hcx hcyImpl; linarith)
  have hd : |dist (J.Y X) (J'.Y X) - dist (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4) (w.derivationInProof.coneImpl P0 sc.n a' subalgebraInProof_4)| ≤ 15 * sc.e :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have powBoundCastInjective := powLeAdd_7 (valueNonneg _) (valueNonneg _) hx hcx (by linarith)
  have toNNRealInProof_4 := powLeAdd_7 (valueNonneg _) (valueNonneg _) hy hcyImpl (by linarith)
  have valuationLePow := powLeAdd_7 dist_nonneg dist_nonneg hd hD (by linarith)
  have hip : conePairing (J.Y X) (J'.Y X) = (radius (J.Y X) ^ 2 + radius (J'.Y X) ^ 2 - dist (J.Y X) (J'.Y X) ^ 2) / 2 := rfl
  have hMulLeB_2 : rangeIoi sc.n a a' = (radius (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4) ^ 2 + radius (w.derivationInProof.coneImpl P0 sc.n a' subalgebraInProof_4) ^ 2 -
      dist (w.derivationInProof.coneImpl P0 sc.n a subalgebraInProof_4) (w.derivationInProof.coneImpl P0 sc.n a' subalgebraInProof_4) ^ 2) / 2 := by rw [g1, g2, continuousLinearMapInProof]; ring
  rw [hip, hMulLeB_2]
  have uniformPoints : sc.e * √sc.T ≤ sc.e * (sc.T / 10) := mul_le_mul_of_nonneg_left hsTImpl he.le
  have hEBound : 100 * sc.e ≤ sc.e * sc.T := by nlinarith
  rw [abs_le] at powBoundCastInjective toNNRealInProof_4 valuationLePow ⊢
  constructor <;> linarith [powBoundCastInjective.1, powBoundCastInjective.2, toNNRealInProof_4.1, toNNRealInProof_4.2, valuationLePow.1, valuationLePow.2]

theorem PairMemDomUpperData.AtTopMeasureCondition.distLeMul_12 {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc β q a)
    (hc : w.algebraMapInProof ≤ sc.T) (J' : w.AtTopMeasureCondition sc β q' a) {X : MixedSampleSpace → expIdentity w.D q} {X' : MixedSampleSpace → expIdentity w.D q'} (hX : IsUniformLocal X)
    (hX' : IsUniformLocal X') (h : eventProbability (fun o => w.submoduleInProof_5 β X o ≠ w.submoduleInProof_5 β X' o) ≤ sc.τ / 2) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e := by
  have hτ := sc.valuePos_2
  have hM := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (J.names X hX) (J'.names X' hX')
  have hQ : sc.ω.EvalGtNcardCondition (sc.e + sc.e) fun P => dist (w.polynomialIdentity P (J.Y X)) (w.polynomialIdentity P (J'.Y X')) ≤ 2 * sc.e := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.existsSubmoduleZMod_2 w hX P hP
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E ((hE.zModCondition h).mono (by linarith))
    calc dist (w.polynomialIdentity P (J.Y X)) (w.polynomialIdentity P (J'.Y X'))
        ≤ dist (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n a E) + dist (w.polynomialIdentity P (J'.Y X')) (w.derivationInProof.coneImpl P sc.n a E) :=
          dist_triangle_right _ _ _
      _ ≤ sc.e + sc.e := add_le_add d1 d2
      _ = 2 * sc.e := by ring
  have := w.distLeAdd_5 sc (J.approx X hX) (J'.approx X' hX') J.subalgebraInProof_10 hc
    (by linarith [sc.oneDivLeOneDivOfLeLe]) hQ
  linarith [sc.valuePos]

theorem PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc β q a) (hc : w.algebraMapInProof ≤ sc.T) (J' : w.AtTopMeasureCondition sc β q' a) {X : MixedSampleSpace → expIdentity w.D q}
    {X' : MixedSampleSpace → expIdentity w.D q'} (hX : IsUniformLocal X) (hX' : IsUniformLocal X') {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4)
    (h : eventProbability (fun o => w.submoduleInProof_5 β X o ≠ w.submoduleInProof_5 β X' o) ≤ τ₀) :
    dist (J.Y X) (J'.Y X') ≤ 20 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hτ := sc.valuePos_2
  have he := sc.valuePos
  have he1 := sc.oneDivLeOneDivOfLeLe
  have hT := sc.tEqLeSelfPowLe
  have hLeTransIdentity_56 : 0 ≤ τ₀ := le_trans (by unfold eventProbability; exact measureReal_nonneg) h
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ 1 / 100 := (div_le_self he.le (by linarith)).trans he1
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
      _ ≤ (sc.e / sc.T) ^ 1 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by simpa using h1
  have rEqZero : 0 ≤ binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hcone : ∀ P ∈ sc.ω.S, ∀ E E' : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.DigitsCondition P sc.n (sc.τ / 10) E (w.submoduleInProof_5 β X) →
      w.DigitsCondition P sc.n (sc.τ / 10) E' (w.submoduleInProof_5 β X') →
        dist (w.derivationInProof.coneImpl P sc.n a E) (w.derivationInProof.coneImpl P sc.n a E') ≤ 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
    intro P hP E E' hE hEImpl
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hnPImpl : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.existsComputableEffectiveCase P hP).2) (Nat.cast_nonneg _)).trans sc.hLogLeT
    have hpr : eventProbability (fun o => E o ≠ E' o) ≤ sc.τ / 10 + τ₀ + sc.τ / 10 := PairMemDomUpperData.DigitsCondition.integralBoundEqZero (hE.zModCondition h) hEImpl
    by_cases hx : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
    · have := w.derivationInProof.distLeMul_7 P J.of_applyInProof J.le_one hE.1 hEImpl.1 (hpr.trans (by linarith)) hx hnPImpl
      linarith
    · have hd := w.derivationInProof.distLeMul_7 P J.of_applyInProof J.le_one hE.1 hEImpl.1 (τ₀ := 1 / 2)
        (hpr.trans (by linarith)) le_rfl hnPImpl
      have hExpBound_9 : binEntropyBound (1 / 2) sc.T ≤ √sc.T := by
        unfold binEntropyBound
        refine Real.sqrt_le_sqrt ?_
        have := Real.binEntropy_le_log_two (p := 1 / 2)
        linarith [Real.log_two_lt_d9]
      have memComplSingletonIff_5 : √sc.T ≤ 5 * √(sc.T / 2) := by
        have h1 : √sc.T ≤ √(25 * (sc.T / 2)) := Real.sqrt_le_sqrt (by linarith)
        rwa [Real.sqrt_mul (by norm_num), show √(25 : ℝ) = 5 by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      have hlowImpl : √(sc.T / 2) ≤ binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
        unfold binEntropyBound
        refine Real.sqrt_le_sqrt ?_
        have hb := Real.binEntropy_nonneg (p := 2 * τ₀ + 2 * sc.τ) (by linarith) (by linarith)
        nlinarith
      linarith
  have hM := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (J.names X hX) (J'.names X' hX')
  have hQ : sc.ω.EvalGtNcardCondition (sc.e + sc.e) fun P => dist (w.polynomialIdentity P (J.Y X)) (w.polynomialIdentity P (J'.Y X')) ≤
      2 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hM le_rfl fun P hP hPQ => ?_
    obtain ⟨E, hE⟩ := J.existsSubmoduleZMod_2 w hX P hP
    obtain ⟨E', hEImpl⟩ := J'.existsSubmoduleZMod_2 w hX' P hP
    have d1 := hPQ.1 E (hE.mono (by linarith))
    have d2 := hPQ.2 E' (hEImpl.mono (by linarith))
    have t1 := dist_triangle_right (w.polynomialIdentity P (J.Y X)) (w.polynomialIdentity P (J'.Y X')) (w.derivationInProof.coneImpl P sc.n a E')
    have t2 := dist_triangle (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n a E) (w.derivationInProof.coneImpl P sc.n a E')
    calc dist (w.polynomialIdentity P (J.Y X)) (w.polynomialIdentity P (J'.Y X'))
        ≤ dist (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n a E') + dist (w.polynomialIdentity P (J'.Y X')) (w.derivationInProof.coneImpl P sc.n a E') := t1
      _ ≤ (dist (w.polynomialIdentity P (J.Y X)) (w.derivationInProof.coneImpl P sc.n a E) +
            dist (w.derivationInProof.coneImpl P sc.n a E) (w.derivationInProof.coneImpl P sc.n a E')) +
            dist (w.polynomialIdentity P (J'.Y X')) (w.derivationInProof.coneImpl P sc.n a E') := add_le_add_left t2 _
      _ ≤ (sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) + sc.e :=
          add_le_add (add_le_add d1 (hcone P hP E E' hE hEImpl)) d2
      _ = 2 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have := w.distLeAdd_5 sc (J.approx X hX) (J'.approx X' hX') J.subalgebraInProof_10 hc (by linarith) hQ
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
