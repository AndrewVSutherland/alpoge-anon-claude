module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.MinMax
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.HqGeOfTendsto2
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MonotoneLeTopLe
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqFam
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
import P.Framework.SubmoduleSystems.L2Filtrations.TendstoGeAtTop
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.MixedMoment
import P.Framework.SubmoduleSystems.L2Filtrations.PowEqMeasure
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.InfLeSupMinTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction MeasureTheory
open scoped NNReal

namespace IntegralSmulNnrealMeasureAeOfAeMapTheory

theorem addGt_101 (t : ℝ≥0) (s : ℝ) : L2Filtration.PrimesPminLogPminData fun a : ℝ => (t : ℝ) * a + s := by
  refine ⟨fun x y hxy => ?_, ⟨t + |s|, fun a => ?_⟩⟩
  · have : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
    linarith
  · have h1 : |(t : ℝ) * a + s| ≤ t * |a| + |s| := by
      calc |(t : ℝ) * a + s| ≤ |(t : ℝ) * a| + |s| := abs_add_le _ _
        _ = t * |a| + |s| := by rw [abs_mul, NNReal.abs_eq]
    nlinarith [abs_nonneg a, abs_nonneg s, t.2, mul_nonneg (abs_nonneg s) (abs_nonneg a)]

theorem mulGt_45 (t : ℝ≥0) : L2Filtration.PrimesPminLogPminData fun a : ℝ => (t : ℝ) * a := by
  simpa using addGt_101 t 0

theorem addGtEqNatAbs {L : Type*} [CompleteRankLattice L] (t : ℝ≥0) (s : ℝ) (x : L2Filtration L) :
    L2Filtration.comp (fun a => (t : ℝ) * a + s) (addGt_101 t s) x = (t • x).shift s := by
  rw [L2Filtration.maxMinEq t (mulGt_45 t) x]
  apply L2Filtration.ext
  funext a
  rw [L2Filtration.comp_step, L2Filtration.natAbsEqStep, L2Filtration.comp_step]
  refine iSup_congr fun y => ?_
  have e : (a ≤ (t : ℝ) * y + s) ↔ (a - s ≤ (t : ℝ) * y) := by
    constructor <;> intro h <;> linarith
  simp only [Set.mem_setOf_eq, e]

theorem distBound_78 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (W O V : X) :
    dist W (O ⊞₂ V) ^ 2 ≤ dist W O ^ 2 + radius V ^ 2 - 2 * (conePairing W V - conePairing O V) := by
  have h1 := RadialMetricAction.matrixBound W O V
  have h2 := RadialMetricAction.powEqMatrix O V
  have e1 : conePairing W (O ⊞₂ V) = (radius W ^ 2 + radius (O ⊞₂ V) ^ 2 - dist W (O ⊞₂ V) ^ 2) / 2 := rfl
  have e2 : conePairing W O = (radius W ^ 2 + radius O ^ 2 - dist W O ^ 2) / 2 := rfl
  linarith

theorem minGt_6 (t : ℝ≥0) (s L : ℝ) (hL : 0 ≤ L) :
    L2Filtration.PrimesPminLogPminData fun a : ℝ => min (max ((t : ℝ) * a + s) 0) L := by
  refine ⟨fun x y hxy => ?_, ⟨L, fun a => ?_⟩⟩
  · have : (t : ℝ) * x + s ≤ t * y + s := by
      have h : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
      linarith
    exact min_le_min_right _ (max_le_max_right _ this)
  · have h0 : 0 ≤ min (max ((t : ℝ) * a + s) 0) L := le_min (le_max_right _ _) hL
    have h1 : min (max ((t : ℝ) * a + s) 0) L ≤ L := min_le_right _ _
    rw [abs_of_nonneg h0]
    nlinarith [mul_nonneg hL (abs_nonneg a)]

theorem minLePow {u v L : ℝ} (hv0Impl : 0 ≤ v) (algebraMapInProof_161 : v ≤ L) :
    (u - min (max u 0) L) ^ 2 ≤ (u - v) ^ 2 := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, min_eq_left (hv0Impl.trans algebraMapInProof_161), sub_zero]
    nlinarith [mul_nonneg hv0Impl (by linarith : (0 : ℝ) ≤ v - 2 * u)]
  · rw [max_eq_left hu]
    rcases le_total u L with hIntegrableIdentity | hIntegrableIdentity
    · rw [min_eq_left hIntegrableIdentity, sub_self]
      nlinarith [sq_nonneg (u - v)]
    · rw [min_eq_right hIntegrableIdentity]
      nlinarith [mul_nonneg (sub_nonneg.2 algebraMapInProof_161) (by linarith : (0 : ℝ) ≤ 2 * u - v - L)]

theorem minMax_11 {y θ L : ℝ} {b : ℕ} (hb : 1 ≤ b) (hθ : 0 ≤ θ) (hBStrictBound : θ < b) :
    |min (max y 0) L - b * ⌊min (max (y + θ) 0) L / b⌋| ≤ b := by
  have hNormEqLtOfLeOfLt_2 : (0 : ℝ) < b := by exact_mod_cast hb
  have hvu : min (max (y + θ) 0) L ≤ min (max y 0) L + θ := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have huv : min (max y 0) L ≤ min (max (y + θ) 0) L :=
    min_le_min_right _ (max_le_max_right _ (by linarith))
  set v := min (max (y + θ) 0) L with hvImpl
  have h1 := Int.floor_le (v / b)
  have h2 := Int.lt_floor_add_one (v / b)
  have e : (b : ℝ) * (v / b) = v := by field_simp
  have h1Impl : (b : ℝ) * ⌊v / b⌋ ≤ v := by
    have := mul_le_mul_of_nonneg_left h1 hNormEqLtOfLeOfLt_2.le
    linarith
  have h2' : v - b < (b : ℝ) * ⌊v / b⌋ := by
    have := mul_lt_mul_of_pos_left h2 hNormEqLtOfLeOfLt_2
    rw [mul_add, e, mul_one] at this
    linarith
  rw [abs_le]
  constructor <;> linarith

end IntegralSmulNnrealMeasureAeOfAeMapTheory

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem valueNeZero_416 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) : onePointMatrix g ≠ 0 := by
  intro h
  simp only [onePointMatrix, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h
  apply hg
  rw [Matrix.det_fin_two, h.1, h.2]
  ring

theorem realIciGe (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0) (q : ℕ) :
    (c.supportMemIdeal g hg q).rankMeasure = (q : ℝ≥0) • (c.fiber p).rankMeasure := by
  refine L2Filtration.measureExtOfIciEq _ fun a => ?_
  have e : ((q : ℝ≥0) • (c.fiber p).rankMeasure).real (Set.Ici a) = (q : ℝ) * (c.fiber p).rankMeasure.real (Set.Ici a) := by
    simp [Measure.real, ENNReal.toReal_mul]
  rw [e, L2Filtration.rankMeasure_Ici_eq_val_step, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq]
  change (q : ℝ) * FiniteMassSubmoduleSystem.rank ((c.step a).fiber p) = FiniteMassSubmoduleSystem.rank ((c.step a).supportMemIdeal g q)
  rw [SaturatedFamily.tendstoNhdsUniqueEq _ hp, SaturatedFamily.mulIdentity_17 (hg := hg)]

theorem filterLeDist (hM : M.mass = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b intermediateFieldFrame : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * intermediateFieldFrame) {θ : ℝ} (hθ : 0 ≤ θ) (hBStrictBound : θ < b)
    {z : M.F} (hz : IsIntegerStepWithin z intermediateFieldFrame) (a' : M.F) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (subInProof_25 (z.shift intermediateFieldFrame) q) (subInProof_100 c g hg hκ b intermediateFieldFrame θ q) ≤
        √(q : ℝ) * (2 * (dist z a' + √(radius a' ^ 2 + c.limUnderCofinite c / κ ^ 2 - 2 * c.isIntegralToSubring g a' / κ)) + b + ε q) := by
  set t : ℝ≥0 := ⟨κ⁻¹, (inv_pos.2 hκ).le⟩ with ht
  have htrImpl : (t : ℝ) = κ⁻¹ := rfl
  have hNormEqLtOfLeOfLt_2 : (0 : ℝ) < b := by exact_mod_cast hb
  set T : ℝ := radius a' ^ 2 + c.limUnderCofinite c / κ ^ 2 - 2 * c.isIntegralToSubring g a' / κ with hT
  set F : ℕ → ℝ := fun q => radius a' ^ 2 + (t : ℝ) ^ 2 * c.limUnderCofinite c -
    2 * (t : ℝ) * ((conePairing (subInProof_25 a' q) (c.supportMemIdeal g hg q) - conePairing (subInProof_25 (0 : M.F) q) (c.supportMemIdeal g hg q)) / q) with hF
  have onePointZMod_41 : Filter.Tendsto F Filter.atTop (nhds T) := by
    have e1 : T = (radius a' ^ 2 + (t : ℝ) ^ 2 * c.limUnderCofinite c) - 2 * (t : ℝ) * c.isIntegralToSubring g a' := by
      rw [hT, htrImpl]; ring
    rw [e1]
    refine (((SaturatedFiltration.tendstoGtMatrix_2 hg c a').const_mul (2 * (t : ℝ))).const_sub _).congr (fun q => ?_)
    simp only [hF]
  have hp := valueNeZero_416 hg
  set f : M.F := c.fiber (onePointMatrix g) with hf
  have hfaImpl : dist (t • f) a' ≤ √T := by
    have hPowIdentityIdentity_2 : c.limUnderCofinite c = radius f ^ 2 := SaturatedFiltration.powIdentity_8 c hp
    have hcon : c.isIntegralToSubring g a' ≤ conePairing a' f := SaturatedFiltration.matrixBound_3 hg c a'
    have e1 : conePairing a' (t • f) = (radius a' ^ 2 + radius (t • f) ^ 2 - dist a' (t • f) ^ 2) / 2 := rfl
    rw [RadialMetricAction.matrixIdentity_2, RadialMetricAction.valuationIdentity_3, htrImpl] at e1
    have hk : 0 ≤ κ⁻¹ := (inv_pos.2 hκ).le
    have h3 : κ⁻¹ * c.isIntegralToSubring g a' ≤ κ⁻¹ * conePairing a' f := mul_le_mul_of_nonneg_left hcon hk
    have e2 : c.limUnderCofinite c / κ ^ 2 = (κ⁻¹ * radius f) ^ 2 := by rw [hPowIdentityIdentity_2]; field_simp
    have e3Impl : 2 * c.isIntegralToSubring g a' / κ = 2 * (κ⁻¹ * c.isIntegralToSubring g a') := by field_simp
    have hsq : dist (t • f) a' ^ 2 ≤ T := by
      rw [dist_comm, hT, e2, e3Impl]
      nlinarith
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (t • f) a')]
    exact Real.sqrt_le_sqrt hsq
  have hzf : dist (t • f) z ≤ dist z a' + √T := by
    have := dist_triangle (t • f) a' z
    rw [dist_comm a' z] at this
    linarith
  have hzr : ∀ᵐ p ∂(L2Filtration.jointRankMeasure f z), p.2 ∈ Set.Icc (-(intermediateFieldFrame : ℝ)) intermediateFieldFrame := by
    have h1 : z.step (-(intermediateFieldFrame : ℝ)) = ⊤ := hz.2.1
    have h2 : ∀ a > (intermediateFieldFrame : ℝ), z.step a = ⊥ := by
      intro a ha
      rw [hz.1 a]
      have hc : (intermediateFieldFrame : ℤ) + 1 ≤ ⌈a⌉ := by
        rw [Int.add_one_le_iff, Int.lt_ceil]
        exact_mod_cast ha
      have hc' : (intermediateFieldFrame : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast hc
      have := z.anti hc'
      rw [hz.2.2] at this
      exact le_bot_iff.1 this
    have := L2Filtration.aMemIcc h1 h2
    rw [← L2Filtration.map_snd_jointRankMeasure f z] at this
    exact ae_of_ae_map measurable_snd.aemeasurable this
  have extraInProof := IntegralSmulNnrealMeasureAeOfAeMapTheory.addGt_101 t (intermediateFieldFrame : ℝ)
  have hClosureMembership := IntegralSmulNnrealMeasureAeOfAeMapTheory.minGt_6 t (intermediateFieldFrame : ℝ) (2 * (intermediateFieldFrame : ℝ)) (by positivity)
  have hDistStrictBound : dist (t • f) z ^ 2 = ∫ p, ((t : ℝ) * p.1 - p.2) ^ 2 ∂(L2Filtration.jointRankMeasure f z) := by
    have e := L2Filtration.powEqMeasure (L2Filtration.dilate t f) (L2Filtration.dilate 1 z)
    rw [L2Filtration.measureIdentity_13, integral_map (by fun_prop) (by fun_prop)] at e
    rw [L2Filtration.arithmeticActionLeftMulMatrix]
    conv_lhs => rw [← L2Filtration.evalIffEqX z]
    simp only [NNReal.coe_one, one_mul] at e
    exact e
  have hint : Integrable (fun p : ℝ × ℝ => ((t : ℝ) * p.1 - p.2) ^ 2) (L2Filtration.jointRankMeasure f z) := by
    have h := (((L2Filtration.memLpGtMeasure f z).integrable_sq.const_mul ((t : ℝ) ^ 2)).sub
      ((L2Filtration.integrableGtMeasure_4 f z).const_mul (2 * (t : ℝ)))).add (L2Filtration.memLpGtMeasure_2 f z).integrable_sq
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have key : ∀ q : ℕ, dist (L2Filtration.comp _ extraInProof (c.supportMemIdeal g hg q)) (L2Filtration.comp _ hClosureMembership (c.supportMemIdeal g hg q)) ≤
      √(q : ℝ) * dist (t • f) z := by
    intro q
    have hd := L2Filtration.IntegralMapAemeasurableTheory.distEqIntegral _ _ extraInProof hClosureMembership (c.supportMemIdeal g hg q)
    rw [realIciGe c hg hp q, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_natCast] at hd
    have hI : ∫ a, ((t : ℝ) * a + intermediateFieldFrame - min (max ((t : ℝ) * a + intermediateFieldFrame) 0) (2 * (intermediateFieldFrame : ℝ))) ^ 2 ∂f.rankMeasure ≤
        dist (t • f) z ^ 2 := by
      rw [hDistStrictBound, ← L2Filtration.map_fst_jointRankMeasure f z, integral_map measurable_fst.aemeasurable (by fun_prop)]
      refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) hint (hzr.mono fun p hp2 => ?_)
      have h := IntegralSmulNnrealMeasureAeOfAeMapTheory.minLePow (u := (t : ℝ) * p.1 + intermediateFieldFrame) (v := p.2 + intermediateFieldFrame) (L := 2 * (intermediateFieldFrame : ℝ))
        (by linarith [hp2.1]) (by linarith [hp2.2])
      refine le_of_le_of_eq h ?_
      ring
    have hsq : dist (L2Filtration.comp _ extraInProof (c.supportMemIdeal g hg q)) (L2Filtration.comp _ hClosureMembership (c.supportMemIdeal g hg q)) ^ 2 ≤
        (√(q : ℝ) * dist (t • f) z) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), hd]
      exact mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg q)
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (by positivity : 0 ≤ √(q : ℝ) * dist (t • f) z)]
    exact Real.sqrt_le_sqrt hsq
  have weierstrassCurve_31 : ∀ q : ℕ, dist (L2Filtration.comp _ hClosureMembership (c.supportMemIdeal g hg q)) (subgroupMvPolynomial c g hg hκ b intermediateFieldFrame θ q) ≤ b * √(q : ℝ) := by
    intro q
    unfold subgroupMvPolynomial
    have hd := L2Filtration.IntegralMapAemeasurableTheory.distEqIntegral _ _ hClosureMembership (minMax_7 hκ b intermediateFieldFrame θ) (c.supportMemIdeal g hg q)
    have key2Impl := L2Filtration.IntegralMapAemeasurableTheory.dLeReal (μ := (c.supportMemIdeal g hg q).rankMeasure)
      (f := fun a => min (max ((t : ℝ) * a + intermediateFieldFrame) 0) (2 * (intermediateFieldFrame : ℝ)) - minMax_5 κ b intermediateFieldFrame θ a) hNormEqLtOfLeOfLt_2.le hd
      (ae_of_all _ fun a => ?_)
    · rw [L2Filtration.rankMeasure_univ, FiniteMassSubmoduleSystem.subEqCard_3, Fintype.card_fin, hM, mul_one] at key2Impl
      exact key2Impl
    · have singleIdentity : (t : ℝ) * a + intermediateFieldFrame = a / κ + intermediateFieldFrame := by rw [htrImpl]; ring
      simp only [minMax_5]
      rw [singleIdentity]
      exact IntegralSmulNnrealMeasureAeOfAeMapTheory.minMax_11 hb hθ hBStrictBound
  refine ⟨fun q => √(F q) - √T, ?_, fun q hq => ?_⟩
  · have h2 := ((Real.continuous_sqrt.tendsto T).comp onePointZMod_41).sub_const (√T)
    rw [sub_self] at h2
    exact h2
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : radius a' = dist a' 0 := rfl
  have d1 : dist (subInProof_25 (z.shift intermediateFieldFrame) q) (subInProof_25 (a'.shift intermediateFieldFrame) q) = √(q : ℝ) * dist z a' := by
    rw [distIdentity_40, L2Filtration.distIdentity_17]
  have d2 : dist (subInProof_25 (a'.shift intermediateFieldFrame) q) (subInProof_25 (0 : M.F) q ⊞₂ (t • c.supportMemIdeal g hg q).shift (intermediateFieldFrame : ℝ)) ≤
      √(q : ℝ) * √(F q) := by
    rw [ArithmeticProofFramework.BinaryForms.natAbsIdentity_11, RadialMetricAction.boxMidIdentityEq (subInProof_25 (0 : M.F) q), L2Filtration.natAbsIdentity_2, L2Filtration.distIdentity_17,
      RadialMetricAction.boxMidIdentityEq]
    have hsq := IntegralSmulNnrealMeasureAeOfAeMapTheory.distBound_78 (subInProof_25 a' q) (subInProof_25 (0 : M.F) q) (t • c.supportMemIdeal g hg q)
    rw [distIdentity_37 a' 0 q, RadialMetricAction.valuationIdentity_3, RadialMetricAction.matrixIdentity_2, RadialMetricAction.matrixIdentity_2, mul_pow,
      SaturatedFiltration.powEqMul_10 hg c q] at hsq
    have hCardIdentity_5 : (q : ℝ) * F q = q * dist a' 0 ^ 2 + (t : ℝ) ^ 2 * (q * c.limUnderCofinite c) -
        2 * ((t : ℝ) * conePairing (subInProof_25 a' q) (c.supportMemIdeal g hg q) - t * conePairing (subInProof_25 (0 : M.F) q) (c.supportMemIdeal g hg q)) := by
      simp only [hF, hn]
      field_simp
    rw [← Real.sqrt_mul hq0Impl.le, ← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (by rw [hCardIdentity_5]; exact hsq)
  have d3 : dist (subInProof_25 (0 : M.F) q ⊞₂ (t • c.supportMemIdeal g hg q).shift (intermediateFieldFrame : ℝ))
      (subInProof_25 (0 : M.F) q ⊞₂ L2Filtration.comp _ hClosureMembership (c.supportMemIdeal g hg q)) ≤ √(q : ℝ) * dist (t • f) z := by
    calc _ ≤ dist (subInProof_25 (0 : M.F) q) (subInProof_25 (0 : M.F) q) +
          dist ((t • c.supportMemIdeal g hg q).shift (intermediateFieldFrame : ℝ)) (L2Filtration.comp _ hClosureMembership (c.supportMemIdeal g hg q)) := RadialMetricAction.distBound _ _ _ _
      _ ≤ √(q : ℝ) * dist (t • f) z := by
        rw [dist_self, zero_add, ← IntegralSmulNnrealMeasureAeOfAeMapTheory.addGtEqNatAbs]
        exact key q
  have mulLePow : dist (subInProof_25 (0 : M.F) q ⊞₂ L2Filtration.comp _ hClosureMembership (c.supportMemIdeal g hg q)) (subInProof_100 c g hg hκ b intermediateFieldFrame θ q) ≤
      b * √(q : ℝ) := by
    unfold subInProof_100
    calc _ ≤ dist (subInProof_25 (0 : M.F) q) (subInProof_25 (0 : M.F) q) +
          dist (L2Filtration.comp _ hClosureMembership (c.supportMemIdeal g hg q)) (subgroupMvPolynomial c g hg hκ b intermediateFieldFrame θ q) := RadialMetricAction.distBound _ _ _ _
      _ ≤ b * √(q : ℝ) := by
        rw [dist_self, zero_add]
        exact weierstrassCurve_31 q
  have t1 := dist_triangle4 (subInProof_25 (z.shift intermediateFieldFrame) q) (subInProof_25 (a'.shift intermediateFieldFrame) q)
    (subInProof_25 (0 : M.F) q ⊞₂ (t • c.supportMemIdeal g hg q).shift (intermediateFieldFrame : ℝ))
    (subInProof_25 (0 : M.F) q ⊞₂ L2Filtration.comp _ hClosureMembership (c.supportMemIdeal g hg q))
  have t2 := dist_triangle (subInProof_25 (z.shift intermediateFieldFrame) q) (subInProof_25 (0 : M.F) q ⊞₂ L2Filtration.comp _ hClosureMembership (c.supportMemIdeal g hg q))
    (subInProof_100 c g hg hκ b intermediateFieldFrame θ q)
  have hs0 : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have h5 : √(q : ℝ) * dist (t • f) z ≤ √(q : ℝ) * (dist z a' + √T) := mul_le_mul_of_nonneg_left hzf hs0
  have e : √(q : ℝ) * (2 * (dist z a' + √T) + b + (√(F q) - √T)) =
      √(q : ℝ) * dist z a' + √(q : ℝ) * √(F q) + √(q : ℝ) * (dist z a' + √T) + b * √(q : ℝ) := by ring
  show _ ≤ √(q : ℝ) * (2 * (dist z a' + √T) + b + (√(F q) - √T))
  rw [e]
  linarith

end ArtinLSeries.NodeInterpolation.InfLeSupMinTheory
