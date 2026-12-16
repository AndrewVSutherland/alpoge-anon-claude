module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.AbsAddLeGcongr
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MonotoneLeTopLe
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
import P.Framework.SubmoduleSystems.L2Filtrations.TendstoGeAtTop
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction
open scoped NNReal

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

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem distLeMul_96 (hM : M.mass = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b intermediateFieldFrame : ℕ} (hb : 1 ≤ b) {θ : ℝ} (hθ : 0 ≤ θ) (hBStrictBound : θ < b) (t : ℝ≥0)
    (ht : (t : ℝ) = κ⁻¹) (q : ℕ) :
    dist ((t • c.supportMemIdeal g hg q).shift (intermediateFieldFrame : ℝ)) (xiImpl c g hg hκ b intermediateFieldFrame θ q) ≤ b * √(q : ℝ) := by
  rw [← addGtEqNatAbs t (intermediateFieldFrame : ℝ) (c.supportMemIdeal g hg q)]
  unfold xiImpl
  have hd := L2Filtration.distEqIntegral (fun a => (t : ℝ) * a + intermediateFieldFrame) (artinLSeriesMatrix_2 κ b intermediateFieldFrame θ) (addGt_101 t intermediateFieldFrame)
    (unfoldGcongr_2 hκ b intermediateFieldFrame θ) (c.supportMemIdeal g hg q)
  have hNormEqLtOfLeOfLt_2 : (0 : ℝ) < b := by exact_mod_cast hb
  have key := L2Filtration.IntegralMapAemeasurableTheory.dLeReal (μ := (c.supportMemIdeal g hg q).rankMeasure)
    (f := fun a => (t : ℝ) * a + intermediateFieldFrame - artinLSeriesMatrix_2 κ b intermediateFieldFrame θ a) hNormEqLtOfLeOfLt_2.le hd
    (MeasureTheory.ae_of_all _ fun a => ?_)
  · rw [L2Filtration.rankMeasure_univ, FiniteMassSubmoduleSystem.subEqCard_3, Fintype.card_fin, hM, mul_one] at key
    exact key
  · simp only [artinLSeriesMatrix_2]
    set y : ℝ := a / κ + intermediateFieldFrame + θ with hy
    have h1 := Int.floor_le (y / b)
    have h2 := Int.lt_floor_add_one (y / b)
    have e : (b : ℝ) * (y / b) = y := by field_simp
    have h1Impl : (b : ℝ) * ⌊y / b⌋ ≤ y := by
      have := mul_le_mul_of_nonneg_left h1 hNormEqLtOfLeOfLt_2.le
      linarith
    have h2' : y - b < (b : ℝ) * ⌊y / b⌋ := by
      have := mul_lt_mul_of_pos_left h2 hNormEqLtOfLeOfLt_2
      rw [mul_add, e, mul_one] at this
      linarith
    have singleIdentity : (t : ℝ) * a = a / κ := by rw [ht]; ring
    rw [singleIdentity, abs_le]
    constructor <;> linarith

theorem filterLeDist (hM : M.mass = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b intermediateFieldFrame : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * intermediateFieldFrame) {θ : ℝ} (hθ : 0 ≤ θ) (hBStrictBound : θ < b)
    (htop : ∀ x ≤ -κ * ((intermediateFieldFrame : ℝ) - b), c.step x = SaturatedFamily.const ⊤)
    (hbot : ∀ x > κ * ((intermediateFieldFrame : ℝ) - b), c.step x = SaturatedFamily.const ⊥) {z : M.F} (hz : IsIntegerStepWithin z intermediateFieldFrame) (a' : M.F) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (subInProof_25 (z.shift intermediateFieldFrame) q) (aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q) ≤
        √(q : ℝ) * (dist z a' + √(radius a' ^ 2 + c.limUnderCofinite c / κ ^ 2 - 2 * c.isIntegralToSubring g a' / κ) + b + ε q) := by
  set t : ℝ≥0 := ⟨κ⁻¹, (inv_pos.2 hκ).le⟩ with ht
  have htrImpl : (t : ℝ) = κ⁻¹ := rfl
  set T : ℝ := radius a' ^ 2 + c.limUnderCofinite c / κ ^ 2 - 2 * c.isIntegralToSubring g a' / κ with hT
  set F : ℕ → ℝ := fun q => radius a' ^ 2 + (t : ℝ) ^ 2 * c.limUnderCofinite c -
    2 * (t : ℝ) * ((conePairing (subInProof_25 a' q) (c.supportMemIdeal g hg q) - conePairing (subInProof_25 (0 : M.F) q) (c.supportMemIdeal g hg q)) / q) with hF
  have onePointZMod_41 : Filter.Tendsto F Filter.atTop (nhds T) := by
    have e1 : T = (radius a' ^ 2 + (t : ℝ) ^ 2 * c.limUnderCofinite c) - 2 * (t : ℝ) * c.isIntegralToSubring g a' := by
      rw [hT, htrImpl]; ring
    rw [e1]
    refine (((SaturatedFiltration.tendstoGtMatrix_2 hg c a').const_mul (2 * (t : ℝ))).const_sub _).congr (fun q => ?_)
    simp only [hF]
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
    have hsq := distBound_78 (subInProof_25 a' q) (subInProof_25 (0 : M.F) q) (t • c.supportMemIdeal g hg q)
    rw [distIdentity_37 a' 0 q, RadialMetricAction.valuationIdentity_3, RadialMetricAction.matrixIdentity_2, RadialMetricAction.matrixIdentity_2, mul_pow,
      SaturatedFiltration.powEqMul_10 hg c q] at hsq
    have hCardIdentity_5 : (q : ℝ) * F q = q * dist a' 0 ^ 2 + (t : ℝ) ^ 2 * (q * c.limUnderCofinite c) -
        2 * ((t : ℝ) * conePairing (subInProof_25 a' q) (c.supportMemIdeal g hg q) - t * conePairing (subInProof_25 (0 : M.F) q) (c.supportMemIdeal g hg q)) := by
      simp only [hF, hn]
      field_simp
    rw [← Real.sqrt_mul hq0Impl.le, ← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (by rw [hCardIdentity_5]; exact hsq)
  have d3 : dist (subInProof_25 (0 : M.F) q ⊞₂ (t • c.supportMemIdeal g hg q).shift (intermediateFieldFrame : ℝ)) (aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q) ≤
      b * √(q : ℝ) := by
    unfold aevalIdentity_5
    calc _ ≤ dist (subInProof_25 (0 : M.F) q) (subInProof_25 (0 : M.F) q) +
          dist ((t • c.supportMemIdeal g hg q).shift (intermediateFieldFrame : ℝ)) (xiImpl c g hg hκ b intermediateFieldFrame θ q) := RadialMetricAction.distBound _ _ _ _
      _ ≤ b * √(q : ℝ) := by
        rw [dist_self, zero_add]
        exact distLeMul_96 hM c hg hκ hb hθ hBStrictBound t htrImpl q
  have triImpl := dist_triangle4 (subInProof_25 (z.shift intermediateFieldFrame) q) (subInProof_25 (a'.shift intermediateFieldFrame) q)
    (subInProof_25 (0 : M.F) q ⊞₂ (t • c.supportMemIdeal g hg q).shift (intermediateFieldFrame : ℝ)) (aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q)
  have e : √(q : ℝ) * (dist z a' + √T + b + (√(F q) - √T)) =
      √(q : ℝ) * dist z a' + √(q : ℝ) * √(F q) + b * √(q : ℝ) := by ring
  show _ ≤ √(q : ℝ) * (dist z a' + √T + b + (√(F q) - √T))
  rw [e]
  linarith

end ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54
