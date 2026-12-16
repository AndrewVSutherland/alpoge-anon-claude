module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.GaussianModels.StepRankIntegrals.OfApply
import P.Framework.PointHyperplaneModels.ModelAxioms.HzBox
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.BoxHxEq
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.MeasureIdentity
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.SubalgebraEndTopIntIdemData

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def asymptoticDist (Ξ x y : M.F) : ℝ := ⨅ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)

def IsAsymptotic (Ξ x y : M.F) : Prop := asymptoticDist Ξ x y = 0

def differenceMeasure (x y : M.F) : Measure ℝ := (L2Filtration.jointRankMeasure x y).map fun q => q.1 - q.2

private lemma matrixIdentity_306 (V x : M.F) (s : ℝ≥0) : conePairing V (x ⊞₂ s • V) = conePairing V x + s * radius V ^ 2 := by
  have e := congrArg (fun z => radius z ^ 2) (L2Filtration.addIdentity_144 x V s 1)
  simp only [powEqMatrix, valuationIdentity_3, matrixIdentity_2, mul_pow] at e
  push_cast at e
  nlinarith [matrixIdentity V x, matrixIdentity V (x ⊞₂ s • V)]

private lemma matrixIdentity_991 (x x' : M.F) (a c : ℝ≥0) :
    conePairing x' (a • x ⊞₂ c • x) = conePairing x' (a • x) + conePairing x' (c • x) := by
  rw [addIdentity_5, matrixIdentity_2, matrixIdentity_2, matrixIdentity_2]; push_cast; ring

private lemma distIdentity_165 {Ξ hyInProof_2 : M.F} (powerSeriesCoeff_13 : L2Filtration.IsOpposite Ξ hyInProof_2) {N : FiniteMassSubmoduleSystem.{0} K} {d : FiniteMassSubmoduleSystem.LaxHom M N}
    {V : N.F} (grImpl : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe d Ξ V) {y y' : M.F} (hy : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y)
    (hy' : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y') :
    dist (d.mapFiltration y) (d.mapFiltration y') = dist y y' ∧ conePairing (d.mapFiltration y) (d.mapFiltration y') = conePairing y y' := by
  have hr := grImpl.distIdentity_6 (powerSeriesCoeff_13.matrixIdentity_15 hy hy')
  refine ⟨hr, ?_⟩
  have h1 := integrableOnEqIoi (d.mapFiltration y) (d.mapFiltration y')
  have h2 := integrableOnEqIoi y y'
  rw [d.matrixIdentityEq_3, d.matrixIdentityEq_3, hr] at h1
  linarith

private lemma matrixIdentity_1069 {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (t : ℝ≥0) :
    conePairing u (u' ⊞₂ t • V) = conePairing u u' + t * conePairing u V := by
  have ht : conePairing (t • V) (u ⊞₂ u') = conePairing (t • V) u + conePairing (t • V) u' := by simp [matrixIdentity_4, h]; ring
  have hd := CastLEProdNonnegTheory.distBound_161
    (by rw [CastLEProdNonnegTheory.midIdentity_9 ht]; exact distIdentity_4 _ _)
    (by rw [dist_comm]; exact distIdentity_4 u' (t • V)) (distIdentity_4 u (t • V))
  rw [integrableOnEqIoi u u', integrableOnEqIoi u (u' ⊞₂ t • V), integrableOnEqIoi u' (u ⊞₂ t • V),
    powEqMatrix, powEqMatrix] at hd
  linarith [matrixBound u u' (t • V), matrixBound u' u (t • V), matrixIdentity u' u, matrixIdentity_2 t u V]

private lemma matrixMatrixIdentityEq_5 {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (t : ℝ≥0) :
    (u ⊞₂ u') ⊞₂ t • V = u ⊞₂ (u' ⊞₂ t • V) := by
  have e : conePairing u (u' ⊞₂ t • V) = conePairing u u' + conePairing u (t • V) := by
    rw [matrixIdentity_1069 h t, matrixIdentity_2]
  have hT : conePairing (u ⊞₂ u') (t • V) = conePairing u (t • V) + conePairing u' (t • V) := by
    rw [matrixIdentity_2, matrixIdentity_2, matrixIdentity_2, matrixIdentity _ V, h, matrixIdentity V u, matrixIdentity V u']
    ring
  have n1 := powEqMatrix (u ⊞₂ u') (t • V)
  have n2Impl := powEqMatrix u (u' ⊞₂ t • V)
  have hw : radius ((u ⊞₂ u') ⊞₂ t • V) ^ 2 = radius (u ⊞₂ (u' ⊞₂ t • V)) ^ 2 := by
    linarith [powEqMatrix u u', powEqMatrix u' (t • V)]
  refine wIdentity ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 hw).le ?_
  linarith [matrixBound u (u ⊞₂ u') (t • V), matrixBound u u u', matrixBound (u' ⊞₂ t • V) (u ⊞₂ u') (t • V),
    matrixBound (u' ⊞₂ t • V) u u', matrixBound u' u' (t • V), matrixBound (t • V) u' (t • V), matrixEqPow u,
    matrixIdentity ((u ⊞₂ u') ⊞₂ t • V) u, matrixIdentity ((u ⊞₂ u') ⊞₂ t • V) (u' ⊞₂ t • V),
    matrixIdentity (u' ⊞₂ t • V) u, matrixIdentity (u' ⊞₂ t • V) u', matrixIdentity (u' ⊞₂ t • V) (t • V),
    matrixIdentity (t • V) u', matrixEqPow u', matrixEqPow (t • V), powEqMatrix u u', powEqMatrix u' (t • V)]

private lemma matrixIdentity_912 {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (t : ℝ≥0) :
    conePairing V (u ⊞₂ (u' ⊞₂ t • V)) = conePairing V u + conePairing V (u' ⊞₂ t • V) := by
  rw [← matrixMatrixIdentityEq_5 h t, matrixIdentity_306, matrixIdentity_306, h]; ring

private lemma addIdentity_1100 {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have h' : conePairing V (u' ⊞₂ u) = conePairing V u' + conePairing V u := by rw [boxMidIdentityEq, h, add_comm]
  have h'' : conePairing V ((u ⊞₂ s • V) ⊞₂ u') = conePairing V (u ⊞₂ s • V) + conePairing V u' := by
    rw [boxMidIdentityEq, add_comm]; exact matrixIdentity_912 h' s
  rw [← matrixMatrixIdentityEq_5 h'' t, boxMidIdentityEq (u ⊞₂ s • V) u', ← matrixMatrixIdentityEq_5 h' s,
    boxMidIdentityEq u' u, L2Filtration.addIdentity_144]

private lemma matrixIdentity_1216 {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (s t : ℝ≥0) :
    conePairing (u ⊞₂ s • V) (u' ⊞₂ t • V) = conePairing u u' + t * conePairing u V + s * conePairing u' V + s * t * radius V ^ 2 := by
  have hy : conePairing V ((u' ⊞₂ t • V) ⊞₂ u) = conePairing V (u' ⊞₂ t • V) + conePairing V u := by
    rw [boxMidIdentityEq, add_comm, matrixIdentity_912 h]
  rw [matrixIdentity, matrixIdentity_1069 hy s, matrixIdentity _ u, matrixIdentity_1069 h t,
    matrixIdentity (u' ⊞₂ t • V) V, matrixIdentity_306 V u' t, matrixIdentity V u']
  ring

private lemma smulSubmoduleMatrixEq (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [addIdentity_1100 (matrixIdentity_991 x x' a c), addIdentity_5]

private lemma matrixBound_104 (x x' : M.F) (a b c d : ℝ≥0) : conePairing (a • x ⊞₂ b • x') (c • x ⊞₂ d • x') =
    a * c * radius x ^ 2 + (a * d + b * c) * conePairing x x' + b * d * radius x' ^ 2 := by
  rw [matrixIdentity_1216 (matrixIdentity_991 x x' a c), matrixIdentity_9, matrixIdentity_4, matrixIdentity_4, matrixEqPow]; ring

theorem distIdentity_6 (V u u' : M.F) (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := FiniteMassSubmoduleSystem.distIdentity_62 h t

theorem addIdentity_130 (V u u' : M.F) (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := addIdentity_1100 h s t

theorem measureIdentity_17 (V u u' : M.F) (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    differenceMeasure (u ⊞₂ V) (u' ⊞₂ V) = differenceMeasure u u' := by
  obtain ⟨N, d, V', hg⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M V
  have key {x y : M.F} (e : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y) :
      L2Filtration.jointRankMeasure (d.mapFiltration x) (d.mapFiltration y) = L2Filtration.jointRankMeasure x y := by
    refine L2Filtration.distEq _ _ _ (le_of_eq ?_)
    change conePairing (d.mapFiltration x) (d.mapFiltration y) = conePairing x y
    simp only [conePairing, FiniteMassSubmoduleSystem.LaxHom.matrixIdentityEq_3, hg.distIdentity_6 e]
  have e2 : conePairing V ((u ⊞₂ (1 : ℝ≥0) • V) ⊞₂ (u' ⊞₂ (1 : ℝ≥0) • V)) =
      conePairing V (u ⊞₂ (1 : ℝ≥0) • V) + conePairing V (u' ⊞₂ (1 : ℝ≥0) • V) := by
    rw [addIdentity_1100 h, matrixIdentity_306, matrixIdentity_306,
      matrixIdentity_306, h]; push_cast; ring
  unfold differenceMeasure
  rw [← one_smul ℝ≥0 V, ← key e2, hg.matrixIdentityLowIdentityEq, hg.matrixIdentityLowIdentityEq, one_smul,
    CastLEProdNonnegTheory.measureIdentity_24 hg.topInProof (hg.comapBound u) (hg.comapBound u'), key h]

theorem addIdentity_28 (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  L2Filtration.addIdentity_144 x V s t

theorem distIdentity_39 {𝒦 setInProof_5 : Set M.F} (spanInProof_19 : SmulBoxSpanDisjointUnionRightData 𝒦) (midInProof_3 : SmulBoxSpanDisjointUnionRightData setInProof_5)
    (h : ∀ x ∈ 𝒦, ∀ y ∈ setInProof_5, conePairing x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨CastLEProdNonnegTheory.distIdentity_69 spanInProof_19 midInProof_3 h hx hx' hy hy', CastLEProdNonnegTheory.matrixIdentity_301 spanInProof_19 midInProof_3 h hx hx' hy hy',
    CastLEProdNonnegTheory.boxHxEq spanInProof_19 midInProof_3 h hx hx' hy hy'⟩

theorem smulBoxIdentityGe (x x' : M.F) : SmulBoxMatrixInfixlData {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} := by
  refine ⟨⟨0, 0, by simp [boxEqTop]⟩,
    fun c _ ⟨a, b, h⟩ => ⟨c * a, c * b, by rw [h, boxIdentity, mul_smul, mul_smul]⟩,
    fun _ ⟨a, b, h⟩ _ ⟨c, d, h'⟩ => ⟨a + c, b + d, by rw [h, h', smulSubmoduleMatrixEq]⟩, ?_⟩
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
  rw [smulSubmoduleMatrixEq, matrixBound_104, matrixBound_104, matrixBound_104]; push_cast; ring

theorem matrixEqZero_58 {u x x' : M.F} (h : conePairing u x = 0) (h' : conePairing u x' = 0)
    (h'' : conePairing u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) : conePairing u (a • x ⊞₂ b • x') = 0 := by
  have lo (c d : ℝ≥0) : 0 ≤ conePairing u (c • x ⊞₂ d • x') :=
    (by simp [matrixIdentity_2, h, h'] : (0 : ℝ) = _).trans_le (matrixBound u _ _)
  have e := smulSubmoduleMatrixEq x x' a b b a
  rw [add_comm b a, ← boxIdentity] at e
  have up := matrixBound u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [e, matrixIdentity_2] at up
  nlinarith [lo a b, lo b a, (a + b).coe_nonneg]

theorem distIdentity_28 {N : FiniteMassSubmoduleSystem.{0} K} {d : FiniteMassSubmoduleSystem.LaxHom M N} {Ξ : M.F} {hyInProof_2 : N.F}
    (h : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe d Ξ hyInProof_2) (x y : M.F) : asymptoticDist Ξ x y = dist (d.mapFiltration x) (d.mapFiltration y) := by
  rw [h.distIdentity_59]; rfl

private theorem distMeasureLeDist_3 (Ξ x y : M.F) (t : ℝ≥0) :
    asymptoticDist Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

theorem tendstoGeDist_2 (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (asymptoticDist Ξ x y)) :=
  tendsto_atTop_ciInf (antitoneGeDist Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

theorem distMeasureNonneg (Ξ x y : M.F) : 0 ≤ asymptoticDist Ξ x y := Real.iInf_nonneg fun _ => dist_nonneg

theorem distMeasureLeDist (Ξ x y : M.F) : asymptoticDist Ξ x y ≤ dist x y := by
  simpa [RadialMetricAction.zero_smul', RadialMetricAction.boxEqTop] using distMeasureLeDist_3 Ξ x y 0

theorem distMeasureIdentity_2 (Ξ x y : M.F) : asymptoticDist Ξ x y = asymptoticDist Ξ y x := by simp only [asymptoticDist, dist_comm]

theorem distMeasureBound (Ξ x y z : M.F) : asymptoticDist Ξ x z ≤ asymptoticDist Ξ x y + asymptoticDist Ξ y z := by
  obtain ⟨_, _, _, g⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M Ξ
  simpa only [distIdentity_28 g] using dist_triangle _ _ _

theorem distMeasureIdentity (Ξ x y : M.F) (c : ℝ≥0) : asymptoticDist Ξ (c • x) (c • y) = c * asymptoticDist Ξ x y := by
  obtain ⟨_, d, _, g⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M Ξ
  simp only [distIdentity_28 g, d.continuousContinuousEq_2, RadialMetricAction.dist_smul_eq_mul]

theorem leAntisymmTransEq_2 {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : IsAsymptotic Ξ x y :=
  le_antisymm (by simpa [h] using distMeasureLeDist_3 Ξ x y t) (distMeasureNonneg Ξ x y)

theorem IsAsymptotic.castGtNeSec {Ξ x y : M.F} (h : IsAsymptotic Ξ x y) :
    x.rankMeasure = y.rankMeasure ∧ radius x = radius y ∧ conePairing Ξ x = conePairing Ξ y := by
  obtain ⟨N, d, hyInProof_2, hg⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M Ξ
  have hfil : d.mapFiltration x = d.mapFiltration y := dist_eq_zero.mp ((distIdentity_28 hg x y).symm.trans h)
  refine ⟨by rw [← d.matrixEq_2 x, ← d.matrixEq_2 y, hfil],
    by rw [← d.matrixIdentityEq_3 x, ← d.matrixIdentityEq_3 y, hfil], ?_⟩
  rw [RadialMetricAction.matrixIdentity, ← hg.lowIdentity x, hfil, hg.lowIdentity y, RadialMetricAction.matrixIdentity]

theorem iffDistMeasureHy {x y : M.F} : IsAsymptotic 0 x y ↔ x = y := by
  simp only [IsAsymptotic, asymptoticDist, RadialMetricAction.valueEqZero_10, RadialMetricAction.boxEqTop, ciInf_const, dist_eq_zero]

section finrankIdentityLowRange

variable {Ξ hyInProof_2 : M.F} (powerSeriesCoeff_13 : L2Filtration.IsOpposite Ξ hyInProof_2)

include powerSeriesCoeff_13

theorem distMeasureEqDist {y y' : M.F} (hy : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y) (hy' : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y') :
    asymptoticDist Ξ y y' = dist y y' := by
  obtain ⟨N, d, V, grImpl⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M Ξ
  exact (distIdentity_28 grImpl y y').trans (distIdentity_165 powerSeriesCoeff_13 grImpl hy hy').1

theorem matrixBound_28 {x y u : M.F} (hy : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y) (hu : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 u) :
    conePairing x u ≤ conePairing y u + asymptoticDist Ξ x y * radius u := by
  obtain ⟨N, d, V, grImpl⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M Ξ
  have h := matrixLeDist (d.mapFiltration u) (d.mapFiltration x) (d.mapFiltration y)
  rw [matrixIdentity (d.mapFiltration u), matrixIdentity (d.mapFiltration u), d.matrixIdentityEq_3, ← distIdentity_28 grImpl,
    (distIdentity_165 powerSeriesCoeff_13 grImpl hy hu).2] at h
  nlinarith [d.matrixNonpos x u]

theorem matrixInProof_107 {x x' y y' : M.F} (hy : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y) (hy' : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y')
    (h : IsAsymptotic Ξ x y) (h' : IsAsymptotic Ξ x' y') :
    conePairing x x' ≤ conePairing y y' ∧ (conePairing y y' ≤ conePairing x x' → IsAsymptotic Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V, grImpl⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M Ξ
  have ex := dist_eq_zero.1 ((distIdentity_28 grImpl x y).symm.trans h)
  have ex' := dist_eq_zero.1 ((distIdentity_28 grImpl x' y').symm.trans h')
  have hk := (distIdentity_165 powerSeriesCoeff_13 grImpl hy hy').2
  have hp : conePairing x x' ≤ conePairing y y' := by simpa [ex, ex', hk] using d.matrixNonpos x x'
  refine ⟨hp, fun hgeImpl => (distIdentity_28 grImpl _ _).trans ?_⟩
  rw [d.continuousContinuousEq (by rw [ex, ex', hk]; exact le_antisymm hgeImpl hp), d.continuousContinuousEq hk, ex, ex', dist_self]

theorem grpOverBound_2 {x y : ℕ → M.F} (hy : ∀ i, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (y i))
    (h : ∀ i, IsAsymptotic Ξ (x i) (y i)) (N : ℕ) :
    radius (grpOver x N) ^ 2 + asymptoticDist Ξ (grpOver x N) (grpOver y N) ^ 2 ≤ radius (grpOver y N) ^ 2 := by
  obtain ⟨N', d, V', grImpl⟩ := FiniteMassSubmoduleSystem.existsExistsSubTriv M Ξ
  have e i : d.mapFiltration (x i) = d.mapFiltration (y i) := dist_eq_zero.1 ((distIdentity_28 grImpl _ _).symm.trans (h i))
  have hm : d.mapFiltration (grpOver y N) = grpOver (fun i => d.mapFiltration (y i)) N :=
    grpOverIdentity_6 powerSeriesCoeff_13.smulStepCondition_2
      (fun u hu u' hu' => (distIdentity_28 grImpl u u').symm.trans (distMeasureEqDist powerSeriesCoeff_13 hu hu')) hy N
  have hN : (0 : ℝ) < N + 1 := by positivity
  have sp := distBound_36 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.mapFiltration (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.mapFiltration (grpOver x N))
  have le : ∑ i ∈ Finset.range (N + 1), dist (d.mapFiltration (grpOver x N)) (d.mapFiltration (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (grpOver x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← distIdentity_28 grImpl]
    exact pow_le_pow_left₀ (distMeasureNonneg _ _ _) (distMeasureLeDist _ _ _) 2
  have mvPolynomialBound_2 := (grpOverMembership x N).2.1
  have subIsSymm := (grpOverMembership (fun i => d.mapFiltration (y i)) N).2.1
  simp only [← e, d.matrixIdentityEq_3] at subIsSymm
  simp only [e] at subIsSymm
  rw [← grpOver, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, subIsSymm, ← hm,
    ← distIdentity_28 grImpl, d.matrixIdentityEq_3] at sp
  linarith [div_le_div_of_nonneg_right le hN.le]

end finrankIdentityLowRange

theorem leAntisymmLeOfLeOfEq {Ξ V V₁ V₂ x x' : M.F} (h : IsAsymptotic Ξ x x') (o₁ : L2Filtration.IsOpposite V V₁)
    (o₂ : L2Filtration.IsOpposite V V₂) (k₁ : L2Filtration.PairingsCancelOnSteps V V₁ x) (k₁' : L2Filtration.PairingsCancelOnSteps V V₁ Ξ) (k₂ : L2Filtration.PairingsCancelOnSteps V V₂ x')
    (k₂' : L2Filtration.PairingsCancelOnSteps V V₂ Ξ) : IsAsymptotic (Ξ ⊞₂ V) x x' := by
  have e : ∀ {W z}, L2Filtration.IsOpposite V W → L2Filtration.PairingsCancelOnSteps V W z → L2Filtration.PairingsCancelOnSteps V W Ξ → ∀ t : ℝ≥0,
      z ⊞₂ t • (Ξ ⊞₂ V) = (z ⊞₂ t • Ξ) ⊞₂ t • V := fun o hz powerSeriesCoeff_13 t => by
    rw [boxIdentity]
    exact ((o.smul t).elimShiftEq (o.smulStepCondition hz t) (o.smulStepCondition (o.smulStep powerSeriesCoeff_13 t) t)).symm
  refine le_antisymm ((ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ fun t => ?_).trans_eq
    (h : asymptoticDist Ξ x x' = 0)) (distMeasureNonneg _ _ _)
  simpa [e o₁ k₁ k₁', e o₂ k₂ k₂'] using distBound (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem submoduleSystemSub_7 {a b b' : M.F} (h : L2Filtration.IsOpposite a b) (h' : L2Filtration.IsOpposite a b') {ρ κ κ' : Type}
    [Fintype ρ] [Fintype κ] [Fintype κ'] (x : κ → M.F) (y : κ' → M.F)
    (hx : ∀ i, L2Filtration.PairingsCancelOnSteps a b (x i) ∧ L2Filtration.PairingsCancelOnSteps a b' (x i))
    (hy : ∀ k, L2Filtration.PairingsCancelOnSteps a b (y k) ∧ L2Filtration.PairingsCancelOnSteps a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, SubmoduleSystem.Sub.columnImage (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    FiniteMassSubmoduleSystem.rank (M := M) ((⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, SubmoduleSystem.Sub.columnImage (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  CastLEProdNonnegTheory.submoduleSystemSub_7 h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end ArithmeticProofFramework.ResidueGeometry
