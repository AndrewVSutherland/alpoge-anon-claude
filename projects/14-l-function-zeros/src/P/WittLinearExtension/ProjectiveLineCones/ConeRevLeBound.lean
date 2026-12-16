module
public import P.WittLinearExtension.ProjectiveLineCones.Bound
public import P.WittLinearExtension.ProjectiveLineCones.GamSubmoduleZMod

public import P.WittLinearExtension.ProjectiveLineCones.Bound
public import P.WittLinearExtension.ProjectiveLineCones.GamSubmoduleZMod
public import P.WittLinearExtension.ProjectiveLineCones.MatrixNonpos
public import P.WittLinearExtension.ProjectiveLineCones.ConeRevIdentity
public import P.WittLinearExtension.ProjectiveLineCones.SpanRangeGam2
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.ProjectiveLineCones.LamLow
public import P.WittLinearExtension.ProjectiveLineCones.SpanRangeGam
public import P.WittLinearExtension.ProjectiveLineCones.MatrixNonneg
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixIdentity
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Shift
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PointHyperplaneModels.ModelConstruction.LeComapMapLe
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DistLeMass
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.FinsuppEqAdd
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn
public import P.WittLinearExtension.ProjectiveLineCones.ConeGam

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}

private theorem coneNonneg_2 (a b : FinSignTypeAttributeData r) : 0 ≤ coneInProof_3 p 1 a b := by
  unfold coneInProof_3 ZeroFreeHalfPlane.Cone.cardEqT weightInner
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun μ => ?_
  positivity

private theorem coneRevEqCone_2 {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition 1 a) (ι : ℕ ↪ ℕ) (w : SpecAlgebraicClosureCarrier) :
    radius (coneRev S 1 a (submoduleZMod_53 ι r) w) ^ 2 = coneInProof_3 p 1 a a := by
  have hU : IsUniformLocal (submoduleZMod_53 (p := p) ι r) := IsOpenIsDenseTheory.subgroupZModFinrankIdentity (ι := ι)
  rw [← matrixEqPow]
  exact matrixIdentity_32 S ha ha hU w

private theorem lamConeRev_2 (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ windowRange p)
    (hok : SubringLamCondition p (gam U) lam) (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier} (hℓ : ∀ v, (ℓ v).idealInclusion p = v)
    {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : SpecAlgebraicClosureCarrier) {y : W.M.F}
    (hy : (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).subalgebraMvPolynomial W y) :
    OnePointInftyCondition (gamSubmoduleZMod S U lam ι r ℓ) (coneRev S 1 a (submoduleZMod_53 ι r) w ⊞₂ y) ∧
      L2Filtration.PairingsCancelOnSteps (S.spanRange_6 (gam U) lam ι 0 (r + 1)) (S.wittVector_4 (gam U) ι (low p 0 (r + 1)))
        (coneRev S 1 a (submoduleZMod_53 ι r) w ⊞₂ y) := by
  refine ⟨?_, PerfectRingOnePointTheory.stepInProof (S.wittVectorLow_2 (ι := ι) hok 0 (r + 1)).1.symm
    (spanRangeGam_3 S hW hUo hUI hok ha haU w) (spanRangeGam_2 S hW hUo hUI hok hy)⟩
  have h1 := lamSubmoduleZMod_2 S (ι := ι) hW hUo hUI hok hℓ ha haU w
  have h2 := lamInProof_43 S (ι := ι) (r := r) hW hUo hUI hok hℓ hy
  have hT := lamInProof_42 S (ι := ι) (r := r) hW hUo hUI hok hℓ
  rw [DiracSFiniteTheory.zModIff_7 (p := p)] at h1 h2 ⊢
  have h01Impl : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by
    intro h
    exact zero_ne_one (OnePoint.coe_injective h)
  have hValueNeZero_38 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have hValueNeZero_36 : ((1 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 1
  exact ⟨PerfectRingOnePointTheory.stepInProof (hT.topInProof _ _ h01Impl) h1.1 h2.1, PerfectRingOnePointTheory.stepInProof (hT.topInProof _ _ hValueNeZero_38) h1.2.1 h2.2.1,
    PerfectRingOnePointTheory.stepInProof (hT.topInProof _ _ hValueNeZero_36) h1.2.2 h2.2.2⟩

private theorem matrixNonneg_52 (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ windowRange p)
    (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier} (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition 1 a)
    (hfaImpl : UnivFilterCondition_2 p a) (w v : OnePoint (ZMod p)) :
    0 ≤ conePairing (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ w)) (coneRev S 1 a (submoduleZMod_53 ι r) (ℓ v)) := by
  have hU : IsUniformLocal (submoduleZMod_53 (p := p) ι r) := IsOpenIsDenseTheory.subgroupZModFinrankIdentity (ι := ι)
  have hUT := IsOpenIsDenseTheory.coneGam (r := r) hW hUo hUI
  by_cases hwv : w = v
  · subst hwv
    rw [matrixIdentity_32 S hUT ha hU]
    exact coneNonneg_2 _ _
  · have hc : SpecAlgebraicClosureCarrier.idealInclusion p (ℓ v) ≠ SpecAlgebraicClosureCarrier.idealInclusion p (ℓ w) := by rw [hℓ, hℓ]; exact Ne.symm hwv
    rw [matrixIdentity_401 S hUT ha IsOpenIsDenseTheory.coneGam_4.1                             hfaImpl hU hc]
    exact coneNonneg_2 _ _

private theorem mvPolynomialGtBit (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ windowRange p)
    (hok : SubringLamCondition p (gam U) lam) (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier} (hℓ : ∀ v, (ℓ v).idealInclusion p = v)
    (N : Finset (OnePoint (ZMod p))) {sumMemSubmodule_2 : OnePoint (ZMod p) → FinSignTypeAttributeData r} (hr : ∀ v, MeasurableConditionCondition 1 (sumMemSubmodule_2 v))
    (hrUImpl : ∀ v, ∀ i j, ∀ μ ∈ U, sumMemSubmodule_2 v i j μ = 0) (hrf : ∀ v, UnivFilterCondition_2 p (sumMemSubmodule_2 v))
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).subalgebraMvPolynomial W (y v))
    (δ σ : ℝ≥0) (w s : OnePoint (ZMod p)) :
    conePairing (coneRev S 1 (coneGam_3 r U δ σ) (submoduleZMod_53 ι r) (ℓ w))
      (fibZMod p N (fun v => coneRev S 1 (sumMemSubmodule_2 v) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) s) = 0 := by
  set x : OnePoint (ZMod p) → W.M.F := fun v => coneRev S 1 (sumMemSubmodule_2 v) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v with hxdef
  set Y := fibZMod p N x s with hAlgebraMapEqAeval
  set wittVector_4 := S.wittVector_4 (gam U) ι (low p 0 (r + 1)) with wittVectorGam
  set nV := S.spanRange_6 (gam U) lam ι 0 (r + 1) with spanRangeGam_4
  have hU : IsUniformLocal (submoduleZMod_53 (p := p) ι r) := IsOpenIsDenseTheory.subgroupZModFinrankIdentity (ι := ι)
  obtain ⟨ihInProof_2, hNBound_4, hOneLeLog_2⟩ := S.wittVectorLow_2 (ι := ι) hok 0 (r + 1)
  have hIntermediateFieldMembership : RenamingDisjointCondition (coordIndices (p ^ (0 + 1)) ι (r + 1)) wittVector_4 := IioEqRangeMapValEmbeddingUnivTheory.rangeImageWittVector S hok.pf le_rfl
  have integerInProof_16 : IsPolarToInvariants wittVector_4 := by
    rw [wittVectorGam, IioEqRangeMapValEmbeddingUnivTheory.wittVectorEqSpan S hok.pf]
    exact (IioEqRangeMapValEmbeddingUnivTheory.matrixConditionSpan_2 (fun l => IioEqRangeMapValEmbeddingUnivTheory.coneInProof_11 S hok.pf (IioEqRangeMapValEmbeddingUnivTheory.submoduleZModSubmoduleSubfield l)) (r + 1)).1
  have hopImpl : wittVector_4 ⊞₂ nV = 0 := ihInProof_2
  have hop' : nV ⊞₂ wittVector_4 = 0 := by rw [boxMidIdentityEq]; exact hopImpl
  have hlev : ∀ v ∈ N, conePairing (x v) wittVector_4 = 0 ∧ conePairing (x v) nV = 0 := by
    intro v hvImpl
    obtain ⟨-, hynImpl, hyz⟩ := matrixIdentity_58 (LevelLift.evalIffSmul_4 ihInProof_2) ⟨hNBound_4, LevelLift.subringIff.2 hOneLeLog_2⟩
      ⟨integerInProof_16, LevelLift.subringIff.2 hIntermediateFieldMembership⟩ (hy v hvImpl)
    have t1 := ArtinLSeries.RevBijectivePiFinTwoEquivTheory.matrixNonneg_28 S (ι := ι) hok (hr v) (hrUImpl v) (ℓ v)
    have t2 := ArtinLSeries.RevBijectivePiFinTwoEquivTheory.matrixNonneg_14 S (ι := ι) hok (hr v) (hrUImpl v) (ℓ v)
    change 0 ≤ conePairing (coneRev S 1 (sumMemSubmodule_2 v) (submoduleZMod_53 ι r) (ℓ v)) wittVector_4 at t1
    change 0 ≤ conePairing (coneRev S 1 (sumMemSubmodule_2 v) (submoduleZMod_53 ι r) (ℓ v)) nV at t2
    have b1Impl := matrixBound wittVector_4 (coneRev S 1 (sumMemSubmodule_2 v) (submoduleZMod_53 ι r) (ℓ v)) (y v)
    have b2Impl := matrixBound nV (coneRev S 1 (sumMemSubmodule_2 v) (submoduleZMod_53 ι r) (ℓ v)) (y v)
    have o := matrixNonpos_2 hopImpl (x v)
    rw [matrixIdentity wittVector_4, matrixIdentity wittVector_4, matrixIdentity wittVector_4] at b1Impl
    rw [matrixIdentity nV, matrixIdentity nV, matrixIdentity nV] at b2Impl
    rw [matrixIdentity] at hynImpl hyz
    constructor <;> linarith
  have hLtInProof_16 : conePairing Y wittVector_4 = 0 := OnePointIcoTheory.valueEqZero_115 hopImpl hlev s
  have hSqrtBound_2 : conePairing Y nV = 0 := OnePointIcoTheory.valueEqZero_115 hop' (fun v hvImpl => (hlev v hvImpl).symm) s
  obtain ⟨w', hw'⟩ : ∃ w' : OnePoint (ZMod p), w' ≠ w := by
    by_cases hs : w = OnePoint.infty
    · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hs]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, Ne.symm hs⟩
  have hptImpl : ∀ u : OnePoint (ZMod p), ∀ v ∈ N, 0 ≤ conePairing (x v) (IsOpenIsDenseTheory.mvPolynomialEqAeval S U lam ι r (ℓ u)) := by
    intro u v hvImpl
    have e1 := matrixNonneg_52 S hW hUo hUI ι hℓ (hr v) (hrf v) u v
    have e2 : conePairing (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ u)) (y v) = 0 :=
      matrixEqZero_8 (matrixCondition_10 S (IsOpenIsDenseTheory.coneGam hW hUo hUI) hU _) (NatCastApplyNsmulLeNsmulLeftTheory.rangeImageSubring S (IsOpenIsDenseTheory.coneGam hW hUo hUI) ι _)
        (hy v hvImpl)
    have b1Impl := matrixBound (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ u)) (coneRev S 1 (sumMemSubmodule_2 v) (submoduleZMod_53 ι r) (ℓ v)) (y v)
    have b2Impl := matrixBound (x v) (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ u)) (((r : ℝ≥0) / 2) • nV)
    rw [matrixIdentity_2, (hlev v hvImpl).2, mul_zero] at b2Impl
    rw [matrixIdentity (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ u)) (x v)] at b1Impl
    change _ ≤ conePairing (x v) (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ u) ⊞₂ ((r : ℝ≥0) / 2) • nV) at b2Impl
    have : conePairing (x v) (IsOpenIsDenseTheory.mvPolynomialEqAeval S U lam ι r (ℓ u)) =
        conePairing (x v) (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ u) ⊞₂ ((r : ℝ≥0) / 2) • nV) := rfl
    linarith
  have hAevalIdentity_7 : SpecAlgebraicClosureCarrier.idealInclusion p (ℓ w) ≠ SpecAlgebraicClosureCarrier.idealInclusion p (ℓ w') := by rw [hℓ, hℓ]; exact Ne.symm hw'
  have hLamIdentity_67 : IsOpenIsDenseTheory.mvPolynomialEqAeval S U lam ι r (ℓ w) ⊞₂ IsOpenIsDenseTheory.mvPolynomialEqAeval S U lam ι r (ℓ w') = 0 :=
    IsOpenIsDenseTheory.lamInProof_31 S hW hUo hUI hok hAevalIdentity_7
  have hMatrixIdentity_187 : conePairing Y (IsOpenIsDenseTheory.mvPolynomialEqAeval S U lam ι r (ℓ w)) = 0 := by
    refine OnePointIcoTheory.valueEqZero_115 hLamIdentity_67 (fun v hvImpl => ?_) s
    have a1 := hptImpl w v hvImpl
    have a2 := hptImpl w' v hvImpl
    have o := matrixNonpos_2 hLamIdentity_67 (x v)
    constructor <;> linarith
  have hWittVectorEqBy_7 : IdealIndRenameBindData nV wittVector_4 Y := by
    have hk := cardIdentityCard (C := N) (z := x) (L2Filtration.IsOpposite.symm ihInProof_2)
      (fun v hvImpl => (lamConeRev_2 S hW hUo hUI hok ι hℓ (hr v) (hrUImpl v) (ℓ v) (hy v hvImpl)).2) s
    exact (L2Filtration.IsOpposite.sEqStep (L2Filtration.IsOpposite.symm ihInProof_2) Y).1 hk
  have hParEqToExt : IdealIndRenameBindData nV wittVector_4 (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ w)) :=
    (L2Filtration.IsOpposite.sEqStep (L2Filtration.IsOpposite.symm ihInProof_2) _).1 (IsOpenIsDenseTheory.spanRangeGam S hW hUo hUI hok (ℓ w))
  have hMatrixIdentity_124 : conePairing Y (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ w)) = 0 := by
    have h := IdealIndRenameBindData.matrixBound (valueEqZero_12 hop' ((r : ℝ≥0) / 2)) (hParEqToExt.stepCondition _) (hWittVectorEqBy_7.stepCondition _)
    have e : conePairing Y (IsOpenIsDenseTheory.mvPolynomialEqAeval S U lam ι r (ℓ w)) =
        conePairing Y (coneRev S 1 (coneInProof_6 r 1 (gam U)) (submoduleZMod_53 ι r) (ℓ w) ⊞₂ ((r : ℝ≥0) / 2) • nV) := rfl
    rw [← e, hMatrixIdentity_187, matrixIdentity_2, hSqrtBound_2, mul_zero, add_zero] at h
    exact h.symm
  rw [NatCastApplyNsmulLeNsmulLeftTheory.submoduleZModEqGam S hW hUo hUI hok ι δ σ (ℓ w), matrixIdentity]
  have h := IdealIndRenameBindData.matrixBound (valueEqZero_12 hopImpl (σ - δ * (r : ℝ≥0) / 2)) ((hParEqToExt.symm.smul δ).stepCondition _)
    (hWittVectorEqBy_7.symm.stepCondition _)
  rw [h, matrixIdentity_2, matrixIdentity_2, hMatrixIdentity_124, hLtInProof_16, mul_zero, mul_zero, add_zero]

theorem coneRevLeBound_2 (hW : ZeroFreeHalfPlane.IooCondition) {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ windowRange p ∧ ∃ lam : ℝ≥0, SubringLamCondition p (gam (U k)) lam)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p)))
    (a b : OnePoint (ZMod p) → κ → ℝ≥0) (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier) (hℓ : ∀ v, (ℓ v).idealInclusion p = v)
    {Δ : Type} {Z' : MixedSampleSpace → Δ} (hZ' : (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).LocSetoidCondition Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, IsFixedByStabilizer Z' (y v)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => coneRev S 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, a v k • gam (U k)))
            (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, b v k • gam (U k)))) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, a v k • gam (U k)))
        (fun v => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k, b v k • gam (U k))) 0 + radius (fibZMod p N y s) ^ 2 := by
  classical
  have hUo : ∀ k, IsOpen (U k) ∧ U k ⊆ windowRange p := fun k => ⟨(hU k).1, (hU k).2.1⟩
  have hoff : ∀ v ∈ N, (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).subalgebraMvPolynomial W (y v) := fun v hvImpl => IsFixedByStabilizer.existsMvPolynomialAeval (hy v hvImpl) hZ'
  have hEqInProof_35 : ∀ (c : κ → ℝ≥0) (T : Finset κ), Measurable (∑ k ∈ T, c k • gam (U k)) ∧
      ∃ B : ℝ≥0, ∀ μ, (∑ k ∈ T, c k • gam (U k)) μ ≤ B := fun c T => NatCastApplyNsmulLeNsmulLeftTheory.measurableGeGam U hUo c T
  have coefficientNormInProof : ∀ (v : OnePoint (ZMod p)) (T : Finset κ),
      MeasurableConditionCondition 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k ∈ T, a v k • gam (U k))) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k ∈ T, b v k • gam (U k)))) :=
    fun v T => NatCastApplyNsmulLeNsmulLeftTheory.coneInProof_26 (hEqInProof_35 (a v) T).1 (hEqInProof_35 (b v) T).1 (hEqInProof_35 (a v) T).2 (hEqInProof_35 (b v) T).2
  have key : ∀ T : Finset κ,
      radius (fibZMod p N (fun v => coneRev S 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k ∈ T, a v k • gam (U k)))
        (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k ∈ T, b v k • gam (U k)))) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 =
      ∑ k ∈ T, coneInProof_3 p 1 (coneGam_3 r (U k) (onePointZMod_7 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2)))
        (coneGam_3 r (U k) (onePointZMod_7 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2))) +
        radius (fibZMod p N y s) ^ 2 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have hU' : IsUniformLocal (submoduleZMod_53 (p := p) ι r) := IsOpenIsDenseTheory.subgroupZModFinrankIdentity (ι := ι)
      have e0 : ∀ v ∈ N, coneRev S 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k ∈ (∅ : Finset κ), a v k • gam (U k)))
          (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k ∈ (∅ : Finset κ), b v k • gam (U k)))) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v = y v := by
        intro v _
        have ht : artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k ∈ (∅ : Finset κ), a v k • gam (U k)))
            (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k ∈ (∅ : Finset κ), b v k • gam (U k))) =
            (0 : ℝ≥0) • artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k ∈ (∅ : Finset κ), a v k • gam (U k)))
              (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ k ∈ (∅ : Finset κ), b v k • gam (U k))) := by
          funext i j μ
          simp [artinLSeries_15, ZeroFreeHalfPlane.Cone.coneInProof_2]
        rw [ht, coneRevEq S (coefficientNormInProof v ∅) 0 hU', RadialMetricAction.valueEqZero_3, boxMidIdentityEq, boxEqTop]
      rw [memMapInvFunEq e0 s]
      simp
    | insert k T hk ih =>
      obtain ⟨lam, hok⟩ := (hU k).2.2
      set sumMemSubmodule_2 : OnePoint (ZMod p) → FinSignTypeAttributeData r := fun v => artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ j ∈ T, a v j • gam (U j)))
        (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ j ∈ T, b v j • gam (U j))) with hrestImpl
      have hr : ∀ v, MeasurableConditionCondition 1 (sumMemSubmodule_2 v) := fun v => coefficientNormInProof v T
      have hrUImpl : ∀ v, ∀ i j, ∀ μ ∈ U k, sumMemSubmodule_2 v i j μ = 0 := by
        intro v i j μ hμ
        simp only [hrestImpl, artinLSeries_15, ZeroFreeHalfPlane.Cone.coneInProof_2]
        split_ifs
        · simp only [Pi.add_apply, Pi.smul_apply, NatCastApplyNsmulLeNsmulLeftTheory.gamEqZero_9 U hdisj (a v) hk μ hμ,
            NatCastApplyNsmulLeNsmulLeftTheory.gamEqZero_9 U hdisj (b v) hk μ hμ, add_zero]
          exact smul_zero _
        · simp
      have hrf : ∀ v, UnivFilterCondition_2 p (sumMemSubmodule_2 v) := fun v => NatCastApplyNsmulLeNsmulLeftTheory.addApplySmulApply _ _
      set x : OnePoint (ZMod p) → W.M.F := fun v => coneRev S 1 (sumMemSubmodule_2 v) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v with hx
      have hsingle : ∀ v, MeasurableConditionCondition 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (a v k • gam (U k))) (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (b v k • gam (U k)))) := by
        intro v
        have h := coefficientNormInProof v {k}
        simpa using h
      have e1 : ∀ v ∈ N, coneRev S 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ j ∈ insert k T, a v j • gam (U j)))
          (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (∑ j ∈ insert k T, b v j • gam (U j)))) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ y v =
          coneRev S 1 (artinLSeries_15 r (ZeroFreeHalfPlane.Cone.coneInProof_2 1 ((fun v => a v k) v • gam (U k)))
            (ZeroFreeHalfPlane.Cone.coneInProof_2 1 ((fun v => b v k) v • gam (U k)))) (submoduleZMod_53 ι r) (ℓ v) ⊞₂ x v := by
        intro v hvImpl
        rw [Finset.sum_insert hk, Finset.sum_insert hk, NatCastApplyNsmulLeNsmulLeftTheory.coneIdentity_51]
        exact NatCastApplyNsmulLeNsmulLeftTheory.zMod_8 S (hsingle v) (hr v) ι (ℓ v) (hoff v hvImpl)
      have hkx : ∀ v ∈ N, OnePointInftyCondition (gamSubmoduleZMod S (U k) lam ι r ℓ) (x v) := fun v hvImpl =>
        (lamConeRev_2 S hW (hU k).1 (hU k).2.1 hok ι hℓ (hr v) (hrUImpl v) (ℓ v) (hoff v hvImpl)).1
      have existsDenCast : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps (S.spanRange_6 (gam (U k)) lam ι 0 (r + 1)) (S.wittVector_4 (gam (U k)) ι (low p 0 (r + 1))) (x v) :=
        fun v hvImpl => (lamConeRev_2 S hW (hU k).1 (hU k).2.1 hok ι hℓ (hr v) (hrUImpl v) (ℓ v) (hoff v hvImpl)).2
      rw [memMapInvFunEq e1 s, coneRevIdentity_6 S hW (hU k).1 (hU k).2.1 hok hℓ N (fun v => a v k) (fun v => b v k) hkx existsDenCast s,
        powEqMatrix, mvPolynomialGtBit S hW (hU k).1 (hU k).2.1 hok ι hℓ N hr hrUImpl hrf hoff _ _ _ s, ih,
        coneRevEqCone_2 S (NatCastApplyNsmulLeNsmulLeftTheory.gamIdentityConeGam hW (hU k).1 (hU k).2.1 _ _) ι, Finset.sum_insert hk]
      ring
  have h := key Finset.univ
  have h2 := NatCastApplyNsmulLeNsmulLeftTheory.sumLeBound (r := r) U hUo hdisj N a b
  linarith

end ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory
