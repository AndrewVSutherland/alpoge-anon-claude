module
public import P.WittLinearExtension.TeichmullerFibres.SubfieldDistinct
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.TeichmullerFibres.AlgebraicClosureEqAlgebraMap

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.TorStepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : MatrixZModCondition M}

theorem hCInvNeZero {C : ℝ≥0} (hC0Impl : C ≠ 0) {x y : M.F} {e : subgroupInProof_17 (M.Sub Unit)} {c : ℝ}
    (h : ArithmeticProofFramework.PrimePowerModules.CondSuccCondition x (e • C⁻¹ • y) c) : ArithmeticProofFramework.PrimePowerModules.CondSuccCondition (C • x) (e • y) (C * c) := by
  have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast hC0Impl
  have indepInProof_40 : C⁻¹ ≠ 0 := inv_ne_zero hC0Impl
  unfold ArithmeticProofFramework.PrimePowerModules.CondSuccCondition at h ⊢
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have h1 := h.1 (a / C)
    rw [L2Filtration.stepBoundInProof hC0Impl, subgroupInProof_17.stepBoundInProof]
    rw [subgroupInProof_17.stepBoundInProof, L2Filtration.stepBoundInProof indepInProof_40] at h1
    have e1 : (a / C - c) / ((C⁻¹ : ℝ≥0) : ℝ) = a - C * c := by
      rw [NNReal.coe_inv]; field_simp
    rwa [e1] at h1
  · have h2 := h.2 (a / C)
    rw [L2Filtration.stepBoundInProof hC0Impl, subgroupInProof_17.stepBoundInProof]
    rw [subgroupInProof_17.stepBoundInProof, L2Filtration.stepBoundInProof indepInProof_40] at h2
    have e2 : a / C / ((C⁻¹ : ℝ≥0) : ℝ) = a := by rw [NNReal.coe_inv]; field_simp
    have e3Impl : (a - C * c) / C = a / C - c := by field_simp
    rw [e2] at h2
    rw [e3Impl]
    exact h2

theorem artinLSeriesEqS (D : ℕ) (s : (PrimeFieldClosure p)ˣ) :
    ((ArtinLSeries.WittLinearExtension.adjoinRoot D s : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) ^ p ^ D = s := by
  have h := (iterateFrobeniusEquiv (PrimeFieldClosure p) p D).apply_symm_apply (s : PrimeFieldClosure p)
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at h
  exact h

theorem submonoidEndEqMatrix_2 {w : M.F} (hn : radius (submoduleInProof_34 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up w N.totalDegreeIffEval)) = radius w)
    (hupImpl : conePairing (submonoidEnd.coeffEqSupport _ N.up) (submoduleInProof_34 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up w N.totalDegreeIffEval)) = conePairing N.up w)
    (hdn : conePairing (submonoidEnd.coeffEqSupport _ N.totalDegreeIffEval) (submoduleInProof_34 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up w N.totalDegreeIffEval)) = conePairing N.totalDegreeIffEval w) :
    submonoidEnd.isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) N.up (submoduleInProof_34 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up w N.totalDegreeIffEval)) = -conePairing N.totalDegreeIffEval w ∧
      submonoidEnd.isIntegralToSubring OnePoint.infty N.totalDegreeIffEval (submoduleInProof_34 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up w N.totalDegreeIffEval)) = -conePairing N.up w ∧
      (submoduleInProof_34 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up w N.totalDegreeIffEval)).ringHomEqSupport ≤ -conePairing N.up w - conePairing N.totalDegreeIffEval w := by
  set h := submoduleInProof_34 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up w N.totalDegreeIffEval) with hh
  have H := submoduleInProof_52 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up w N.totalDegreeIffEval)
  rw [← hh] at H
  have h01Impl : ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ≠ ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by simp
  have hValueNeZero_38 : ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have hValueNeZero_36 : ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have ihInProof_2 : N.up ⊞₂ N.totalDegreeIffEval = 0 := N.topInProof
  have uInProof_3 : N.totalDegreeIffEval ⊞₂ N.up = 0 := N.topInProof.symm
  have u0 := submonoidEnd.addBound_8 (ξ := h) (s := ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (z := N.up) (z' := N.totalDegreeIffEval)
  rw [ihInProof_2, submonoidEnd.valueEqZero_29, hdn] at u0
  have lamGt := submonoidEnd.addBound_8 (ξ := h) (s := OnePoint.infty) (z := N.totalDegreeIffEval) (z' := N.up)
  rw [uInProof_3, submonoidEnd.valueEqZero_29, hupImpl] at lamGt
  have analyticAtInProof := addLeMatrix p hValueNeZero_38 N.up 0 H.fin
  rw [submonoidEnd.valueEqZero_29, boxEqTop, matrixIdentity, hupImpl] at analyticAtInProof
  have li := addLeMatrix p hValueNeZero_38 0 N.totalDegreeIffEval H.fin
  rw [submonoidEnd.valueEqZero_29, xIdentity, matrixIdentity, hdn] at li
  have c1 := submonoidEnd.matrixBound_3 (ξ := h) (s := ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (z := w)
  have c2 := (le_abs_self _).trans (matrixLeMul w (h.ringHomBound ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))))
  rw [submonoidEnd.matrixIdentityMatrixEq, hn] at c2
  have hE := H.eq
  have hsum : submonoidEnd.TotalDegreeTopCondition (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up w N.totalDegreeIffEval) h =
      submonoidEnd.isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) N.up h + submonoidEnd.isIntegralToSubring ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) w h +
        submonoidEnd.isIntegralToSubring OnePoint.infty N.totalDegreeIffEval h - h.ringHomEqSupport := by
    classical
    unfold submonoidEnd.TotalDegreeTopCondition ArithmeticProofFramework.PrimePowerModules.onePointZMod_3
    rw [Finset.sum_insert (by simp [h01Impl, hValueNeZero_38]), Finset.sum_insert (by simp [hValueNeZero_36]), Finset.sum_singleton]
    simp [ArithmeticProofFramework.PrimePowerModules.onePointZMod_8, h01Impl.symm, hValueNeZero_38.symm, hValueNeZero_36.symm]
    ring
  rw [hsum, hn] at hE
  have hsq : radius w ^ 2 = radius w * radius w := sq _
  refine ⟨by linarith, by linarith, by linarith⟩

theorem subfieldEqMatrix_2 (aevalIdentityEqZero_2 : ∀ a, N.up.rankMeasure {a} = 0) (hNu : N.up.firstMoment = 0)
    (hNdImpl : N.totalDegreeIffEval.firstMoment = 0) {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤)
    (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ} (hfp : ∀ D, D₀ ≤ D → N.TorCondition p D c y) :
    ∃ ξ : MonotoneCharZeroCondition p M, ξ.MatrixSubmonoidEndCondition ∧
      (∃ K : ℝ, ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → ∀ D : ℕ,
        ArithmeticProofFramework.PrimePowerModules.CondSuccCondition (ξ.ringHomBound ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
          (subgroupSub (N.tor p D (ArtinLSeries.WittLinearExtension.adjoinRoot D s))⁻¹ • y) (K / (p : ℝ) ^ D)) ∧
      submonoidEnd.isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) N.up ξ = -conePairing N.totalDegreeIffEval y ∧
      submonoidEnd.isIntegralToSubring OnePoint.infty N.totalDegreeIffEval ξ = -conePairing N.up y ∧
      ξ.ringHomEqSupport ≤ -conePairing N.up y - conePairing N.totalDegreeIffEval y := by
  obtain ⟨C, hCPos, valuationAlgebraMap_5⟩ := subfieldDistinct_2 aevalIdentityEqZero_2 htop hbot hfp
  have hC0Impl : C ≠ 0 := hCPos.ne'
  have hCr : (C : ℝ) ≠ 0 := by exact_mod_cast hC0Impl
  set h := submoduleInProof_34 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up (C⁻¹ • y) N.totalDegreeIffEval) with hh
  have hSLeUniv : ∀ s : OnePoint (PrimeFieldClosure p), h.ringHomBound s = ceilInProof N (C⁻¹ • y) s := fun s =>
    submoduleIdentity_2 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up (C⁻¹ • y) N.totalDegreeIffEval) s
  have hAddBound_20 : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → ∀ D : ℕ,
      ArithmeticProofFramework.PrimePowerModules.CondSuccCondition (h.ringHomBound ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
        (subgroupSub (N.tor p D (ArtinLSeries.WittLinearExtension.adjoinRoot D s))⁻¹ • C⁻¹ • y) (3 / (p : ℝ) ^ D) := by
    intro s hs D
    have h1 := valuationAlgebraMap_5 D (ArtinLSeries.WittLinearExtension.adjoinRoot D s) (by rw [artinLSeriesEqS]; exact hs)
    rw [artinLSeriesEqS] at h1
    rw [hSLeUniv]
    exact h1
  obtain ⟨hn, hupImpl, hdn⟩ := MvPolynomialArithmeticCondition.algebraicClosureEqAlgebraMap aevalIdentityEqZero_2 hNu hNdImpl htop hbot hCPos hAddBound_20
  obtain ⟨mvPolynomialInProof, condInrFilterGt, detBound⟩ := submonoidEndEqMatrix_2 hn hupImpl hdn
  have H := submoduleInProof_52 p (ArithmeticProofFramework.PrimePowerModules.onePointZMod_3 p) (ArithmeticProofFramework.PrimePowerModules.onePointZMod_8 N.up (C⁻¹ • y) N.totalDegreeIffEval)
  rw [← hh] at H
  have hiu : conePairing N.up (C⁻¹ • y) = (C⁻¹ : ℝ≥0) * conePairing N.up y := matrixIdentity_2 _ _ _
  have hidImpl : conePairing N.totalDegreeIffEval (C⁻¹ • y) = (C⁻¹ : ℝ≥0) * conePairing N.totalDegreeIffEval y := matrixIdentity_2 _ _ _
  rw [NNReal.coe_inv] at hiu hidImpl
  refine ⟨C • h, H.fin.smul C, ⟨3 * C, fun s hs D => ?_⟩, ?_, ?_, ?_⟩
  · rw [submonoidEnd.matrixMatrixIdentityEq]
    have h2 := hCInvNeZero hC0Impl (hAddBound_20 s hs D)
    have e : (3 * (C : ℝ)) / (p : ℝ) ^ D = C * (3 / (p : ℝ) ^ D) := by ring
    rw [e]
    exact h2
  · rw [submonoidEnd.mulIdentity_37, mvPolynomialInProof, hidImpl]
    field_simp
  · rw [submonoidEnd.mulIdentity_37, condInrFilterGt, hiu]
    field_simp
  · have torsionPoints : (C • h).ringHomEqSupport = C * h.ringHomEqSupport := by
      unfold submonoidEnd.ringHomEqSupport
      rw [submonoidEnd.matrixIdentity_64, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rw [torsionPoints]
    have hcomapImpl : (0 : ℝ) ≤ C := C.2
    have e : -conePairing N.up y - conePairing N.totalDegreeIffEval y = C * ((C : ℝ)⁻¹ * -conePairing N.up y - (C : ℝ)⁻¹ * conePairing N.totalDegreeIffEval y) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hcomapImpl
    rw [hiu, hidImpl] at detBound
    linarith

end ArtinLSeries.ProjectiveLineCones.TorStepTheory
