module

public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.RationalPointApproximation.FamilyOperations.DistLeMul4
public import P.RationalPointApproximation.FamilyOperations.SupportMonomial
import P.RationalPointApproximation.FamilyOperations.CastFin
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.ResidueGeometry.UnipotentAveraging.ExpMemC
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.DetNeZeroOnePoint
import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CeilSubIntCastAntiTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ExportDependsOnTheory
open FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem topLeIffAnti {K : Type} [Field K] {M : FiniteMassSubmoduleSystem K} {y : M.F} {ρ R : ℕ} (h : BinaryForms.IsIntegerStepWithin y ρ)
    (hρ : ρ ≤ R) : BinaryForms.IsIntegerStepWithin y R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hR : (ρ : ℝ) ≤ R := by exact_mod_cast hρ
  refine ⟨h1, ?_, ?_⟩
  · apply top_unique
    rw [← h2]
    exact y.anti (by linarith)
  · apply le_bot_iff.mp
    rw [← h3]
    exact y.anti (by linarith)

theorem supportMonomialEqY {K : Type} [Field K] {M : FiniteMassSubmoduleSystem K} {y : M.F} {R : ℕ} (h : BinaryForms.IsIntegerStepWithin y R) :
    BinaryForms.roundedTruncation R y = y := by
  unfold BinaryForms.roundedTruncation
  rw [Ultralimits.TransIsBigOCeilLtAddOneTheory.lamIdentity_2 h]
  apply L2Filtration.ext
  funext a
  rw [L2Filtration.inlBoundEqStep]
  simp only [zero_add, sub_zero, div_one, one_mul]
  exact (h.1 a).symm

theorem supportMonomialFoldr {K : Type} [Field K] {M : FiniteMassSubmoduleSystem K} {ι : Type} (u : ι → M.F) {R : ℕ}
    (hu : ∀ i, BinaryForms.IsIntegerStepWithin (u i) R) (l : List ι) :
    BinaryForms.IsIntegerStepWithin ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R) := by
  induction l with
  | nil => simpa using ExpectSumCommExpectConstTheory.ceilNonpos
  | cons a l ih =>
    have h := supportMonomial_23 (hu a) ih
    have e : (a :: l).length * R = R + l.length * R := by
      rw [List.length_cons]
      ring
    rw [e]
    exact h

theorem submoduleMatrixSupportMonomial {Γ : Type} {Z : MixedSampleSpace → Γ} {y : w.A.M.F} (h : IsFixedByStabilizer Z y) (t : ℝ≥0) (R : ℕ) :
    IsFixedByStabilizer Z (BinaryForms.roundedTruncation R (t • y)) := by
  intro g hg
  have e : g • BinaryForms.roundedTruncation R (t • y) = BinaryForms.roundedTruncation R (g • (t • y)) := by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix]
    exact PerfectRingInfiniteTheory_2.appCone (w.A.act.hom g) (w.A.rank_act g Unit) R (t • y)
  rw [e, smul_comm g t y, h g hg]

theorem submoduleMatrixFoldr {ι Γ : Type} (Z : MixedSampleSpace → Γ) (u : ι → w.A.M.F) (l : List ι) (h : ∀ i ∈ l, IsFixedByStabilizer Z (u i)) :
    IsFixedByStabilizer Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  intro g hg
  induction l with
  | nil => exact valueEqZero_4 g
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [isometrySmulLipschitzWithEq, h a List.mem_cons_self g hg, ih fun i hi => h i (List.mem_cons_of_mem a hi)]

theorem submoduleIndepEquivGt_6 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]
    (A : ∀ α, MixedSampleSpace → Γ' α) (hA : IsUniformLocal fun ω α => A α ω) (p : σ → Prop) [DecidablePred p] [Fintype {β // p β}] (a : σ)
    (ha : ¬ p a) : IsUniformLocal (pairVariables (A a) fun ω (β : {β // p β}) => A β ω) := by
  have hpi := (iffCardSubmoduleIndep (E := A)).mp hA
  have h2 := submoduleIndep hA (Equiv.piEquivPiSubtypeProd p Γ')
  have h3 : IsUniformLocal (pairVariables (fun ω (β : {β // p β}) => A β ω) fun ω (β : {β // ¬ p β}) => A β ω) := h2
  obtain ⟨extInProof, -, hI⟩ := indepIff.mp h3
  have hI' : Indep (A a) fun ω (β : {β // p β}) => A β ω := by
    refine (hI.mono (submoduleInjectiveSubmodule _) ?_).symm
    intro ω ω' h
    exact congrFun h ⟨a, ha⟩
  exact indepIff.mpr ⟨hpi.1 a, extInProof, hI'⟩

theorem supportMonomialDistBoundEq {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) (y : Fin k → w.A.M.F)
    (R₁ R₂ : ℕ) (h₁ : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R₁) (h₂ : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R₂) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (supportMonomialData existsIsUnitFactorial hdetImpl hap y R₁ h₁).saturatedFiltration.fiber p = (supportMonomialData existsIsUnitFactorial hdetImpl hap y R₂ h₂).saturatedFiltration.fiber p := by
  have hd := BinaryForms.distBound_11 (supportMonomialData existsIsUnitFactorial hdetImpl hap y R₁ h₁) (supportMonomialData existsIsUnitFactorial hdetImpl hap y R₂ h₂) rfl p hp
  have h0 : ∑ v, dist ((supportMonomialData existsIsUnitFactorial hdetImpl hap y R₁ h₁).z v) ((supportMonomialData existsIsUnitFactorial hdetImpl hap y R₂ h₂).z v) = 0 :=
    Finset.sum_eq_zero fun v _ => by
      show dist (y v) (y v) = 0
      exact dist_self _
  exact dist_le_zero.mp (hd.trans h0.le)

theorem addIdentityNegAddRevEq {L : Type*} [CompleteRankLattice L] (x y : L2Filtration L) : (x ⊞₂ y).shiftByNegFirstMoment = x.shiftByNegFirstMoment ⊞₂ y.shiftByNegFirstMoment := by
  unfold L2Filtration.shiftByNegFirstMoment
  rw [L2Filtration.natAbsIdentity_2, boxMidIdentityEq x (y.shift (-y.firstMoment)), L2Filtration.natAbsIdentity_2, L2Filtration.natAbsIdentity,
    L2Filtration.addIdentity, boxMidIdentityEq y x]
  congr 1
  ring

theorem foldrIdentity_27 {ι : Type} (c : ℝ≥0) (f : ι → w.A.M.F) (l : List ι) :
    (l.map fun i => c • (f i).shiftByNegFirstMoment).foldr (· ⊞₂ ·) 0 = c • ((l.map f).foldr (· ⊞₂ ·) 0).shiftByNegFirstMoment := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    rw [L2Filtration.valueEqZero_42, RadialMetricAction.valueEqZero_10]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih, addIdentityNegAddRevEq, RadialMetricAction.boxIdentity]

end ArtinLSeries.CeilSubIntCastAntiTheory
