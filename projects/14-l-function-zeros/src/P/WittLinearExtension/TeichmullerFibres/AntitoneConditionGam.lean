module

public import P.WittLinearExtension.TeichmullerFibres.EncardIdentity
public import P.WittLinearExtension.TeichmullerFibres.AevalEqU
public import P.WittLinearExtension.TeichmullerFibres.LamMin
public import P.WittLinearExtension.TeichmullerFibres.GamSum
import P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod
import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod
import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {ξ : SubmoduleZModCarrier W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem encodeBoundGt : IsUniformLocal fun ω (α : Fin (r + 1)) => encodeBound (p := p) (m := m) ι r α ω := by
  have h := matrixZModZModGt (ι := ι) (1 : stableGLModPow p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => isHomogeneousIdentity ι (ResidueGeometry.column (1 : stableGLModPow p m) l) ω) =
      fun ω α => encodeBound (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [encodeBound]
    rw [IsDenseAtTopTheory.finrankLeTotalDegree]
  rwa [e] at h

omit [NeZero p] in
theorem filterCofinite {P : OnePoint (PrimeFieldClosure p) → Prop}
    (h : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → P ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} :
    Set (OnePoint (PrimeFieldClosure p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

theorem antitoneConditionGam (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (hc : AntitoneCondition (m + 1) c)
    {η : MonotoneCharZeroCondition p W.M} (hη : FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ c η) :
    (∀ y, AntitoneCondition (m + 1) y → CastSuccSuccCondition_2 p (gam U) (gam_2 y U) →
      coneInProof_3 p (m + 1) (gam_2 y U) (gam_2 c U) ≤
        submonoidEnd.isIntegralToSubring ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (coneAevalIdentity S (m + 1) (gam_2 y U) (fun ω α => encodeBound (m := m) ι r α ω) 0) η) ∧
    (CastSuccSuccCondition_2 p (gam U) (gam_2 c U) →
      η.ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => encodeBound (m := m) ι r α ω) 0) ∧
    radius η ^ 2 = coneInProof_3 p (m + 1) (gam_2 c U) (gam_2 c U) ∧
    (∀ s, IsFixedByStabilizer (fun (ω : MixedSampleSpace) (α : Fin (r + 1)) => encodeBound (p := p) (m := m) ι r α ω) (η.ringHomBound s)) ∧
    (∀ u : W.M.F, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ u) η) ∧
    ∀ B : FamElimInrDepNilData, -coneInProof_9 p (m + 1) (gam_2 c U) ≤ conePairing (submonoidEnd.coeffEqSupport _ (B.existsCharZeroIsAlgClosed W)) η := by
  classical
  have hZImpl : IsUniformLocal fun ω (α : Fin (r + 1)) => encodeBound (p := p) (m := m) ι r α ω := encodeBoundGt ι
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hcon := EventuallyCofiniteCofiniteTheory.encardIdentity S ι hφ hU hUI ok hξ hX hc hη
  have sqrtLog_7 : radius η ^ 2 = coneInProof_3 p (m + 1) (gam_2 c U) (gam_2 c U) := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeFieldClosure p))
    have h0 : t ≠ 0 := fun h => ht (by simp [h])
    have h1 : t ≠ 1 := fun h => ht (by simp [h])
    have hf := hη.fib (Units.mk0 t h0) h1
    simp only [Units.val_mk0] at hf
    rw [← submonoidEnd.matrixIdentityMatrixEq η ((t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ← matrixEqPow, hf]
    exact matrixEqCone_2 S hU hUI ok hξ hc hc hZImpl _
  have hT : MeasurableConditionCondition (m + 1) (gam_2 c U) := MeasureTheoryBigOperatorsTheory.gam_7 hc hU.measurableSet hUI
  refine ⟨hcon, fun hg => ?_, sqrtLog_7, EventuallyCofiniteCofiniteTheory.aevalEqU S ι hφ hU hUI ok hξ hX hc hη, fun u hu => ?_, fun B => ?_⟩
  · have h := hcon c hc hg
    have h2 := submonoidEnd.matrixBound_3 η ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))
      (coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => encodeBound (m := m) ι r α ω) 0)
    have hT2Impl : radius (coneAevalIdentity S (m + 1) (gam_2 c U) (fun ω α => encodeBound (m := m) ι r α ω) 0) ^ 2 =
        coneInProof_3 p (m + 1) (gam_2 c U) (gam_2 c U) := by
      rw [← matrixEqPow]
      exact matrixIdentity_32 S hT hT hZImpl (some 0)
    have hf : radius (η.ringHomBound ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) ^ 2 = coneInProof_3 p (m + 1) (gam_2 c U) (gam_2 c U) := by
      rw [submonoidEnd.matrixIdentityMatrixEq]
      exact sqrtLog_7
    apply RadialMetricAction.ZeroSmulMetricSpaceTheory.xEqY
    rw [hf, hT2Impl, matrixIdentity]
    linarith
  · refine ge_of_tendsto (submonoidEnd.tendstoGtMatrix (submonoidEnd.coeffEqSupport _ u) η) (filterCofinite fun s hs => ?_)
    rw [submonoidEnd.zIdentity_3, hη.fib s hs, matrixIdentity]
    exact matrixNonneg_43 S hU hUI ok hξ hc hZImpl _ hu
  · refine ge_of_tendsto (submonoidEnd.tendstoGtMatrix (submonoidEnd.coeffEqSupport _ (B.existsCharZeroIsAlgClosed W)) η) (filterCofinite fun s hs => ?_)
    rw [submonoidEnd.zIdentity_3, hη.fib s hs, matrixIdentity]
    exact coneLeMatrix_7 S hU hUI ok hξ hc hZImpl _ B

end ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory
