module

public import P.WittLinearExtension.TeichmullerFibres.FibSubfieldOnePointTeichmullerData
public import P.WittLinearExtension.TeichmullerFibres.LamMin
import P.Framework.PrimePowerFiltrations.LiftingModels.OnePointZMod
import P.ResidueGeometry.FiltrationSystems.SubmoduleZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory.EventuallyCofiniteCofiniteTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms Matrix ArtinLSeries.WittLinearExtension ArtinLSeries.ProjectiveLineCones

namespace EventuallyCofiniteHunifTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem indepIffMonoGt : IsUniformLocal fun ω (α : Fin (r + 1)) => encodeBound (p := p) (m := m) ι r α ω := by
  have h := matrixZModZModGt (ι := ι) (1 : stableGLModPow p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => isHomogeneousIdentity ι (ResidueGeometry.column (1 : stableGLModPow p m) l) ω) =
      fun ω α => encodeBound (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [encodeBound]
    rw [IsDenseAtTopTheory.finrankLeTotalDegree]
  rwa [e] at h

end EventuallyCofiniteHunifTheory

open EventuallyCofiniteHunifTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))}
  {φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) {ξ : SubmoduleZModCarrier W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem aevalEqU (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hX : ∀ N, ModulesCondition N → FiniteMassSubmoduleSystem.mapFiltration φ (hφ Unit) (X.ζ N) = S.wittVectorLow (gam U) lam ι N) (hc : AntitoneCondition (m + 1) c)
    {η : MonotoneCharZeroCondition p W.M} (hη : FibSubfieldOnePointTeichmullerData S ι hφ (X := X) (U := U) ξ c η) :
    ∀ s, IsFixedByStabilizer (fun (ω : MixedSampleSpace) (α : Fin (r + 1)) => encodeBound (p := p) (m := m) ι r α ω) (η.ringHomBound s) := by
  intro s g hg
  have hunif := indepIffMonoGt (p := p) (m := m) (r := r) ι
  set η' := submonoidEnd.hom (W.act.hom g) (W.rank_act g Unit) η with existsCongr
  have hSLeUniv : ∀ t, η'.ringHomBound t = g • η.ringHomBound t := fun t => by
    rw [existsCongr, submonoidEnd.appIdentity_5]
    rfl
  have key : ∀ u : PrimeFieldClosure p, u ≠ 0 → u ≠ 1 →
      η'.ringHomBound (u : OnePoint (PrimeFieldClosure p)) = η.ringHomBound (u : OnePoint (PrimeFieldClosure p)) := by
    intro u h0 h1
    rw [hSLeUniv]
    have e1 := hη.fib (Units.mk0 u h0) h1
    simp only [Units.val_mk0] at e1
    rw [e1]
    exact submoduleMatrixGtMatrix S (Z := encodeBound (p := p) (m := m) ι r) hU hUI ok hξ hc hunif _ g hg
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have logHeightLeFinrank : ∀ᶠ t in Filter.cofinite, η'.ringHomBound t = η.ringHomBound t := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
      ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} : Set (OnePoint (PrimeFieldClosure p)))).subset ?_
    intro t ht
    induction t using OnePoint.rec with
    | infty => simp
    | coe u =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1⟩ := hmem
      exact ht (key u (fun h => n0 (by rw [h])) (fun h => n1 (by rw [h])))
  have h11Impl : conePairing η' η = conePairing η' η' :=
    tendsto_nhds_unique (submonoidEnd.tendstoGtMatrix (ξ := η') (η := η))
      ((submonoidEnd.tendstoGtMatrix (ξ := η') (η := η')).congr' (logHeightLeFinrank.mono fun t ht => by
        show conePairing (η'.ringHomBound t) (η'.ringHomBound t) = conePairing (η'.ringHomBound t) (η.ringHomBound t)
        rw [ht]))
  have memComplSingletonIff_2 : conePairing η' η = conePairing η η :=
    tendsto_nhds_unique (submonoidEnd.tendstoGtMatrix (ξ := η') (η := η))
      ((submonoidEnd.tendstoGtMatrix (ξ := η) (η := η)).congr' (logHeightLeFinrank.mono fun t ht => by
        show conePairing (η.ringHomBound t) (η.ringHomBound t) = conePairing (η'.ringHomBound t) (η.ringHomBound t)
        rw [ht]))
  have hd : dist η' η ^ 2 = 0 := by
    rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow]
    linarith
  have h0 : dist η' η = 0 := (pow_eq_zero_iff two_ne_zero).1 hd
  have hs := submonoidEnd.distBound_21 (ξ := η') (η := η) (s := s)
  rw [h0] at hs
  rw [← hSLeUniv]
  exact dist_le_zero.1 hs

end ArtinLSeries.ProjectiveLineCones.FibIsDenseTheory.EventuallyCofiniteCofiniteTheory
