module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.DistBound
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ClosedAppSubAppDataTriv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.IntegralMonoUltrafilterTheory

open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}

private theorem measureIdentity_49 {L : Type} [CompleteRankLattice L] (z : L2Filtration L) :
    z.rankMeasure = (L2Filtration.jointRankMeasure z 0).map fun q => q.1 - q.2 := by
  have e := congrArg (Measure.map fun q : ℝ × ℝ => 2 * q.1 - q.2) (L2Filtration.prodIdentity_7 z 0)
  rw [boxEqTop, L2Filtration.measureIdentity_12, Measure.map_map, Measure.map_map] at e
  · simpa only [Function.comp_def, two_mul, add_sub_cancel_right, add_sub_add_left_eq_sub,
      Measure.map_id'] using e
  all_goals fun_prop

section MonomialOrderBasisCondition

variable {d : FiniteMassSubmoduleSystem.LaxHom M N} {V : M.F} {V' : N.F} (h : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe d V V')
include h

theorem measureIdentity_29 (x : M.F) : (d.mapFiltration x ⊞₂ V').rankMeasure = differenceMeasure x V := by
  have e := measureIdentity_17 V' (d.mapFiltration x) (d.mapFiltration V)
    (h.topInProof.symm.matrixIdentity_15 (h.comapBound x).symm (h.comapBound V).symm)
  rw [h.topInProof] at e
  rw [measureIdentity_49, ← differenceMeasure, e, differenceMeasure, differenceMeasure]
  exact congrArg _ (L2Filtration.distEq _ _ _ (h.lowIdentity x).le)

theorem distEqMul_2 (x y : M.F) : dist (d.mapFiltration x ⊞₂ V') (d.mapFiltration y ⊞₂ V') = asymptoticDist V x y := by
  rw [h.topInProof.symm.distBound (h.comapBound x).symm (h.comapBound y).symm, h.distIdentity_59]
  rfl

theorem lowIdentity_6 (u : M.F) : d.mapFiltration (u ⊞₂ V) ⊞₂ V' = d.mapFiltration u := by
  rw [d.continuousContinuousEq (h.lowIdentity u), h.topInProof.xIdentity_4 (h.comapBound u)]

theorem distLeMax_2 (x : M.F) (A : ℝ) : dist (d.mapFiltration x ⊞₂ V') ((d.mapFiltration x ⊞₂ V').truncate A.toNNReal) ^ 2
    ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂differenceMeasure x V := by
  rw [L2Filtration.distEqMax, measureIdentity_29 h]
  exact integral_mono (integrableGtMax (memLpGt _ _) _)
    (integrableGtMax (memLpGt _ _) A) fun t => by gcongr; exact Real.le_coe_toNNReal A

end MonomialOrderBasisCondition

theorem filterEqIdealInclusion {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteMassSubmoduleSystem.{0} K}
    (U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 P N) {Γ : Type} [Group Γ] (H : I → Subgroup Γ)
    (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i) (b : ∀ i, FiniteMassSubmoduleSystem.ClosedAppSubAppData (H i) (P i)) :
    ∃ (B : FiniteMassSubmoduleSystem.ClosedAppSubAppData Γ N) (π : Γ → ∀ i, H i), (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.idealInclusion S) =
        U.idealInclusion fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨c, hc⟩ := U.subEqApp b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g =>
    (hH g).mono fun i h => by simp [π, h]
  have mul : ∀ g h, c.hom (π (g * h)) = c.hom (π g * π h) := fun g h => SubmoduleSystem.Hom.ext fun ι _ A => by
    obtain ⟨S, rfl⟩ := U.surjectiveComap A
    rw [hc, hc]
    refine U.clsIdentity ((((hπ g).and (hπ h)).and (hπ (g * h))).mono fun i e => ?_)
    rw [(Subtype.ext (by rw [e.2, Pi.mul_apply, Subgroup.coe_mul, e.1.1, e.1.2]) :
      π (g * h) i = (π g * π h) i)]
  refine ⟨⟨⟨fun g => c.hom (π g), fun ι _ A => ?_,
    fun g h ι _ A => by rw [mul]; exact c.mul _ _ ι A⟩, fun g => c.logLeNatAbs (π g)⟩, π, hπ,
    fun g ι _ S => hc (π g) ι S⟩
  rw [show π 1 = 1 from funext fun i => Subtype.ext (by simp [π])]; exact c.one ι A

end ArithmeticProofFramework.ResidueGeometry.IntegralMonoUltrafilterTheory
