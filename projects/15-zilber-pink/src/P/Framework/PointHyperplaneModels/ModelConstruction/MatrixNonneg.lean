module

public import P.Framework.PointHyperplaneModels.ModelConstruction.LeAntisymmSqLeSq
import P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
  {a₂ : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel PerfectRingInfiniteTheory

theorem finsuppLapplyEqZero {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    coordFunctional p 2 ((valuationEqOne_7 p succSuccInjective (subgroupZMod_5 p 0 n)).1 (pointVector s)) = 0 := by
  have h₁ : (valuationEqOne_7 p succSuccInjective (subgroupZMod_5 p 0 n)).1 (e p 1) = e p (n + 1) := by
    simpa using zModIdentity_22 succSuccInjective (subgroupZMod_5 p 0 n) (e p 0)
  induction s using OnePoint.rec <;>
    simp [pointVector, h₁, subgroupZModRangeEq succSuccInjective _ zeroNotMemRange, show (2 : ℕ) ≠ n + 1 by omega]

theorem finsuppLapplyIdentity_12 {v : FpSpace p} (hvImpl : v ≠ 0) (h : coordFunctional p 2 v = 0) :
    ∃ j, coordFunctional p 2 (e p j) = 0 ∧ finsuppLinearCombination v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hvImpl
  refine ⟨j, ?_, by rwa [zModFlipEq, finsuppLapplyIdentity_3]⟩
  rw [finsuppLapplyIdentity_2, ite_eq_right_iff]
  rintro rfl
  exact absurd h hj

theorem matrixIdentity_268 (X : PointHyperplaneModel a) {A : M.Sub Unit}
    (hA : ∀ v ψ, coordFunctional p 2 v = 0 → IsNonzeroFinitelySupported p ψ → ψ v ≠ 0 → L2Filtration.PairingsCancelAt (X.F v) (X.H ψ) A)
    {v : FpSpace p} (hvImpl : v ≠ 0) (h : coordFunctional p 2 v = 0) :
    conePairing (L2Filtration.ofLatticeElement A) (X.F v) = 0 ∧ conePairing (L2Filtration.ofLatticeElement A) (X.H (finsuppLinearCombination v)) = 0 := by
  obtain ⟨j, hj2, hj⟩ := finsuppLapplyIdentity_12 hvImpl h
  have hOneBound_32 : coordFunctional p j v ≠ 0 := by rwa [zModFlipEq, finsuppLapplyIdentity_3] at hj
  exact ⟨(X.matrixIdentity_184 (.inr (eventuallyGtAtTopMono 2)) hA h (eventuallyGtAtTopMono j) hOneBound_32).1,
    (X.matrixIdentity_184 (.inr (eventuallyGtAtTopMono 2)) hA hj2 (injectiveMono hvImpl) hj).2⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : PointHyperplaneModel a₂}
  (Φ : ZModTailDistSigData X 0)
variable {i : SubAppZModLeComapData a a₂} (hΦ : Φ.ValuationCondition i) {z : M.F} (h₀ : conePairing (i.linearMapIff z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, coordFunctional p 2 v = 0 → conePairing (i.linearMapIff z) (X.F v) = 0)
include hΦ h₀ hz
theorem matrixNonneg_19 {n : ℕ} (hn : n ≠ 1) : 0 ≤ conePairing (i.linearMapIff z) (Φ.H (e p n)) := by
  set g := valuationEqOne_7 p succSuccInjective (subgroupZMod_5 p 0 n)
  have back : a₂.smul g (i.linearMapIff (a.smul g⁻¹ z)) = i.linearMapIff z := by
    rw [i.zModEq, ← Action.mulIdentity_47, mul_inv_cancel, Action.xIdentity_9]
  have hMatrixIdentity_32 : ∀ v ≠ 0, conePairing (i.linearMapIff (a.smul g⁻¹ z)) (X.F v) = conePairing (i.linearMapIff z) (X.F (g.1 v)) :=
    fun v hvImpl => by rw [← back, ← X.smul_F _ _ hvImpl, matrixIdentity_104]
  have hf := hMatrixIdentity_32 _ (valueNeZero_3 0)
  rw [subgroupZModRangeEq succSuccInjective _ zeroNotMemRange, hz _ (valueNeZero_3 0) (by simp)] at hf
  have hh : conePairing (i.linearMapIff (a.smul g⁻¹ z)) (X.h 0) = 0 := by rw [← matrixIdentity_104 a₂ g, back, zModEq_2, h₀]
  have pos := hΦ.1 _ ((eqOrNeElim X 0).comapBoundHA (by rw [hf, hh, add_zero]))
  rw [Finset.sum_eq_zero fun s _ => by
    rw [matrixIdentity, hMatrixIdentity_32 _ (valueNeZero_5 s)]
    exact hz _ ((LinearEquiv.map_ne_zero_iff _).2 (valueNeZero_5 s)) (finsuppLapplyEqZero hn s)] at pos
  rw [← Equiv.swap_apply_left 0 n, ← equivIdentity_5, ← Φ.hToLinearMapIdentity _ _ (valueNeZero_3 0), ← back, matrixIdentity_104, matrixIdentity]
  simpa using pos
theorem matrixNonneg_16 : 0 ≤ conePairing (i.linearMapIff z) Φ.fromBlocksIdentity := by
  have hb : 0 ≤ conePairing Φ.b (i.linearMapIff z) := Φ.elimNeZero.tLeMatrix ((eventually_gt_atTop 1).mono fun n hn =>
    matrixIdentity (i.linearMapIff z) _ ▸ matrixNonneg_19 Φ hΦ h₀ hz hn.ne')
  have := matrixBound (i.linearMapIff z) Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [matrixIdentity_2, h₀, mul_zero, matrixIdentity (i.linearMapIff z)] at this
  rw [ZModTailDistSigData.fromBlocksIdentity]
  linarith

end ArithmeticProofFramework.ResidueGeometry.PerfectRingSrcTheory
