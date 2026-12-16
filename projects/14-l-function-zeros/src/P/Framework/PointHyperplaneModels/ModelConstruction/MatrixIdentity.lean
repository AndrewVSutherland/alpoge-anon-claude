module

public import P.Framework.PointHyperplaneModels.ModelConstruction.SigTail
public import P.Framework.PointHyperplaneModels.ModelConstruction.TEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X G : PointHyperplaneModel a} {ε : ℝ} (Φ : ZModTailDistSigData X ε)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem negNonposMatrix {i : ℕ} {z : M.F} (h : polynomialMvPolynomial_2 (G.f i) (G.h i) z ≤ 0) :
    G.IsBalancedAt i z := (eqOrNeElim G i).comapBoundHA (by unfold polynomialMvPolynomial_2 at h; linarith)

theorem matrixEq_6 {g : eventuallyFixingGL p} {j : FpSpace p} (hg : g.1 (e p 0) = j) :
    a.smul (valuationEqOne_7 p succSuccInjective g) Φ.H₀ = Φ.H j := by subst hg; exact Φ.hToLinearMapIdentity g _ (valueNeZero_3 0)

theorem matrixIdentity_329 {z : M.F} (hz : ∀ g, a.smul (valuationEqOne_7 p succSuccInjective g) z = z) {j : FpSpace p} (hj : j ≠ 0) :
    conePairing (Φ.H j) z = conePairing Φ.H₀ z := by
  obtain ⟨g, hg⟩ := zModIdentity_3 hj
  simpa only [hz, matrixEq_6 Φ hg] using matrixIdentity_104 a (valuationEqOne_7 p succSuccInjective g) Φ.H₀ z

theorem matrixEqMatrixEq {j : FpSpace p} (hj : j ≠ 0) : radius (Φ.H j) = radius Φ.H₀ := by
  obtain ⟨g, hg⟩ := zModIdentity_3 hj
  simpa only [matrixEq_6 Φ hg] using coneIdentityActIdentityEq_2 a (valuationEqOne_7 p succSuccInjective g) Φ.H₀

theorem matrixEqPow_2 {j : FpSpace p} (hj : j ≠ 0) : conePairing (Φ.H j) Φ.b = radius Φ.b ^ 2 :=
  (matrixIdentity_329 Φ Φ.filterUpwardsIsAlgClosedEq hj).trans (Φ.elimNeZero.matrixEqPow_11 0)

private theorem matrixBound_257 {z : M.F} (hz : ∀ g, a.smul (valuationEqOne_7 p succSuccInjective g) z = z) :
    conePairing Φ.H₀ z ≤ conePairing Φ.b z :=
  Φ.elimNeZero.tLeMatrix (.of_forall fun n => (matrixIdentity_329 Φ hz (valueNeZero_3 n)).ge)

theorem matrixIdentity_812 {z z' : M.F} (hz : ∀ g, a.smul (valuationEqOne_7 p succSuccInjective g) z = z)
    (hz' : ∀ g, a.smul (valuationEqOne_7 p succSuccInjective g) z' = z')
    (le : conePairing Φ.b z + conePairing Φ.b z' ≤ 0) (h : conePairing Φ.H₀ z + conePairing Φ.H₀ z' = 0) : conePairing Φ.b z = conePairing Φ.H₀ z := by
  linarith [matrixBound_257 Φ hz, matrixBound_257 Φ hz']

theorem matrixEqKeyEq : Φ.b.firstMoment = Φ.H₀.firstMoment := by
  have key (c : ℝ) : c * Φ.H₀.firstMoment ≤ c * Φ.b.firstMoment := by
    rw [← L2Filtration.matrixEqMul c Φ.b, matrixIdentity]
    refine Φ.elimNeZero.tLeMatrix (.of_forall fun n => ?_)
    obtain ⟨g, hg⟩ := zModIdentity_3 (valueNeZero_3 (p := p) n)
    show _ ≤ conePairing (Φ.H (e p n)) _
    rw [matrixIdentity, L2Filtration.matrixEqMul, ← matrixEq_6 Φ hg, actionEq_4]
  linarith [key 1, key (-1)]

theorem matrixEqEventually (h : G.IsBalancedAt 0 Φ.H₀) {j : FpSpace p} (hj : j ≠ 0) : G.IsBalancedAt 0 (Φ.H j) := by
  obtain ⟨g, hg⟩ := zModIdentity_3 hj
  simpa only [subgroupZModEq, zModEq_2, matrixEq_6 Φ hg] using actionInProof_3 a (valuationEqOne_7 p succSuccInjective g) h

theorem eventuallyOfForall (h : G.IsBalancedAt 0 Φ.H₀) : G.IsBalancedAt 0 Φ.b :=
  Φ.elimNeZero.cMembership_2 (smulStepCondition_2 (eqOrNeElim G 0)) (.of_forall fun n => matrixEqEventually Φ h (valueNeZero_3 n))

theorem matrixIdentity_197 (h : G.IsBalancedAt 0 Φ.H₀) : conePairing Φ.b (G.f 0) = conePairing Φ.H₀ (G.f 0) :=
  matrixIdentity_812 Φ (subgroupZModEq G) (zModEq_2 G) ((eqOrNeElim G 0).matrixNonpos _) ((eqOrNeElim G 0).evalIffAeval h)

section AtTopHQCondition
variable (h : G.IsBalancedAt 2 Φ.H₀)
include h

theorem zModEqMatrix_4 {j v : FpSpace p} {ψ : FpDual p} (hj : j ≠ 0) (hψ : IsNonzeroFinitelySupported p ψ) (h0 : ψ j = 0)
    (hvImpl : ψ v ≠ 0) :
    L2Filtration.PairingsCancelOnSteps (G.F (zMod_14 succSuccInjective v)) (G.H (finsuppLcomapDomain succSuccInjective ψ)) (Φ.H j) ∧
      conePairing (Φ.H j) (G.H (finsuppLcomapDomain succSuccInjective ψ)) = conePairing Φ.H₀ (G.h 2) := by
  obtain ⟨g, hg₀, hg₁, hg₂⟩ := existsFilterUpwardsOnePoint (v := (ψ v)⁻¹ • v) hj hψ h0 (by simp [hvImpl])
  have hk := actionInProof_3 a (valuationEqOne_7 p succSuccInjective g) h
  rw [addEqZMod_2 G g 1, addEqFinsuppLapply G g 1, hg₁, hg₂, zModIdentity_72 G hvImpl, matrixEq_6 Φ hg₀] at hk
  exact ⟨hk, by rw [← matrixIdentity_104 a (valuationEqOne_7 p succSuccInjective g) Φ.H₀ (G.h 2), addEqFinsuppLapply G g 1, hg₂, matrixEq_6 Φ hg₀]⟩

theorem matrixEqZero_118 : conePairing Φ.H₀ (G.h 2) = 0 := by
  have k (i : ℕ) := zModEqMatrix_4 Φ h (v := e p (i + 1)) (valueNeZero_3 0) (eventuallyGtAtTopMono (i + 1))
    (by simp) (by simp)
  simp only [zModIdentity_10, finsuppLapplyIdentity] at k
  exact tEqZero_3 G (succSuccInjective.trans succSuccInjective) (fun i => (k i).1) fun i => (k i).2

theorem zModEqZero_5 {j v : FpSpace p} {ψ : FpDual p} (hj : j ≠ 0) (hψ : IsNonzeroFinitelySupported p ψ) (h0 : ψ j = 0)
    (hvImpl : ψ v ≠ 0) :
    L2Filtration.PairingsCancelOnSteps (G.F (zMod_14 succSuccInjective v)) (G.H (finsuppLcomapDomain succSuccInjective ψ)) (Φ.H j) ∧ conePairing (Φ.H j) (G.H (finsuppLcomapDomain succSuccInjective ψ)) = 0 :=
  (zModEqMatrix_4 Φ h hj hψ h0 hvImpl).imp_right (·.trans (matrixEqZero_118 Φ h))

theorem zMod_99 {v : FpSpace p} {ψ : FpDual p} (hψ : IsNonzeroFinitelySupported p ψ) (hvImpl : ψ v ≠ 0) :
    L2Filtration.PairingsCancelOnSteps (G.F (zMod_14 succSuccInjective v)) (G.H (finsuppLcomapDomain succSuccInjective ψ)) Φ.b :=
  Φ.elimNeZero.cMembership_2 (smulStepCondition_2 (zMod_83 G hψ hvImpl))
    (hψ.2.mono fun n hn => (zModEqZero_5 Φ h (valueNeZero_3 n) hψ hn hvImpl).1)

theorem zModMatrix_5 (i : ℕ) : G.IsBalancedAt (i + 1) Φ.b := by
  simpa using zMod_99 Φ h (v := e p i) (eventuallyGtAtTopMono i) (by simp)

theorem matrixIdentity_302 {v : FpSpace p} {ψ : FpDual p} (hψ : IsNonzeroFinitelySupported p ψ) (hvImpl : ψ v ≠ 0) :
    conePairing Φ.b (G.F (zMod_14 succSuccInjective v)) = 0 ∧ conePairing Φ.b (G.H (finsuppLcomapDomain succSuccInjective ψ)) = 0 := by
  have move {v : FpSpace p} {ψ : FpDual p} (hψ : IsNonzeroFinitelySupported p ψ) (hvImpl : ψ v ≠ 0) :
      conePairing Φ.b (G.H (finsuppLcomapDomain succSuccInjective ψ)) = conePairing Φ.b (G.h 1) := by
    obtain ⟨g, -, hg⟩ := existsDerivationIdentity_2 (v := (ψ v)⁻¹ • v) hψ (by simp [hvImpl])
    simpa only [Φ.filterUpwardsIsAlgClosedEq, addEqFinsuppLapply G g 0, hg] using matrixIdentity_104 a (valuationEqOne_7 p succSuccInjective g) Φ.b (G.h 1)
  have h₁ : conePairing Φ.b (G.h 1) = 0 := tEqZero_3 G succSuccInjective (zModMatrix_5 Φ h) fun i => by
    simpa using move (v := e p i) (eventuallyGtAtTopMono i) (by simp)
  have hH := (move hψ hvImpl).trans h₁
  exact ⟨by linarith [(zMod_83 G hψ hvImpl).matrixIdentity_61 (zMod_99 Φ h hψ hvImpl)], hH⟩

theorem matrixIdentity_355 (i : ℕ) : conePairing Φ.b (G.f (i + 1)) = 0 ∧ conePairing Φ.b (G.h (i + 1)) = 0 := by
  simpa using matrixIdentity_302 Φ h (v := e p i) (eventuallyGtAtTopMono i) (by simp)

end AtTopHQCondition

end ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory
