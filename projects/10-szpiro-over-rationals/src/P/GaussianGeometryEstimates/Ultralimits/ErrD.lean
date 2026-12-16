module

public import P.GaussianGeometryEstimates.Ultralimits.FilterLab

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry}
abbrev massOnePoint (A : ArithmeticGaussianGeometry) (y : Fin 3 → A.M.F) : A.M.F := supportMonomialData_3 A.mass (onePoint_2 ℚ) y (0, 1)
abbrev resInProof_9 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  evalIdentity_7 (K := AlgebraicClosure (ZMod P)) P (onePoint_2 _) w (0 : AlgebraicClosure (ZMod P))
def logInProof_66 (d : ArakelovDegree A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))

theorem errBound_3 {d : ArakelovDegree A} {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.IsFiniteStepGenerated (y v))
    (hρ : ∀ v, BinaryForms.IsIntegerStepWithin (y v) ρ) :
    A.IsFiniteStepGenerated (massOnePoint A y) ∧ BinaryForms.IsIntegerStepWithin (massOnePoint A y) (3 * ρ) ∧ d.D (massOnePoint A y) ≤ logInProof_66 d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ logInProof_66 d C y ρ) ∧
      ∀ P, dist (A.reduceFiltration P (massOnePoint A y)) (resInProof_9 A P fun v => A.reduceFiltration P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, rfl, hR⟩ := equivFinIdentity (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hρ
  let E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A 3 := ⟨D, matrixInProof_228, fun v => (hg v).trans (matrixIdentity_237 ℚ v), matrixEqOne_34, hf, 1, matrixLeOne⟩
  have dEqAdd : D.sumR = 3 * ρ := by simp [BinaryForms.Data.sumR, hR]
  have e : massOnePoint A D.z = (D.h A.mass).fiber (atTopElim (0, 1)) := by
    rw [show atTopElim (0, 1) = (0, 1) by simp [atTopElim]]
    exact oneSmulEq_2 _ D hg (valueNeZero_108 ℚ)
  have eβ : d.logInProof_14 C E (0, 1) = logInProof_66 d C D.z ρ := by
    simp [ArakelovDegree.logInProof_14, logInProof_66, E, dEqAdd, ht]
  obtain ⟨fin, hD, err, h0, hs, hd⟩ := hA.node E (0, 1) isCoprime_one_right
  rw [eβ] at hD hs
  refine ⟨e ▸ fin, ?_, e ▸ hD, err, h0, hs, fun P => ?_⟩
  · rw [massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), ← dEqAdd]
    exact D.onePointInfty (valueNeZero_108 ℚ)
  · obtain ⟨D', hg', hz', hR'⟩ := equivFinIdentity (M := (A.res P).M) injectiveOnePoint (ρ := fun _ => ρ)
      fun v => ArithmeticGaussianGeometry.supportMonomialRes P (hρ v)
    have h := hd P D' ⟨fun v => (hg' v).trans (matrixIdentity_237 _ v), fun v => congrFun hz' v, hR'.trans hR.symm⟩
    have e' : (resInProof_9 A P fun v => A.reduceFiltration P (D.z v)) =
        (D'.h (A.res P).mass).fiber (((0 : ℤ) : AlgebraicClosureZMod P), ((1 : ℤ) : AlgebraicClosureZMod P)) := by
      rw [Int.cast_zero, Int.cast_one, ← oneSmulEq_2 _ D' hg' (valueNeZero_108 _), hz']
      exact evalIdentityEqSupportMonomial (A.res P).mass P injectiveOnePoint (fun v => ⟨ρ, ArithmeticGaussianGeometry.supportMonomialRes P (hρ v)⟩) _
    rw [e, e']
    refine h.trans_eq ?_
    change 4 * (D.sumR : ℝ) * _ = _
    rw [dEqAdd]
    push_cast
    ring

theorem dBoxGt {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) ρ) (hf : ∀ v, BinaryForms.IsIntegerStepWithin (f v) ρ)
    {I I' : Finset MixedAlphabetIndex} (hI' : Disjoint I I')
    (wyImpl : ∀ v a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) Unit ((y v).step a))
    (wf : ∀ v a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I') Unit ((f v).step a)) :
    massOnePoint A (fun v => y v ⊞₂ f v) = massOnePoint A y ⊞₂ massOnePoint A f := by
  obtain ⟨D'', hAlgebraicIndependentEqBy, complexInProof_12, -⟩ := equivFinIdentity (M := A.M) injectiveOnePoint fun v => (hy v).box (hf v)
  obtain ⟨D, hg, rfl, -⟩ := equivFinIdentity (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hy
  obtain ⟨D', hg', rfl, -⟩ := equivFinIdentity (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hf
  rw [← complexInProof_12, massOnePoint, massOnePoint, massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), oneSmulEq_2 _ D' hg' (valueNeZero_108 ℚ),
    oneSmulEq_2 _ D'' hAlgebraicIndependentEqBy (valueNeZero_108 ℚ)]
  exact A.eEqMass D D' D'' I I' hI' wyImpl wf ⟨funext fun v => (hg' v).trans (hg v).symm,
    funext fun v => (hAlgebraicIndependentEqBy v).trans (hg v).symm⟩ (congrFun complexInProof_12) _ (valueNeZero_108 ℚ)

theorem matrixBound_76 {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, BinaryForms.IsIntegerStepWithin (f v) ρ) (u : A.M.F) :
    ∑ v, RadialMetricAction.conePairing (f v) u ≤ RadialMetricAction.conePairing (massOnePoint A f) u := by
  obtain ⟨D, hg, rfl, -⟩ := equivFinIdentity (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hf
  rw [massOnePoint, oneSmulEq_2 _ D hg (valueNeZero_108 ℚ)]
  exact BinaryForms.aIdentity D _ (valueNeZero_108 ℚ) u

end ArithmeticProofFramework.Ultralimits
