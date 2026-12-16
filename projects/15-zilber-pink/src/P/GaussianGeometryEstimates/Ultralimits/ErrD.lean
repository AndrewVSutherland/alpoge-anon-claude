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

private theorem supportMonomialEqMass {y : Fin 3 → A.M.F} {ρ : ℕ} (hρ : ∀ v, BinaryForms.IsIntegerStepWithin (y v) ρ) :
    ∃ D : BinaryForms.Data A.M 3, (∀ v, D.g v = BinaryForms.toZeroMatrix (onePoint_2 ℚ v)) ∧ D.z = y ∧ D.R = (fun _ => ρ) ∧
      massOnePoint A y = (D.h A.mass).fiber (0, 1) := by
  obtain ⟨D, hg, hz, hR⟩ := equivFinIdentity (M := A.M) (injectiveOnePoint (K := ℚ)) (ρ := fun _ => ρ) hρ
  exact ⟨D, hg, hz, hR, hz ▸ oneSmulEq_2 A.mass D hg (valueNeZero_108 ℚ)⟩

theorem errBound_3 {d : ArakelovDegree A} {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.IsFiniteStepGenerated (y v))
    (hρ : ∀ v, BinaryForms.IsIntegerStepWithin (y v) ρ) :
    A.IsFiniteStepGenerated (massOnePoint A y) ∧ BinaryForms.IsIntegerStepWithin (massOnePoint A y) (3 * ρ) ∧ d.D (massOnePoint A y) ≤ logInProof_66 d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ logInProof_66 d C y ρ) ∧
      ∀ P, dist (A.reduceFiltration P (massOnePoint A y)) (resInProof_9 A P fun v => A.reduceFiltration P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, hz, hR, fib⟩ := supportMonomialEqMass hρ
  obtain ⟨E, rfl, hgzImpl, hH⟩ : ∃ E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A 3, E.toData = D ∧ E.existsIsUnitFactorial = matrixInProof_228 ∧ E.H = 1 :=
    ⟨⟨D, matrixInProof_228, fun v => (hg v).trans (matrixIdentity_237 ℚ v), matrixEqOne_34, hz ▸ hf, 1,
      fun v => by simpa using matrixLeOne v⟩, rfl, rfl, rfl⟩
  have dEqAdd : E.sumR = 3 * ρ := by simp [BinaryForms.Data.sumR, hR]
  have bound : d.logInProof_14 C E (0, 1) = logInProof_66 d C y ρ := by
    simp only [ArakelovDegree.logInProof_14, logInProof_66, ht, dEqAdd, hH, hz]
    norm_num
  obtain ⟨fin, hD, err, hFinErr, errs, red⟩ := hA.node E (0, 1) isCoprime_one_right
  refine ⟨fib ▸ fin, ?_, fib ▸ bound ▸ hD, err, hFinErr, fun s => bound ▸ errs s, fun P => ?_⟩
  · rw [fib, ← dEqAdd]
    exact E.onePointInfty (by simp)
  obtain ⟨E', hg', hz', hR'⟩ := equivFinIdentity (K := AlgebraicClosure (ZMod P)) (M := (A.res P).M)
    (injectiveOnePoint) (ρ := fun _ => ρ) fun v => ArithmeticGaussianGeometry.supportMonomialRes P (hρ v)
  have isRed : E.ResCondition P E' :=
    ⟨fun v => by rw [hg', hgzImpl, matrixIdentity_237], fun v => by rw [hz', hz], hR'.trans hR.symm⟩
  have powLeDist : resInProof_9 A P (fun v => A.reduceFiltration P (y v)) = (E'.h (A.res P).mass).fiber (0, 1) := by
    rw [resInProof_9, evalIdentityEqSupportMonomial (A.res P).mass P injectiveOnePoint (fun v => ⟨ρ, ArithmeticGaussianGeometry.supportMonomialRes P (hρ v)⟩),
      ← hz']
    exact oneSmulEq_2 (A.res P).mass E' hg' (BinaryForms.valueNeZero_4 _) |>.trans (by simp [BinaryForms.homogeneousCoords])
  have := red P E' isRed
  simp only [dEqAdd, atTopElim, Int.cast_zero, Int.cast_one] at this
  rw [fib, powLeDist]
  exact this.trans_eq (by push_cast; ring)

theorem dBoxGt {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) ρ) (hf : ∀ v, BinaryForms.IsIntegerStepWithin (f v) ρ)
    {I I' : Finset MixedAlphabetIndex} (hI' : Disjoint I I')
    (wyImpl : ∀ v a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) Unit ((y v).step a))
    (wf : ∀ v a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I') Unit ((f v).step a)) :
    massOnePoint A (fun v => y v ⊞₂ f v) = massOnePoint A y ⊞₂ massOnePoint A f := by
  obtain ⟨E, hg, hz, -, e⟩ := supportMonomialEqMass hy
  obtain ⟨E', hg', hz', -, e'⟩ := supportMonomialEqMass hf
  obtain ⟨E'', hAlgebraicIndependentEqBy, complexInProof_12, -, e''⟩ := supportMonomialEqMass fun v => (hy v).box (hf v)
  rw [e, e', e'']
  exact A.eEqMass E E' E'' I I' hI' (hz ▸ wyImpl) (hz' ▸ wf)
    ⟨funext fun v => (hg' v).trans (hg v).symm, funext fun v => (hAlgebraicIndependentEqBy v).trans (hg v).symm⟩
    (fun v => by rw [hz, hz', complexInProof_12]) _ (valueNeZero_108 ℚ)

theorem matrixBound_76 {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, BinaryForms.IsIntegerStepWithin (f v) ρ) (u : A.M.F) :
    ∑ v, RadialMetricAction.conePairing (f v) u ≤ RadialMetricAction.conePairing (massOnePoint A f) u := by
  obtain ⟨D, -, hz, -, e⟩ := supportMonomialEqMass hf
  rw [e, ← hz]
  exact BinaryForms.aIdentity D _ (valueNeZero_108 ℚ) u

end ArithmeticProofFramework.Ultralimits
