module

public import P.LocalDegreesAtPrimes.LipschitzStepBounds.SublatticeSubCondition2
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.E.BoundCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules RadialMetricAction RealValuedLattice

private theorem redIdentity_13 (A : ArithmeticGaussianGeometry) (P : Nat.Primes) (U : A.M.Sub Unit) : val (A.red P U) = val U := A.rank_red P U

private theorem redBound_4 (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (P : Nat.Primes) {U U' : A.M.Sub Unit}
    (h : A.IsStepGenerated U) (h' : A.IsStepGenerated U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.localJoinDefect P U U' := by
  have fin := ArithmeticGaussianGeometry.matrixDistinct P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules h h'))
  have cast : ∀ (K : Type) [CommRing K],
      intMatrixCast K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.map_red_le_and_rel_le P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (ArithmeticGaussianGeometry.directSumSubspace U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FiniteMassSubmoduleSystem.relEqSub le, ← ArithmeticGaussianGeometry.toRealIdentity, ← ArithmeticGaussianGeometry.matrixIdentity_86] at bound
  simpa only [ArithmeticGaussianGeometry.directSumSubspace, cast, A.red_directSum, SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS, FiniteMassSubmoduleSystem.subCardEq] using bound

theorem boundRedBound : R1Impl := by
  intro A d P U U' h h'
  have bound := redBound_4 A d P h h'
  rw [supCommInfCommEq, subIdentity_3 ((A.red P).mono.le_map_sup U U'), subIdentity_3 ((A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := val_sup_add_val_inf U U'
  have below := val_sup_add_val_inf (A.red P U) (A.red P U')
  simp only [redIdentity_13] at bound below ⊢
  linarith

private theorem addBound_39 {L : Type*} [Lattice L] [RealValuedLattice L] (a a' b b' : L) :
    rankDistance (a ⊔ a') (b ⊔ b') ≤ rankDistance a b + rankDistance a' b' := by
  have right := relIdentityAddLeAddLe_2 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [relBound_4 (a ⊔ a') (b ⊔ a') (b ⊔ b'), relIdentityAddLeAddLe_2 a b a']

private theorem addBound_31 {L : Type*} [Lattice L] [RealValuedLattice L] (a a' b b' : L) :
    rankDistance (a ⊓ a') (b ⊓ b') ≤ rankDistance a b + rankDistance a' b' := by
  have right := relIdentityAddLeAddLe a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [relBound_4 (a ⊓ a') (b ⊓ a') (b ⊓ b'), relIdentityAddLeAddLe a b a']

private theorem evalLeLevel (A : ArithmeticGaussianGeometry) {α : Type} (f : α → A.M.Sub Unit) (x : submoduleInProof_6 α)
    (hx : x.ForAllDataInProof (fun a => A.IsStepGenerated (f a))) : A.IsStepGenerated (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact ArithmeticGaussianGeometry.submoduleSystemSup (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact ArithmeticGaussianGeometry.submoduleSystemInf (ih hx.1) (ih' hx.2)

theorem atomRed : CoefficientNormFamCondition := by
  intro hR1 A d P α f V x hx
  induction x with
  | atom a =>
    show rankDistance (A.red P (f a)) (V a) ≤ rankDistance (A.red P (f a)) (V a) + 0
    linarith
  | sup x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (evalLeLevel A f x hx.1) (evalLeLevel A f y hx.2)
    have t := relBound_4 (A.red P (x.eval f ⊔ y.eval f)) (A.red P (x.eval f) ⊔ A.red P (y.eval f))
      (x.eval V ⊔ y.eval V)
    have s := addBound_39 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i1Impl := ih hx.1
    have i2Impl := ih' hx.2
    show rankDistance (A.red P (x.eval f ⊔ y.eval f)) (x.eval V ⊔ y.eval V) ≤
      (submoduleInProof_183 (fun a => rankDistance (A.red P (f a)) (V a)) x + submoduleInProof_183 (fun a => rankDistance (A.red P (f a)) (V a)) y) +
      (submoduleInProof_191 A P f x + submoduleInProof_191 A P f y + A.localJoinDefect P (x.eval f) (y.eval f))
    linarith [e.1]
  | inf x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (evalLeLevel A f x hx.1) (evalLeLevel A f y hx.2)
    have t := relBound_4 (A.red P (x.eval f ⊓ y.eval f)) (A.red P (x.eval f) ⊓ A.red P (y.eval f))
      (x.eval V ⊓ y.eval V)
    have s := addBound_31 (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i1Impl := ih hx.1
    have i2Impl := ih' hx.2
    show rankDistance (A.red P (x.eval f ⊓ y.eval f)) (x.eval V ⊓ y.eval V) ≤
      (submoduleInProof_183 (fun a => rankDistance (A.red P (f a)) (V a)) x + submoduleInProof_183 (fun a => rankDistance (A.red P (f a)) (V a)) y) +
      (submoduleInProof_191 A P f x + submoduleInProof_191 A P f y + A.localJoinDefect P (x.eval f) (y.eval f))
    linarith [e.2]

end Arithmetic.E.BoundCondition
