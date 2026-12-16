import P.LocalDegreesAtPrimes.LipschitzStepBounds.PadicValIntPrimes
import P.Framework.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValuationSubringMvPolynomial
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

section appInProof_7
variable {T : ClosedSubmoduleSystem} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ)

theorem appIdentity_56 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.limUnderAtTop_2 (a.app g S) (a.app g n) = T.limUnderAtTop_2 S n := by
  unfold ClosedSubmoduleSystem.limUnderAtTop_2
  congr 1
  funext φ
  simp only [SubmoduleSystem.Sub.nIdentity]
  have hp : T.scale (-φ) S ∈ T.C Unit := T.scale_mem_C _ _ hS
  have hi : n ⊓ T.scale (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn hp
  rw [← a.scale g (-φ) S hS, ← a.degreeOfLeN g hn hp]
  unfold ClosedSubmoduleSystem.comapDistinct
  rw [a.rel g _ hi _ hS, a.rel g _ hS _ hi]

theorem supEqApp {α : Type} (s : Finset α) (f : α → T.Sub Unit) (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨(a.numberFieldEqOne g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

end appInProof_7

theorem grpOverMembership_4 (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (S : A.M.Sub Unit) : A.realize q S ∈ (A.pl q).T.C Unit :=
  (A.isPure_and_localRank_eq_rank q S).1.1

theorem unfoldAppIdentityEq_2 (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (g : renamingGroup MixedAlphabetIndex) (n : A.X q) (S : A.M.Sub Unit) :
    A.grpOverPrimes q (cardPos_2 A g S) (g • n) = A.grpOverPrimes q S n := by
  unfold ArithmeticGaussianGeometry.grpOverPrimes cardPos_2
  rw [← A.localAct_realize q g Unit S]
  exact appIdentity_56 (A.localAct q) g (grpOverMembership_4 A q S) ((A.pl q).T.L_le_C Unit n.pt.2)

theorem scalarColumnImageIdentity_13 (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (g : renamingGroup MixedAlphabetIndex) (y z : A.M.F) :
    A.scalarColumnImage q (A.toGaussianGeometry.actFiltration g y) (A.toGaussianGeometry.actFiltration g z) = A.scalarColumnImage q y z := by
  unfold ArithmeticGaussianGeometry.scalarColumnImage
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toGaussianGeometry.subgroupEquivNatAbsEq_2]
  simp only [GaussianGeometry.stepEqAct, ← map_inf, ← A.localAct_realize q g Unit]
  have h := supEqApp (A.localAct q) g s (fun a => A.realize q (y.step a ⊓ z.step (c - a))) fun a =>
      grpOverMembership_4 A q _
  rw [h.1, (A.localAct q).rel g _ (grpOverMembership_4 A q _) _ h.2]

theorem unfoldAct : LieCastCondition := by
  intro A d q g n
  refine ⟨fun S => unfoldAppIdentityEq_2 A q g n S, fun S hS => ?_, fun y hy => ?_, fun y z =>
      scalarColumnImageIdentity_13 A q g y z⟩
  · unfold polynomialInProof_2
    rw [unfoldAppIdentityEq_2, cardPos_2, d.act g S hS]
  · unfold logInProof_2
    rw [d.actNatAbsEq g hy, (A.placeEq q g y y n).2]

end Arithmetic.E.ValuationSubringMvPolynomial
