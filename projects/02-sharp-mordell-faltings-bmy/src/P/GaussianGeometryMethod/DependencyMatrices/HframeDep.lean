import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

theorem isUnitZMod_12 {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := by
  refine (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right n ((Nat.coprime_primes q.2 P.2).2 ?_))
  exact fun e => h (Subtype.ext e.symm)

theorem hframeDep : DepConditionCondition_14 := by
  intro _ hframe A d n ι _ _ K dep τ a
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP realInProof_31 E hE h hh
    have hF := (hframe ((P : ℕ) ^ n) a.q a.PrimrecConstCondition z E (isUnitZMod_12 realInProof_31 n)).1 hE
    obtain ⟨κ₁, l, hz⟩ := (K.S.exact P hP).zeta
    have hfix : (fun α => moveVar h (valuationEqAeval_2 a.q a.PrimrecConstCondition z E α)) = valuationEqAeval_2 a.q a.PrimrecConstCondition z E := by
      funext α
      rcases α with ⟨β, _ | _⟩
      · funext ω
        show moveVar h (E (β, false)) ω + ((z (G.FamElimInrDepNilData.submatrixIdentity β) : ℤ) : ZMod ((P : ℕ) ^ n)) * moveVar h (E (β, true)) ω =
          E (β, false) ω + ((z (G.FamElimInrDepNilData.submatrixIdentity β) : ℤ) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω
        rw [hh, hh]
      · funext ω
        show ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.PrimrecConstCondition (G.FamElimInrDepNilData.submatrixIdentity β) * moveVar h (E (β, true)) ω =
          ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.PrimrecConstCondition (G.FamElimInrDepNilData.submatrixIdentity β) * E (β, true) ω
        rw [hh]
    show ((A.res P).act.hom h).app Unit ((K.S.ζ' P (valuationEqAeval_2 a.q a.PrimrecConstCondition z E) (G.wt dep s t)).step b) =
      (K.S.ζ' P (valuationEqAeval_2 a.q a.PrimrecConstCondition z E) (G.wt dep s t)).step b
    rw [← GaussianGeometry.stepEqAct, ← GaussianGeometry.arithmeticActionLeftMulMatrix, hz.zMod_5 _ _ h hF, hfix]
  · intro P hP realInProof_31 E hE h hh
    induction x with
    | atom i => exact hU i P hP realInProof_31 E hE h hh
    | sup x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [SubmoduleSystem.Hom.appIdentity_3, ihx, ihy]
    | inf x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [SubmoduleSystem.Hom.appIdentity, ihx, ihy]

end Arithmetic.E.RuleSystemTransfer
