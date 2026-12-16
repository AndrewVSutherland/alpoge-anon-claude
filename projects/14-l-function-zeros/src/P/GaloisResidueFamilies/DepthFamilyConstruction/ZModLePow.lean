module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisResidueFamilies.DepthFamilyConstruction.ZModGtSubmodule
public import P.GaloisResidueFamilies.DepthFamilyConstruction.SubmoduleGt
public import P.GaloisResidueFamilies.DepthFamilyConstruction.AddGt
public import P.GaloisResidueFamilies.DepthFamilyConstruction.AddLeCard

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.PushNegIndepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zModLePow_3 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n q q' : ℕ} [NeZero q] [NeZero q']
    [NeZero ((P : ℕ) ^ n)] {κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq (L ≃ₐ[ℚ] L)] (hdivImpl : (P : ℕ) ^ n ∣ q ∨ Fintype.card κ ≤ 1) (realInProof_31 : (P : ℕ) ^ n ≤ q')
    (X : MixedSampleSpace → expIdentity w.D q') (submoduleExpIdentity_31 : κ → MixedSampleSpace → expIdentity w.D q) (hU : IsUniformLocal (pairVariables X fun o k => submoduleExpIdentity_31 k o)) :
    ∃ E' : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.ScCondition P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q') E' (fun _ => w.submoduleInProof_5 1 X) ∧
      Indep (fun o i => E' i o) (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o) ∧
      IsUniformLocal (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o +
        w.fractionRingAlgebraMap P n (i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 i.1) (fun o' => -w.submoduleInProof_5 1 X o') o))) ∧
      w.ScCondition P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q)
        (fun i o => E' ((), i.2) o + w.fractionRingAlgebraMap P n (i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 i.1) (fun o' => -w.submoduleInProof_5 1 X o') o)))
        (fun k => w.submoduleInProof_5 1 (submoduleExpIdentity_31 k)) := by
  classical
  have hD := MulSemiringActionRightInvTheory.submoduleGt_31 w X submoduleExpIdentity_31 hU
  obtain ⟨hX, hYMembership, eqvInProof_52⟩ := indepIff.1 hD
  obtain ⟨E', hEImpl, hind⟩ := MulSemiringActionRightInvTheory.zModGtSubmodule_3 w hP n realInProof_31 hX eqvInProof_52
  have hE'' := hEImpl
  unfold ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.ScCondition at hE''
  have hclosedInProof := MulSemiringActionRightInvTheory.addGt_61 w hP hdivImpl
    (fun k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o')) hYMembership E' (by convert hE''.1) hind
  refine ⟨E', hEImpl, hind, by convert hclosedInProof, ?_⟩
  unfold ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.ScCondition
  refine ⟨by convert hclosedInProof, fun k τ' => ?_⟩
  dsimp only
  have h1 := hE''.2 () τ'
  have h2 := MulSemiringActionRightInvTheory.addLeCard_13 w hP n X submoduleExpIdentity_31 hU k τ'
  refine le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun o => E' ((), τ') o ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 X o))
    (C := fun o => w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (submoduleExpIdentity_31 k) o) ≠
      w.fractionRingAlgebraMap P n (τ' • lieLeNorm (w.linearIndependentMemSubmodule 1) (w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) +
        w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 X o)) ?_) (add_le_add h1 h2)
  intro o hB hC hA
  apply hA
  push_neg at hB hC
  rw [hC, hB, add_comm]

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.PushNegIndepTheory
