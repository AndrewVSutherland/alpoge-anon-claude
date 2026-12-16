module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.NumberFieldIsGaloisCondition
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.OverSpecEqAct

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

theorem Ext.degIdentity_4 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : ArithmeticGaussianGeometry) (deg : ArakelovDegree A)
    (bGt : deg.NumberFieldAlgebraMapCondition 2000) (exact : PreservesStepJoinsAtPrimes A) (frob : IsFrobeniusRankInvariant A) (input : NumberFieldIsGaloisCondition_4) :
    ∃ h : Ext L, h.A = A ∧ HEq h.deg deg := by
  classical
  let ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L) :=
    Module.finBasisOfFinrankEq ℤ (𝓞 L) (NumberField.RingOfIntegers.rank L)
  obtain ⟨b, hb, evalIdentity_4, hwe, hwx, hd, hscImpl, hred⟩ := input L A ω
  refine ⟨
    { D := Fin (Module.finrank ℚ L)
      ω := ω
      b := b
      b_eq := hb
      A := A
      deg := deg
      bGt := bGt
      exact := exact
      frob := frob
      W := evalIdentity_4.W
      dense := fun κ _ S ε hε => hd S ε hε
      e := evalIdentity_4.e
      e_inj := evalIdentity_4.e_inj
      hCardIdentity := evalIdentity_4.hCardIdentity
      e_map := evalIdentity_4.e_map
      matrixSub := evalIdentity_4.matrixSub
      hSIdentity := evalIdentity_4.hSIdentity
      eqvInProof_3 := evalIdentity_4.eqvInProof_3
      ext := evalIdentity_4.ext
      zEqW := evalIdentity_4.zEqW
      hStepIdentity := evalIdentity_4.hStepIdentity
      submoduleSystemFinrank := fun S hS => hwe S hS
      submoduleSystem_3 := fun U hU => hwx U hU
      overSpec := fun σ κ _ S => by
        letI := Classical.decEq κ
        exact (evalIdentity_4.evalIdentityIdentity_17 σ S).choose
      subInProof_71 := by
        intro σ κ _ inst S
        obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
        exact (evalIdentity_4.evalIdentityIdentity_17 σ S).choose_spec
      scalar := by
        intro ℓ κ _ _ S a ha
        exact hscImpl ℓ S a ha
      polynomialIdentityEqFinrankBound := by
        intro P hP ι g κ _ _ S
        exact (hred P hP ι).1 g S
      polynomialIdentityIdentity_3 := by
        intro P hP ι κ κ' _ _ _ _ S S'
        exact (hred P hP ι).2.1 S S'
      polynomialIdentityBound := by
        intro P hP ι κ κ' _ _ _ _ t S
        exact (hred P hP ι).2.2.1 t S
      hRedIdentity := by
        intro P hP ι U
        exact (hred P hP ι).2.2.2 U }, rfl, HEq.rfl⟩

end ZeroFreeHalfPlane.Field
