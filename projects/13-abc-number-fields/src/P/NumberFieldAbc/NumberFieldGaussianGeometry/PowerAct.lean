import P.NumberFieldAbc.NumberFieldGaussianGeometry.NumberFieldBasisCondition
import P.NumberFieldAbc.NumberFieldGaussianGeometry.BEqHpure

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

private theorem keySumConstEq_2 {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω) (U : A.M.Sub Unit) :
    FiniteMassSubmoduleSystem.rank (E.ext Unit U) = FiniteMassSubmoduleSystem.rank U := by
  have key := E.st.logLeNatAbs (E.ext Unit U)
  rw [E.zEqW, FiniteMassSubmoduleSystem.submoduleSystemEqSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem powerAct : NumberFieldBasisCondition := by
  intro power act A 𝔽 _ _ ω E uniformMordellCountSharpEqRoot scalar powerAct_4 heightInProof_8 powerAct_3
  have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  choose T' hT' using fun ℓ : Nat.Primes => power (A.pl ℓ).T (Fin (finrank ℚ 𝔽))
  let h : ∀ ℓ, ClosedSubMatrixActData (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) := fun ℓ => (hT' ℓ).some
  choose a ha using fun ℓ => act (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) (h ℓ) (A.localAct ℓ)
  have hEqInProof_11 : ∀ U, FiniteMassSubmoduleSystem.rank (E.ext Unit U) = FiniteMassSubmoduleSystem.rank U := keySumConstEq_2 E
  refine ⟨{ toGaussianGeometry := E.B
            pl := fun ℓ => GeometryPlace.placeInProof_4 (T' ℓ) E.B.mass (E.subInProof_84 ℓ (h ℓ) Unit)
              (fun S => (E.keyCardEq ℓ (h ℓ) S).1)
                  (fun S => (E.keyCardEq ℓ (h ℓ) S).2.trans (FiniteMassSubmoduleSystem.subCardEq S).symm)
            hUnivIdentity := fun _ => rfl
            normLeN := fun ℓ => (h ℓ).subgroupEquivProd (A.subgroupEquivProd ℓ)
            grpOver := fun ℓ ι _ => E.subInProof_84 ℓ (h ℓ) ι
            hGrpOverIdentity_2 := fun _ _ => rfl
            hGrpOverIdentity := fun ℓ _ _ S => E.keyCardEq ℓ (h ℓ) S
            subInProof_17 := fun ℓ _ _ _ _ S S' => E.directSumSubmodulesIdentity_10 ℓ (h ℓ) S S'
            grpOverIdentity := fun ℓ _ _ _ _ t S S' => E.comapSubmoduleIdentity_26 ℓ (h ℓ) t S S'
            aevalEqValuationSubring := a
            hAppEqGrpOver := fun ℓ g ι _ S => E.appEqAct ℓ (h ℓ) (a ℓ) (ha ℓ) g ι S
            op := fun ℓ _ _ _ _ t X => (h ℓ).subInProof_88 ω t X
            matrixInProof_101 := fun ℓ _ _ _ _ t X => (h ℓ).matrixFinrankEq ω t X
            op_mul := fun ℓ _ _ _ _ _ _ t s X => (h ℓ).mulIdentity_248 ω t s X
            op_sup := fun ℓ _ _ _ _ t X X' => (h ℓ).mapSupSubmoduleSystemEq ω t X X'
            op_add := fun ℓ _ _ _ _ t t' X => (h ℓ).addBound_109 ω t t' X
            matrixSub_2 := fun ℓ _ _ _ _ t S => E.grpOverLeIffLeLe ℓ (h ℓ) t S
            hADistinct := fun ℓ b S hb => E.relEqENNReal_15 ℓ (h ℓ) scalar b S hb
            red := fun π ι _ => ⟨fun S => E.polynomialIdentity π S, fun _ _ hS =>
              SubmoduleSystem.Sub.monoIdentity _ ((A.red π.1).monotone (OrderHomClass.mono (E.st.e ι) hS))⟩
            finrankBoundPolynomialIdentity := fun π ι _ S => powerAct_4 π ι S
            polynomialIdentityEqFinrankBound := fun π g ι _ S => (heightInProof_8 π).1 g ι S
            polynomialIdentityIdentity_3 := fun π ι κ _ _ S S' => (heightInProof_8 π).2.1 ι κ S S'
            pairMatrix := fun π ι κ _ _ t S => (heightInProof_8 π).2.2.1 ι κ t S
            polynomialIdentityBound := fun P s ι κ _ _ t S =>
              (powerAct_3 P s ι κ t S).trans_eq (E.finrankIdentity_15 P (h P) t S).symm
            ext := E.ext Unit
            hEqInProof_11 := hEqInProof_11
            ext_top := CompleteRankLattice.aEqTop (((hEqInProof_11 ⊤).trans A.mass).trans E.B.mass.symm).ge
            hMap_44 := fun U hU => uniformMordellCountSharpEqRoot.2.1 Unit U hU
            hRedIdentity := fun π U => (heightInProof_8 π).2.2.2 U },
    ⟨{ toNumberFieldBasisFinrankActData_2 := ⟨E.b, E.b_eq, E.st, E.act, uniformMordellCountSharpEqRoot.1, E.zEqW Unit,
          fun ℓ _ _ _ _ t S => E.finrankIdentity_15 ℓ (h ℓ) t S⟩
       pow := h
       hGrpOverIdentity_5 := fun ℓ _ _ S => E.grpOverIdentity_10 ℓ (h ℓ) S
       e_op := fun ℓ _ _ _ _ t X => OrderIso.apply_symm_apply _ _ }⟩⟩

end Arithmetic.AllDegreesForm
