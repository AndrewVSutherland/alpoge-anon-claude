import P.VojtaSharpForm.TangentSpaceHeights.ArithmeticCondition
import P.ArithmeticVariants.GrowthSteps.Specialise

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.Variants.Toolkit.ParameterDependence.MvPolynomialCharZeroCondition_2
open Fintype (card)

theorem cardElim_3 : CharZeroCardCondition_6 := by
  intro K γ σ _ _ _ _ _ s r 𝒮 c t ϑ ξ z ⟨hT, hminImpl, hreg, _⟩ ⟨E, _, _, t₀, germInProof_16, hspecInProof_2, hSubmoduleEqTop⟩
  set countableAlgebraicNumbers : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with hBoundedDegreeIdentity_3
  have hmapImpl : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ countableAlgebraicNumbers =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [hBoundedDegreeIdentity_3, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, hJImpl⟩ := (submoduleMembership_25 𝒮 hspecInProof_2 _).1 hSubmoduleEqTop
  have hE : evalDerivation (algebraMap ℚ E ∘ countableAlgebraicNumbers) t₀ germInProof_16 (polynomialMvPolynomial_23 𝒮 J) ≠ 0 := by
    rw [hmapImpl E]
    exact (elimEqSubmatrix 𝒮 _ (fun b k => (z b k : E)) t₀ germInProof_16 J).trans_ne hJImpl
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have hAlgebraMapNeNeEq : evalDerivation (algebraMap ℚ K ∘ countableAlgebraicNumbers) t ϑ W' = 0 := by
    rw [hmapImpl K, elimIdentity_42]
    exact hreg.1
  have hMinpolyIdentity_12 : MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap ℚ K ∘ countableAlgebraicNumbers) t ϑ W' := by
    rw [hmapImpl K]
    exact elimGtRename z 𝒮.monic hminImpl
  have withTopInProof_5 : evalDerivation (algebraMap ℚ E ∘ countableAlgebraicNumbers) t₀ germInProof_16 W' = 0 := by
    rw [hmapImpl E, elimIdentity_42]
    exact hspecInProof_2.1
  have hK := algebraMapNeZero_14 countableAlgebraicNumbers (polynomialMvPolynomial_23 𝒮 J) (𝒮.monic.map _) hT hAlgebraMapNeNeEq hMinpolyIdentity_12 withTopInProof_5 hE
  rw [hmapImpl K] at hK
  exact (submoduleMembership_25 𝒮 hreg _).2 ⟨J, (elimEqSubmatrix 𝒮 _ (fun b k => (z b k : K)) t ϑ J).symm.trans_ne hK⟩

end Arithmetic.V.SharpForm
