import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition3
import P.ArithmeticVariants.GrowthSteps.Specialise

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.GrowthSteps.InverseInverseMulCancelRightTheory
open Arithmetic.Variants.Toolkit.ParameterDependence.MvPolynomialCharZeroCondition_2
open Fintype (card)

theorem hnormHcard_2 : ArithmeticVariantsCondition_44 := by
  intro hgvImpl a G hG hnorm F γ σ _ _ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT oneLeExpExp hminImpl E _ _ z
    t₀ germInProof_16 h hz hspecInProof_2 hSubmoduleEqTop
  set d : Fin (card σ) × γ → F := fun p => z p.1 p.2
  set cF : γ ⊕ (Fin (card σ) × γ) → F := Sum.elim c d with hcF
  have hmapImpl : ∀ (S : Type) [CommRing S] [Algebra F S], algebraMap F S ∘ cF =
      Sum.elim (algebraMap F S ∘ c) fun p : Fin (card σ) × γ => algebraMap F S (z p.1 p.2) := by
    intro S _ _
    rw [hcF, Sum.comp_elim]
    rfl
  obtain ⟨J, hJImpl⟩ := (submoduleMembership_25 𝒮 hspecInProof_2 _).1 hSubmoduleEqTop
  have hE : evalDerivation (algebraMap F E ∘ cF) t₀ germInProof_16 (polynomialMvPolynomial_23 𝒮 J) ≠ 0 := by
    rw [hmapImpl E]
    exact (elimEqSubmatrix 𝒮 _ (fun b k => algebraMap F E (z b k)) t₀ germInProof_16 J).trans_ne hJImpl
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have hAlgebraMapNeNeEq : evalDerivation (algebraMap F K ∘ cF) T Θ W' = 0 := by
    rw [hmapImpl K, elimIdentity_42]
    exact oneLeExpExp
  have hMinpolyIdentity_12 : MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap F K ∘ cF) T Θ W' := hminImpl _ d
  have withTopInProof_5 : evalDerivation (algebraMap F E ∘ cF) t₀ germInProof_16 W' = 0 := by
    rw [hmapImpl E, elimIdentity_42]
    exact hspecInProof_2.1
  have hK : evalDerivation (algebraMap F K ∘ cF) T Θ (polynomialMvPolynomial_23 𝒮 J) ≠ 0 := fun h0 =>
    hE (hgvImpl F _ (Fin s) K E cF T Θ W' (polynomialMvPolynomial_23 𝒮 J) hT (𝒮.monic.map _) hMinpolyIdentity_12 hAlgebraMapNeNeEq h0 t₀ germInProof_16 withTopInProof_5)
  have hcastInProof := addBound_68 (g := g) (show card σ ≤ a by omega)
  have hFInProof := hG.2 g
  have hγ := hsize.1
  have hCardEqBy_29 : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have hsizeInProof_2 : NatDegreeBoundedDegreeCondition (G g) W' := boundedDegree_7 (by nlinarith) (renameToRingHom_2 _ hsize.2.1)
  have hfb : NatDegreeBoundedDegreeCondition (G g) (polynomialMvPolynomial_23 𝒮 J) := boundedDegree_7 (by omega) (cardInProof_64 𝒮 hsize J)
  have hHImpl : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (cF k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have hWLePow : evalDerivation cF t ϑ W' = 0 := by
    rw [hcF, elimIdentity_42]
    exact hreg.1
  rcases hnorm F _ s (G g) W' (polynomialMvPolynomial_23 𝒮 J) cF (H + |h|) K T Θ t ϑ hCardEqBy_29 (𝒮.monic.map _) hsizeInProof_2 hfb hHImpl hc' hT hAlgebraMapNeNeEq
    hMinpolyIdentity_12 hK hWLePow with hrel | hNeInProof
  · left
    rwa [← Function.iterate_succ_apply G 3 g] at hrel
  · right
    exact (submoduleMembership_25 𝒮 hreg _).2 ⟨J, (elimEqSubmatrix 𝒮 c z t ϑ J).symm.trans_ne hNeInProof⟩

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
