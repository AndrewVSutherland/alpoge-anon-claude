module

public import P.EllipticGaloisImages.ModularPolynomials.Discriminant2
public import P.EllipticGaloisImages.ModularPolynomials.OfComplexEqAdd
public import P.EllipticGaloisImages.ModularPolynomials.OfComplexIdentity
public import P.EllipticGaloisImages.ModularPolynomials.DiscriminantIdentity

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

theorem monicInProof_21 (m : ℕ) (τ : ℍ) : (discriminantInProof_3 m τ).Monic := by
  exact monic_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _

theorem natDegreeEqCard (m : ℕ) (τ : ℍ) :
    (discriminantInProof_3 m τ).natDegree = (divisorsAntidiagonalBiUnion m).card := by
  rw [discriminantInProof_3, natDegree_prod_of_monic _ _ fun x _ ↦ monic_X_sub_C _]
  simp

theorem prodCoeSortProdEquivEq (m : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    discriminantInProof_3 m (γ • τ) = discriminantInProof_3 m τ := by
  obtain ⟨e, he⟩ := ofComplexIdentity_2 m γ
  rw [discriminantInProof_3, discriminantInProof_3, ← Finset.prod_coe_sort (divisorsAntidiagonalBiUnion m),
    ← Finset.prod_coe_sort (divisorsAntidiagonalBiUnion m)]
  refine Fintype.prod_equiv e _ _ fun x ↦ ?_
  obtain ⟨δ, hδ⟩ := he x
  rw [hδ τ, discriminantIdentity]

end UpperHalfPlaneMatrixGroupsTheory_2
