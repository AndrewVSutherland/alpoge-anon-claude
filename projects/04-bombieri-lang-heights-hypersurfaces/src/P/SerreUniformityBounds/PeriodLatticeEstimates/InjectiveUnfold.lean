module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory

open Matrix MvPolynomial

namespace PrimeMvPolynomialCondition_46

variable {p : ℕ}

private theorem injectiveInProof_45 {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : IsUnit g) :
    Function.Injective (· ᵥ* g) := by
  intro x y hxy
  have hdetImpl : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg
  have h := congrArg (· ᵥ* g⁻¹) hxy
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv g hdetImpl] using h

private theorem mulEqSum_3 (m g : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) :
    (m * g) i = m i ᵥ* g := by
  funext j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

private theorem finCasesEq_16 (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : Fin 2 → ZMod 2) (v : Fin 2 → ZMod p) :
    corollariesInProof_125 g ∘ corollariesInProof_99 h v = corollariesInProof_99 h (v ᵥ* g) := by
  funext i
  fin_cases i <;> rfl

private theorem renameIdentity_28 (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : Fin 2 → ZMod 2)
    (v : Fin 2 → ZMod p) (P : MvPolynomial (Fin 3) ℤ) :
    rename (corollariesInProof_125 g) (rename (corollariesInProof_99 h v) P) = rename (corollariesInProof_99 h (v ᵥ* g)) P := by
  rw [rename_rename, finCasesEq_16]

end PrimeMvPolynomialCondition_46

open PrimeMvPolynomialCondition_46 in
theorem injectiveUnfold : PrimeMvPolynomialCondition_46 := by
  intro p _ Q N S b a k g hg hS
  have hinj := injectiveInProof_45 hg
  obtain ⟨u, rfl⟩ := hg
  unfold mvPolynomialInProof_204
  rw [map_sum]
  apply Fintype.sum_equiv (Units.mulRight u)
  intro m
  simp only [Units.mulRight_apply, map_mul, map_sum, map_sub, map_pow, map_natCast, map_ofNat,
    algHom_C, rename_X, renameIdentity_28, mulEqSum_3]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hS i m, Finset.sum_image fun x _ y _ hxy => hinj hxy]
  rfl
end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory
