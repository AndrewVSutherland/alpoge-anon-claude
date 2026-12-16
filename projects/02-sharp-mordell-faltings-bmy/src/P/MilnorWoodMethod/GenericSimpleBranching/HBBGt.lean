import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {A B : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ}

theorem IsCompositumAlgebraMapCondition.bGt (existsCastSubmatrix : IsAdmissibleSubalgebraCondition) (hA : OrderEncardCondition A γ) (hB : IsCompositumAlgebraMapCondition A B) :
    A ≤ B ∧ IsIntegrallyClosed B ∧ ∃ γ', OrderEncardCondition B γ' := by
  obtain ⟨B', γ', h₁, h₂, h₃, h₄, -⟩ := (existsCastSubmatrix.2 A γ hA).2.2.2
  obtain rfl : B' = B := SetLike.ext fun y => (h₁ y).trans (hB y).symm
  exact ⟨h₂, h₄, γ', h₃⟩

theorem SubalgebraCoeffConditionCondition_2.monicEqNatDegree_2 (dl : SubalgebraCoeffConditionCondition_2) {γ' : ℕ} (hA : OrderEncardCondition A γ) (hB : OrderEncardCondition B γ') (i : A ≤ B)
    (hk : 0 < k)
    {φ f : A} (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1) {D : ℂ[X]} (hD : D.Monic) (hd : IsAlgClosedCondition k φ D) :
    ∃ D' η : ℂ[X], D'.Monic ∧ IsAlgClosedCondition k (Subalgebra.inclusion i φ) D' ∧ η.Monic ∧ D = D' * η ^ 2 ∧
      γ' + η.natDegree = γ ∧ ∀ y ∈ B, aeval φ.1 η * y ∈ A := by
  obtain ⟨D', ⟨h₁, h₂⟩, -⟩ := (dl B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf).1
  obtain ⟨η, h⟩ := (dl A γ k φ f hA hk hφ hf).2.2.2 B γ' i D D' hB hD h₁ hd h₂
  exact ⟨D', η, h₁, h₂, h⟩

theorem hBBGt (existsCastSubmatrix : IsAdmissibleSubalgebraCondition) (fl : SubalgebraCoeffConditionCondition) (dl : SubalgebraCoeffConditionCondition_2) (hA : OrderEncardCondition A γ) (hB : IsCompositumAlgebraMapCondition A B) :
    (arithmeticInProof_45 A B).Finite := by
  obtain ⟨i, -, γ', hB'⟩ := hB.bGt existsCastSubmatrix hA
  obtain ⟨φ, hφA, hφ⟩ := (existsCastSubmatrix.2 A γ hA).1 (2 * γ + 1) (by omega)
  obtain ⟨f, hfA, hf⟩ := (existsCastSubmatrix.2 A γ hA).1 (2 * γ + 1 + 1) (by omega)
  have hk : 0 < 2 * γ + 1 := by omega
  obtain ⟨D, ⟨hD, hd⟩, -⟩ := (dl A γ _ ⟨φ, hφA⟩ ⟨f, hfA⟩ hA hk hφ hf).1
  obtain ⟨-, η, -, -, hη, -, -, h⟩ := dl.monicEqNatDegree_2 hA hB' i hk (φ := ⟨φ, hφA⟩) (f := ⟨f, hfA⟩) hφ hf hD hd
  refine ((η.finite_setOfPred_isRoot hη.ne_zero).biUnion fun T _ =>
    (fl A γ _ ⟨φ, hφA⟩ ⟨f, hfA⟩ hA hk hφ hf).2.2.1 T).subset fun x hx => ?_
  refine mem_biUnion (x := x ⟨φ, hφA⟩) ?_ rfl
  have h0 := hx (aeval (⟨φ, hφA⟩ : A) η) fun z hz => by rw [polynomialIdentity_6]; exact h z hz
  rwa [aevalEqEval_5] at h0

end Arithmetic.MilnorWood.PointedCurveAlgebra
