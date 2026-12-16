module

public import P.ResidueBoxFamilies.FamilyOperations.ActZMod

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ArithmeticProofFramework.ResidueGeometry

abbrev Box {σ : Type} (q : σ → ℕ) : Type := ∀ α, ZMod (q α)

abbrev InjectiveElimCondition (Pl rInProof_4 σ : Type) : Type := (Pl × Fin 2) ⊕ rInProof_4 ≃ σ

namespace InjectiveElimCondition

variable {Pl rInProof_4 σ : Type} (e : InjectiveElimCondition Pl rInProof_4 σ)

def up (π : Pl) : σ := e (Sum.inl (π, 0))

def lo (π : Pl) : σ := e (Sum.inl (π, 1))

def BoxCondition_3 (α : σ) : Prop := ∃ π, e.lo π = α

def LimitsPullbackCondition (α : σ) : Prop := ∃ π, e.up π = α

variable {q : σ → ℕ}

def boxInProof_10 (v : ℤ) (X : Box q) : Box q := fun α =>
  match e.symm α with
  | Sum.inl (π, i) =>
      if i = 0 then X α + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q α)) else X α
  | Sum.inr _ => X α

theorem boxEqZMod (v : ℤ) (X : Box q) (π : Pl) :
    e.boxInProof_10 v X (e.up π) = X (e.up π) + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) := by
  simp [boxInProof_10, up]

theorem boxIdentity_20 (v : ℤ) (X : Box q) (π : Pl) : e.boxInProof_10 v X (e.lo π) = X (e.lo π) := by
  simp [boxInProof_10, lo]

theorem boxEqInr (v : ℤ) (X : Box q) (j : rInProof_4) : e.boxInProof_10 v X (e (Sum.inr j)) = X (e (Sum.inr j)) := by
  simp [boxInProof_10]

theorem boxEqX_3 (v : ℤ) (X : Box q) : e.boxInProof_10 (-v) (e.boxInProof_10 v X) = X := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · show e.boxInProof_10 (-v) (e.boxInProof_10 v X) (e.up π) = X (e.up π)
      rw [boxEqZMod, boxEqZMod, boxIdentity_20]
      push_cast
      ring
    · show e.boxInProof_10 (-v) (e.boxInProof_10 v X) (e.lo π) = X (e.lo π)
      rw [boxIdentity_20, boxIdentity_20]
  · rw [boxEqInr, boxEqInr]

theorem boxEqX_2 (v : ℤ) (X : Box q) : e.boxInProof_10 v (e.boxInProof_10 (-v) X) = X := by
  have h := e.boxEqX_3 (-v) X
  rwa [neg_neg] at h

def mvPolynomialDvdAeval (v : ℤ) : Box q ≃ Box q where
  toFun := e.boxInProof_10 v
  invFun := e.boxInProof_10 (-v)
  left_inv := e.boxEqX_3 v
  right_inv := e.boxEqX_2 v

theorem boxSurjectiveEq (v : ℤ) (X : Box q) (α : σ) (hα : ¬ e.LimitsPullbackCondition α) : e.mvPolynomialDvdAeval v X α = X α := by
  show e.boxInProof_10 v X α = X α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · exact absurd ⟨π, rfl⟩ hα
    · exact e.boxIdentity_20 v X π
  · exact e.boxEqInr v X j

theorem zModIdentity_23 (v : ℤ) (X : Box q) (π : Pl) :
    e.mvPolynomialDvdAeval v X (e.up π) = X (e.up π) + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) :=
  e.boxEqZMod v X π

theorem submoduleCondition_3 [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] (v : ℤ) :
    SubmoduleCondition_3 (e.mvPolynomialDvdAeval (q := q) v) :=
  uniqueApplySymmApply _

end InjectiveElimCondition

end ArtinLSeries.BoxShearEstimates
