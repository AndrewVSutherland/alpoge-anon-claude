import P.ExplicitAbelianVarieties.ThetaHeightBounds.Tangent
import P.ExplicitAbelianVarieties.ThetaHeightBounds.EncardCondition

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

section
variable {L κ β ι σ : Type} [Field L] [NumberField L] [Fintype κ]

open Classical in
structure IntegralIsIntegralDualFormData (c : ℕ) (δ ω : κ → L) : Prop where
  integral : ∀ j, IsIntegral ℤ (ω j)
  dual : ∀ j y, IsIntegral ℤ y → ∃ z : ℤ, Algebra.trace ℚ L (δ j * y) = z
  norm_le : ∀ (φ : L →+* ℂ) j, ‖φ (δ j)‖ ≤ c
  sum_eq : ∀ φ ψ : L →+* ℂ, ∑ j, φ (ω j) * ψ (δ j) = if φ = ψ then 1 else 0
  bounded : ∀ φ : L →+* ℂ, ∃ γ : κ → ℂ, (∀ j, ‖γ j‖ ≤ c) ∧
    ∀ ψ : L →+* ℂ, ∑ j, γ j * ψ (δ j) = if φ = ψ then 1 else 0

noncomputable def traceInProof (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[ℚ] L) → β)) : ℚ :=
  Algebra.trace ℚ L (δ v.1 * ∏ s : L ≃ₐ[ℚ] L, s (p (v.2 s)))

def matrixGt [Fintype σ] [DecidableEq σ] (T : Matrix ι σ ℂ) (I : σ → ι) : ℂ := (T.submatrix I id).det

variable {g k : ℕ}

noncomputable def matrixInProof_216 (ψ : ι → FinInProof (Fin g) → ℂ) (a : FinInProof (Fin g)) :
    Matrix ι (Option (Fin g)) ℂ :=
  of fun l j => j.elim (ψ l a) fun n => deriv (fun s : ℝ => ψ l (a + s • (0, Pi.single n 1))) 0

structure SubgroupRingAutMatrixActionData.FormKerGtLatticeFormData (X : SubgroupRingAutMatrixActionData g k ⊤) (N : ℕ) (i : L →+* ℂ) where
  form : (L ≃ₐ[ℚ] L) → FactorialCarrier (Fin g) N → FinInProof (Fin g) → ℂ
  kerGt : ∀ s b, ActionCondition X.Ω X.lattice (N ^ 2) (form s b)
  valueEqZero_91 : ∀ b a, form 1 b a = valuationIdentity_4 N X.Ω ((N : ℝ) • a) b
  value : ∀ a : ExplicitBoundsCarrier (Fin g), (a : ExplicitBoundsCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity →
    ∃ p : FactorialCarrier (Fin g) N → L, ∀ s : L ≃ₐ[ℚ] L, IdealSpanCondition i (s ∘ p) fun b =>
      form s b (explicitBounds_6 a)

noncomputable def SubgroupRingAutMatrixActionData.FormKerGtLatticeFormData.trace {X : SubgroupRingAutMatrixActionData g k ⊤} {N : ℕ} {i : L →+* ℂ}
    (D : X.FormKerGtLatticeFormData N i)
    (δ : κ → L) (v : κ × ((L ≃ₐ[ℚ] L) → FactorialCarrier (Fin g) N)) (a : FinInProof (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

end

end ExplicitAbelianVarieties
