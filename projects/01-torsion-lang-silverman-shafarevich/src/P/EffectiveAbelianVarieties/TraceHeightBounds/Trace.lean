import P.EffectiveAbelianVarieties.RationalPeriodLattices.Submodule
import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableFactorialCondition
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Dense
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Bound

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ChartsAndUniformization Matrix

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

noncomputable def matrixInProof_216 (ψ : ι → V (Fin g) → ℂ) (a : V (Fin g)) : Matrix ι (Option (Fin g)) ℂ :=
  of fun l j => j.elim (ψ l a) fun n => deriv (fun s : ℝ => ψ l (a + s • (0, Pi.single n 1))) 0

structure SubgroupRingAutMatrixActionData.FormKerGtLatticeFormData (X : SubgroupRingAutMatrixActionData g k ⊤) (N : ℕ) (i : L →+* ℂ) where
  form : (L ≃ₐ[ℚ] L) → toLexInProof (Fin g) N → V (Fin g) → ℂ
  kerGt : ∀ s b, ActionCondition X.Ω X.lattice (N ^ 2) (form s b)
  valueEqZero_91 : ∀ b a, form 1 b a = valuationIdentity_4 N X.Ω ((N : ℝ) • a) b
  value : ∀ a : ZmultiplesCarrier (Fin g), (a : ZmultiplesCarrier (Fin g) ⧸ X.lattice) ∈ X.isLocalRingIdentity →
    ∃ p : toLexInProof (Fin g) N → L, ∀ s : L ≃ₐ[ℚ] L, IdealSpanCondition i (s ∘ p) fun b => form s b (existsEncArr a)

noncomputable def SubgroupRingAutMatrixActionData.FormKerGtLatticeFormData.trace {X : SubgroupRingAutMatrixActionData g k ⊤} {N : ℕ} {i : L →+* ℂ} (D : X.FormKerGtLatticeFormData N i)
    (δ : κ → L) (v : κ × ((L ≃ₐ[ℚ] L) → toLexInProof (Fin g) N)) (a : V (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

end

def factorialInProof_26 (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 * (d + 1).factorial

def factorialInProof_15 (g k N : ℕ) : ℕ := ((2 * (N ^ 2 * k ^ 2) ^ 2 * k) ^ (2 * g)).factorial

def boundInProof (e : ℕ → ℕ) (n r : ℕ) : ℕ := IsLeftHeightTheory.bound e (n * (n + 2) ^ n + r * n + r + n + 1)

def formInProof_2 (n : ℕ) : ℕ := (n * (n + 2) ^ n + 1) * (n * ((n + 2) ^ n * ((n + 2) ^ n + n))) + 1

end ExplicitAbelianVarieties
