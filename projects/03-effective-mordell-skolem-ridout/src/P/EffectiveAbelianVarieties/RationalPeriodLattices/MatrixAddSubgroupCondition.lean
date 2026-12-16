import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableAddSubgroupCondition
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.QuotientAddGroupSym

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix

variable {g c : ℕ}

structure MatrixLinearAdjointSymData (Ω : Matrix (Fin g) (Fin g) ℂ) (e : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, mapsToIdentity Ω (e a) = N *ᵥ mapsToIdentity Ω a
  adjoint : ∀ a b, sym (e a) b = sym a (e b)
  idempotent : ∀ a, e (e a) = e a

structure MatrixLinearFormSymData (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin c) (Fin c) ℂ) (T : V (Fin c) →ₗ[ℝ] V (Fin g)) :
    Prop where
  pNeEval : subringMvPolynomial Ω'
  linear : ∃ A : Matrix (Fin g) (Fin c) ℂ, ∀ a, mapsToIdentity Ω (T a) = A *ᵥ mapsToIdentity Ω' a
  form : ∀ a b, sym (T a) (T b) = sym a b
  integral : ∀ a l, T a = weierstrassPIdentity l → ∃ l', a = weierstrassPIdentity l'

def addSubgroupInProof_7 (g : ℕ) : AddSubgroup (V (Fin g)) := (AddMonoidHom.mk' weierstrassPIdentity SpanBoundArithmeticActionCondition.addIdentity_8).range

def addSubgroupInProof_15 (Λ : AddSubgroup (V (Fin g))) : AddSubgroup (V (Fin g)) where
  carrier := {b | DetIdentityCondition Λ b}
  add_mem' := DetIdentityCondition.add
  zero_mem' _ _ := ⟨0, by simp [sym]⟩
  neg_mem' h l hl := (h l hl).elim fun n e => ⟨-n, by rw [SpanBoundArithmeticActionCondition.symIdentity_10, e, Int.cast_neg]⟩

def MatrixAddSubgroupCondition_3 : Prop := ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (H : AddSubgroup (V (Fin g)))
  (S : Set (V (Fin g) → ℂ)), subringMvPolynomial Ω → Even N → N ≠ 0 → (∀ F ∈ S, WittVectorMvPolynomialCondition N Ω 1 F) → (∀ x, x ∈ H ↔ ∀ F ∈ S, F x = 0) →
  ∃ e, MatrixLinearAdjointSymData Ω e ∧ (∀ x, e x ∈ H) ∧
    ∀ x ∈ H, ∃ l, (denseInProof g N ^ 2).factorial • (x - e x) = (N : ℝ) • weierstrassPIdentity l

end ExplicitAbelianVarieties
