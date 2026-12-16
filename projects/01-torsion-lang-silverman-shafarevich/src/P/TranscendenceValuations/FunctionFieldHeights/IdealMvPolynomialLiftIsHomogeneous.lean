import Mathlib
import P.TranscendenceValuations.FunctionFieldHeights.FullCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial FunctionFieldHeights

noncomputable section

def isHomogeneousInProof_85 (a b : ℕ) : Set ℕ := {n | ∃ j : ℕ, n = a + b * j}

def idealMvPolynomial_62 {ι : Type} (p : ℕ → ι → AlgebraicClosureCarrier) (s : Set ℕ) : Ideal (MvPolynomial ι AlgebraicClosureCarrier) :=
  ⨅ n ∈ s, ⨅ c : AlgebraicClosureCarrier, RingHom.ker (eval (c • p n))

def IsHomogeneousCondition_9 {ι : Type} (p : ℕ → ι → AlgebraicClosureCarrier) (a b : ℕ) : Prop :=
  0 < b ∧ ∀ a' b' : ℕ, 0 < b' → idealMvPolynomial_62 p (isHomogeneousInProof_85 (a + b * a') (b * b')) = idealMvPolynomial_62 p (isHomogeneousInProof_85 a b)

def evalInProof_21 {N d : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic N d) (v : Fin (N + 1) → AlgebraicClosureCarrier) : Fin (N + 1) → AlgebraicClosureCarrier := fun i => eval v (f.F i)

structure IdealMvPolynomialLiftIsHomogeneous {N : ℕ} (𝔭 : Ideal (MvPolynomial (Fin (N + 1)) AlgebraicClosureCarrier))
    (g : (Fin (N + 1) → AlgebraicClosureCarrier) → Fin (N + 1) → AlgebraicClosureCarrier) where
  S : EvenAevalIdentityValuationData AlgebraicClosureCarrier
  pr : (S.ι → AlgebraicClosureCarrier) → Fin (N + 1) → AlgebraicClosureCarrier
  lift : ∀ v : Fin (N + 1) → AlgebraicClosureCarrier, (∀ A ∈ 𝔭, eval v A = 0) → ∃ z, S.subringInProof_3 z ∧ ∃ c : AlgebraicClosureCarrier, c ≠ 0 ∧ pr z = c • v
  comm : ∀ z, S.subringInProof_3 z → ∃ c : AlgebraicClosureCarrier, c ≠ 0 ∧ pr (S.eNNRealIdentity z) = c • g (pr z)
  pull : ∀ (m : ℕ) (A : MvPolynomial (Fin (N + 1)) AlgebraicClosureCarrier), A.IsHomogeneous m → A ∉ 𝔭 → ∃ (m' : ℕ) (P : S.R),
    P.IsHomogeneous m' ∧ P ∉ S.I ∧ ∀ z, S.subringInProof_3 z → eval (pr z) A = 0 → eval z P = 0
  push : ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → P ∉ S.I → ∃ (m' : ℕ) (A : MvPolynomial (Fin (N + 1)) AlgebraicClosureCarrier),
    A.IsHomogeneous m' ∧ A ∉ 𝔭 ∧ ∀ z, S.subringInProof_3 z → eval z P = 0 → eval (pr z) A = 0

end
end ValuationHeightToolkit
