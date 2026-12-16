import Mathlib
set_option autoImplicit false

namespace UniformBoundedness.Y
open MvPolynomial
noncomputable section
structure distLeAdd (K : Type) [Field K] (M δ β r : ℕ) where
  G : Fin r → MvPolynomial (Fin (M + 1)) K
  F : Fin (M + 1) → MvPolynomial (Fin (M + 1)) K
  isHomogeneousInProof_24 : ∀ i, (G i).IsHomogeneous β
  isHomogeneousInProof : ∀ j, (F j).IsHomogeneous δ
namespace distLeAdd
variable {K : Type} [Field K] {M δ β r r' : ℕ} (f : distLeAdd K M δ β r)
def subringInProof_3 {L : Type} [Field L] [Algebra K L] (x : Fin (M + 1) → L) : Prop := ∀ i, aeval x (f.G i) = 0
def arithmeticActionImpl {L : Type} [Field L] [Algebra K L] (x : Fin (M + 1) → L) : Fin (M + 1) → L := fun j => aeval x (f.F j)
def AevalNormCondition (P : MvPolynomial (Fin (M + 1)) (AlgebraicClosure K)) : Prop := ∀ x, f.subringInProof_3 x → eval x P = 0
structure addSubmonoidInProof : Prop where
  vanishingIdealEqIdeal : ∀ P Q, f.AevalNormCondition (P * Q) → f.AevalNormCondition P ∨ f.AevalNormCondition Q
  lin : ∀ P, f.AevalNormCondition P → P.IsHomogeneous 1 → P = 0
  inlEqMvPolynomial : ∀ P Q n (c : Fin n → MvPolynomial (Fin (M + 1)) (AlgebraicClosure K)), ¬ f.AevalNormCondition Q → (∀ i, (c i).IsHomogeneous (n - i)) →
    f.AevalNormCondition (P ^ n + ∑ i, c i * P ^ i.1 * Q ^ (n - i)) → ∃ L, L.IsHomogeneous 1 ∧ f.AevalNormCondition (P - L * Q)
  maps : ∀ x : Fin (M + 1) → AlgebraicClosure K, f.subringInProof_3 x → f.subringInProof_3 (f.arithmeticActionImpl x) ∧ (f.arithmeticActionImpl x = 0 → x = 0)
def ClosedConditionDimCondition_2 (u : GL (Fin (M + 1)) K) (g : distLeAdd K M δ β r') : Prop := ∃ c : AlgebraicClosure K, c ≠ 0 ∧ ∀ x : Fin (M + 1) → AlgebraicClosure K,
  (g.subringInProof_3 ((u.1.map (algebraMap K _)).mulVec x) ↔ f.subringInProof_3 x) ∧
    (f.subringInProof_3 x → g.arithmeticActionImpl ((u.1.map (algebraMap K _)).mulVec x) = c • (u.1.map (algebraMap K _)).mulVec (f.arithmeticActionImpl x))
variable [NumberField K]
def canonInProof (x : Fin (M + 1) → K) : ℝ := Filter.atTop.limUnder fun n => Height.logHeight (f.arithmeticActionImpl^[n] x) / (δ : ℝ) ^ n
def size : ℝ := Height.logHeight fun o : Option ((Fin r ⊕ Fin (M + 1)) × (Fin (M + 1) → Fin (β + δ + 1))) =>
  o.elim 1 fun p => (Sum.elim f.G f.F p.1).coeff (Finsupp.equivFunOnFinite.symm fun j => p.2 j)
end distLeAdd
def NumberFieldAddSubmonoidCondition : Prop := ∀ M δ β r d, 1 ≤ M → 2 ≤ δ → ∃ (c : ℝ) (e : ℕ), 0 < c ∧ ∀ (K : Type) [Field K] [NumberField K] (f : distLeAdd K M δ β r),
  f.addSubmonoidInProof → Module.finrank ℚ K ≤ d → ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : distLeAdd K M δ β r') (H : MvPolynomial (Fin (M + 1)) K), f.ClosedConditionDimCondition_2 u g ∧
    H.IsHomogeneous e ∧ ¬ f.AevalNormCondition (map (algebraMap K _) H) ∧
      ∀ x : Fin (M + 1) → K, x ≠ 0 → f.subringInProof_3 x → eval x H ≠ 0 → c * (1 + g.size) ≤ f.canonInProof x

end
end UniformBoundedness.Y
