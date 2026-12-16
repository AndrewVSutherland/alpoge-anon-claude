import P.NumberFieldHouses.EffectiveCurveHeights.WeightInr

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework MvPolynomial

def CardCondition_43 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (ArithmeticCarrier ι φ s) ≤ traceEqMul k ∧ Fintype.card (ArithmeticCarrier_3 κ φ s) ≤ traceEqMul k ∧ Fintype.card φ ≤ traceEqMul k ∧ n ≤ traceEqMul k ∧ s ≤ traceEqMul k ∧
    k < traceEqMul k ∧ 1 ≤ k

def CardMvPolynomialCondition_3 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (AevalIdentitySubmoduleSystem : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), 0 < J → ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ → M ≠ 0 → intLogHeight M ≤ k * J →
  (∀ l, 0 ≤ inlSubgroup (s := s) n k τ u l ∧ inlSubgroup (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, (∀ f, g j f ≤ traceEqMul k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      intLogHeight (eval z (u j f)) ≤ (mvPolynomialSupport_2 k * J) / 4) ∧
    Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ inrAevalIff_2 k γ j ∧
    inrAevalIff_2 k γ j + 1 / (traceEqMul k : ℝ) ≤ ∑ f, g j f * (intLogHeight (eval z (u j f)) / (mvPolynomialSupport_2 k * J))) ∧
  M' s z u M ≠ 0 ∧ intLogHeight (M' s z u M) ≤ (traceEqMul k : ℝ) * (mvPolynomialSupport_2 k * J)

def CardMvPolynomialCondition_17 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (AevalIdentitySubmoduleSystem Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ AevalIdentitySubmoduleSystem →
    ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (mvPolynomialSupport_2 k * J) ^ 10 →
  ∀ l : ArithmeticCarrier ι φ s, e' n k q J τ z u l * Real.log q ≤ inlSubgroup n k τ u l * (mvPolynomialSupport_2 k * J) ∧
    Q' * (intLogHeight (y' n k q J z u l) - e' n k q J τ z u l * Real.log q) ≤ mvPolynomialSupport_2 k * J

def CardMvPolynomialCondition_16 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (AevalIdentitySubmoduleSystem Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ AevalIdentitySubmoduleSystem →
    ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (mvPolynomialSupport_2 k * J) ^ 10 →
  (∀ i : ArithmeticCarrier_3 κ φ s, CharZeroCondition (traceEqMul k) Q' (mvPolynomialSupport_2 k * J) (mvPolynomialInProof_53 n k τ ρ u i) ∧
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (mvPolynomialInProof_53 n k τ ρ u i) = 0) ∧
  ∀ j < s, ∀ f, y' n k q J z u (inrAevalIff s j f) = eval z (u j f)

def CardMvPolynomialCondition_4 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (AevalIdentitySubmoduleSystem : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), 0 < J → ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ →
    ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
    (∀ z', ZMODCondition q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
      ConstantTuple.NullSubfieldCondition n s (traceEqMul k) p z' (mvPolynomialInProof_53 n k τ ρ u) (fun j f => X (inrAevalIff s j f)) g (inlSubgroup n k τ u) (inrAevalIff_2 k γ)) →
    ConstantTuple.NullSubfieldCondition n s k p z ρ u g τ γ

end Arithmetic.E.ConstantHAbcStatementCondition
