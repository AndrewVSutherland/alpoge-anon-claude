module
public import P.EffectiveVojtaInequality.IteratedDerivatives.ArithmeticCondition
public import P.EffectiveFunctionFields.PlaceDeterminants.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
open Module AbcStatement Filter Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition

def mvPolynomialIffEval {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.CharZeroCondition_4 i w f then 𝒮.𝔸.val i (m f a) else 0

def surjectiveIffValuation (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime := ⟨q.2⟩; Rat.AbsoluteValue.padic q

def arithmeticInProof_54 {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → 𝒮.𝔸.L :=
  fun a => X.ι (v a f / f)

def LeadInlCarrier {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def eNNReal_2 {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (v : κ → Derivation ℚ X.K X.K) (i : ℕ) : ℝ := ∑ᶠ w, Real.log (addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w))

def bound (𝒮 : UltrafilterTendstoTendstoCharZero) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp (-μ * 𝒮.J i)) fun _ => 1

def BoundMatrixDetCondition {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) :
    Prop := ∃ θ : Fin r → 𝒮.𝔸.L, θ ≠ 0 ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
  (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 i w (f k) ∧ elimPadicNorm w (c k) ≤ bound 𝒮 μ i w) ∧ matrixDet_2 v f ≠ 0 ∧
    ∀ a, 𝒮.𝔸.val i (θ a) = ∑ k, c k * 𝒮.𝔸.val i (X.coeffIdentity_2 v (f k) a)

def SubmoduleCondition_12 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.CharZeroCondition_2 Φ → X.LinearIndependentCondition v → ∀ ε > (0 : ℝ), BoundMatrixDetCondition X Φ v μ ∨ X.MatrixDetCondition_6 Φ v (μ + ε)

def EtaleCoordinatesPrimesCondition_3 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.CharZeroCondition_2 Φ → X.SubmoduleSpanCondition_7 v → BoundMatrixDetCondition X Φ v μ →
    ∃ (X' : FieldCharZeroCharZeroData 𝒮) (Φ' : Finset X'.K) (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K),
      r' < r ∧ X'.CharZeroCondition_2 Φ' ∧ X'.SubmoduleSpanCondition_7 v' ∧ X.integralIdentityCoeffIdentity Φ v + min μ (r * μ) ≤ X'.integralIdentityCoeffIdentity Φ' v'

def NumberFieldPlaceCondition : Prop := (∀ w x, surjectiveIffValuation w x = elimPadicNorm w x) ∧ (∀ q, IsNonarchimedean (surjectiveIffValuation (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (elimPadicNorm w x)).Finite ∧ ∑ᶠ w, Real.log (elimPadicNorm w x) = 0 ∧
    ∑ᶠ w, |Real.log (elimPadicNorm w x)| ≤ 2 * ht x

def DerivationSubmoduleCondition : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K) (κ : Type) [Fintype κ] [DecidableEq κ]
  (u : κ → Derivation ℚ X.K X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.CharZeroCondition_2 Φ → LeadInlCarrier X u → X.LinearIndependentCondition v →
  Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v) →
    (∀ᶠ i in 𝒮.U, (∀ w, 0 < addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X u) i w)) ∧
      (Function.support fun w => Real.log (addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X u) i w))).Finite) ∧
    Tendsto (fun i => eNNReal_2 X Φ u i / 𝒮.J i) 𝒮.U (nhds (X.integralIdentity Φ (X.coeffIdentity_2 v)))

def PrimesSupportCondition : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (a a' : ℕ → Option Nat.Primes → ℝ) (x x' μ N : ℝ) (n : ℕ) (y : 𝒮.𝔸.L), y ≠ 0 →
  (∀ᶠ i in 𝒮.U, (Function.support fun w => Real.log (a i w)).Finite ∧
    (Function.support fun w => Real.log (a' i w)).Finite ∧ ∀ w, 0 < a i w ∧ 0 < a' i w ∧
      elimPadicNorm w (𝒮.𝔸.val i y) * a i w ≤ evalNeTop (surjectiveIffValuation w) N * bound 𝒮 μ i w ^ n * a' i w) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a i w)) / 𝒮.J i) 𝒮.U (nhds x) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i) 𝒮.U (nhds x') → x + n * μ ≤ x'

structure SubmoduleSpanCondition_24 {𝒮 : UltrafilterTendstoTendstoCharZero} (X X' : FieldCharZeroCharZeroData 𝒮) (j : X.K →+* X'.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (W : Submodule X'.K (Derivation ℚ X'.K X'.K)) : Prop where
  comp : ∀ x, X'.ι (j x) = X.ι x
  mem_iff : ∀ u, u ∈ W ↔ (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (j x) = ∑ a, c a * j (v a x)

def EtaleCoordinatesCardCondition : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (τ : Type) [Fintype τ] (y : τ → 𝒮.𝔸.L),
  ∃ (X' : FieldCharZeroCharZeroData 𝒮) (j : X.K →+* X'.K) (g : τ → X'.K), (∀ x, X'.ι (j x) = X.ι x) ∧ (∀ t, X'.ι (g t) = y t) ∧
    ∀ u : Derivation ℚ X'.K X'.K, (∀ x, u (j x) = 0) → (∀ t, u (g t) = 0) → u = 0

def EtaleCoordinatesDerivationCondition_4 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X X' : FieldCharZeroCharZeroData 𝒮) (j : X.K →+* X'.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K), (∀ x, X'.ι (j x) = X.ι x) → X.LinearIndependentCondition v → ∃ W, SubmoduleSpanCondition_24 X X' j v W ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ W, ∀ x, u (j x) = ∑ a, c a * j (v a x)) ∧ (X.SubmoduleSpanCondition_7 v → ArithmeticCondition_18 W)

def EtaleCoordinatesPrimesCondition_8 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X X' : FieldCharZeroCharZeroData 𝒮) (j : X.K →+* X'.K) (Φ : Finset X.K) (Φ' : Finset X'.K)
  (r r' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K), X.CharZeroCondition_2 Φ → X'.CharZeroCondition_2 Φ' →
  (∀ f ∈ Φ, j f ∈ Φ') → X.LinearIndependentCondition v → X'.LinearIndependentCondition v' → SubmoduleSpanCondition_24 X X' j v (Submodule.span X'.K (Set.range v')) →
    X.integralIdentityCoeffIdentity Φ v ≤ X'.integralIdentityCoeffIdentity Φ' v'

def EtaleCoordinatesPrimesCondition_5 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K) (n r c r' : ℕ) (f₀ g₀ : Fin n → X.K)
  (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (v : Fin r' → Derivation ℚ X.K X.K) (t : 𝒮.𝔸.L) (μ : ℝ)
  (𝒯 : Finset ((Fin n → X.K) × (Fin n → X.K))), X.CharZeroCondition_2 Φ → LeadInlCarrier X b → X.LinearIndependentCondition v → t ≠ 0 →
  Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) → ArithmeticCondition_18 (Submodule.span X.K (Set.range b)) →
  (∀ x, aevalInProof_2 f₀ g₀ (b (.inl x)) = 0) → aevalInProof_2 f₀ g₀ (b (.inr ())) ≠ 0 →
  (∀ a x, aevalInProof_2 f₀ g₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => aevalInProof_2 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ p ∈ 𝒯, (∀ x, aevalInProof_2 p.1 p.2 (b x) = aevalInProof_2 f₀ g₀ (b x)) ∧ ∀ k l,
    (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ) ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ)) →
  (∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ ∧ X.CharZeroCondition_4 i w (p.1 k) ∧
    elimPadicNorm w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ bound 𝒮 μ i w) →
  2 * X.integralIdentity Φ (X.coeffIdentity_2 fun a => b (.inl (.inl a))) + (c + 2) * μ ≤ 2 * X.integralIdentity Φ (X.coeffIdentity_2 v)

def LiftConditionDualConditionCondition : Prop := DerivationValuationCondition → NumberFieldPlaceCondition → CharZeroIntermediateFieldCondition_6 → DerivationSubmoduleCondition
def LiftCondition_53 : Prop := DerivationValuationCondition → NumberFieldPlaceCondition → PrimesSupportCondition
def LiftCondition_9 : Prop := FieldRangeSubfieldCondition → EtaleCoordinatesCardCondition
def LiftCondition_16 : Prop := DualCondition_2 → CharZeroIntermediateFieldCondition_6 → EtaleCoordinatesDerivationCondition_4
def LiftCondition_54 : Prop := DerivationValuationCondition → FieldRangeSubfieldCondition → CharZeroIntermediateFieldCondition_6 → EtaleCoordinatesDerivationCondition_4 → DerivationSubmoduleCondition → PrimesSupportCondition →
  AbsoluteValueCondition_2 → EtaleCoordinatesPrimesCondition_8
def LiftBoundConditionCondition_2 : Prop := DerivationValuationCondition → NumberFieldPlaceCondition → DerivationSubmoduleCondition → PrimesSupportCondition → AbsoluteValueInlCondition → AbsoluteValueInlCondition_2 →
  CharZeroDerivationCondition_3 → EtaleCoordinatesPrimesCondition_5
def DerivationConditionLiftCondition : Prop := EtaleCoordinatesPrimesCondition_8 → DerivationCondition_6
def LiftBoundConditionCondition : Prop := DerivationValuationCondition → NumberFieldAlgebraMapCondition → NumberFieldPlaceCondition → DerivationSubmoduleCondition → PrimesMatrixCondition_4 → SubmoduleCondition_12
def BoundConditionCondition : Prop := DerivationValuationCondition → EtaleCoordinatesCardCondition → EtaleCoordinatesDerivationCondition_4 → CharZeroSubmoduleCondition_3 → EtaleCoordinatesPrimesCondition_8 →
  EtaleCoordinatesPrimesCondition_5 → EtaleCoordinatesPrimesCondition_3
def SubmoduleConditionDerivation : Prop :=
  FieldRangeSubfieldCondition → SubmoduleCondition_12 → DerivationCondition_6 → EtaleCoordinatesPrimesCondition_3 → DerivationLamCondition → DerivationCondition_2 → CharZeroCondition_6

theorem stepValuationConditionGt (values : DerivationValuationCondition) (rootInProof : NumberFieldAlgebraMapCondition) (expansion : CharZeroIntermediateFieldCondition_6) (dual : DualCondition_2)
    (fderivIdentity_2 : FieldRangeSubfieldCondition) (cardMembership : DerivationLamCondition) (space : DerivationCondition_2) (maximalIdealEqLog : NumberFieldPlaceCondition) (pivot : AbsoluteValueMatrixCondition_6)
    (normLeEval : ValuationIdentityLiftCondition) (transfer : SeminormMatrixCondition) (lattice : PrimesMatrixCondition_10) (short : ArithmeticCondition_171)
    (bracket : CharZeroDerivationCondition_3) (matrixCard : ArithmeticCondition_165) (limit : LiftConditionDualConditionCondition) (sum : LiftCondition_53)
    (adjoin : LiftCondition_9) (schemeInProof_4 : LiftCondition_16) (integralIdentityCoeffIdentity : LiftCondition_54) (mvPolynomialInProof_4 : LiftBoundConditionCondition_2)
    (mono : DerivationConditionLiftCondition) (dichotomy : LiftBoundConditionCondition) (step : BoundConditionCondition) (free : SubmoduleConditionDerivation) : CharZeroCondition_6 :=
  let liftCondition_4 := limit values maximalIdealEqLog expansion
  let matrixEqFinitePlace := integralIdentityCoeffIdentity values fderivIdentity_2 expansion (schemeInProof_4 dual expansion) liftCondition_4 (sum values maximalIdealEqLog) (normLeEval pivot).2.2
  free fderivIdentity_2 (dichotomy values rootInProof maximalIdealEqLog liftCondition_4 (short transfer lattice)) (mono matrixEqFinitePlace)
    (step values (adjoin fderivIdentity_2) (schemeInProof_4 dual expansion) (matrixCard bracket) matrixEqFinitePlace
      (mvPolynomialInProof_4 values maximalIdealEqLog liftCondition_4 (sum values maximalIdealEqLog) (normLeEval pivot).1 (normLeEval pivot).2.1 bracket)) cardMembership space

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
