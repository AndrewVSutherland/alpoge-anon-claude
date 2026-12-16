module
public import P.EffectiveFunctionFields.PlaceDeterminants.Bound

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData
open Module AbcStatement Filter Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants

section
variable {K : Type} [Field K] [CharZero K]
def matrixNeNatAbs {m : ℕ} (u : Fin m → Derivation ℚ K K) : Module.End ℚ K := (List.ofFn fun j => (u j : K →ₗ[ℚ] K)).prod
def submoduleInProof_288 {r : ℕ} (v : Fin r → Derivation ℚ K K) (m : ℕ) : Submodule K (K →ₗ[ℚ] K) :=
  Submodule.span K {φ | ∃ j < m, ∃ a : Fin j → Fin r, φ = matrixNeNatAbs (v ∘ a)}
def existsSubalgebraAlgebraicIndependent {n k : ℕ} (t : Fin n → K) (a : Fin n → Fin k) : K := ∏ j, t j ^ (a j : ℕ)
def ArithmeticCondition_75 {r : ℕ} {τ : Type} [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K) : Prop :=
  ∀ c : τ → K, (∀ l a, v a (c l) = 0) → ∑ l, c l * x l = 0 → c = 0
end

def EtaleCoordinatesDerivationCondition_9 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.SubmoduleSpanCondition_7 v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.LinearIndependentCondition v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ ∀ a b, ⁅v' a, v' b⁆ = 0

def DerivationSubmoduleCondition_2 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v v' : Fin r → Derivation ℚ X.K X.K) (μ : ℝ), X.LinearIndependentCondition v →
  Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.MatrixDetCondition_6 Φ v μ → X.MatrixDetCondition_6 Φ v' μ

def CharZeroDerivationCondition_5 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r m : ℕ) (v : Fin r → Derivation ℚ K K)
  (c : Fin m → Fin r → K) (g : K), (matrixNeNatAbs fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g -
    g • ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (matrixNeNatAbs (v ∘ a) : K →ₗ[ℚ] K) ∈ submoduleInProof_288 v m

def CharZeroDerivationCondition_8 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), ArithmeticCondition_75 v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (Matrix.of fun b l => matrixNeNatAbs (v ∘ a b) (x l)).det ≠ 0

def DerivationCondition_15 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.LinearIndependentCondition v → ¬ X.AlgebraicIndependentCondition v →
    ∃ t : Fin (r + 1) → X.K, (∀ j, t j ≠ 0) ∧ ∀ k, ArithmeticCondition_75 v (existsSubalgebraAlgebraicIndependent (k := k) t)

def EtaleCoordinatesDerivationCondition_7 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (r n : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (t : Fin n → X.K),
  X.LinearIndependentCondition v → ∃ (N C : ℕ) (G : Fin N → X.K), ∀ (k m : ℕ) (a : Fin m → Fin r) (b : Fin n → Fin k),
    ∃ P : MvPolynomial (Fin N) X.κ, P.totalDegree ≤ C * (k + m) ∧ MvPolynomial.aeval G P = matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent t b)

def EtaleCoordinatesDerivationCondition_2 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (t : Fin (r + 1) → X.K) (A : ℕ), X.LinearIndependentCondition v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ (k : ℕ) (y : (Fin (r + 1) → Fin k) → 𝒮.𝔸.L), y ≠ 0 ∧
      (∀ᶠ i in 𝒮.U, ∀ w b, elimPadicNorm w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) ∧
      ∀ m < A * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.ι (matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent t b)) = 0

def DerivationIntegralIdentityCondition : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.CharZeroCondition_2 Φ → X.LinearIndependentCondition v → (∀ Φ', X.CharZeroCondition_2 Φ' → Φ ⊆ Φ' → X.MatrixDetCondition_6 Φ' v μ) → ∀ η > (0 : ℝ),
    ∃ Φ₁, X.CharZeroCondition_2 Φ₁ ∧ Φ ⊆ Φ₁ ∧ ∀ Φ', X.CharZeroCondition_2 Φ' → Φ₁ ⊆ Φ' → X.integralIdentity Φ' (X.coeffIdentity_2 v) ≤ X.integralIdentity Φ₁ (X.coeffIdentity_2 v) + η

def EtaleCoordinatesPrimesCondition_9 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (Φ S : Finset X.K) (r m : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CharZeroCondition_2 Φ → X.LinearIndependentCondition v → ∃ (Φ' : Finset X.K) (c : (Fin r → X.K) → Matrix (Fin r) (Fin r) X.K),
    X.CharZeroCondition_2 Φ' ∧ Φ ⊆ Φ' ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 i w (f k)) ∧
      c f * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧ ∀ x ∈ S, elimPadicNorm w (𝒮.𝔸.val i (X.ι x)) ≤ 1 →
        ∀ a : Fin m → Fin r, elimPadicNorm w (𝒮.𝔸.val i (X.ι (matrixNeNatAbs (fun j => ∑ b, c f (a j) b • v b) x))) *
          addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w) ^ 2 ^ m ≤ addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ' (arithmeticInProof_54 X v) i w) ^ 2 ^ m

def DerivationLamCondition_2 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (n : ℕ) (t : Fin n → X.K), (∀ j, t j ≠ 0) → ∃ H : ℝ,
  ∀ (Φ : Finset X.K) (r k m : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ) (y : (Fin n → Fin k) → 𝒮.𝔸.L),
    X.CharZeroCondition_2 Φ → X.LinearIndependentCondition v → (∀ Φ', X.CharZeroCondition_2 Φ' → Φ ⊆ Φ' → X.MatrixDetCondition_6 Φ' v (-lam)) →
    (∀ᶠ i in 𝒮.U, ∀ w b, elimPadicNorm w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) →
    (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.ι (matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent t b)) = 0) →
    (∃ a : Fin m → Fin r, ∑ b, y b * X.ι (matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent t b)) ≠ 0) → m * lam ≤ k * H

def LiftProCondition : Prop := CharZeroIntermediateFieldCondition_6 → EtaleCoordinatesDerivationCondition_9
def DerivationConditionLiftCondition_2 : Prop := CharZeroIntermediateFieldCondition_6 → DerivationCondition_15
def LiftCondition_19 : Prop := DerivationValuationCondition → NumberFieldAlgebraMapCondition → EtaleCoordinatesDerivationCondition_7 → EtaleCoordinatesDerivationCondition_2
def LiftConditionDerivationCondition_2 : Prop := DerivationValuationCondition → NumberFieldPlaceCondition → DerivationSubmoduleCondition → PrimesSupportCondition → DerivationIntegralIdentityCondition
def LiftCondition_49 : Prop := DerivationValuationCondition → NumberFieldPlaceCondition → DerivationSubmoduleCondition → EtaleCoordinatesPrimesCondition_9
def LiftConditionDerivationCondition : Prop := DerivationValuationCondition → NumberFieldPlaceCondition → DerivationSubmoduleCondition → PrimesSupportCondition → CharZeroDerivationCondition_5 → DerivationIntegralIdentityCondition → EtaleCoordinatesPrimesCondition_9 →
  DerivationLamCondition_2
def LiftCondition_45 : Prop := EtaleCoordinatesDerivationCondition_9 → DerivationSubmoduleCondition_2 → CharZeroDerivationCondition_8 → DerivationCondition_15 →
  EtaleCoordinatesDerivationCondition_2 → DerivationLamCondition_2 → DerivationLamCondition

theorem cardMembershipCommuting (values : DerivationValuationCondition) (rootInProof : NumberFieldAlgebraMapCondition) (expansion : CharZeroIntermediateFieldCondition_6)
    (maximalIdealEqLog : NumberFieldPlaceCondition) (liftCondition_4 : DerivationSubmoduleCondition) (sum : PrimesSupportCondition) (span : DerivationSubmoduleCondition_2) (leading : CharZeroDerivationCondition_5)
    (wronskian : CharZeroDerivationCondition_8) (degree : EtaleCoordinatesDerivationCondition_7) (commuting : LiftProCondition)
    (independent : DerivationConditionLiftCondition_2) (small : LiftCondition_19) (stationary : LiftConditionDerivationCondition_2)
    (rangeMemNonunits : LiftCondition_49) (order : LiftConditionDerivationCondition) (cardMembership : LiftCondition_45) : DerivationLamCondition :=
  cardMembership (commuting expansion) span wronskian (independent expansion) (small values rootInProof degree)
    (order values maximalIdealEqLog liftCondition_4 sum leading (stationary values maximalIdealEqLog liftCondition_4 sum) (rangeMemNonunits values maximalIdealEqLog liftCondition_4))

end Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData
