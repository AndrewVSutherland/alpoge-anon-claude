import P.TranscendenceValuations.ValuationLemmas.BallIsPreconnected
import P.TranscendenceValuations.ValuationLemmas.RangeAlgebraMapCondition

set_option autoImplicit false
noncomputable section
namespace MapsToBijectiveTheory.Bd
open Filter Topology Metric MvPolynomial ValuationHeightToolkit
open Function (Injective Surjective Bijective)
open VectorFieldLieBracketTheory.submoduleResidueField (E SubmoduleFinrankCondition_4 AnalyticOnNhdMetricCondition)

def idealMvPolynomial_9 {ι : Type} (I : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) := {x | I ≤ colLeSpan ℂ x}
structure repEqZero {ι κ : Type} [Fintype ι] [Fintype κ] (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ)) (f : (ι → ℂ) → κ → ℂ)
    (N : ℕ) (w : MvPolynomial κ ℂ) : Prop where
  ne : w ∉ J
  maps : Continuous f ∧ Set.MapsTo f (idealMvPolynomial_9 I) (idealMvPolynomial_9 J)
  card : ∀ x ∈ idealMvPolynomial_9 J, eval x w ≠ 0 → {y ∈ idealMvPolynomial_9 I | f y = x}.Finite ∧ {y ∈ idealMvPolynomial_9 I | f y = x}.ncard = N
  lift : ∀ n a r (s : E n → κ → ℂ), subringInProof_2 s a r → (∀ z ∈ ball a r, s z ∈ idealMvPolynomial_9 J ∧ eval (s z) w ≠ 0) → ∃ σ : Fin N → E n → ι → ℂ,
    (∀ j, subringInProof_2 (σ j) a r) ∧ ∀ z ∈ ball a r, Injective (σ · z) ∧ Set.range (σ · z) = {y ∈ idealMvPolynomial_9 I | f y = s z}
  idealEqLog : ∀ P, ∃ Q, (P ∉ I → Q ∉ J) ∧ (∀ y ∈ idealMvPolynomial_9 I, eval y P = 0 → eval (f y) Q = 0) ∧
    ∀ x ∈ idealMvPolynomial_9 J, eval x w ≠ 0 → eval x Q = ∏ᶠ y ∈ {y ∈ idealMvPolynomial_9 I | f y = x}, eval y P
def IdealMvPolynomialCondition_3 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ))
  (f : κ → MvPolynomial ι ℂ), I.IsPrime → IsIntegrallyClosed (MvPolynomial κ ℂ ⧸ J) → (∀ P, P ∈ J ↔ bind₁ f P ∈ I) →
  (∀ i, ∃ χ : Polynomial (MvPolynomial κ ℂ), χ.Monic ∧ χ.eval₂ (bind₁ f).toRingHom (X i) ∈ I) →
    ∃ N w, 0 < N ∧ repEqZero I J (fun y k => eval y (f k)) N w
def IntermediateFieldGeneralType : Prop := (∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] I J (K : Ideal (MvPolynomial μ ℂ)) (f : (ι → ℂ) → κ → ℂ) g N N' w w',
    K.IsPrime → repEqZero I J f N w → repEqZero J K g N' w' → ∃ w'', repEqZero I K (g ∘ f) (N' * N) w'') ∧
  ∀ (ι : Type) [Fintype ι] n I (f : (ι → ℂ) → E n) N w (s : E n → ι → ℂ) z, repEqZero I ⊥ f N w → eval z w ≠ 0 → ContinuousAt s z →
    (∀ᶠ u in 𝓝 z, s u ∈ idealMvPolynomial_9 I ∧ f (s u) = u) → map s (𝓝 z) = 𝓝[idealMvPolynomial_9 I] s z
variable (S : EvenAevalIdentityValuationData ℂ)
abbrev t (x : S.ι → ℂ) : E S.n := x ∘ Sum.inl
structure submonoidEnd_2 (N e : ℕ) : Prop where
  le : S.d ≤ N ∧ 0 < e
  F : ∀ i, ∃ w, repEqZero S.I S.I S.eNNRealIdentity^[i] (N ^ i) w
  T : ∀ i, ∃ w, repEqZero S.I ⊥ (t S ∘ S.eNNRealIdentity^[i]) (e * N ^ i) w
  ptsLeDetIdentity : ∃ C ≥ (1 : ℝ), ∀ i, ∀ y ∈ idealMvPolynomial_9 S.I, ‖y‖ ^ S.d ^ i ≤ C ^ S.d ^ i * ‖t S (S.eNNRealIdentity^[i] y)‖
def SubringCharZeroCondition : Prop := ∀ S : EvenAevalIdentityValuationData ℂ, ∃ N e, submonoidEnd_2 S N e
def FinrankConditionDimCondition (P : EvenAevalIdentityValuationData ℂ → ℕ → Prop) : Prop := ∀ S N e, submonoidEnd_2 S N e → P S N
def endInProof (i : ℕ) (a : E S.n) (r : ℝ) {J : Type} (σ : J → E S.n → S.ι → ℂ) : Prop := (∀ j, subringInProof_2 (σ j) a r) ∧
  ∀ z ∈ ball a r, Injective (σ · z) ∧ ∀ j, σ j z ∈ idealMvPolynomial_9 S.I ∧ t S (S.eNNRealIdentity^[i] (σ j z)) = z
def HasDerivAtCondition (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) : Prop := 0 < r ∧ subringInProof_2 s a r ∧ ∀ z ∈ ball a r, s z ∈ idealMvPolynomial_9 S.I ∧ t S (s z) = z
def BallEvalCondition_2 : Prop := FinrankConditionDimCondition fun S N => ∀ P ∉ S.I, ∃ C : ℝ, ∀ i a (r δ : ℝ) (J : Type) [Fintype J] σ, 0 < δ → δ ≤ r → endInProof S i a r σ →
  (∀ j : J, ∃ z ∈ ball a (r - δ), eval (σ j z) P = 0) → (Fintype.card J : ℝ) ≤ C * (N / S.d) ^ i * (r / δ) ^ (2 * S.n)
def submoduleInProof_70 : Prop := FinrankConditionDimCondition fun S N => ∀ P ∉ S.I, ∃ W ∉ S.I, ∀ a r s, HasDerivAtCondition S a r s → (∀ z ∈ ball a r, eval (s z) W ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
  ∃ (m : ℕ) (σ : Fin m → E S.n → S.ι → ℂ), 3 * N ^ i ≤ 4 * m ∧ endInProof S i a (r / 32) σ ∧ ∀ j, ∀ z ∈ ball a (r / 32),
    S.eNNRealIdentity^[i] (σ j z) = s z ∧ ‖σ j z - σ j a‖ ≤ ε ∧ ∀ k ≤ i, eval (S.eNNRealIdentity^[k] (σ j z)) P ≠ 0
def EvalBallCondition (Q : S.R) (D : ℝ) : Prop := 1 ≤ D ∧ ∃ K : ℝ, ∃ w ∉ S.I, ∀ x ∈ idealMvPolynomial_9 S.I, eval x w ≠ 0 → ‖eval x Q‖ ≤ K * (1 + ‖x‖) ^ D
def BallEvalCondition : Prop := FinrankConditionDimCondition fun S _ => ∀ (a : E S.n) (ρ R : ℝ), 0 < ρ → ∃ C > (0 : ℝ), ∀ Q D (M : ℝ), EvalBallCondition S Q D →
  (∀ y ∈ idealMvPolynomial_9 S.I, t S y ∈ ball a ρ → ‖eval y Q‖ ≤ M) → ∀ y₀ ∈ idealMvPolynomial_9 S.I, ‖y₀‖ ≤ R → ‖eval y₀ Q‖ ≤ M * Real.exp (C * D)
def EvalExpCondition : Prop := FinrankConditionDimCondition fun S _ => ∃ Δ ∉ S.I, ∀ x ∈ idealMvPolynomial_9 S.I, eval x Δ ≠ 0 → ∀ V ∈ 𝓝[idealMvPolynomial_9 S.I] x, ∀ R : ℝ, ∃ C > (0 : ℝ), ∀ Q D, EvalBallCondition S Q D →
  ∀ y₀ ∈ idealMvPolynomial_9 S.I, ‖y₀‖ ≤ R → ∃ y ∈ V, y ∈ idealMvPolynomial_9 S.I ∧ ‖eval y₀ Q‖ ≤ ‖eval y Q‖ * Real.exp (C * D)
def SubmoduleIsSaturatedCondition : Prop := FinrankConditionDimCondition fun S N => ∀ w, repEqZero S.I S.I S.eNNRealIdentity N w → ∀ᶠ R : ℝ in atTop, ∃ C > (0 : ℝ), ∀ Q Q' D, EvalBallCondition S Q D →
  (∀ x ∈ idealMvPolynomial_9 S.I, eval x w ≠ 0 → eval x Q' = ∏ᶠ y ∈ {y ∈ idealMvPolynomial_9 S.I | S.eNNRealIdentity y = x}, eval y Q) → EvalBallCondition S Q' (D * (N / S.d)) ∧
    ∀ y₀ ∈ idealMvPolynomial_9 S.I, ‖y₀‖ ≤ R → ∃ y₁ ∈ idealMvPolynomial_9 S.I, ‖y₁‖ ≤ R ∧ (‖eval y₀ Q‖ * Real.exp (-(C * D))) ^ N ≤ ‖eval y₁ Q'‖
def AtTopBallCondition : Prop := FinrankConditionDimCondition fun S N => ∀ᶠ R : ℝ in atTop, ∃ C : ℝ, ∀ P : S.R, ∀ y₀ ∈ idealMvPolynomial_9 S.I, ‖y₀‖ ≤ R → ∀ a r s, HasDerivAtCondition S a r s → ∀ᶠ i in atTop, ∃ z ∈ ball a r,
  {y ∈ idealMvPolynomial_9 S.I | S.eNNRealIdentity^[i] y = s z}.Finite ∧ (∀ y ∈ idealMvPolynomial_9 S.I, S.eNNRealIdentity^[i] y = s z → ‖y‖ ≤ R) ∧ ∀ T > (0 : ℝ),
    ({y ∈ idealMvPolynomial_9 S.I | S.eNNRealIdentity^[i] y = s z ∧ ‖eval y P‖ < ‖eval y₀ P‖ * Real.exp (-(T * (P.totalDegree + 1)))}.ncard : ℝ) * T ≤ C * N ^ i
def BallEvalCondition_3 (h : S.R) (i : ℕ) (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) (a' : E S.n) (r' : ℝ) (s' : E S.n → S.ι → ℂ) (g : E S.n → E S.n) : Prop :=
  subringInProof_2 g a r ∧ ∀ z ∈ ball a r, g z ∈ ball a' (r' / 8) ∧ S.eNNRealIdentity^[i] (s' (g z)) = s z ∧ ∀ k ≤ i, eval (S.eNNRealIdentity^[k] (s' (g z))) h ≠ 0
def ValuationSubmonoidCondition (N : ℕ) (h : S.R) (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) (a' : E S.n) (r' : ℝ) (s' : E S.n → S.ι → ℂ) : Prop :=
  ∀ π > 0, ∃ c : ℕ, ∃ᶠ i in atTop, π ∣ i ∧ ∃ (m : ℕ) (g : Fin m → E S.n → E S.n), N ^ i ≤ c * m ∧ (∀ j, BallEvalCondition_3 S h i a r s a' r' s' (g j)) ∧
    ∀ z ∈ ball a r, Injective (g · z)
def BallMapsToCondition : Prop := FinrankConditionDimCondition fun S N => ∀ h ∉ S.I, ∃ a r s, HasDerivAtCondition S a r s ∧ (∀ z ∈ ball a r, s z ≠ 0 ∧ map s (𝓝 z) = 𝓝[idealMvPolynomial_9 S.I] s z) ∧ ValuationSubmonoidCondition S N h a r s a r s
def MapsToBallCondition : Prop := ∀ n (a : E n) (r : ℝ) (g : E n → E n), 0 < r → subringInProof_2 g a r → Set.MapsTo g (ball a r) (ball a (r / 8)) →
  (∀ z ∈ ball a (r / 4), ‖fderiv ℂ g z‖ ≤ 1 / 2 ∧ ∀ z' ∈ ball a (r / 4), ‖g z - g z'‖ ≤ ‖z - z'‖ / 2) ∧ ∃ p ∈ ball a (r / 8), g p = p
def IsAlgClosedMvPolynomialCondition_2 : Prop := FinrankConditionDimCondition fun S N => ∀ h a r s π g₀ p, HasDerivAtCondition S a r s → ValuationSubmonoidCondition S N h a r s a r s → 0 < π → BallEvalCondition_3 S h π a r s a r s g₀ → p ∈ ball a r → g₀ p = p →
  ∀ q : E S.n → ℂ, AnalyticAt ℂ q p → (∀ᶠ x in 𝓝 p, (∃ i g, BallEvalCondition_3 S h (π * i) a r s a r s g ∧ g p = x) → q x = 0) → q =ᶠ[𝓝 p] 0
def HImageDisjointAckConditionCondition : Prop := SubringCharZeroCondition → BallMapsToCondition → MapsToBallCondition → RangeAlgebraMapCondition → IsAlgClosedMvPolynomialCondition_2 → AnalyticOnNhdMetricCondition

end MapsToBijectiveTheory.Bd
