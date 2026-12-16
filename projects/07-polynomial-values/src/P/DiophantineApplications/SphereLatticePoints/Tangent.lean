module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.CountingFieldsCondition2
public import P.EffectiveVojtaInequality.IteratedDerivatives.ArithmeticCondition
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.SequenceDividesTheory
open Filter MvPolynomial Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix

variable {n R : ℕ}

def TangentImpl (F : Fin R → MvPolynomial (Fin n) ℤ) (x : Fin n → ℤ) (V : Fin n → ℚ) : Prop :=
  ∀ k, ∑ j, (eval x (pderiv j (F k)) : ℚ) * V j = 0

structure MvPolynomialParParamParData (F : Fin R → MvPolynomial (Fin n) ℤ) (par : Finset (Fin n)) (c : ℤ) (x V : Fin n → ℤ) :
    Prop where
  param : ∀ j ∈ par, V j = 0
  zero : ∀ j, x j = 0 → V j = 0
  tangent : TangentImpl F x fun j => (V j : ℚ)
  divides : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → ∀ j, V j = 0 ∨ padicValInt q (x j) ≤ padicValInt q (V j)

structure UnivFilterCondition (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n) (C J : ℝ)
    (r : Fin n → ℝ) (T : Set (Fin n → ℤ)) : Prop where
  zeros : ∀ x ∈ T, ∀ k, eval x (F k) = 0
  size : ∀ x ∈ T, ∀ j, |(x j : ℝ)| ≤ Real.exp (C * J)
  param : ∀ x ∈ T, ∀ y ∈ T, ∀ j ∈ par, x j = y j
  close : ∀ x ∈ T, ∀ y ∈ T, ∀ j ∈ zc, |((x j - y j : ℤ) : ℝ)| ≤ r j
  modulus : ∀ x ∈ T, x i₀ ≠ 0

def ParLinearIndependentCondition (d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (b : Fin n → ℝ) (x : Fin n → ℤ) : Prop :=
  ∃ V : Fin d → Fin n → ℤ, (∀ a, MvPolynomialParParamParData F par (x i₀) x (V a)) ∧ (∀ a, ∀ j ∈ zc, |(V a j : ℝ)| ≤ b j) ∧
    LinearIndependent ℚ fun a (j : zc) => (V a j : ℚ)

def MvPolynomialTotalDegreeCondition_56 {d : ℕ} (evalInProof : Fin d → Fin n) (D : ℕ) (δ J : ℝ) (T : Finset (Fin n → ℤ)) : Prop :=
  ∀ G : MvPolynomial (Fin d) ℚ, G ≠ 0 → G.totalDegree ≤ D →
    ((T.filter fun x => eval (fun a => (x (evalInProof a) : ℚ)) G = 0).card : ℝ) ≤ Real.exp (δ * J / 3)

def MvPolynomialParCondition_3 : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (evalInProof : Fin d → Fin n) (C δ γ : ℝ), 0 < δ → 0 < γ → i₀ ∈ par → (∀ a, evalInProof a ∈ zc) →
    ∃ D : ℕ, ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ (r : Fin n → ℝ) (T : Finset (Fin n → ℤ)), UnivFilterCondition F par zc i₀ C J r T →
      Real.exp (δ * J) ≤ T.card → MvPolynomialTotalDegreeCondition_56 evalInProof D δ J T →
        ∃ x ∈ T, ParLinearIndependentCondition d F par zc i₀ (fun j => Real.exp (γ * J) * r j) x

def MvPolynomialTotalDegreeCondition_49 {σ : Type} (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (t : σ → ℚ) : Prop := ∀ P : MvPolynomial σ ℤ, P.totalDegree ≤ e →
  (∀ a, |(P.coeff a : ℝ)| ≤ Real.exp (ρ P.totalDegree * J)) → aeval t P = 0 → P = 0

def Choice : Prop := ∀ (n d k : ℕ) (evalInProof : Fin d → Fin n), ∀ δ > (0 : ℝ), ∃ ρ : ℕ → ℝ, (∀ e, 0 < ρ e) ∧ ∀ e : ℕ,
  ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ T : Finset (Fin n → ℤ), Real.exp (δ * J) ≤ T.card → MvPolynomialTotalDegreeCondition_56 evalInProof e δ J T →
    ∃ x : Fin k → Fin n → ℤ, (∀ l, x l ∈ T) ∧ MvPolynomialTotalDegreeCondition_49 ρ e J fun p : Fin k × Fin d => (x p.1 (evalInProof p.2) : ℚ)

def ParRangeCondition {d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (evalInProof : Fin d → Fin n) (C γ : ℝ) (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (r : Fin n → ℝ) {k : ℕ}
    (y : Fin (k + 1) → Fin n → ℤ) : Prop :=
  UnivFilterCondition F par zc i₀ C J r (Set.range y) ∧
    (∀ l : Fin k, ¬ ParLinearIndependentCondition d F par zc i₀ (fun j => Real.exp (γ * J) * r j) (y l.succ)) ∧
    MvPolynomialTotalDegreeCondition_49 ρ e J fun p : Fin k × Fin d => (y p.1.succ (evalInProof p.2) : ℚ)

def CoprimeCoeffConditionCondition : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (evalInProof : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, evalInProof a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ρ : ℕ → ℝ,
    (∀ e, 0 < ρ e) → ∃ e : ℕ, ∀ J ≥ (e : ℝ), ∀ (r : Fin n → ℝ) (y : Fin (k + 1) → Fin n → ℤ),
      ¬ ParRangeCondition F par zc i₀ evalInProof C γ ρ e J r y

structure MvPolynomialParEvalParData {d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
    (evalInProof : Fin d → Fin n) (C γ : ℝ) (k : ℕ) (ρ : ℕ → ℝ) : Type 1 where
  𝒮 : UltrafilterTendstoTendstoCharZero
  x : Fin (k + 1) → Fin n → 𝒮.𝔸.L
  y : ℕ → Fin (k + 1) → Fin n → ℤ
  r : ℕ → Fin n → ℝ
  val : ∀ l j, ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (x l j) = y i l j
  supportLeLog : ∀ e : ℕ, ∀ᶠ i in 𝒮.U, ParRangeCondition F par zc i₀ evalInProof C γ ρ e (𝒮.J i) (r i) (y i)

def MvPolynomialParCondition : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (evalInProof : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, evalInProof a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ρ : ℕ → ℝ,
    (∀ e, 0 < ρ e) → IsEmpty (MvPolynomialParEvalParData F par zc i₀ evalInProof C γ k ρ)

def MvPolynomialParCondition_2 : Prop := ∀ {n R d : ℕ} (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n))
  (i₀ : Fin n) (evalInProof : Fin d → Fin n) (C γ : ℝ) (k : ℕ) (ρ : ℕ → ℝ) (Z : MvPolynomialParEvalParData F par zc i₀ evalInProof C γ k ρ),
    (∀ e, 0 < ρ e) → ∀ P : MvPolynomial (Fin k × Fin d) Z.𝒮.𝔸.L, (∀ a, Z.𝒮.𝔸.CharZeroCondition (P.coeff a)) →
      eval (fun p => Z.x p.1.succ (evalInProof p.2)) P = 0 → P = 0

def SubmoduleNumberFieldCondition_2 {k s : ℕ} (Λ : ℝ) (y : Fin (k + 1) → Fin n → ℤ) (D : Fin s → Fin (k + 1) → Fin n → ℚ) : Prop :=
  (∀ a l j, |(D a l j : ℝ)| ≤ Real.exp Λ * |(y l j : ℝ)| ∧
    |((D a l j - D a 0 j : ℚ) : ℝ)| ≤ Real.exp Λ * |((y l j - y 0 j : ℤ) : ℝ)|) ∧
  ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ, (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ a l j,
    (y l j ≠ 0 → padicNorm q (D a l j / y l j - padicValRat q (y l j) * ρ a) ≤ 1) ∧
    (y l j ≠ y 0 j → padicNorm q ((D a l j - D a 0 j) / (y l j - y 0 j : ℤ) -
      padicValRat q ((y l j - y 0 j : ℤ) : ℚ) * ρ a) ≤ 1)

def MvPolynomialCondition_7 : Prop := ∀ (n R d : ℕ) (F : Fin R → MvPolynomial (Fin n) ℤ) (par zc : Finset (Fin n)) (i₀ : Fin n)
  (evalInProof : Fin d → Fin n) (C γ : ℝ), 0 < γ → i₀ ∈ par → (∀ a, evalInProof a ∈ zc) → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ η > (0 : ℝ),
    ∃ J₀ : ℝ, ∀ J ≥ J₀, ∀ (r : Fin n → ℝ) (s : ℕ) (y : Fin (k + 1) → Fin n → ℤ)
      (D : Fin s → Fin (k + 1) → Fin n → ℚ), UnivFilterCondition F par zc i₀ C J r (Set.range y) → SubmoduleNumberFieldCondition_2 (η * J) y D →
      (∀ a l, TangentImpl F (y l) (D a l)) →
      LinearIndependent ℚ (fun (p : Fin k × Fin d) (a : Fin s) => D a p.1.succ (evalInProof p.2)) →
        ∃ l : Fin k, ParLinearIndependentCondition d F par zc i₀ (fun j => Real.exp (γ * J) * r j) (y l.succ)

def FinrankSubmoduleCondition_5 : Prop := ∀ (N H M : ℕ) (cl : (Fin N → Fin (H + 1)) → Fin M), 0 < M →
  ∃ c : Fin M, (H + 1) ^ N ≤ M * (H + 1) ^ Module.finrank ℚ (Submodule.span ℚ
    {v : Fin N → ℚ | ∃ x y, cl x = c ∧ cl y = c ∧ v = fun b => ((x b : ℕ) : ℚ) - ((y b : ℕ) : ℚ)})

def SubmoduleFinrankCondition_11 : Prop := ∀ (k d : ℕ) (W : Submodule ℚ (Fin k → Fin d → ℚ)), (d - 1) * k < Module.finrank ℚ W →
  ∃ l : Fin k, W.map (LinearMap.proj l) = ⊤

def PrimesPadicNormCondition : Prop := ∀ (f : ℤ) (v : ℚ), f ≠ 0 → (∀ q : Nat.Primes, ∃ ρ : ℚ, padicNorm q ρ ≤ (q : ℕ) ∧
  padicNorm q (v / f - padicValRat q (f : ℚ) * ρ) ≤ 1) → v.den = 1 ∧ ∀ q : Nat.Primes, ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
    padicNorm q (v / f - padicValRat q (f : ℚ) * ρ) ≤ 1 → v = 0 ∨ padicValInt q f ≤ padicValInt q v.num

def TorsionChoiceCondition : Prop := FinrankSubmoduleCondition_5 → SubmoduleFinrankCondition_11 → PrimesPadicNormCondition → MvPolynomialCondition_7
def TorsionChoiceCondition_3 : Prop := ContinuousDifferentiableAtCondition.DerivationValuationCondition → MvPolynomialParCondition_2
def TorsionChoiceCondition_2 : Prop := ContinuousDifferentiableAtCondition.DerivationValuationCondition → FieldRangeSubfieldCondition → EtaleCoordinatesPrimesCondition → V.TorsionImpl.CharZeroTowerConstantsCondition_2 → MvPolynomialParCondition_2 →
  MvPolynomialCondition_7 → MvPolynomialParCondition
def AvoidsCentersCondition_2 : Prop := UltrafilterNumberFieldCondition → MvPolynomialParCondition → CoprimeCoeffConditionCondition
def ChoiceCondition_3 : Prop := Choice → CoprimeCoeffConditionCondition → MvPolynomialParCondition_3

theorem framesRelation (values : ContinuousDifferentiableAtCondition.DerivationValuationCondition) (ambientImpl : UltrafilterNumberFieldCondition) (fderivIdentity_2 : FieldRangeSubfieldCondition)
    (pole : EtaleCoordinatesPrimesCondition) (rank : V.TorsionImpl.CharZeroTowerConstantsCondition_2) (choice : Choice) (box : FinrankSubmoduleCondition_5)
    (component : SubmoduleFinrankCondition_11) (integral : PrimesPadicNormCondition) (parInProof_22 : TorsionChoiceCondition) (castNonnegDivNonneg : TorsionChoiceCondition_3)
    (sequence : TorsionChoiceCondition_2) (relation : AvoidsCentersCondition_2) (frames : ChoiceCondition_3) : MvPolynomialParCondition_3 :=
  frames choice (relation ambientImpl (sequence values fderivIdentity_2 pole rank (castNonnegDivNonneg values) (parInProof_22 box component integral)))

end Arithmetic.IntegerPointCounting.SequenceDividesTheory
