module
public import P.EffectiveVojtaInequality.SizeArithmetic.Germ

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst CharZeroMvPolynomialCondition_8)
open Fintype (card)

def existsLogCard (a A L : ℕ) : ℕ → ℕ
  | 0 => L
  | i + 1 => A * (existsLogCard a A L i + dimInProof a 1) + 2

def sizeDim_4 (a A L m n : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | k + 1 => 2 * (sizeDim_4 a A L m n k + 2) ^ size (A * (existsLogCard a A L (n - k) + dimInProof a 1))

def matrixIdentity_3 (a A L m n i : ℕ) : ℕ := sizeDim_4 a A L m n (n - i)

def MvPolynomialArithmeticCondition_2 (N m : ℕ) (J : ℝ) {ι : Type} (y : ι → ℚ) : Prop :=
  ∀ H : MvPolynomial ι ℤ, H ≠ 0 → Arithmetic.CharZeroCondition N m J H → aeval y H ≠ 0

def System (X L : ℕ) {σ τ : Type} [Fintype τ] (p : σ → ℚ) (ω : τ → ℚ) (U : Finset τ) : Prop :=
  ∃ ρ : τ → MvPolynomial (σ ⊕ τ) ℤ, (∀ i, MatrixDerivationCondition X (size L) (ρ i)) ∧ AevalPderivCondition U (fun i => subst p (ρ i)) ω

def MvPolynomialTotalDegreeCondition_39 : Prop := ∀ (σ υ : Type) (p : σ → ℚ) (H : MvPolynomial (σ ⊕ υ) ℤ), H ≠ 0 → subst p H = 0 →
  ∃ H' : MvPolynomial σ ℤ, H' ≠ 0 ∧ H'.totalDegree ≤ H.totalDegree ∧ (∀ b, ∃ e, H'.coeff b = H.coeff e) ∧
    aeval p H' = 0

def MvPolynomialAevalCondition_45 : Prop := ∀ (σ τ : Type) [Fintype τ] [DecidableEq τ] (p : σ → ℚ) (U : Finset τ)
  (ρ : τ → MvPolynomial (σ ⊕ τ) ℤ) (ω : τ → ℚ) (H : MvPolynomial (σ ⊕ U) ℤ),
  AevalPderivCondition U (fun i => subst p (ρ i)) ω → subst p H ≠ 0 → aeval (Sum.elim p (ω ∘ Subtype.val)) H = 0 →
    ∃ j ∈ U, ∃ H' : MvPolynomial (σ ⊕ τ) ℤ, H'.totalDegree ≤ H.totalDegree ∧
      supportCoeff H' ≤ H.totalDegree ^ H.totalDegree * supportCoeff H ∧
      AevalPderivCondition (U.erase j) (fun i => subst p (Function.update ρ j H' i)) ω

def MvPolynomialCardCondition_40 : Prop := ∀ (ι : Type) [Fintype ι] (a ℓ m X : ℕ) (J : ℝ) (H : MvPolynomial ι ℤ), card ι ≤ a → a ≤ ℓ →
  0 < m → 2 ≤ X → Arithmetic.CharZeroCondition (size ℓ) m J H →
    size ℓ ^ size ℓ * supportCoeff H ≤ max X ⌈Real.exp (J / m)⌉₊ ^ size (ℓ + 2)

def MatrixTranslateIsSymmPhaseCases : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L ℓ m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ) (U : Finset τ), s + card τ ≤ a → a ≤ ℓ → L ≤ ℓ + 2 → 0 < m → 2 ≤ X → System X L p ω U →
  ¬ MvPolynomialArithmeticCondition_2 (size ℓ) m J (Sum.elim p (ω ∘ Subtype.val : U → ℚ)) →
    ¬ MvPolynomialArithmeticCondition_2 (size ℓ) m J p ∨ ∃ j ∈ U, System (max X ⌈Real.exp (J / m)⌉₊) (ℓ + 2) p ω (U.erase j)

def DimCondition_4 : Prop := ∀ a A L i : ℕ, dimInProof a 3 ≤ A → 0 < L →
  L ≤ existsLogCard a A L i ∧ existsLogCard a A L i ≤ existsLogCard a A L (i + 1) ∧ existsLogCard a A L i + dimInProof a 1 ≤ A ^ (2 * i + 1) * L

def DimCondition_7 : Prop := ∀ a A L n : ℕ, dimInProof a 3 ≤ A → 0 < L → n ≤ a →
  A * (existsLogCard a A L n + dimInProof a 1) + n + 1 ≤ A ^ (2 * n + 2) * L

def DimSizeCondition : Prop := ∀ (a A L m n X : ℕ) (J : ℝ), dimInProof a 3 ≤ A → 0 < L → 2 ≤ X → n ≤ a →
  ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X ≤ J → ∀ i ≤ n,
    0 < matrixIdentity_3 a A L m n i ∧ m ≤ matrixIdentity_3 a A L m n i ∧
    4 * ((matrixIdentity_3 a A L m n i + 2) ^ size (A * (existsLogCard a A L i + dimInProof a 1)) : ℕ) * Real.log X ≤ J ∧
    (i < n → matrixIdentity_3 a A L m n i = 2 * (matrixIdentity_3 a A L m n (i + 1) + 2) ^ size (A * (existsLogCard a A L (i + 1) + dimInProof a 1)))

def SubmoduleGenCondition : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L A m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ), s + card τ ≤ a → dimInProof a 3 ≤ A → a ≤ L → 0 < L → 2 ≤ X →
  ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J →
  MvPolynomialArithmeticCondition_2 (size (A ^ (2 * card τ + 2) * L)) m J p →
    ∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + dimInProof a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      System X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + dimInProof a 1)) : ℕ) * Real.log X' ≤ J ∧
      MvPolynomialArithmeticCondition_2 (size (A * (L' + dimInProof a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))

def ArithmeticCondition_6 : Prop := CharZeroGermCondition → CharZeroGermCondition_4 → SubmoduleGenCondition → EtaleCoordinatesCardCondition

def LiftConditionDimConditionCondition : Prop := CharZeroMvPolynomialCondition_8 → MvPolynomialAevalCondition_45
def LiftCondition : Prop := MvPolynomialTotalDegreeCondition_39 → MvPolynomialAevalCondition_45 → MvPolynomialCardCondition_40 → MatrixTranslateIsSymmPhaseCases
def DimConditionCondition_3 : Prop := DimCondition_4 → DimCondition_7 → DimSizeCondition
def DimConditionCondition_4 : Prop := MatrixTranslateIsSymmPhaseCases → DimCondition_4 → DimSizeCondition → SubmoduleGenCondition

end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCondition
