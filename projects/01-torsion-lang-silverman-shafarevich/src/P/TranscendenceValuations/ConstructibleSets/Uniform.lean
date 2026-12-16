import P.TranscendenceValuations.ConstructibleSets.BoundedDegree
import P.TranscendenceValuations.ConstructibleSets.Height
set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability
open MvPolynomial DynamicalSetting
section uniformMordellCountSharpEqRoot
variable {k : Type} [Field k] {ι : Type} {N d : ℕ}
def CardNatAbsCondition (σ : ℕ) (a : k) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0
def TotalDegreeCoeffCondition_4 (σ : ℕ) (A : MvPolynomial ι k) : Prop := A.totalDegree ≤ σ ∧ ∀ m, CardNatAbsCondition σ (A.coeff m)
def SizedImpl (σ : ℕ) (Y : Set (Fin (N + 1) → k)) : Prop := ∃ W : Set (MvPolynomial (Fin (N + 1)) k),
  (∀ A ∈ W, TotalDegreeCoeffCondition_4 σ A ∧ ∃ e, A.IsHomogeneous e) ∧ Y = {x | x ≠ 0 ∧ ∀ A ∈ W, eval x A = 0}
def QuantitativeComputableCondition (σ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic k N d) : Prop := N ≤ σ ∧ 2 ≤ d ∧ ∀ i, TotalDegreeCoeffCondition_4 σ (f.F i)
def quantitativeComputable (f : MvPolynomialIsHomogeneousAlgebraic k N d) (n : ℕ) : Set (Fin (N + 1) → k) :=
  {x | ∃ a b : ℕ, a < b ∧ b ≤ n ∧ ∃ c : k, f.eNNRealIdentity^[b] x = c • f.eNNRealIdentity^[a] x}
end uniformMordellCountSharpEqRoot
def QuantitativeImpl : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧
  ∀ (σ N d : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic AlgebraicClosureCarrier N d) (Y : Set (Fin (N + 1) → AlgebraicClosureCarrier)), QuantitativeComputableCondition σ f → SizedImpl σ Y →
    let Z := isGaloisLeFinrank (G σ) (Y ∩ quantitativeComputable f (T σ))
    SizedImpl (G σ) Z ∧ Z ⊆ Y ∧ MvPolynomialEvalCondition_8 f.cardLeFinrank Z ∧ Y ∩ f.small (1 / (G σ + 1)) ⊆ Z
def ComputableSizedCondition : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧
  ∀ (σ N d : ℕ) (f g : MvPolynomialIsHomogeneousAlgebraic AlgebraicClosureCarrier N d) (Y : Set (Fin (N + 1) → AlgebraicClosureCarrier)), QuantitativeComputableCondition σ f → QuantitativeComputableCondition σ g → SizedImpl σ Y →
    let Z := isGaloisLeFinrank (G σ) (Y ∩ quantitativeComputable f (T σ) ∩ quantitativeComputable g (T σ))
    Z ⊆ Y ∧ MvPolynomialEvalCondition_8 (f.cardLeFinrank ∩ g.cardLeFinrank) Z ∧ Y ∩ f.small (1 / (G σ + 1)) ∩ g.small (1 / (G σ + 1)) ⊆ Z
def UniformImpl : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (σ N d : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic ℂ N d), QuantitativeComputableCondition σ f → f.BoundedDegreeImpl σ (G σ)
def ComputableIrreducibleCondition : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (σ : ℕ) (f : MatrixDetCondition_4.valuationSubringArithmeticAction AlgebraicClosureCarrier) (P : MatrixDetCondition_4.valuationSubringInProof AlgebraicClosureCarrier), (∀ i, TotalDegreeCoeffCondition_4 σ (f (X i))) → TotalDegreeCoeffCondition_4 σ P →
  MatrixDetCondition_4.PeriodicPtsArithmeticActionCondition f → Irreducible P →
    (∃ (s : MatrixDetCondition_4.valuationSubringArithmeticAction AlgebraicClosureCarrier) (l : ℕ), 0 < l ∧ l ≤ G σ ∧ MatrixDetCondition_4.asIdealEqP s ≤ G σ ∧ s * s = 1 ∧ s * f ^ l * s = (f ^ l)⁻¹ ∧
      Function.fixedPoints (MatrixDetCondition_4.arithmeticActionImpl s) = MatrixDetCondition_4.AevalMatrixCondition P) ∨
    ∀ x ∈ MatrixDetCondition_4.small f (1 / (G σ + 1)) ∩ MatrixDetCondition_4.AevalMatrixCondition P, ∃ n, 0 < n ∧ n ≤ G σ ∧ (MatrixDetCondition_4.arithmeticActionImpl f)^[n] x = x
end EffectiveDefinability
