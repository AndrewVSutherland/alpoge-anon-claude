import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K
open MvPolynomial Matrix Filter

def subringInProof_3 (K : Type) [Field K] (P : ∀ (α β : Type) [LstSubgroupCondition K α] [LstSubgroupCondition K β], ℕ → Prop) : Prop :=
  ∀ (α β : Type) [LstSubgroupCondition K α] [LstSubgroupCondition K β] (R : ℕ), ContainsSpecialLinearImpl R → contDiffAtEqFderiv K α ≤ R → contDiffAtEqFderiv K β ≤ R → P α β R

def IsIntegralFactorialCondition : Prop := ∀ R (z : ℂ), IsAlgebraicSubringCondition R z → ‖z‖ ≤ R + 1 ∧ (z ≠ 0 → 1 ≤ (R + 1) * ‖z‖) ∧ IsAlgebraicSubringCondition R z⁻¹ ∧ (∀ σ : ℂ ≃+* ℂ, IsAlgebraicSubringCondition R (σ z)) ∧
  IsIntegral ℤ (R.factorial * z) ∧ (Ab R fun _ V => z ∈ V) ∧ ∀ q : ℚ, z = q → q.den ≤ R ∧ |q.num| ≤ R
def SubringContainsSpecialLinear_6 : Prop := (subringInProof_3 ℂ fun α β _ _ R => ∀ (a : α) (b : β), MvPolynomialMatrixCondition ℂ R a → SubmoduleMatrixCondition ℂ R a b → MvPolynomialMatrixCondition ℂ (A 1 R) b) ∧
  (subringInProof_3 ℝ fun α β _ _ R => ∀ (a : α) (b : β), MvPolynomialMatrixCondition ℝ R a → SubmoduleMatrixCondition ℝ R a b → MvPolynomialMatrixCondition ℝ (A 1 R) b) ∧
  ∀ R (z : ℂ), ContainsSpecialLinearImpl R → (IsAlgebraicSubringCondition R z → MvPolynomialMatrixCondition ℝ (A 1 R) z) ∧ (MvPolynomialMatrixCondition ℝ R z → IsAlgebraicSubringCondition (A 1 R) z)
def ContainsSpecialLinearNcardCondition : Prop := ∀ R (S : Set ℂ), ContainsSpecialLinearImpl R → (∀ z ∈ S, IsAlgebraicSubringCondition R z) → S.Finite ∧ S.ncard ≤ A 1 R ∧ ∃ ζ, IsAlgebraicSubringCondition (A 1 R) ζ ∧ IsIntegral ℤ ζ ∧
  IntermediateField.adjoin ℚ {ζ} = IntermediateField.adjoin ℚ S ∧
  (∀ z ∈ S, ∃ q : Polynomial ℚ, q.natDegree ≤ A 1 R ∧ (∀ i, IsAlgebraicSubringCondition (A 1 R) (q.coeff i)) ∧ Polynomial.aeval ζ q = z) ∧
  ∀ [NumberField (IntermediateField.adjoin ℚ S)], Module.finrank ℚ (IntermediateField.adjoin ℚ S) ≤ A 1 R ∧
    |NumberField.discr (IntermediateField.adjoin ℚ S)| ≤ A 1 R
def ContainsSpecialLinearCardCondition_5 : Prop := ∀ (σ τ : Type) [Fintype σ] [Fintype τ] R (x : σ → ℂ) (z : τ → ℂ) k η, ContainsSpecialLinearImpl R → Fintype.card σ ≤ R →
  Fintype.card τ ≤ R → HsImpl k η x → SubmoduleMatrixCondition ℂ R x z → ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ A 1 R * Module.finrank ℚ k ∧
    HsImpl k' (A 1 R * (η + 1)) z
def ContainsSpecialLinearCardCondition_4 : Prop := ∀ (σ : Type) [Fintype σ] R (𝓛 : Set (σ → ℂ)), ContainsSpecialLinearImpl R → Fintype.card σ ≤ R → (∀ l ∈ 𝓛, MvPolynomialMatrixCondition ℂ R l) →
  let U := {x : σ → ℚ | ∀ l ∈ 𝓛, l ⬝ᵥ (fun i => (x i : ℂ)) = 0}
  let S := {x ∈ U | ∀ i, (x i).den = 1 ∧ |x i| ≤ A 1 R}
  (∀ x ∈ U, (∀ i, (x i).den = 1) → x ∈ AddSubgroup.closure S) ∧ ∀ P : MvPolynomial σ ℂ, P.totalDegree ≤ R →
    (∃ x ∈ U, eval (fun i => (x i : ℂ)) P ≠ 0) → ∃ x ∈ S, eval (fun i => (x i : ℂ)) P ≠ 0

def SubringEqvCondition {K : Type} [Field K] (T : intermediateFieldInProof K) : Prop := subringInProof_3 K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (A 1 R) w a w' a' →
  ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
def SubringAddSubmonoidCondition : Prop := SubringEqvCondition intermediateFieldInProof_2
def SubringAddSubmonoidCondition_3 : Prop := SubringEqvCondition intermediateFieldInProof_9
def SubringAddSubmonoidCondition_2 : Prop := SubringEqvCondition intermediateFieldInProof_21
def MvPolynomialTotalDegreeCondition_3 (K : Type) [Field K] : Prop := subringInProof_3 K fun α β _ _ R => addSubmonoidInProof K R (id : α → α) ∧ addSubmonoidInProof K R (Prod.fst : α × β → α) ∧
  addSubmonoidInProof K R (Prod.snd : α × β → β) ∧ (∀ b : β, MvPolynomialMatrixCondition K R b → addSubmonoidInProof K R fun _ : α => b) ∧
  (∀ (γ : Type) [LstSubgroupCondition K γ] (f : α → β) (g : β → γ), addSubmonoidInProof K R f → addSubmonoidInProof K R g → addSubmonoidInProof K (A 1 R) (g ∘ f)) ∧
  (∀ (ι : Type) (s : Finset ι) (f : ι → α → K), s.card ≤ R → (∀ i ∈ s, addSubmonoidInProof K R (f i)) →
    addSubmonoidInProof K (A 1 R) (fun a => ∑ i ∈ s, f i a) ∧ addSubmonoidInProof K (A 1 R) fun a => ∏ i ∈ s, f i a) ∧
  ∀ (T : intermediateFieldInProof K) (f : α → β) S, addSubmonoidInProof K R f → EqvAddSubmonoidCondition T R S → EqvAddSubmonoidCondition T (A 1 R) fun w a => S w (f a)
def CardAlgOfSizeCondition : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop), ContainsSpecialLinearImpl R → Fintype.card σ ≤ R → ElimCardValuationSubringCondition R S →
  elimCard (A 1 R) S ∧ (IntermediateFieldValuationSubring (A 1 R) fun _ => S) ∧ ∀ τ : ℂ ≃+* ℂ, (∀ z, IsAlgebraicSubringCondition R z → τ z = z) → ∀ x, S x → S (τ ∘ x)
def SubringCountableCondition {K : Type} [Field K] (T : intermediateFieldInProof K) : Prop := subringInProof_3 K fun α β _ _ R => ∀ S : T.W → α × β → Prop, EqvAddSubmonoidCondition T R S → ∀ w a b, S w (a, b) →
  (∃ b', S w (a, b') ∧ SubmoduleMatrixCondition K (A 2 R) a b') ∧ ({b' | S w (a, b')}.Countable → SubmoduleMatrixCondition K (A 2 R) a b ∧ {b' | S w (a, b')}.ncard ≤ A 2 R)
def ContainsSpecialLinearElimCard : Prop := SubringCountableCondition intermediateFieldInProof_2
def ContainsSpecialLinearElimCard_4 : Prop := SubringCountableCondition intermediateFieldInProof_9
def ContainsSpecialLinearElimCard_2 : Prop := ∀ R, ContainsSpecialLinearImpl R → (∀ S : ℝ → Prop, elimCard R S → (∃ᶠ u in atTop, S u) → ∀ u ≥ (A 1 R : ℝ), S u) ∧
  ∀ S : ℝ × ℝ → Prop, elimCard R S → ∀ t ≥ (A 1 R : ℝ), (∃ᶠ u in atTop, S (t, u)) → ∀ u ≥ t ^ A 1 R, S (t, u)
def CharZeroIsAlgClosedCondition_5 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℝ) → Prop), ContainsSpecialLinearImpl R → Fintype.card σ ≤ R → elimCard R S →
  (interior {x | S x}).Nonempty → ∃ q : σ → ℚ, (∀ i, IsAlgebraicSubringCondition (A 5 R) (q i)) ∧
    ∀ x, dist x (fun i => (q i : ℝ)) ≤ 1 / A 5 R → S x
def Vleft : Prop := ∀ R (S : ValuationSubring ℂ → Unit → Prop), ContainsSpecialLinearImpl R → IntermediateFieldValuationSubring R S →
  (∀ b, ∃ p : ℕ, p.Prime ∧ b < p ∧ ∃ V : ValuationSubring ℂ, V.valuation p < 1 ∧ S V ()) → Ab R fun _ V => S V ()
def Vright : Prop := ∀ R (S : ValuationSubring ℂ → ℂ × ℂ → Prop) (V : ValuationSubring ℂ) (c : ℕ), ContainsSpecialLinearImpl R → IntermediateFieldValuationSubring R S →
  (∀ x y u u', V.valuation u = 1 → V.valuation u' = 1 → S V (x, y) → S V (u * x, u' * y)) →
  (∀ x ∈ V, ∀ y, S V (x, y) → (c.factorial * x) ^ c * y ∈ V) →
  ∀ x ∈ V, ∀ y, S V (x, y) → ((A 1 R).factorial * x) ^ A 1 R * y ∈ V
def SubmoduleContainsSpecialLinear_2 : Prop := ∀ (σ : Type) [Fintype σ] R (U : Submodule ℂ (σ → ℂ)), ContainsSpecialLinearImpl R → Fintype.card σ ≤ R → ElimCardValuationSubringCondition R (· ∈ U) →
  U = Submodule.span ℂ {x ∈ U | MvPolynomialMatrixCondition ℂ (A 5 R) x}

def MatrixMvPolynomialCondition_9 : Prop := ∀ (k σ μ ν : Type) [Field k] [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ k)), ContainsSpecialLinearImpl R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, (M i j).totalDegree ≤ R) →
  (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {y | M *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ A 1 R}) ∧
  ∀ x d, (∀ i, ((M *ᵥ x) i).totalDegree ≤ d) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ A 1 R * (d + 1)
def MatrixMvPolynomialCondition_10 : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (M : Matrix μ ν (MvPolynomial σ ℂ)), ContainsSpecialLinearImpl R →
  Fintype.card σ ≤ R → Fintype.card ν ≤ R → (∀ i j, matrixInProof_9 R (M i j)) → Ab (A 3 R) fun _ V => ∀ x,
    (∀ i m, ((M *ᵥ x) i).coeff m ∈ V) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j m, (y j).coeff m ∈ V
def ContainsSpecialLinearCardCondition : Prop := ∀ (α σ : Type) [LstSubgroupCondition ℂ α] [Fintype σ] R (S : α × (σ → ℂ) → Prop) a, ContainsSpecialLinearImpl R → contDiffAtEqFderiv ℂ α ≤ R → Fintype.card σ ≤ R →
  ElimCardValuationSubringCondition R S → let I := vanishingIdeal ℂ {x | S (a, x)}
  I.minimalPrimes.ncard ≤ A 4 R ∧ ∀ q ∈ insert I I.minimalPrimes, q = Ideal.span {f ∈ q | f.totalDegree ≤ A 4 R} ∧
    (MvPolynomialMatrixCondition ℂ R a → q = Ideal.span {f ∈ q | matrixInProof_9 (A 9 R) f})
def SubgroupFiniteIndexCondition : Prop := ∀ (σ L : Type) [Fintype σ] [Field L] [Algebra (MvPolynomial σ ℂ) L] R (η : L)
  (q : Polynomial (MvPolynomial σ ℂ)), ContainsSpecialLinearImpl R → Fintype.card σ ≤ R → Function.Injective (algebraMap (MvPolynomial σ ℂ) L) →
  q.Monic → Irreducible q → q.natDegree ≤ R → (∀ i, (q.coeff i).totalDegree ≤ R) → Polynomial.aeval η q = 0 →
  let N := {g : Fin q.natDegree → MvPolynomial σ ℂ |
    IsIntegral (MvPolynomial σ ℂ) ((∑ i, g i • η ^ (i : ℕ)) / Polynomial.aeval η q.derivative)}
  ∀ g ∈ N, g ∈ Submodule.span (MvPolynomial σ ℂ) {g' ∈ N | ∀ i, (g' i).totalDegree ≤ A 9 R}

end PureShimuraBounds.K
