module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

def AlgOfSizeCardCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K), (∀ i, AlgOfSize g E.y (c i)) →
  ∃ (s : Finset γ) (t : Finset E.τ), s.card + t.card = Fintype.card E.τ ∧
    AlgebraicIndependent ℚ (Sum.elim (fun i : s => c i) (fun i : t => E.y i)) ∧
    AlgebraicIndependent (gen c) (fun i : t => E.y i)

def CharZeroMvPolynomialCondition_82 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ γ κ ι : Type) [Fintype κ] [Fintype ι]
  (u : τ → K) (c : γ → K) (e : κ → K) (Q : MvPolynomial (τ ⊕ γ) ℤ) (P : Option ι → κ → MvPolynomial (τ ⊕ γ) ℤ)
  (v : Option ι → K) (b : ι → K), AlgebraicIndependent (gen c) u → LinearIndependent (gen (Sum.elim u c)) e →
  aeval (Sum.elim u c) Q ≠ 0 → (∀ m, aeval (Sum.elim u c) Q * v m = ∑ k, aeval (Sum.elim u c) (P m k) * e k) →
  (∀ j, b j ∈ gen c) → ((∑ j, b j * v (some j) = v none) ↔ ∀ (k : κ) (β : τ →₀ ℕ),
    ∑ j, b j * aeval c ((sumAlgEquiv ℤ τ γ (P (some j) k)).coeff β) = aeval c ((sumAlgEquiv ℤ τ γ (P none k)).coeff β))

section
variable (G : ℕ → ℕ)

def AppSubMatrixDistribSMulData : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (τ' : Type) [Fintype τ'] (y' : τ' → E.K) (x : E.K),
  Fintype.card τ' = Fintype.card E.τ → E.FamImpl g y' → AlgOfSize g E.y x → AlgOfSize (G g) y' x

def NumberFieldLogCondition_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ κ μ : Type) [Fintype γ] [Fintype κ] [Fintype μ]
  (w : γ → E.K) (e : κ → E.K) (v : μ → E.K), (∀ i, E.y i ∈ gen w) → E.FamImpl g w → E.FamImpl g e → Fintype.card μ ≤ g →
  (∀ m, AlgOfSize g E.y (v m) ∧ v m ∈ Submodule.span (gen w) (Set.range e)) →
    ∃ (Q : MvPolynomial γ ℤ) (P : μ → κ → MvPolynomial γ ℤ), Bounded (G g) Q ∧ (∀ m k, Bounded (G g) (P m k)) ∧
      aeval w Q ≠ 0 ∧ ∀ m, aeval w Q * v m = ∑ k, aeval w (P m k) * e k

end

def DerivationConditionCondition : Prop := ∀ G, InrInlCarrier G → AppSubMatrixDistribSMulData fun g => G (g + 1)

def ValuationConditionQuotCondition : Prop := ValuationConditionJumpCondition → MvPolynomialBoundedDegreeCondition → ∀ G, ValuationCondition G → IntermediateFieldFamCondition G → Quot G → NumberFieldLogCondition_2 G^[4]

def ValuationConditionSpanCondition : Prop := ValuationConditionJumpCondition → MvPolynomialBoundedDegreeCondition → AlgOfSizeCardCondition → CharZeroMvPolynomialCondition_82 → ∀ G, ValuationCondition G →
  AppSubMatrixDistribSMulData (fun g => G (g + 1)) → NumberFieldLogCondition_2 G^[4] → AlgOfSizeQuotOfSizeCondition G → MatrixMvPolynomialCondition_2 G → Span G^[10]

def ArithmeticEffectiveFormCondition_57 : Prop := ValuationConditionJumpCondition → MvPolynomialBoundedDegreeCondition → AlgOfSizeCardCondition → CharZeroMvPolynomialCondition_82 → DerivationConditionCondition →
  ValuationConditionQuotCondition → ValuationConditionSpanCondition → FactorialConditionMonicCondition

end Arithmetic.V.EffectiveForm.SizeCalculus
