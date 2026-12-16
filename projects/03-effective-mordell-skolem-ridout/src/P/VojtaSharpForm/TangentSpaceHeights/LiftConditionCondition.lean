module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

def CharZeroMvPolynomialCondition_61 : Prop := ∀ (F σ : Type) [Field F] [CharZero F] [Fintype σ] (P : MvPolynomial σ F) (D : ℕ),
  P ≠ 0 → P.totalDegree ≤ D → ∃ n : σ → ℕ, (∀ i, n i ≤ D) ∧ eval (fun i => (n i : F)) P ≠ 0

def CharZeroMvPolynomialCondition_81 : Prop := ∀ (k K σ : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] (t : K)
  (z : σ → K) (P : MvPolynomial (Option σ) k) (D : ℕ), P ≠ 0 → P.totalDegree ≤ D →
    aeval (fun o : Option σ => o.elim t z) P = 0 →
      ∃ n : σ → ℕ, (∀ i, n i ≤ D) ∧ IsIntegral (Algebra.adjoin k (Set.range fun i => z i - (n i : K) * t)) t

def ArithmeticEffectiveFormCondition_17 : Prop := CharZeroMvPolynomialCondition_61 → CharZeroMvPolynomialCondition_81

variable (G : ℕ → ℕ)

def FamAlgebraicIndependentCondition_3 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K) (j : ι), E.FamImpl g c → E.FamImpl g z → ¬ AlgebraicIndependent (gen c) z →
    ∃ n : ι → ℕ, (∀ i, n i ≤ G g ∧ AlgOfSize (G g) E.y (z i - (n i : E.K) * z j)) ∧
      IsIntegral (Algebra.adjoin (gen c) (Set.range fun i : {i // i ≠ j} => z i - (n i : E.K) * z j)) (z j)

def LiftCondition_251 : Prop :=
  ∀ G G', Lift G G' → AlgOfSizeNatAbsCondition G → FamAlgebraicIndependentCondition_2 G → CharZeroMvPolynomialCondition_81 → FamAlgebraicIndependentCondition_3 G'

def MonotoneFamCondition : Prop := ∀ (F : ℕ → ℕ), Monotone F → (∀ b, b ≤ F b) → ∀ E : FieldCharZeroCharZeroQuotData,
  (∀ (b : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (j : ι), E.FamImpl b c → E.FamImpl b z →
    ¬ AlgebraicIndependent (gen c) z → ∃ n : ι → ℕ, (∀ i, n i ≤ F b ∧ AlgOfSize (F b) E.y (z i - (n i : E.K) * z j)) ∧
      IsIntegral (Algebra.adjoin (gen c) (Set.range fun i : {i // i ≠ j} => z i - (n i : E.K) * z j)) (z j)) →
  ∀ (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K), E.FamImpl g c → E.FamImpl g z →
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.FamImpl (F^[Fintype.card ι] g) (fun k => ∑ i, ℓ k i * z i) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
      ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def LiftConditionCondition_32 : Prop :=
  CharZeroMvPolynomialCondition_61 → ArithmeticEffectiveFormCondition_17 → LiftCondition_251 → MonotoneFamCondition → LiftSpanCondition_2

end Arithmetic.V.EffectiveForm.SizeCalculus
