import P.PointedCurveHeights.RootDifferenceHeights.RothCondition
import P.EffectiveVojtaInequality.SizeCalculusRules.Count

noncomputable section

open MvPolynomial NumberField Module Arithmetic.V.EffectiveForm

namespace Arithmetic.MilnorWood.Cone

structure System where
  N : ℕ
  A : ℕ
  r : ℕ
  q : ℕ
  wt : Fin N → ℤ
  W : ℕ
  E : ℕ
  metricStrictBound : Finset (Fin N)
  base : Fin r
  eqn : Fin q → MvPolynomial (Fin N) ℤ
  bindEqAdd : Fin r → Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin A) ℤ
  δ : Fin r → Fin q → MvPolynomial (Fin N) ℤ

namespace System
variable (Q : System) {L : Type} [Field L]

def CardNatAbsCondition (s : ℕ) : Prop := 2 * Q.N + Q.A + Q.r + Q.q + Q.W + Q.E ≤ s ∧
  ∀ i, Bounded s (Q.eqn i) ∧ ∀ S, Bounded s (Q.bindEqAdd S i) ∧ Bounded s (Q.δ S i)

def evalIff (μ : L) (x : Fin Q.N → L) (p : Fin Q.N) : L := μ ^ Q.wt p * x p

def pow (x : Fin Q.N → L) (p : Fin Q.N) : L := if 0 < Q.wt p then x p ^ (Q.W / (Q.wt p).toNat) else 0

def IsPointInProof (x : Fin Q.N → L) : Prop := (∀ i, aeval x (Q.eqn i) = 0) ∧ ∃ l, aeval x (Q.δ Q.base l) ≠ 0

def SmoothMatrixMembershipCondition (x : Fin Q.N → L) (S : Fin Q.r) (b : Fin Q.N ⊕ Fin Q.A → L) : Prop := ∀ i, aeval (Sum.elim x b) (Q.bindEqAdd S i) = 0

def formsImpl (x : Fin Q.N → L) : Set (Fin Q.r × (Fin Q.N → L)) := {z | ∃ b, Q.SmoothMatrixMembershipCondition x z.1 (Sum.elim z.2 b)}

def LowOrbitRangeActionData (x : Fin Q.N → L) : Prop := ∀ (L' : Type) [Field L'] (ρ : L →+* L'), ∀ z ∈ Q.formsImpl (ρ ∘ x),
  ∃ z' ∈ Q.formsImpl x, z = (z'.1, ρ ∘ z'.2)

def ValuationCondition (x : Fin Q.N → L) (O : ValuationSubring L) : Prop :=
  ∃ z ∈ Q.formsImpl x, (∀ p, z.2 p ∈ O) ∧ ∃ l, O.valuation (aeval z.2 (Q.δ z.1 l)) = 1

def BelowInProof (x : Fin Q.N → L) (O : ValuationSubring L) (a : L) : Prop :=
  ∀ z ∈ Q.formsImpl x, ∃ p ∈ Q.metricStrictBound, O.valuation (a ^ Q.wt p) ≤ O.valuation (z.2 p)

def HermiteCondition (x : Fin Q.N → L) (v : AbsoluteValue L ℝ) (a : L) : Prop :=
  a ≠ 0 ∧ ∃ z ∈ Q.formsImpl x, ∀ p ∈ Q.metricStrictBound, v (z.2 p) ≤ v (a ^ Q.wt p)

structure ModelCondition : Prop where
  weights : 0 < Q.W ∧ (∀ p, Q.wt p ≠ 0 → Q.wt p ∣ Q.W) ∧ ∀ p ∈ Q.metricStrictBound, 0 < Q.wt p
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L), Q.IsPointInProof x → (Q.base, x) ∈ Q.formsImpl x ∧
    (∀ p, Q.wt p ≤ 0 → x p = 0 ∨ Q.wt p = 0 ∧ x p = 1) ∧ (∀ z ∈ Q.formsImpl x, ∃ p ∈ Q.metricStrictBound, z.2 p ≠ 0) ∧
      ∀ μ ≠ (0 : L), Q.IsPointInProof (Q.evalIff μ x) ∧ ∀ z ∈ Q.formsImpl x, (z.1, Q.evalIff μ z.2) ∈ Q.formsImpl (Q.evalIff μ x)
  normLePadicAlgCl : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) S b, Q.IsPointInProof x → Q.SmoothMatrixMembershipCondition x S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L, (∀ i, ∑ l, v l * aeval (Sum.elim x b) (pderiv (Sum.inr l) (Q.bindEqAdd S i)) = 0) → v = 0
  unit : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) (O : ValuationSubring L), Q.IsPointInProof x →
    O.valuation (Q.W : L) = 1 → ∀ z ∈ Q.formsImpl x, (∀ p, z.2 p ∈ O) → (∃ l, O.valuation (aeval z.2 (Q.δ z.1 l)) = 1) →
      (∃ p ∈ Q.metricStrictBound, O.valuation (z.2 p) = 1) ∧
        ∀ η : L, O.valuation η = 1 → ∃ l, O.valuation (aeval (Q.evalIff η z.2) (Q.δ z.1 l)) = 1
  below : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) (O : ValuationSubring L), Q.IsPointInProof x →
    (∀ c : ℚ, (c : L) ∈ O) → Q.ValuationCondition x O → Q.BelowInProof x O 1

def existsLogCard (c : ℕ) : ℕ := Q.W * ((Q.N + 1) ^ (c + 1) * (c + 1)).factorial

def SubgroupCoreConditionCondition : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (n c j k : ℕ) (x : Fin Q.N → K)
  (D : Basis (Fin n) K (Derivation ℚ K K)), 0 < n → Q.IsPointInProof x → gen x = ⊤ → Q.LowOrbitRangeActionData (algebraMap K L ∘ x) →
  (Q.formsImpl (algebraMap K L ∘ x)).encard ≤ c → ∃ f ≠ (0 : K), ∀ O : ValuationSubring L, (∀ a : ℚ, (a : L) ∈ O) →
    ∃ u : Fin n → K, (Q.ValuationCondition (algebraMap K L ∘ x) O → ∀ i, O.valuation (algebraMap K L (u i)) = 1) ∧
      ∀ a, Q.BelowInProof (algebraMap K L ∘ x) O a → ∀ B, 1 ≤ B → (∀ p, O.valuation (algebraMap K L (Q.pow x p)) ≤ B) → ∀ p,
        O.valuation (a ^ (j * Q.existsLogCard c) * algebraMap K L (Q.pow x p ^ k * f)) ≤
          B ^ (n + 2) * O.valuation (algebraMap K L (eNNReal_2 D u)) ^ (j * Q.existsLogCard c + k * Q.E + 1)

def AlgebraicNumbersFixedClassesPadic {F : Type} [Field F] [NumberField F] (x : Fin Q.N → F) (S : Set (FinitePlace F)) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E], Q.LowOrbitRangeActionData (algebraMap F E ∘ x) →
    ∀ v ∉ CoversAndRothBounds.aevalEqZero_3 E S, v (Q.W : E) = 1 → ∃ μ ≠ (0 : F), ∃ z ∈ Q.formsImpl (algebraMap F E ∘ Q.evalIff μ x),
      (∀ p, v (z.2 p) ≤ 1) ∧ (∃ l, v (aeval z.2 (Q.δ z.1 l)) = 1) ∧
        ∀ a ∈ IntermediateField.adjoin F (Set.range z.2), ∃ b : F, v a = v (algebraMap F E b)

def SpecIsPullbackCondition (r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (x : Fin Q.N → F) (S : Set (FinitePlace F)), Q.IsPointInProof x → S.Finite → Q.AlgebraicNumbersFixedClassesPadic x S →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (a : InfinitePlace E → E) (b : FinitePlace E → E),
      (∀ v, Q.HermiteCondition (algebraMap F E ∘ x) v.1 (a v)) ∧ (∀ v, Q.HermiteCondition (algebraMap F E ∘ x) v.1 (b v)) ∧
      {v : FinitePlace E | v (b v) ≠ 1}.Finite ∧
      ∑ v : InfinitePlace E, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace E, Real.log (v (b v)) ≤
        finrank F E * ((1 + ε) * (primeSum S + Real.log |(discr F : ℝ)|) + B)

end System

def SystemCondition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (Q : System), Q.CardNatAbsCondition g → Q.ModelCondition → Q.SubgroupCoreConditionCondition → Q.SpecIsPullbackCondition g (1 / (g + 1)) (G g)

end Arithmetic.MilnorWood.Cone
