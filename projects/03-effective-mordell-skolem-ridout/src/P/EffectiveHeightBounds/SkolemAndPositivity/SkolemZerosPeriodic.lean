module
public import P.EffectiveHeightBounds.LinearRecurrences.ExpPolySum

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Polynomial

def SkolemZerosPeriodic (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ ZerosPeriodicFrom (recSeq N c u0) (P N) (B N M)

def SkolemBoundCondition : Prop := ∃ B : ℕ → ℕ → ℕ, SkolemBound B

def ComputableConditionSkolemZeros (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ComputableCondition_10 A → ComputableCondition_8 C → SkolemZerosPeriodic skolemPeriod (rangeSkolemPeriod A C)

def ComputableConditionSkolemBound (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ComputableCondition_10 A → ComputableCondition_8 C → SkolemBound (skolemPeriodInProof A C)

def ArithmeticRothCondition_44 : Prop := ComputableComputableCondition_7 → ComputableComputableCondition_13 → ComputableSkolemBoundCondition

def SkolemDecidableCondition : Prop := ComputableComputableCondition_7 → ComputableComputableCondition_13 → SkolemDecidable

def SkolemZeroSetCondition : Prop := ComputableComputableCondition_7 → ComputableComputableCondition_13 → SkolemZeroSet

def CharZeroInjectiveCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N n : ℕ) (α : Fin n → F) (P : Fin n → F[X]),
    Function.Injective α → (∀ i, α i ≠ 0) → ∑ i, ((P i).natDegree + 1) ≤ N →
    (∀ k < N, expPolySum α P k = 0) → ∀ i, P i = 0

def RevCastRingHomCondition : Prop :=
  ∀ (F : Type) [Field F] (N : ℕ) (c : Fin N → ℤ) (a : F) (m : ℕ), a ≠ 0 →
    (X - C a) ^ m ∣ (revInProof_2 N c).map (Int.castRingHom F) →
    ∀ j < m, RevCondition N c (fun k => (k : F) ^ j * a ^ k)

def RecSeqRevConditionCondition : Prop :=
  (∀ (N : ℕ) (c u0 : Fin N → ℤ),
      (∀ k : Fin N, recSeq N c u0 k = u0 k) ∧ RevCondition N c (recSeq N c u0)) ∧
    ∀ (R : Type) [CommRing R] (N : ℕ) (c : Fin N → ℤ) (s t : ℕ → R),
      RevCondition N c s → RevCondition N c t → (∀ k < N, s k = t k) → s = t

def NumberFieldAevalCondition_4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M : ℕ) (c : Fin N → ℤ), (∀ i, |c i| ≤ M) →
    ∀ x : K, aeval x (revInProof_2 N c) = 0 → IsIntegralCondition (M + 1) x

def NumberFieldInjectiveCondition_24 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M n : ℕ) (α : Fin n → K) (m : Fin n → ℕ)
    (b : Fin N → ℤ), Function.Injective α → (∀ i, α i ≠ 0) →
    (∀ i, IsIntegralCondition (M + 1) (α i)) → ∑ i, m i = N → (∀ k, |b k| ≤ M) →
    ∃ (D : K) (P : Fin n → K[X]), D ≠ 0 ∧ IsIntegralCondition (factorialInProof_57 N M) D ∧
      (∀ i, (P i).degree < m i) ∧
      (∀ i j, IsIntegralCondition (factorialInProof_57 N M) ((P i).coeff j)) ∧
      ∀ k : Fin N, D * (b k : K) = expPolySum α P k

def ArithmeticRothCondition_42 : Prop := CharZeroInjectiveCondition_2 → NumberFieldInjectiveCondition_24

def NumberFieldLastCondition_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M : ℕ) (c u0 : Fin (N + 1) → ℤ),
    c (Fin.last N) ≠ 0 → (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    Multiset.card ((revInProof_2 (N + 1) c).map (Int.castRingHom K)).roots = N + 1 →
    ∃ (n : ℕ) (α : Fin n → K) (D : K) (P : Fin n → K[X]), n ≤ N + 1 ∧ Function.Injective α ∧
      (∀ i, α i ≠ 0) ∧ (∀ i, IsIntegralCondition (M + 1) (α i)) ∧
      (∀ x : K, aeval x (revInProof_2 (N + 1) c) = 0 → ∃ i, α i = x) ∧ D ≠ 0 ∧
      IsIntegralCondition (factorialInProof_57 (N + 1) M) D ∧ (∀ i, (P i).natDegree < N + 1) ∧
      (∀ i j, IsIntegralCondition (factorialInProof_57 (N + 1) M) ((P i).coeff j)) ∧
      ∀ k, D * (recSeq (N + 1) c u0 k : K) = expPolySum α P k

def ArithmeticRothCondition_47 : Prop :=
  RevCastRingHomCondition → RecSeqRevConditionCondition → NumberFieldAevalCondition_4 → NumberFieldInjectiveCondition_24 → NumberFieldLastCondition_2

def NumberFieldCoeffCondition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : ℝ) (Q : K[X]), Q ≠ 0 → 1 ≤ R →
    (∀ j, IsIntegralCondition R (Q.coeff j)) → ∀ k : ℤ, Q.eval (k : K) = 0 → |(k : ℝ)| ≤ R + 1

def NumberFieldFormHeightCondition_7 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (R : ℝ) (x : Fin n → K), 1 ≤ R →
    (∀ j, IsIntegralCondition R (x j)) → formHeight x ≤ Real.log R

def NumberFieldInjectiveCondition_7 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M L R n : ℕ) (α : Fin n → K) (P : Fin n → K[X]),
    n ≤ N → Function.Injective α → (∀ i, α i ≠ 0) → (∀ i, IsIntegralCondition (M + 1) (α i)) →
    (∀ i, (P i).natDegree < N) → (∀ i j, IsIntegralCondition R ((P i).coeff j)) → 0 < L →
    (∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1) → ∀ r < L,
    ∃ (n' : ℕ) (β : Fin n' → K) (Q : Fin n' → K[X]), n' ≤ n ∧ ArithmeticRothCondition β ∧
      (∀ s, Q s ≠ 0) ∧ (∀ s, (Q s).natDegree < N) ∧
      (∀ s, IsIntegralCondition (((M + 1) ^ L : ℕ) : ℝ) (β s)) ∧
      (∀ s j, IsIntegralCondition (arithmeticRoth_31 N M L R) ((Q s).coeff j)) ∧
      ∀ m, expPolySum α P (L * m + r) = expPolySum β Q m

def NumberFieldFinrankCondition_351 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M n : ℕ) (α : Fin n → K) (P : Fin n → K[X]),
    Module.finrank ℚ K ≤ N.factorial → n ≤ N → Function.Injective α → (∀ i, α i ≠ 0) →
    (∀ i, IsIntegralCondition (M + 1) (α i)) → IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
    (∀ i, (P i).natDegree < N) →
    (∀ i j, IsIntegralCondition (factorialInProof_57 N M) ((P i).coeff j)) →
    ∀ r m, r < skolemPeriod N → rangeFactorialSkolemPeriod A C N M < m →
      expPolySum α P (skolemPeriod N * m + r) = 0 →
      ∀ m', expPolySum α P (skolemPeriod N * m' + r) = 0

def ComputableConditionCondition_8 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), NumberFieldCoeffCondition → NumberFieldFormHeightCondition_7 →
    NumberFieldInjectiveCondition_7 → ComputableCondition_10 A → ComputableCondition_8 C → NumberFieldFinrankCondition_351 A C

def LastZerosPeriodicFromCondition (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin (N + 1) → ℤ), c (Fin.last N) ≠ 0 → (∀ i, |c i| ≤ M) →
    (∀ i, |u0 i| ≤ M) →
    ZerosPeriodicFrom (recSeq (N + 1) c u0) (skolemPeriod (N + 1))
      (skolemPeriod (N + 1) * (rangeFactorialSkolemPeriod A C (N + 1) M + 1))

def ArithmeticRothCondition_45 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), NumberFieldLastCondition_2 → NumberFieldFinrankCondition_351 A C →
    LastZerosPeriodicFromCondition A C

def LastRecSeqCondition : Prop :=
  ∀ (N : ℕ) (c u0 : Fin (N + 1) → ℤ), c (Fin.last N) = 0 → ∀ k,
    recSeq (N + 1) c u0 (k + 1) = recSeq N (fun i => c i.castSucc) (fun i => u0 i.succ) k

def SkolemZerosPeriodicSkolemPeriod : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), LastRecSeqCondition → LastZerosPeriodicFromCondition A C →
    SkolemZerosPeriodic skolemPeriod (rangeSkolemPeriod A C)

def SkolemZerosPeriodicSkolemBound : Prop :=
  ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), SkolemZerosPeriodic P B → SkolemBound fun N M => B N M + P N

def ComputableSkolemPeriodCondition : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ => C q.1 q.2) →
    Computable skolemPeriod ∧ Computable₂ (rangeSkolemPeriod A C) ∧
      Computable₂ (skolemPeriodInProof A C)

def ComputableRecSeqListCondition : Prop :=
  Computable fun q : (List ℤ × List ℤ) × ℕ => recSeqList q.1.1 q.1.2 q.2

def ComputableSkolemBoundCondition_2 : Prop :=
  ComputableRecSeqListCondition → ∀ B : ℕ → ℕ → ℕ, Computable₂ B → SkolemBound B → SkolemDecidable

def ComputableSkolemZerosPeriodic : Prop :=
  ComputableRecSeqListCondition → ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), Computable P → Computable₂ B →
    SkolemZerosPeriodic P B → SkolemZeroSet

end Arithmetic.Roth.Subspace
