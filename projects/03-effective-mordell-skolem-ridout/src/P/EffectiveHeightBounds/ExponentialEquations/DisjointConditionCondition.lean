module
public import P.EffectiveHeightBounds.FormHeights.Matrix

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def NumberFieldCondition_45 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ),
    AddSubgroupCondition_7 {n | expInProof_30 a β n = 0}

def ComputableConditionCondition_7 : Prop := ComputableCondition_32 → NumberFieldCondition_45

def PrimeCondition_30 (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s L D H : ℕ) (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ), (∀ i, (q i).Prime) → (∀ i, q i ≤ H) → (∀ r i, |C r i| ≤ H) →
    (∀ r d, |C' r d| ≤ H) → (∀ r, |b r| ≤ H) → ∀ (n : Fin s → ℕ) (z : Fin D → ℤ),
      ArithmeticRothCondition_43 q C C' b n z → ∃ (n' : Fin s → ℕ) (z' : Fin D → ℤ),
        ArithmeticRothCondition_43 q C C' b n' z' ∧ (∀ i, n' i ≤ B s L D H) ∧ ∀ d, |z' d| ≤ B s L D H

def PrimeConditionCondition_44 : Prop := ∃ B : ℕ → ℕ → ℕ → ℕ → ℕ, PrimeCondition_30 B

def ComputableConditionCondition_11 : Prop := ComputableCondition_31 → PrimeConditionCondition_44

def ComputableConditionPrimeCondition (A : ℕ → ℕ) : Prop := ComputableCondition_20 A → PrimeCondition_30 (factorialInProof_68 A)

def ComputablePredPrimeCondition_2 : Prop :=
  ∀ s L D : ℕ, ComputablePred fun x : (Fin s → ℕ) × (Fin L → Fin s → ℤ) × (Fin L → Fin D → ℤ) ×
      (Fin L → ℤ) =>
    (∀ i, (x.1 i).Prime) ∧ ∃ (n : Fin s → ℕ) (z : Fin D → ℤ),
      ArithmeticRothCondition_43 x.1 x.2.1 x.2.2.1 x.2.2.2 n z

def ArithmeticRothCondition_38 : Prop := ComputableComputableCondition_9 → ComputablePredPrimeCondition_2

def NumberFieldMatrixCondition_41 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N k m : ℕ) (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ) (G : Fin m → MvPolynomial (Fin N × Fin N) K),
    (∀ i, MatrixDiagonalCondition_3 (A i : Matrix (Fin N) (Fin N) K)) →
      AddSubgroupCondition_7 {n | ∀ l, MvPolynomial.eval (fun x => matrixInProof_348 B A n x.1 x.2) (G l) = 0}

def ComputableConditionCondition_10 : Prop := ComputableCondition_32 → NumberFieldMatrixCondition_41

def NumberFieldFormHeightCondition_6 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (B : ℝ), {x : Fin m → K | formHeight x ≤ B}.Finite

def NumberFieldFinitePlaceCondition_35 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (γ : ι → Kˣ),
    ∃ T : Finset (FinitePlace K), ∀ e : ι → ℤ, FinitePlaceCondition T ((∏ i, γ i ^ e i : Kˣ) : K)

def NumberFieldFinitePlaceCondition_57 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (T : Finset (FinitePlace K)) (r : ℕ) (a : Fin r → K)
    (I : Finset (Fin r)) (j₀ : Fin r), j₀ ∈ I →
      {x : Fin r → K | x j₀ = 1 ∧ (∀ j, j ∉ I → x j = 1) ∧ (∀ j ∈ I, FinitePlaceCondition T (x j)) ∧
        CardCondition_22 (fun j => a j * x j) I}.Finite

def ComputableConditionCondition_5 : Prop := ComputableCondition_32 → NumberFieldFormHeightCondition_6 → NumberFieldFinitePlaceCondition_57

def NumberFieldExpCondition_9 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (I : Finset (Fin r)) (j₀ : Fin r), j₀ ∈ I →
      {ρ : Fin r → K | ∃ n : Fin k → ℤ,
        CardCondition_22 (fun j => a j * (expInProof_13 (β j) n : K)) I ∧
          ρ = expInProof_54 β I j₀ n}.Finite

def ArithmeticRothCondition_46 : Prop := NumberFieldFinitePlaceCondition_35 → NumberFieldFinitePlaceCondition_57 → NumberFieldExpCondition_9

def DisjointCondition : Prop :=
  ∀ (R : Type) [AddCommGroup R] (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → R),
    ∑ i, y i = 0 → ∃ P : Finset (Finset ι), (∀ I ∈ P, CardCondition_22 y I) ∧
      (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ i, y i ≠ 0 → ∃ I ∈ P, i ∈ I

def CommGroupCondition : Prop :=
  (∀ (G : Type) [CommGroup G] (k m : ℕ) (γ : Fin m → Fin k → G) (c : Fin m → G),
    AddSubgroupCondition_7 {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l}) ∧
  (∀ (k : ℕ) (ι : Type) [Finite ι] (E : ι → Set (Fin k → ℤ)),
    (∀ i, AddSubgroupCondition_7 (E i)) → AddSubgroupCondition_7 (⋃ i, E i)) ∧
  ∀ (k : ℕ) (ι : Type) [Finite ι] (E : ι → Set (Fin k → ℤ)),
    (∀ i, AddSubgroupCondition_7 (E i)) → AddSubgroupCondition_7 (⋂ i, E i)

def DisjointConditionCondition_2 : Prop :=
  DisjointCondition → NumberFieldExpCondition_9 → CommGroupCondition → NumberFieldCondition_45

def FactorialCondition_12 : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ M : ℤ, M ≠ 0 ∧ |M| ≤ factorialInProof_34 L H ∧
      ∀ (v : Fin L → ℤ) (V : ℕ), (∀ r, |v r| ≤ V) →
        (∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d) →
          ∃ y : Fin D → ℤ, (∀ r, ∑ d, C' r d * y d = M * v r) ∧
            ∀ d, |y d| ≤ L * factorialInProof_34 L H * V

def FactorialCondition_9 : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ f : Fin L → Fin L → ℤ, (∀ l r, |f l r| ≤ factorialInProof_34 L H) ∧
      ∀ v : Fin L → ℤ, (∀ l, ∑ r, f l r * v r = 0) ↔
        ∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d

def FactorialCondition_26 : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ (M : ℤ) (f : Fin L → Fin L → ℤ), M ≠ 0 ∧ |M| ≤ factorialInProof_34 L H ∧
      (∀ l r, |f l r| ≤ factorialInProof_34 L H) ∧
      (∀ w : Fin L → ℤ, (∃ z : Fin D → ℤ, ∀ r, ∑ d, C' r d * z d = w r) ↔
        (∀ l, ∑ r, f l r * w r = 0) ∧ ∃ z : Fin D → ℤ, ∀ r, M ∣ w r - ∑ d, C' r d * z d) ∧
      ∀ (w : Fin L → ℤ) (W : ℕ), (∀ r, |w r| ≤ W) →
        (∃ z : Fin D → ℤ, ∀ r, ∑ d, C' r d * z d = w r) →
          ∃ z : Fin D → ℤ, (∀ r, ∑ d, C' r d * z d = w r) ∧
            ∀ d, |z d| ≤ factorialInProof_34 L H +
              L * factorialInProof_34 L H * (W + D * (H + 1) * factorialInProof_34 L H)

def FactorialConditionCondition_8 : Prop := FactorialCondition_12 → FactorialCondition_9 → FactorialCondition_26

def FactorialCondition_11 : Prop :=
  ∀ (q M : ℤ) (F : ℕ), M ≠ 0 → |M| ≤ F → ∀ n t : ℕ, F ≤ n →
    M ∣ q ^ (n + t * F.factorial) - q ^ n

def CardPrimeCondition_11 (A : ℕ → ℕ) : Prop :=
  ∀ (s G P : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ s + 1 →
    ∀ (c : ι → ℤ) (p e : ι → ℕ) (I : Finset ι), (∀ i, |c i| ≤ G) →
      (∀ i, p i = 1 ∨ (p i).Prime) → (∀ i, p i ≤ P) →
      CardCondition_22 (fun i => c i * (p i : ℤ) ^ e i) I →
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
          (p i ≠ p j → e i < rangeInProof_27 A s G P) ∧ (p i = p j → e i < e j + rangeInProof_27 A s G P)

def ComputableConditionCondition_3 (A : ℕ → ℕ) : Prop := ComputableCondition_20 A → CardPrimeCondition_11 A

def ArithmeticRothCondition_39 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (B m₀ P : ℕ),
    0 < P →
    (∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B)) →
    ∃ e' : ι → ℕ, (∀ i, e' i ≤ e i ∧ P ∣ e i - e' i ∧ (e' i < e i → m₀ ≤ e' i ∧ p i ≠ 1)) ∧
      (∀ i, p i ≠ 1 → e' i ≤ m₀ + P + Fintype.card ι * B) ∧
      ∀ I ∈ 𝓑, ∃ δ : ℕ, ∀ i ∈ I, e i = e' i + δ ∧ (0 < δ → ∀ j ∈ I, p j = p i)

def PrimeCondition_44 (A : ℕ → ℕ) : Prop :=
  ∀ (s L D H : ℕ) (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ), (∀ i, (q i).Prime) → (∀ i, q i ≤ H) → (∀ r i, |C r i| ≤ H) →
    (∀ r d, |C' r d| ≤ H) → (∀ r, |b r| ≤ H) → ∀ (n : Fin s → ℕ) (z : Fin D → ℤ),
      ArithmeticRothCondition_43 q C C' b n z → ∃ (n' : Fin s → ℕ) (z' : Fin D → ℤ),
        ArithmeticRothCondition_43 q C C' b n' z' ∧ ∀ i, n' i ≤ succMaxLe A s L H

def FactorialConditionDisjointCondition (A : ℕ → ℕ) : Prop :=
  FactorialCondition_26 → FactorialCondition_11 → DisjointCondition → CardPrimeCondition_11 A → ArithmeticRothCondition_39 →
    PrimeCondition_44 A

def PrimeConditionCondition_18 (A : ℕ → ℕ) : Prop :=
  PrimeCondition_44 A → FactorialCondition_26 → PrimeCondition_30 (factorialInProof_68 A)

def ComputablePrimeConditionCondition : Prop :=
  ∀ B : ℕ × ℕ × ℕ × ℕ → ℕ, Computable B →
    PrimeCondition_30 (fun s L D H => B (s, L, D, H)) → ComputablePredPrimeCondition_2

def ComputableCondition_82 : Prop :=
  ∀ A : ℕ → ℕ, Computable A →
    Computable fun x : ℕ × ℕ × ℕ × ℕ => factorialInProof_68 A x.1 x.2.1 x.2.2.1 x.2.2.2

def ExpConditionCondition_6 : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ),
    (∀ c : K, ExpCondition_18 (fun _ : Fin k → ℤ => c)) ∧
    (∀ (i : Fin k) (μ : Kˣ), ExpCondition_18 (fun n : Fin k → ℤ => ((μ ^ n i : Kˣ) : K))) ∧
    (∀ f g : (Fin k → ℤ) → K, ExpCondition_18 f → ExpCondition_18 g → ExpCondition_18 (f + g)) ∧
    ∀ f g : (Fin k → ℤ) → K, ExpCondition_18 f → ExpCondition_18 g → ExpCondition_18 (f * g)

def MatrixMvPolynomialCondition_33 : Prop :=
  ∀ (K : Type) [Field K] (N k : ℕ) (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ),
    (∀ i, MatrixDiagonalCondition_3 (A i : Matrix (Fin N) (Fin N) K)) →
      ∀ G : MvPolynomial (Fin N × Fin N) K,
        ExpCondition_18 fun n => MvPolynomial.eval (fun x => matrixInProof_348 B A n x.1 x.2) G

def ArithmeticRothCondition_35 : Prop := ExpConditionCondition_6 → MatrixMvPolynomialCondition_33


def NumberFieldFinrankCondition_287 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (T : Finset (FinitePlace K)) (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ),
    (∀ j i, FinitePlaceCondition T (β j i : K)) → ∀ n, expInProof_30 a β n = 0 →
      ∃ P : Finset (Finset (Fin r)),
        (∀ I ∈ P, CardCondition_22 (fun j => a j * (expInProof_13 (β j) n : K)) I) ∧
        (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ (∀ j, a j ≠ 0 → ∃ I ∈ P, j ∈ I) ∧
        ∀ I ∈ P, ∀ j₀ ∈ I, ∀ j ∈ I,
          formHeight ![((expInProof_13 (β j) n / expInProof_13 (β j₀) n : Kˣ) : K)] ≤
            A (I.card - 1) d * (1 + ∑ j' ∈ I, formHeight ![a j' / a j₀] +
              Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T))

def ComputableConditionCondition_6 (A : ℕ → ℕ → ℕ) : Prop := ComputableCondition_23 A → NumberFieldFinrankCondition_287 A

def NumberFieldFinrankCondition_339 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (T : Finset (FinitePlace K)) (r : ℕ) (a x : Fin r → K) (I : Finset (Fin r)) (j₀ : Fin r),
    j₀ ∈ I → x j₀ = 1 → (∀ j ∈ I, FinitePlaceCondition T (x j)) →
    CardCondition_22 (fun j => a j * x j) I → ∀ j ∈ I,
      formHeight ![x j] ≤ A (I.card - 1) d * (1 + ∑ j' ∈ I, formHeight ![a j' / a j₀] +
        Real.log |(discr K : ℝ)| + Real.log (idealAbsNorm T))

def ComputableConditionCondition_4 (A : ℕ → ℕ → ℕ) : Prop := ComputableCondition_23 A → NumberFieldFinrankCondition_339 A

def DisjointConditionCondition (A : ℕ → ℕ → ℕ) : Prop :=
  DisjointCondition → NumberFieldFinrankCondition_339 A → NumberFieldFinrankCondition_287 A

end Arithmetic.Roth.Subspace
