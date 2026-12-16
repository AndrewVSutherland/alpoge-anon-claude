import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section
namespace Arithmetic.LevelSeven
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial IntermediateField

section SectionsConesFramesSeparatesData
def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
def MvPolynomialIsHomogeneousCondition_15 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, MvPolynomial.X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → MvPolynomial.eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ (1 + ε)
def rangeNatDegree (f : ℤ[X]) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * a ^ i * b ^ (f.natDegree - i)
def CastRingHomSeparableCondition_2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    b * rangeNatDegree f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (naturalRadical (b * rangeNatDegree f a b).natAbs : ℝ)
end SectionsConesFramesSeparatesData

def IsNondegenerateZeroSum {R : Type} [AddCommGroup R] (s : Fin 4 → R) : Prop :=
  ∑ i, s i = 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i + s j ≠ 0

def UnivGcdCondition_16 : Prop := {s : Fin 4 → ℤ | IsNondegenerateZeroSum s ∧ Finset.univ.gcd s = 1 ∧ (∀ i, Odd (s i)) ∧
  ∀ i (l : ℕ), l.Prime → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def IsCoprimePrimeCondition : Prop := {s : Fin 4 → ℤ | ∑ i, s i = 0 ∧ (∀ i j, i ≠ j → IsCoprime (s i) (s j)) ∧
  ∀ i (l : ℕ), l.Prime → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def ContainsSpecialLinearTopCondition : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | IsNondegenerateZeroSum s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∀ i j, k i = 8 → k j = 8 → i = j) ∨ ∀ i, Odd (s i))}.Finite

def Cone (T : Fin 4 → Set ℕ) : Prop := ∀ i, 0 ∈ T i ∧ ∀ n ∈ T i, (n = 0 ∨ 7 ≤ n) ∧ ∀ e, e * n ∈ T i
def MatrixPosCardBitsData (M : ℕ) (T : Fin 4 → Set ℕ) : Set (Fin 4 → ℤ) := {s | IsNondegenerateZeroSum s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → padicValInt l (s i) ∈ T i}
def NullCondition {L : Type} [Field L] [Algebra ℚ L] (u : Fin 4 → L) (S : Set (Fin 4 → ℤ)) : Prop :=
  IsNondegenerateZeroSum u ∧ u 0 = 1 ∧ {r : Fin 4 → ℚ | (∃ s ∈ S, r = fun i => (s i : ℚ) / s 0) ∧
    ∃ O ∈ pointsImpl ℚ L, ∀ i, O.valuation (u i - algebraMap ℚ L (r i)) < 1}.Infinite
def LowStepFtopData {L : Type} [Field L] [Algebra ℚ L] (u : Fin 4 → L) (T : Fin 4 → Set ℕ) : Prop :=
  ∀ v : Valuation L Γ, PlaceImpl ℚ v → ∀ i, (valuationIdentity v u i).toNat ∈ T i
def SquarefreeNatDegreeCondition_3 (Q : ∀ {L : Type} [Field L] [Algebra ℚ L], (Fin 4 → L) → Prop) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] (f : ℚ[X]) (t y : L) (u : Fin 4 → L), Squarefree f → f.natDegree = 3 →
    TranscendentalAevalCondition f t y → Q u

def NullConditionUnivCondition_2 : Prop := SquarefreeNatDegreeCondition_3 fun u => ∀ k : Fin 4 → ℕ, (∀ i, 7 ≤ k i ∧ k i ≤ 14) →
  (∀ i j, k i = 8 → k j = 8 → i = j) → (1 : ℚ) / 2 ≤ ∑ i, 1 / (k i : ℚ) →
  LowStepFtopData u (fun i => {n | k i ∣ n}) → ¬ NullCondition u Set.univ
def NullConditionOddCondition : Prop := SquarefreeNatDegreeCondition_3 fun u => LowStepFtopData u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ NullCondition u {s | ∀ i, Odd (s i)}
def NullConditionUnivCondition : Prop := SquarefreeNatDegreeCondition_3 fun u => ∀ k : Fin 4 → ℕ, (∀ i, 7 ≤ k i) → ∑ i, 1 / (k i : ℚ) < 1 / 2 →
  LowStepFtopData u (fun i => {n | n = 0 ∨ k i ≤ n}) → ¬ NullCondition u Set.univ

def ComputableIrreducibleCondition : Prop := ∀ (M : ℕ) (T : Fin 4 → Set ℕ) (S : Set (Fin 4 → ℤ)), M ≠ 0 → Cone T → S ⊆ MatrixPosCardBitsData M T →
  S.Infinite → ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (u : Fin 4 → L), SquarefreeNatDegreeCondition ℚ L ∧ NullCondition u S
def ConeNullConditionCondition : Prop := ∀ (M : ℕ) (T : Fin 4 → Set ℕ) (L : Type) [Field L] [Algebra ℚ L] (t : L) (u : Fin 4 → L),
  M ≠ 0 → Cone T → ℚ⟮t⟯ = ⊤ → ¬ NullCondition u (MatrixPosCardBitsData M T)
def FiniteDimensionalSubalgebraCondition : Prop := SquarefreeNatDegreeCondition_3 fun u => ∀ (M : ℕ) (T : Fin 4 → Set ℕ), M ≠ 0 → Cone T → NullCondition u (MatrixPosCardBitsData M T) →
  LowStepFtopData u T

def CardCarrierCondition_3 : Prop := MvPolynomialIsHomogeneousCondition_15 → MordellImpl → BinaryPolynomialNatDegreeCondition → ComputableIrreducibleCondition
def FullConditionCondition_3 : Prop := CastRingHomSeparableCondition_2 → NumberFieldFinrankCondition_16 → ConeNullConditionCondition
def CardConditionSchemeSettingCondition : Prop := CastRingHomSeparableCondition_2 → FiniteDimensionalSubalgebraCondition
def FullConditionCondition_9 : Prop := BaseConditionCondition → SubmonoidEndBaseConditionCondition_4 → NullConditionUnivCondition_2
def FullConditionCondition_4 : Prop := BaseConditionCondition → TopologicalSpaceNcardCondition → SubmonoidEndBaseConditionCondition → NullConditionOddCondition
def FullConditionCondition_8 : Prop := BaseConditionCondition → NullConditionUnivCondition
def FullCondition_4 : Prop := ComputableIrreducibleCondition → ConeNullConditionCondition → FiniteDimensionalSubalgebraCondition → NullConditionOddCondition → UnivGcdCondition_16 ∧ IsCoprimePrimeCondition
def NumberFieldBasisCondition : Prop := ComputableIrreducibleCondition → ConeNullConditionCondition → FiniteDimensionalSubalgebraCondition → NullConditionOddCondition → NullConditionUnivCondition_2 → NullConditionUnivCondition → ContainsSpecialLinearTopCondition

end Arithmetic.LevelSeven
