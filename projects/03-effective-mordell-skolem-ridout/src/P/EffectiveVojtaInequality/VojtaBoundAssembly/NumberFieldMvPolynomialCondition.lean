module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.GaussianIntCondition
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaBound
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section

namespace Corollaries

namespace ContinuousOnIccCondition

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement IsAlgClosedValuationPrimesCondition Arithmetic.V.EffectiveForm

def arithmeticExplicitInequalities_23 (E m : ℕ) : ℕ := (2 ^ (E + 1) + 1) ^ ((m + 1) ^ E)

def ncardInProof (E m : ℕ) : ℕ := E * arithmeticExplicitInequalities_23 E m ^ (E + 1)

def polynomialMvPolynomial_73 {F σ : Type} [Field F] (E : ℕ) (y : σ → F) : Set F :=
  {c | ∃ q : Polynomial (MvPolynomial σ ℤ), NatDegreeBoundedDegreeCondition E q ∧
    q.map (aeval y).toRingHom ≠ 0 ∧ (q.map (aeval y).toRingHom).eval c = 0}

def ncardInProof_3 {F : Type} {k n : ℕ} (p : Fin k → Fin n → F) (j : Fin k) :
    {l : Fin k × Fin n // l.1 < j} → F :=
  fun l => p l.1.1 l.1.2

def arithmeticBoundedDegree_2 (n d : ℕ) (H : ℝ) : ℝ :=
  ((d : ℝ) ^ 2 * (2 ^ (d + 2) * exp (d * H)) ^ (d + 1)) ^ n

def finRangeFoldr_2 {K : Type} [CommRing K] {r : ℕ} (d : Fin r → Derivation ℤ K K) (α : Fin r → ℕ)
    (y : K) : K :=
  (List.finRange r).foldr (fun a z => (⇑(d a))^[α a] z) y

def ncardInProof_2 {K : Type} [Field K] {r : ℕ} (d : Fin r → Derivation ℤ K K) (y : K) :
    List (Fin r) → K
  | [] => y
  | s :: w => d s (ncardInProof_2 d y w) / ncardInProof_2 d y w

def ncardInProof_4 (a : ℕ) : ℕ := a * a + a

def factorialInProof_92 (n b : ℕ) : ℕ := (n + 1).factorial * 2 ^ (n * b + n + 1)

def NumberFieldHeightOneSpectrum_105 (G : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n κ : ℕ) (V : ℝ)
    (subringMvPolynomial : Finset (HeightOneSpectrum (𝓞 F))), 1 ≤ n → 1 ≤ V → charZeroAlgebraicClosure subringMvPolynomial ≤ κ * V →
      GaussianIntCondition (valuationCondition_35 (n := n) subringMvPolynomial V κ)
        (G (n + κ + finrank ℚ F + (discr F).natAbs))

def NcardCondition_10 : Prop := ∀ G : ℕ → ℕ, NumberFieldHeightOneSpectrum_105 G → NumberFieldHeightOneSpectrum_96

def ModelConditionCondition_96 : Prop :=
  ∀ G G' : ℕ → ℕ, ClosedConditionDimCondition 4 G G' → MvPolynomialCardCondition_4 G (atSum G) → SizeCalculus.ModelCondition G → Field.CharZeroMvPolynomialCondition_5 →
    Field.MvPolynomialSpecialisesCondition → Field.ArithmeticRelativeFormCondition_2 → NumberFieldHeightOneSpectrum_105 G'

def NcardCardCondition : Prop :=
  ∀ (F σ : Type) [Field F] [Fintype σ] (E : ℕ) (y : σ → F),
    (polynomialMvPolynomial_73 E y).Finite ∧ (polynomialMvPolynomial_73 E y).ncard ≤ ncardInProof E (Fintype.card σ)

def NcardCondition_12 : Prop :=
  ∀ (F : Type) [Field F] (n k E : ℕ) (T : Set (Fin n → F)), 1 ≤ n →
    ¬ GaussianIntCondition T (ncardInProof E (k * n) ^ n) →
    ∃ p : Fin k → Fin n → F, (∀ j, p j ∈ T) ∧ ∀ (j : Fin k) (c : Fin n → F), c ≠ 0 →
      (∀ i, c i ∈ polynomialMvPolynomial_73 E (ncardInProof_3 p j)) → ∑ i, c i * p j i ≠ 0

def NcardConditionCondition_16 : Prop := NcardCardCondition → NcardCondition_12

def NumberFieldNcardCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (H : ℝ),
    {t : Fin n → F | logHeightCons_3 t ≤ H}.Finite ∧
      (({t : Fin n → F | logHeightCons_3 t ≤ H}.ncard : ℕ) : ℝ) ≤ arithmeticBoundedDegree_2 n (finrank ℚ F) H

def DerivationMatrixCondition_4 : Prop :=
  ∀ (K : Type) [Field K] (r n : ℕ) (d : Fin r → Derivation ℤ K K),
    (∀ a b y, d a (d b y) = d b (d a y)) →
    ∀ u : Fin n → K, (∀ c : Fin n → K, (∀ i a, d a (c i) = 0) → ∑ i, c i * u i = 0 → c = 0) →
      ∃ α : Fin n → Fin r → ℕ, (∀ l, ∑ a, α l a ≤ (l : ℕ)) ∧
        (Matrix.of fun l i => finRangeFoldr_2 d (α l) (u i)).det ≠ 0

def DerivationMvPolynomialCondition_6 : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (d : Fin r → Derivation ℤ K K),
    (∀ a b y, d a (d b y) = d b (d a y)) → ∀ (α : Fin r → ℕ) (y : K),
      ∃ P : MvPolynomial (List (Fin r)) ℤ, Bounded (ncardInProof_4 (∑ a, α a)) P ∧
        (∀ w ∈ P.vars, 1 ≤ w.length ∧ w.length ≤ ∑ a, α a) ∧
          finRangeFoldr_2 d α y = y * aeval (ncardInProof_2 d y) P

def NumberFieldHeightOneSpectrum_113 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (y : Fin N → F)
    (subringMvPolynomial : Finset (HeightOneSpectrum (𝓞 F))) (L : Finset (Fin N)), (∀ l, y l ≠ 0) →
    (∀ l ∉ L, ValuationCondition_11 subringMvPolynomial (y l)) →
      heightOneSpectrumValuation_7 y ≤ charZeroAlgebraicClosure subringMvPolynomial + 2 * ∑ l ∈ L, logHeight₁ (y l) / finrank ℚ F

def NumberFieldMvPolynomialCondition_118 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n b : ℕ) (κ : Type) [Fintype κ]
    (P : Fin n → Fin n → MvPolynomial κ ℤ), (∀ l i, Bounded b (P l i)) →
    ∀ (z : κ → F) (t : Fin n → F), (Matrix.of fun l i => aeval z (P l i)).det ≠ 0 →
      (∀ l, ∑ i, aeval z (P l i) * t i = if (l : ℕ) = 0 then 1 else 0) →
        logHeightCons_3 t ≤ factorialInProof_92 n b * (∑ c, logHeight₁ (z c) / finrank ℚ F + 1)

end ContinuousOnIccCondition

end Corollaries
