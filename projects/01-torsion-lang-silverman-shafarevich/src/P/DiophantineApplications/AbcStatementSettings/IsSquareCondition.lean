module
public import P.DiophantineApplications.AbcStatementSettings.Pair
public import P.DiophantineApplications.AbcStatementSettings.NoVanishingSubsum
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement

namespace IsAlgClosedValuationPrimesCondition

def IsSquareCondition_3 {K : Type} [Field K] {n : ℕ} (x : Fin n → K) : Prop :=
  ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, x i ≠ 0

def logHeightCons_3 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) : ℝ :=
  logHeight (Fin.cons (α := fun _ => F) 1 x) / finrank ℚ F

def heightOneSpectrumValuation_7 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∃ i, v.valuation F (x i) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def NumberFieldFinrankCondition_322 (n d : ℕ) (κ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, ∑ i, x i = 1 →
    IsSquareCondition_3 x → logHeightCons_3 x ≤ κ * heightOneSpectrumValuation_7 x + A * (1 + log |(discr F : ℝ)|)

def CrossProductCardCondition {q : ℕ} (l : Fin q → Fin 3 → ℤ) : Prop :=
  (∀ i j, i ≠ j → crossProduct (l i) (l j) ≠ 0) ∧
    ∀ s : Finset (Fin q), s.card = 4 → ∀ y : Fin 3 → ℤ, (∀ i ∈ s, l i ⬝ᵥ y = 0) → y = 0

end IsAlgClosedValuationPrimesCondition

open IsAlgClosedValuationPrimesCondition

def IsSquareCondition_2 : Prop := ∀ n d : ℕ, ∃ κ A : ℝ, NumberFieldFinrankCondition_322 n d κ A

def MvPolynomialIsHomogeneousCondition_95 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 7 ≤ q → CrossProductCardCondition l →
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin 3 → ℤ, Finset.univ.gcd x = 1 → (∀ i, IsPowerful (l i ⬝ᵥ x)) → eval x G = 0

def MvPolynomialIsHomogeneousCondition_89 : Prop :=
  ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    ∀ a b c : ℤ, IsSquare (a ^ 2 + b ^ 2) → IsSquare (b ^ 2 + c ^ 2) → IsSquare (a ^ 2 + c ^ 2) →
      IsSquare (a ^ 2 + b ^ 2 + c ^ 2) → eval ![a ^ 2, b ^ 2, c ^ 2] G = 0

def MvPolynomialIsHomogeneousCondition_90 : Prop :=
  ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    ∀ a b c : ℤ, (∀ i j : ℤ, |i| ≤ 1 → |j| ≤ 1 → IsSquare (c + i * a + j * b)) → eval ![a, b, c] G = 0

def PairConditionCondition_9 : Prop := PairCondition_2 → IsSquareCondition_2

def PairConditionCondition_34 : Prop := PairCondition_2 → MvPolynomialIsHomogeneousCondition_95

def PairConditionCondition_21 : Prop := PairCondition_2 → MvPolynomialIsHomogeneousCondition_89

def PairConditionCondition_14 : Prop := PairCondition_2 → MvPolynomialIsHomogeneousCondition_90

namespace IsAlgClosedValuationPrimesCondition

def IsPrimeCondition_7 {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) : Prop :=
  P.IsPrime ∧ (∑ i, X i - 1) ∈ P ∧ ∀ s : Finset (Fin n), s.Nonempty → ∑ i ∈ s, X i ∉ P

def AevalCondition_19 {K : Type} [Field K] [CharZero K] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ))
    (x : Fin n → K) : Prop :=
  ∀ p ∈ P, aeval x p = 0

def NumberFieldFinrankCondition_335 {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) (H : MvPolynomial (Fin n) ℚ) (d : ℕ)
    (κ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, AevalCondition_19 P x →
    IsSquareCondition_3 x → aeval x H ≠ 0 → logHeightCons_3 x ≤ κ * heightOneSpectrumValuation_7 x + A * (1 + log |(discr F : ℝ)|)

def matrixDet_2 {K : Type} [Field K] [CharZero K] {r : ℕ} (aevalEqPolynomial : Basis (Fin r) K (Derivation ℚ K K))
    (u : Fin r → K) : K :=
  (Matrix.of fun i j => aevalEqPolynomial j (u i) / u i).det

def CastConsCondition {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n) :
    Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = Fin.cons (α := fun _ => Q.K) 1 E ∧
    RingHom.ker (aeval E : MvPolynomial (Fin n) ℚ →ₐ[ℚ] Q.K) = P ∧ ∀ j, Q.g j = ∏ i, X i

def IdealMvPolynomialCondition_100 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), IsPrimeCondition_7 P →
    ∃ (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n), CastConsCondition P Q E hM

def IdealMvPolynomialCondition_109 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    IsPrimeCondition_7 P → CastConsCondition P Q E hM → ∀ I : Fin Q.n → Fin n, Q.AevalConditionMatrixDetCondition 1 0 (Q.matrixDet (E ∘ I))

def IdealMvPolynomialCondition_111 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    CastConsCondition P Q E hM → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), (∀ i, x i ≠ 0) →
      Q.heightOneSpectrumValuation (Fin.cons (α := fun _ => F) 1 x ∘ Fin.cast (congrArg (· + 1) hM)) = heightOneSpectrumValuation_7 x

def IdealMvPolynomialCondition_99 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    CastConsCondition P Q E hM → ∀ (N : ℕ) (f : Fin N → Q.K) (U : Q.SubalgebraPairData f),
      ∃ H : MvPolynomial (Fin n) ℚ, H ∉ P ∧ ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
        AevalCondition_19 P x → aeval x H ≠ 0 → ∃ φ : U.A →ₐ[ℚ] F,
          ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.singleMemAntidiagonalTupleMem _⟩ = Fin.cons (α := fun _ => F) 1 x i

def IdealMvPolynomialCondition_97 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    IsPrimeCondition_7 P → CastConsCondition P Q E hM →
    ∀ (e : ℕ) (G : MvPolynomial (Fin n) ℚ) (matrixMvPolynomial_3 : (Fin Q.n → Fin n) → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 → (∀ I, aeval E (matrixMvPolynomial_3 I) = Q.matrixDet (E ∘ I) * aeval E G ^ e) →
      ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ (H : MvPolynomial (Fin n) ℚ) (C : ℝ), H ∉ P ∧
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin n → F, AevalCondition_19 P x →
          IsSquareCondition_3 x → aeval x H ≠ 0 →
            logHeight (fun I => aeval x (matrixMvPolynomial_3 I)) / d ≤
              heightOneSpectrumValuation_7 x + ε * logHeightCons_3 x + C * (1 + log |(discr F : ℝ)|)

def PairConditionCondition_33 : Prop :=
  PairCondition_2 → IdealMvPolynomialCondition_109 → IdealMvPolynomialCondition_111 → IdealMvPolynomialCondition_99 → IdealMvPolynomialCondition_97

def CharZeroIntermediateFieldCondition_61 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Set K), s.Finite → IntermediateField.adjoin ℚ s = ⊤ →
    ∀ E : IntermediateField ℚ K, ¬ Algebra.IsAlgebraic E K → ∃ D : Derivation ℚ K K, D ≠ 0 ∧ ∀ y ∈ E, D y = 0

def IndicatorCondition : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (w x : Fin n → K), (∀ m : ℕ, 1 ≤ m → ∑ j, w j ^ m * x j = 0) →
    ∀ c : K, c ≠ 0 → ∑ j, Set.indicator {j | w j = c} x j = 0

def CharZeroBasisCondition_2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n r : ℕ) (x : Fin n → K) (aevalEqPolynomial : Basis (Fin r) K (Derivation ℚ K K)),
    ∑ i, x i = 1 → IsSquareCondition_3 x → IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℚ
        {y | ∃ I J : Fin r → Fin n, matrixDet_2 aevalEqPolynomial (x ∘ J) ≠ 0 ∧ y = matrixDet_2 aevalEqPolynomial (x ∘ I) / matrixDet_2 aevalEqPolynomial (x ∘ J)}) K

def IndicatorConditionCondition : Prop := CharZeroIntermediateFieldCondition_61 → IndicatorCondition → CharZeroBasisCondition_2

def NumberFieldLogCondition_2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (E : Fin n → K) (ι : Type) [Fintype ι] (f : ι → K),
    IntermediateField.adjoin ℚ (Set.range E) = ⊤ → ∃ (G : MvPolynomial (Fin n) ℚ) (matrixMvPolynomial_3 : ι → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 ∧ ∀ i, aeval E (matrixMvPolynomial_3 i) = f i * aeval E G

def IdealMvPolynomialCondition_85 : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)) (Q : Pair) (E : Fin n → Q.K) (hM : Q.M = n),
    CastConsCondition P Q E hM →
    ∀ (e : ℕ) (G : MvPolynomial (Fin n) ℚ) (matrixMvPolynomial_3 : (Fin Q.n → Fin n) → MvPolynomial (Fin n) ℚ),
      aeval E G ≠ 0 → (∀ I, aeval E (matrixMvPolynomial_3 I) = Q.matrixDet (E ∘ I) * aeval E G ^ e) →
      Algebra.IsAlgebraic (IntermediateField.adjoin ℚ {y | ∃ I J : Fin Q.n → Fin n,
        Q.matrixDet (E ∘ J) ≠ 0 ∧ y = Q.matrixDet (E ∘ I) / Q.matrixDet (E ∘ J)}) Q.K →
      ∀ j, ∃ (m w : ℕ) (A : Fin (m + 1) → MvPolynomial (Fin Q.n → Fin n) ℤ), (∀ t, (A t).IsHomogeneous w) ∧
        aeval (fun I => aeval E (matrixMvPolynomial_3 I)) (A (Fin.last m)) ≠ 0 ∧
        ∑ t, aeval (fun I => aeval E (matrixMvPolynomial_3 I)) (A t) * E j ^ (t : ℕ) = 0

def NumberFieldLastCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (e : ℕ) (a : Fin (e + 1) → F) (y : F), a (Fin.last e) ≠ 0 →
    ∑ t, a t * y ^ (t : ℕ) = 0 → logHeight₁ y ≤ logHeight a + finrank ℚ F * log 2

def MvPolynomialIsHomogeneousCondition_88 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (w : ℕ) (A : κ → MvPolynomial ι ℤ), (∀ t, (A t).IsHomogeneous w) →
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (z : ι → F),
      logHeight (fun t => aeval z (A t)) ≤ w * logHeight z + finrank ℚ F * C

def NumberFieldLogHeightCondition_21 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x : Fin n → F),
    logHeight (Fin.cons (α := fun _ => F) 1 x) ≤ ∑ j, logHeight₁ (x j)

def IdealMvPolynomialCondition_35 : Prop :=
  ∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), IsPrimeCondition_7 P →
    ∃ H : MvPolynomial (Fin n) ℚ, H ∉ P ∧ ∃ κ A : ℝ, NumberFieldFinrankCondition_335 P H d κ A

def IsSquareCondition_4 : Prop :=
  IdealMvPolynomialCondition_100 → IdealMvPolynomialCondition_97 → CharZeroBasisCondition_2 → NumberFieldLogCondition_2 → IdealMvPolynomialCondition_85 →
    NumberFieldLastCondition → MvPolynomialIsHomogeneousCondition_88 → NumberFieldLogHeightCondition_21 → IdealMvPolynomialCondition_35

def IdealMvPolynomialCondition_119 : Prop :=
  IdealMvPolynomialCondition_35 → ∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), IsPrimeCondition_7 P →
    ∃ κ A : ℝ, NumberFieldFinrankCondition_335 P 1 d κ A

def IdealMvPolynomialCondition_107 : Prop :=
  (∀ (n d : ℕ) (P : Ideal (MvPolynomial (Fin n) ℚ)), IsPrimeCondition_7 P → ∃ κ A : ℝ, NumberFieldFinrankCondition_335 P 1 d κ A) →
    IsSquareCondition_2

def IsSquareCondition_7 : Prop := IsSquareCondition_2 → CorollariesCondition_249

def matrixDet_27 {q : ℕ} (l : Fin q → Fin 3 → ℤ) (x : Fin 3 → ℤ) (t : Fin q × Fin q × Fin q) : ℤ :=
  (Matrix.of ![l t.1, l t.2.1, l t.2.2]).det * ∏ m ∈ Finset.univ \ {t.1, t.2.1, t.2.2}, l m ⬝ᵥ x

def logHeightMatrixDet {q : ℕ} (l : Fin q → Fin 3 → ℤ) (x : Fin 3 → ℤ) : ℝ :=
  logHeight (fun t => (matrixDet_27 l x t : ℚ))

def logUniv_5 {ι : Type} [Fintype ι] (x : ι → ℤ) : ℝ := log (Finset.univ.sup fun k => (x k).natAbs : ℕ)

def CrossProductMvPolynomialCondition : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), (∀ i, l i ≠ 0) → (∀ i j, i ≠ j → crossProduct (l i) (l j) ≠ 0) →
    ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin 3 → ℤ, Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) → eval x G ≠ 0 →
        logHeightMatrixDet l x ≤ log (naturalRadical (∏ i, l i ⬝ᵥ x).natAbs) + ε * logUniv_5 x + C

def PairConditionCondition_5 : Prop := PairCondition_2 → CrossProductMvPolynomialCondition

def LogHeightLogUnivCondition : Prop :=
  ∀ (ι : Type) [Fintype ι] (v : ι → ℤ), v ≠ 0 →
    logHeight (fun t => (v t : ℚ)) = logUniv_5 v - log ((Finset.univ.gcd v : ℤ) : ℝ)

def UnivGcdCondition_25 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 3 ≤ q → CrossProductCardCondition l → ∃ C : ℝ, ∀ x : Fin 3 → ℤ,
    Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) → (∀ i, IsPowerful (l i ⬝ᵥ x)) →
      log (naturalRadical (∏ i, l i ⬝ᵥ x).natAbs) + log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| / 2 - C ≤
        log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| - log ((Finset.univ.gcd (matrixDet_27 l x) : ℤ) : ℝ)

def UnivGcdCondition_27 : Prop :=
  ∀ (q : ℕ) (l : Fin q → Fin 3 → ℤ), 3 ≤ q → CrossProductCardCondition l → ∃ C : ℝ, ∀ x : Fin 3 → ℤ,
    Finset.univ.gcd x = 1 → (∀ i, l i ⬝ᵥ x ≠ 0) →
      ((q : ℝ) / 2 - 3) * logUniv_5 x - log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)| / 2 - C ≤
        logUniv_5 (matrixDet_27 l x) - log |((∏ i, l i ⬝ᵥ x : ℤ) : ℝ)|

def IsSquareCondition_8 : Prop :=
  CrossProductMvPolynomialCondition → LogHeightLogUnivCondition → UnivGcdCondition_25 → UnivGcdCondition_27 → MvPolynomialIsHomogeneousCondition_95

def IsSquareCondition_10 : Prop := MvPolynomialIsHomogeneousCondition_95 → MvPolynomialIsHomogeneousCondition_89

def IsSquareCondition_5 : Prop := MvPolynomialIsHomogeneousCondition_95 → MvPolynomialIsHomogeneousCondition_90

end IsAlgClosedValuationPrimesCondition

end Corollaries
