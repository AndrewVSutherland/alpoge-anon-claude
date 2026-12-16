module
public import P.DiophantineApplications.AbcStatementSettings.Pair
public import P.DiophantineApplications.AbcStatementSettings.Choice

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement

def evalInProof_7 {F : Type} [Field F] (m : ℕ) (f : Polynomial F) : Set (F × F) :=
  {p | p.2 ^ m = f.eval p.1}

def NumberFieldFinrankCondition_182 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ d : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Polynomial F, f.natDegree = n → Squarefree f → (evalInProof_7 2 f).encard ≤ B

def NumberFieldPolynomialCondition_23 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∀ n : ℕ, 5 ≤ n → ∃ B : ℕ, ∀ f : Polynomial F, f.natDegree = n →
    Squarefree f → Multiset.card f.roots = n → (evalInProof_7 2 f).encard ≤ B

def NumberFieldFinrankCondition_337 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → (∃ N : ℕ, (N = n ∨ N = n + 1) ∧ m ∣ N ∧ N + 2 * m < m * N) → ∀ d : ℕ, ∃ B : ℕ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ f : Polynomial F, f.natDegree = n → Squarefree f → (evalInProof_7 m f).encard ≤ B

def GcdEncardCondition_2 : Prop :=
  ∃ B : ℕ, ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∃ k : ℕ, Int.gcd a b ∣ 6 ^ k) →
    {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b}.encard ≤ B

def PairConditionCondition_28 : Prop := PairCondition_3 → NumberFieldFinrankCondition_182

def PairConditionCondition_8 : Prop := PairCondition_2 → NumberFieldPolynomialCondition_23

def PairConditionCondition_17 : Prop := PairCondition_3 → NumberFieldFinrankCondition_337

def PairConditionCondition_11 : Prop := PairCondition_3 → GcdEncardCondition_2

namespace CharZeroTrdegCondition

section Defs

variable {L : Type} [Field L] [NumberField L]

def logHeightFinrank_4 {ι : Type} (v : ι → L) : ℝ := logHeight v / finrank ℚ L

def encardInProof {N : ℕ} (e : Fin N → L) : ℝ := ∑ a, ht (e a)

def polynomialHasseDeriv {N : ℕ} (e : Fin N → L) (x : L) : L := ∏ a, (x - e a)

def encardInProof_2 {N : ℕ} (e : Fin N → L) (x : L) : Fin N → L := fun a => (x - e a)⁻¹

def mvPolynomialEval_11 {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  logHeightFinrank_4 fun p : Fin N × Fin N => encardInProof_2 e x p.1 - encardInProof_2 e x p.2

def InjectiveCondition_2 {N : ℕ} (e : Fin N → L) : Prop := Function.Injective e ∧ ∀ a, e a ≠ 0

def ValuationCondition_4 {N : ℕ} (e : Fin N → L) (v : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ a, v.valuation L (e a) = 1 ∧ ∀ b, a ≠ b → v.valuation L (e a - e b) = 1

def heightOneSpectrumValuation_23 {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : ValuationCondition_4 e v ∧
      (1 < v.valuation L x ∨ ∃ a, v.valuation L (x - e a) < 1)), log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def heightOneSpectrumValuation_13 {N : ℕ} (e : Fin N → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : ¬ ValuationCondition_4 e v), log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def isSquareInProof_2 {N : ℕ} (e : Fin N → L) : Set L := {x | (∀ a, x ≠ e a) ∧ IsSquare (polynomialHasseDeriv e x)}

def encardInProof_6 (x : L) : Fin 2 → L := ![x, 1]

def insertInProof_5 (S : Set L) : Set (Fin 2 → L) := insert ![1, 0] (encardInProof_6 '' S)

def arithmeticInProof_151 {N : ℕ} (e : Fin N → L) (p q r : Fin 2 → L) : Fin N → L :=
  fun a => Arithmetic.NumberFieldProjectivizationCondition.formInProof_3 p q r (encardInProof_6 (e a))

def InjectiveConditionIsSquareCondition {N : ℕ} (e : Fin N → L) (S : Set L) : Prop :=
  InjectiveCondition_2 e ∧ S ⊆ isSquareInProof_2 e ∧ 0 ∈ S ∧ 1 ∈ S ∧
    ∀ p ∈ insertInProof_5 S, ∀ q ∈ insertInProof_5 S, ∀ r ∈ insertInProof_5 S, Arithmetic.NumberFieldProjectivizationCondition.FormCondition ![p, q, r] →
      encardInProof e ≤ encardInProof (arithmeticInProof_151 e p q r)

def heightOneSpectrumValuation_10 {N k : ℕ} (e : Fin N → L) (x : Fin k → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (∃ a, v.valuation L (e a) ≠ 1) ∨ (∃ i, 1 < v.valuation L (x i)) ∨
      (∃ a b, a ≠ b ∧ v.valuation L (e a - e b) < 1) ∨ ∃ i a, v.valuation L (x i - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

end Defs

def elimInProof_17 {K : Type} [Field K] {N k : ℕ} (e : Fin N → K) (x : Fin k → K) : Fin (N + k + 1) → K :=
  Fin.cons (α := fun _ => K) 1 (Fin.append e x)

def AevalCondition_7 {K : Type} [Field K] [CharZero K] {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) (e : Fin N → K) : Prop :=
  ∀ p ∈ P, aeval e p = 0

def IsPrimeCondition_2 {N : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) : Prop :=
  P.IsPrime ∧ (∀ a, X a ∉ P) ∧ ∀ a b, a ≠ b → X a - X b ∉ P

def derivationInProof_2 {K : Type} [Field K] [CharZero K] {N k : ℕ} (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ))
    (e : Fin N → K) (x : Fin k → K) : K :=
  eval₂ (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] K).toRingHom x G

def encardInProof_3 (d : ℕ) (C t : ℝ) : ℝ := t / d + C

def encardInProof_5 (_d : ℕ) (C t : ℝ) : ℝ := C * (1 + t)

def EvenNumberFieldCondition : Prop :=
  ∀ N D : ℕ, 6 ≤ N → Even N → ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D →
    ∀ (e : Fin N → L) (S : Set L), InjectiveConditionIsSquareCondition e S → S.Finite → S.encard ≤ B

def NumberFieldEvenCondition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], ∀ N : ℕ, 6 ≤ N → Even N → ∃ B : ℕ,
    ∀ (e : Fin N → L) (S : Set L), InjectiveConditionIsSquareCondition e S → S.Finite → S.encard ≤ B

def Frame : Prop := EvenNumberFieldCondition → NumberFieldFinrankCondition_182

def EncardCondition_5 : Prop := NumberFieldEvenCondition → NumberFieldPolynomialCondition_23

def finitePlaceLog {L : Type} [Field L] [NumberField L] {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : ValuationCondition_4 e v ∧ 1 < v.valuation L x), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ L

def sumInProof_2 {L : Type} [Field L] [NumberField L] {N : ℕ} (e : Fin N → L) (x : L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : ValuationCondition_4 e v ∧ ∃ a, v.valuation L (x - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

def NumberFieldInjectiveCondition_8 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L), InjectiveCondition_2 e → (∀ a, x ≠ e a) →
    mvPolynomialEval_11 e x - log 2 ≤ logHeightFinrank_4 (encardInProof_2 e x) - finitePlaceLog e x

def EvenNumberFieldCondition_2 : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    InjectiveCondition_2 e → (∀ a, x ≠ e a) → IsSquare (polynomialHasseDeriv e x) → sumInProof_2 e x ≤ 3 / 4 * mvPolynomialEval_11 e x

def LocalImpl : Prop :=
  ∀ N : ℕ, 6 ≤ N → Even N → ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    InjectiveCondition_2 e → (∀ a, x ≠ e a) → IsSquare (polynomialHasseDeriv e x) →
      mvPolynomialEval_11 e x / 4 - log 2 ≤ logHeightFinrank_4 (encardInProof_2 e x) - heightOneSpectrumValuation_23 e x

def AbcStatementRelativeInequalityAt : Prop := NumberFieldInjectiveCondition_8 → EvenNumberFieldCondition_2 → LocalImpl

def NumberFieldInjectiveCondition_15 : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L),
    InjectiveCondition_2 e → heightOneSpectrumValuation_13 e ≤ C * (encardInProof e + 1)

def NumberFieldInjectiveCondition_11 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : L),
    InjectiveCondition_2 e → (∀ a, x ≠ e a) → ht x ≤ mvPolynomialEval_11 e x + C * (encardInProof e + 1)

def NumberFieldInjectiveCondition_23 : Prop :=
  ∀ N : ℕ, 3 ≤ N → ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (η : ℝ) (p q r : L),
    InjectiveCondition_2 e → p ≠ q → q ≠ r → p ≠ r → (∀ a, p ≠ e a ∧ q ≠ e a ∧ r ≠ e a) →
    mvPolynomialEval_11 e p ≤ η * (encardInProof e + 1) → mvPolynomialEval_11 e q ≤ η * (encardInProof e + 1) →
    mvPolynomialEval_11 e r ≤ η * (encardInProof e + 1) →
      encardInProof (arithmeticInProof_151 e (encardInProof_6 p) (encardInProof_6 q) (encardInProof_6 r)) ≤ C * η * (encardInProof e + 1) + C

def UnivFilterCondition : Prop :=
  ∀ N D : ℕ, 6 ≤ N → Even N → ∃ c > (0 : ℝ), ∀ T : ℝ, ∃ B : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D → ∀ (e : Fin N → L) (S : Set L), InjectiveConditionIsSquareCondition e S →
      {x ∈ S | ¬ (c * (ht x + encardInProof e + 1) ≤ mvPolynomialEval_11 e x ∧ T ≤ ht x + encardInProof e + 1)}.encard ≤ B

def CardConditionDistConditionCondition : Prop := NumberFieldInjectiveCondition_11 → NumberFieldInjectiveCondition_23 → Arithmetic.NumberFieldProjectivizationCondition.NumberFieldFinrankCondition_21 → UnivFilterCondition

def NumberFieldFinrankCondition_346 : Prop :=
  ∀ N D : ℕ, ∃ C : ℝ, ∀ R : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D →
    ∀ (e : Fin N → L) (z y : ℕ → L), Monotone (fun j => ht (z j)) → (∀ j, y j ^ 2 = polynomialHasseDeriv e (z j)) →
      ∃ i, i + R ≤ (Nat.log 2 D + 1) * R ∧ ∃ K : IntermediateField ℚ L, (∀ a, e a ∈ K) ∧
        (∀ j, i ≤ j → j < i + R → z j ∈ K ∧ y j ∈ K) ∧
          log |(discr K : ℝ)| ≤ C * (encardInProof e + 1 + ht (z i))

def IdealMvPolynomialCondition_32 (err : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N k d : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), IsPrimeCondition_2 P → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ)) (C : ℝ), (∃ μ, G.coeff μ ∉ P) ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ (e : Fin N → L) (x : Fin k → L),
        AevalCondition_7 P e → InjectiveCondition_2 e → (∀ i a, x i ≠ e a) → derivationInProof_2 G e x ≠ 0 →
          ∑ i, logHeightFinrank_4 (encardInProof_2 e (x i)) ≤
            heightOneSpectrumValuation_10 e x + ε * logHeightFinrank_4 (elimInProof_17 e x) + err d C (log |(discr L : ℝ)|)

def mvPolynomialInProof_314 {N k : ℕ} (a : Fin N) : Fin (N + k + 1) := (Fin.castAdd k a).succ

def natAddSucc_2 {N k : ℕ} (i : Fin k) : Fin (N + k + 1) := (Fin.natAdd N i).succ

def matrixZMod_5 (N k : ℕ) : MvPolynomial (Fin (N + k + 1)) ℤ :=
  X 0 * (∏ a : Fin N, X (mvPolynomialInProof_314 (k := k) a)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (X (mvPolynomialInProof_314 (k := k) p.1) - X (mvPolynomialInProof_314 (k := k) p.2))) *
    ∏ q : Fin k × Fin N, (X (natAddSucc_2 (N := N) q.1) - X (mvPolynomialInProof_314 (k := k) q.2))

def CastElimCondition {N k m : ℕ} (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K)
    (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k) : Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = elimInProof_17 E Y ∧
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] Q.K) = P ∧
    IsTranscendenceBasis ℚ (Fin.append (E ∘ I) Y) ∧
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) ∧
    (∀ j l : Fin (m + k), Q.aevalEqPolynomial (Fin.cast hn.symm j) (Fin.append (E ∘ I) Y l) = if j = l then 1 else 0) ∧
    ∀ j, Q.g j = rename (Fin.cast (congrArg (· + 1) hM).symm) (matrixZMod_5 N k)

def IdealMvPolynomialCondition_69 : Prop :=
  ∀ (N k : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), IsPrimeCondition_2 P →
    ∃ (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (m : ℕ) (I : Fin m → Fin N) (hM : Q.M = N + k)
      (hn : Q.n = m + k), CastElimCondition P Q E Y I hM hn

def IdealMvPolynomialCondition_92 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), IsPrimeCondition_2 P → CastElimCondition P Q E Y I hM hn →
      ∀ b q, (∀ a, Q.AevalCondition_8 b q (E a)) ∧ ∀ i a, Q.AevalCondition_8 b q (Y i - E a)

def IdealMvPolynomialCondition_57 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), IsPrimeCondition_2 P → CastElimCondition P Q E Y I hM hn →
      ∀ α : Fin k → Fin N, Q.matrixDet (Fin.append (E ∘ I) (fun i => Y i - E (α i)) ∘ Fin.cast hn) =
        (∏ j, E (I j))⁻¹ * ∏ i, (Y i - E (α i))⁻¹

def NumberFieldHeightCondition_9 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k N : ℕ) (c : L) (w : Fin k → Fin N → L), c ≠ 0 → (∀ i, w i ≠ 0) →
    logHeight (fun α : Fin k → Fin N => c * ∏ i, w i (α i)) = ∑ i, logHeight (w i)

def PairUnivCondition : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), IsPrimeCondition_2 P → CastElimCondition P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.SubalgebraPairData f) (L : Type) [Field L] [NumberField L]
        (φ : U.A →ₐ[ℚ] L) (e : Fin N → L) (x : Fin k → L),
        (∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.singleMemAntidiagonalTupleMem _⟩ = elimInProof_17 e x i) →
        InjectiveCondition_2 e → (∀ i a, x i ≠ e a) → Q.heightOneSpectrumValuation (fun i => φ ⟨Q.x i, U.singleMemAntidiagonalTupleMem i⟩) ≤ heightOneSpectrumValuation_10 e x

def IdealMvPolynomialCondition_79 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k), IsPrimeCondition_2 P → CastElimCondition P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.SubalgebraPairData f),
        ∃ G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ), (∃ μ, G.coeff μ ∉ P) ∧
          ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), AevalCondition_7 P e →
            derivationInProof_2 G e x ≠ 0 → ∃ φ : U.A →ₐ[ℚ] L,
              ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.singleMemAntidiagonalTupleMem _⟩ = elimInProof_17 e x i

def PairConditionCondition_10 : Prop :=
  IdealMvPolynomialCondition_69 → IdealMvPolynomialCondition_92 → IdealMvPolynomialCondition_57 → NumberFieldHeightCondition_9 → PairUnivCondition → IdealMvPolynomialCondition_79 →
    (PairCondition_3 → IdealMvPolynomialCondition_32 encardInProof_3) ∧ (PairCondition_2 → IdealMvPolynomialCondition_32 encardInProof_5)

def NumberFieldIntermediateField_24 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (K : IntermediateField ℚ L),
    (∀ (ι : Type) [Fintype ι] (v : ι → K), logHeightFinrank_4 (fun i => (v i : L)) = logHeightFinrank_4 v) ∧
      ∀ t : K, ht (t : L) = ht t

def ArithmeticCondition_630 : Prop := Arithmetic.NumberFieldProjectivizationCondition.NumberFieldFinrankCondition_15 → NumberFieldIntermediateField_24 → NumberFieldFinrankCondition_346

def IdealMvPolynomialCondition_120 : Prop :=
  ∀ (N D : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), 6 ≤ N → Even N → IsPrimeCondition_2 P → ∃ B : ℕ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = D → ∀ (e : Fin N → L) (S : Set L),
      InjectiveConditionIsSquareCondition e S → S.Finite → AevalCondition_7 P e → S.encard ≤ B

def NumberFieldIdealCondition_27 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), 6 ≤ N → Even N →
    IsPrimeCondition_2 P → ∃ B : ℕ, ∀ (e : Fin N → L) (S : Set L),
      InjectiveConditionIsSquareCondition e S → S.Finite → AevalCondition_7 P e → S.encard ≤ B

def ArithmeticAllDegreesFormCondition_14 : Prop := IdealMvPolynomialCondition_32 encardInProof_3 → LocalImpl → NumberFieldInjectiveCondition_15 → UnivFilterCondition → NumberFieldFinrankCondition_346 → NumberFieldIntermediateField_24 → IdealMvPolynomialCondition_120

def LocalCondition_2 : Prop := IdealMvPolynomialCondition_32 encardInProof_5 → LocalImpl → NumberFieldInjectiveCondition_15 → UnivFilterCondition → NumberFieldIdealCondition_27

def EncardCondition_6 : Prop := (IdealMvPolynomialCondition_120 → EvenNumberFieldCondition) ∧ (NumberFieldIdealCondition_27 → NumberFieldEvenCondition)

def MaxCandidateOrderCondition : Prop :=
  Frame → NumberFieldInjectiveCondition_8 → EvenNumberFieldCondition_2 → AbcStatementRelativeInequalityAt → NumberFieldInjectiveCondition_15 → NumberFieldInjectiveCondition_11 → NumberFieldInjectiveCondition_23 →
    Arithmetic.NumberFieldProjectivizationCondition.NumberFieldFinrankCondition_21 → CardConditionDistConditionCondition → Arithmetic.NumberFieldProjectivizationCondition.NumberFieldFinrankCondition_15 → ArithmeticCondition_630 →
    IdealMvPolynomialCondition_69 → IdealMvPolynomialCondition_92 → IdealMvPolynomialCondition_57 → NumberFieldHeightCondition_9 → PairUnivCondition → IdealMvPolynomialCondition_79 →
    PairConditionCondition_10 → NumberFieldIntermediateField_24 → ArithmeticAllDegreesFormCondition_14 → EncardCondition_6 → PairConditionCondition_28

def FilterConditionAbcStatementCondition : Prop :=
  EncardCondition_5 → NumberFieldInjectiveCondition_8 → EvenNumberFieldCondition_2 → AbcStatementRelativeInequalityAt → NumberFieldInjectiveCondition_15 → NumberFieldInjectiveCondition_11 → NumberFieldInjectiveCondition_23 →
    Arithmetic.NumberFieldProjectivizationCondition.NumberFieldFinrankCondition_21 → CardConditionDistConditionCondition →
    IdealMvPolynomialCondition_69 → IdealMvPolynomialCondition_92 → IdealMvPolynomialCondition_57 → NumberFieldHeightCondition_9 → PairUnivCondition → IdealMvPolynomialCondition_79 →
    PairConditionCondition_10 → LocalCondition_2 → EncardCondition_6 → PairConditionCondition_8

end CharZeroTrdegCondition

end Corollaries
