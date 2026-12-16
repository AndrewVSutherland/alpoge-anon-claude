module
public import P.DiophantineApplications.AbcStatementSettings.Local
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CastRingHomSeparableCondition

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField Height IsDedekindDomain Real Module MvPolynomial AbcStatement

def maxNumInProof_3 (x : ℚ) : ℕ := max x.num.natAbs x.den

def weierstrassCurve_25 (f : Polynomial ℤ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (f.coeff 2 : ℚ)
  a₃ := 0
  a₄ := (f.coeff 1 : ℚ)
  a₆ := (f.coeff 0 : ℚ)

def toAffinePoint_7 {W : WeierstrassCurve ℚ} : W.toAffine.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

def polynomialInProof_50 (φ : Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => Polynomial.X
  | i + 1 => φ.comp (polynomialInProof_50 φ i)

def PolynomialAevalCondition_5 (φ : Polynomial ℤ) (α : ℤ) : Prop :=
  ∀ c : ℂ, Polynomial.aeval c (Polynomial.derivative φ) = 0 → ∀ k : ℕ, 1 ≤ k →
    Polynomial.aeval c (polynomialInProof_50 φ k) ≠ (α : ℂ)

def PolynomialCastRingHomCondition_3 : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ c > (0 : ℝ),
      ∀ a b a' b' : ℤ, IsCoprime a b → IsCoprime a' b' → b ≠ 0 → b' ≠ 0 →
        rangeNatDegree f a b ≠ 0 → rangeNatDegree g a' b' ≠ 0 → eval ![(a / b : ℚ), (a' / b' : ℚ)] G ≠ 0 →
          c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) *
              max |(a' : ℝ)| |(b' : ℝ)| ^ ((g.natDegree : ℝ) - 1 - ε) ≤
            (naturalRadical (b * rangeNatDegree f a b * (b' * rangeNatDegree g a' b')).natAbs : ℝ)

def PolynomialMonicCondition_10 : Prop :=
  ∀ f g : Polynomial ℤ, f.Monic → g.Monic → f.natDegree = 3 → g.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (g.map (Int.castRingHom ℚ)).Separable →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x y x' y' : ℚ,
      y ^ 2 = Polynomial.aeval x f → y' ^ 2 = Polynomial.aeval x' g → eval ![x, x'] G ≠ 0 →
        (Nat.gcd x.den x'.den : ℝ) ≤ C * ((maxNumInProof_3 x : ℝ) * maxNumInProof_3 x') ^ ε

def PolynomialMonicCondition_12 : Prop :=
  ∀ f g : Polynomial ℤ, f.Monic → g.Monic → f.natDegree = 3 → g.natDegree = 3 →
    (f.map (Int.castRingHom ℚ)).Separable → (g.map (Int.castRingHom ℚ)).Separable →
    ∀ (P : (weierstrassCurve_25 f).toAffine.Point) (Q : (weierstrassCurve_25 g).toAffine.Point),
      (∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 →
        {n : ℕ | n • P ≠ 0 ∧ n • Q ≠ 0 ∧ eval ![toAffinePoint_7 (n • P), toAffinePoint_7 (n • Q)] G = 0}.Finite) →
      ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀, n • P ≠ 0 → n • Q ≠ 0 →
        log (Nat.gcd (toAffinePoint_7 (n • P)).den (toAffinePoint_7 (n • Q)).den : ℝ) ≤ ε * (n : ℝ) ^ 2

def PolynomialMonicCondition_14 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ S : Finset ℕ, ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x y u : ℚ,
      y ^ 2 = Polynomial.aeval x f → u ≠ 0 → (u.num * u.den).natAbs.primeFactors ⊆ S →
        eval ![x, u] G ≠ 0 →
          (Int.gcd x.den (u.num - u.den) : ℝ) ≤ C * ((maxNumInProof_3 x : ℝ) * maxNumInProof_3 u) ^ ε

def MvPolynomialEvalCondition_36 : Prop :=
  ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ x x' : ℚ, eval ![x, x'] G ≠ 0 →
    (Int.gcd (x.num - x.den) (x'.num - x'.den) : ℝ) ≤
      C * naturalRadical (x.num * x.den * (x'.num * x'.den)).natAbs * ((maxNumInProof_3 x : ℝ) * maxNumInProof_3 x') ^ ε

def PolynomialNatDegreeCondition_29 : Prop :=
  ∀ (φ ψ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ψ.natDegree = d →
    ∀ α β x₀ x₀' : ℤ, PolynomialAevalCondition_5 φ α → PolynomialAevalCondition_5 ψ β →
    (∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 →
      {n : ℕ | eval ![(((polynomialInProof_50 φ n).eval x₀ : ℤ) : ℚ), (((polynomialInProof_50 ψ n).eval x₀' : ℤ) : ℚ)] G = 0}.Finite) →
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      log (Int.gcd ((polynomialInProof_50 φ n).eval x₀ - α) ((polynomialInProof_50 ψ n).eval x₀' - β) : ℝ) ≤ ε * (d : ℝ) ^ n

def PolynomialCastRingHomCondition_4 : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
    ∀ ε > (0 : ℝ), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ∃ C : ℝ, ∀ a a' : ℤ,
      eval ![(a : ℚ), (a' : ℚ)] G ≠ 0 →
        (Int.gcd (f.eval a) (g.eval a') : ℝ) ≤ C * (max |(a : ℝ)| 1 * max |(a' : ℝ)| 1) ^ (1 + ε) ∧
          |((f.eval a * g.eval a' : ℤ) : ℝ)| ≤
            C * (max |(a : ℝ)| 1 * max |(a' : ℝ)| 1) ^ (1 + ε) *
              naturalRadical (f.eval a * g.eval a').natAbs

def PairConditionCondition_24 : Prop := PairCondition_2 → PolynomialCastRingHomCondition_3

def PairConditionCondition_12 : Prop := PairCondition_2 → PolynomialMonicCondition_10

def PairConditionCondition_36 : Prop := PairCondition_2 → PolynomialMonicCondition_12

def PairConditionCondition_31 : Prop := PairCondition_2 → PolynomialMonicCondition_14

def PairConditionCondition_7 : Prop := PairCondition_2 → MvPolynomialEvalCondition_36

def PairConditionCondition_13 : Prop := PairCondition_2 → PolynomialNatDegreeCondition_29

def PairConditionCondition_27 : Prop := PairCondition_2 → PolynomialCastRingHomCondition_4

namespace DefsAppendTheory

open CharZeroTrdegCondition

section Defs

def mvPolynomialInProof_778 (N k : ℕ) (S : Fin k → Finset (Fin N)) : MvPolynomial (Fin (N + k + 1)) ℤ :=
  X 0 * (∏ a : Fin N, X (mvPolynomialInProof_314 (k := k) a)) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      (X (mvPolynomialInProof_314 (k := k) p.1) - X (mvPolynomialInProof_314 (k := k) p.2))) *
    ∏ i : Fin k, ∏ a ∈ S i, (X (natAddSucc_2 (N := N) i) - X (mvPolynomialInProof_314 (k := k) a))

variable {L : Type} [Field L]

def separableInProof_3 {N : ℕ} (A : Finset (Fin N)) (e : Fin N → L) (x : L) : Fin N → L :=
  fun a => if a ∈ A then (x - e a)⁻¹ else 0

def heightOneSpectrumValuation_20 [NumberField L] {N k : ℕ} (S : Fin k → Finset (Fin N)) (e : Fin N → L)
    (x : Fin k → L) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : (∃ a, v.valuation L (e a) ≠ 1) ∨
      (∃ i, 1 < v.valuation L (x i)) ∨ (∃ a b, a ≠ b ∧ v.valuation L (e a - e b) < 1) ∨
      ∃ i, ∃ a ∈ S i, v.valuation L (x i - e a) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ L

end Defs

def CastElimCondition_2 {N k m : ℕ} (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (P : Ideal (MvPolynomial (Fin N) ℚ)) (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K)
    (I : Fin m → Fin N) (hM : Q.M = N + k) (hn : Q.n = m + k) : Prop :=
  Q.x ∘ Fin.cast (congrArg (· + 1) hM).symm = elimInProof_17 E Y ∧
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] Q.K) = P ∧
    IsTranscendenceBasis ℚ (Fin.append (E ∘ I) Y) ∧
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) ∧
    (∀ j l : Fin (m + k),
      Q.aevalEqPolynomial (Fin.cast hn.symm j) (Fin.append (E ∘ I) Y l) = if j = l then 1 else 0) ∧
    ∀ j, Q.g j = rename (Fin.cast (congrArg (· + 1) hM).symm) F

def IdealMvPolynomialCondition_93 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (K : Type) [Field K] [CharZero K]
    (E : Fin N → K) (Y : Fin k → K) (I : Fin m → Fin N), IsPrimeCondition_2 P →
    RingHom.ker (aeval E : MvPolynomial (Fin N) ℚ →ₐ[ℚ] K) = P →
    AlgebraicIndependent ℚ (Fin.append (E ∘ I) Y) →
    (∀ a, IsAlgebraic (Algebra.adjoin ℚ (Set.range (E ∘ I))) (E a)) →
      aeval (elimInProof_17 E Y) (matrixZMod_5 N k) ≠ 0 ∧
        ∀ S : Fin k → Finset (Fin N), aeval (elimInProof_17 E Y) (mvPolynomialInProof_778 N k S) ≠ 0

def IdealMvPolynomialCondition_105 : Prop :=
  ∀ (N k : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)), IsPrimeCondition_2 P →
    ∃ (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (m : ℕ) (I : Fin m → Fin N)
      (hM : Q.M = N + k) (hn : Q.n = m + k), CastElimCondition_2 (mvPolynomialInProof_778 N k S) P Q E Y I hM hn

def SeparableCondition_15 : Prop := IdealMvPolynomialCondition_69 → IdealMvPolynomialCondition_93 → IdealMvPolynomialCondition_105

def IdealMvPolynomialCondition_90 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)) (Q : Pair)
    (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), IsPrimeCondition_2 P → CastElimCondition_2 (mvPolynomialInProof_778 N k S) P Q E Y I hM hn →
      ∀ b q, (∀ a, Q.AevalCondition_8 b q (E a)) ∧ ∀ i, ∀ a ∈ S i, Q.AevalCondition_8 b q (Y i - E a)

def IdealMvPolynomialCondition_114 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), IsPrimeCondition_2 P → CastElimCondition_2 F P Q E Y I hM hn →
      ∀ α : Fin k → Fin N,
        Q.matrixDet (Fin.append (E ∘ I) (fun i => Y i - E (α i)) ∘ Fin.cast hn) =
          (∏ j, E (I j))⁻¹ * ∏ i, (Y i - E (α i))⁻¹

def SeparableCondition_14 : Prop := IdealMvPolynomialCondition_57 → IdealMvPolynomialCondition_93 → IdealMvPolynomialCondition_114

def IdealMvPolynomialCondition_115 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (F : MvPolynomial (Fin (N + k + 1)) ℤ)
    (Q : Pair) (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), IsPrimeCondition_2 P → CastElimCondition_2 F P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.SubalgebraPairData f),
        ∃ G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ), (∃ μ, G.coeff μ ∉ P) ∧
          ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L) (x : Fin k → L), AevalCondition_7 P e →
            derivationInProof_2 G e x ≠ 0 → ∃ φ : U.A →ₐ[ℚ] L,
              ∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.singleMemAntidiagonalTupleMem _⟩ = elimInProof_17 e x i

def SeparableCondition_8 : Prop := IdealMvPolynomialCondition_79 → IdealMvPolynomialCondition_93 → IdealMvPolynomialCondition_115

def IdealMvPolynomialCondition_101 : Prop :=
  ∀ (N k m : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)) (S : Fin k → Finset (Fin N)) (Q : Pair)
    (E : Fin N → Q.K) (Y : Fin k → Q.K) (I : Fin m → Fin N) (hM : Q.M = N + k)
    (hn : Q.n = m + k), IsPrimeCondition_2 P → CastElimCondition_2 (mvPolynomialInProof_778 N k S) P Q E Y I hM hn →
      ∀ (M' : ℕ) (f : Fin M' → Q.K) (U : Q.SubalgebraPairData f) (L : Type) [Field L] [NumberField L]
        (φ : U.A →ₐ[ℚ] L) (e : Fin N → L) (x : Fin k → L),
        (∀ i, φ ⟨Q.x (Fin.cast (congrArg (· + 1) hM).symm i), U.singleMemAntidiagonalTupleMem _⟩ = elimInProof_17 e x i) →
        InjectiveCondition_2 e → (∀ i, ∀ a ∈ S i, x i ≠ e a) →
          Q.heightOneSpectrumValuation (fun i => φ ⟨Q.x i, U.singleMemAntidiagonalTupleMem i⟩) ≤ heightOneSpectrumValuation_20 S e x

def IdealMvPolynomialCondition_98 (err : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (N k d : ℕ) (P : Ideal (MvPolynomial (Fin N) ℚ)), IsPrimeCondition_2 P →
    ∀ S : Fin k → Finset (Fin N), (∀ i, (S i).Nonempty) → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin k) (MvPolynomial (Fin N) ℚ)) (C : ℝ), (∃ μ, G.coeff μ ∉ P) ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d →
        ∀ (e : Fin N → L) (x : Fin k → L), AevalCondition_7 P e → InjectiveCondition_2 e →
          (∀ i, ∀ a ∈ S i, x i ≠ e a) → derivationInProof_2 G e x ≠ 0 →
            ∑ i, logHeightFinrank_4 (separableInProof_3 (S i) e (x i)) ≤
              heightOneSpectrumValuation_20 S e x + ε * logHeightFinrank_4 (elimInProof_17 e x) + err d C (log |(discr L : ℝ)|)

def PairConditionCondition_18 : Prop :=
  IdealMvPolynomialCondition_105 → IdealMvPolynomialCondition_90 → IdealMvPolynomialCondition_114 → NumberFieldHeightCondition_9 → IdealMvPolynomialCondition_101 →
    IdealMvPolynomialCondition_115 →
      (PairCondition_3 → IdealMvPolynomialCondition_98 encardInProof_3) ∧ (PairCondition_2 → IdealMvPolynomialCondition_98 encardInProof_5)

def NumberFieldInjOnCondition_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L) (A : Finset (Fin N)),
    Set.InjOn e A → ∃ C : ℝ, ∀ x : L, (∀ a ∈ A, x ≠ e a) →
      ((A.card : ℝ) - 1) * ht x - C ≤ logHeightFinrank_4 (separableInProof_3 A e x)

def NumberFieldElimCondition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e : Fin N → L), ∃ C : ℝ,
    ∀ x : Fin k → L, logHeightFinrank_4 (elimInProof_17 e x) ≤ ∑ i, ht (x i) + C

def NumberFieldPolynomialCondition_29 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e : Fin N → L) (S : Fin k → Finset (Fin N))
    (F : Fin k → Polynomial ℤ), InjectiveCondition_2 e → (∀ i, F i ≠ 0) →
    (∀ i, ∀ a ∈ S i, Polynomial.aeval (e a) (F i) = 0) → ∃ C : ℝ,
      ∀ a b : Fin k → ℤ, (∀ i, b i ≠ 0) → (∀ i, IsCoprime (a i) (b i)) →
        (∀ i, rangeNatDegree (F i) (a i) (b i) ≠ 0) →
          heightOneSpectrumValuation_20 S e (fun i => (a i : L) / b i) ≤
            log (naturalRadical (∏ i, b i * rangeNatDegree (F i) (a i) (b i)).natAbs) + C

def NumberFieldMvPolynomialCondition_150 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (G : MvPolynomial (Fin k) L), G ≠ 0 →
    ∃ G' : MvPolynomial (Fin k) ℚ, G' ≠ 0 ∧
      ∀ x : Fin k → ℚ, eval x G' ≠ 0 → eval (fun i => (x i : L)) G ≠ 0

def CharZeroIntermediateFieldCondition_13 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (x : ℚ), ht (x : L) = log (maxNumInProof_3 x : ℝ)

def PolynomialCastRingHomCondition_2 : Prop :=
  ∀ f g : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable →
    (g.map (Int.castRingHom ℚ)).Separable →
    ∃ (c : ℤ) (L : Type) (_ : Field L) (_ : NumberField L) (N : ℕ) (e : Fin N → L)
      (A B : Finset (Fin N)), InjectiveCondition_2 e ∧ A.card = f.natDegree ∧ B.card = g.natDegree ∧
      (∀ a ∈ A, Polynomial.aeval (e a) (f.comp (Polynomial.X - Polynomial.C c)) = 0) ∧
      (∀ a ∈ B, Polynomial.aeval (e a) (g.comp (Polynomial.X - Polynomial.C c)) = 0) ∧
      ∀ a b : ℤ, rangeNatDegree (f.comp (Polynomial.X - Polynomial.C c)) (a + c * b) b = rangeNatDegree f a b ∧
        rangeNatDegree (g.comp (Polynomial.X - Polynomial.C c)) (a + c * b) b = rangeNatDegree g a b

def EncardCondition_8 : Prop :=
  IdealMvPolynomialCondition_98 encardInProof_5 → NumberFieldInjOnCondition_2 → NumberFieldElimCondition → NumberFieldPolynomialCondition_29 →
    NumberFieldMvPolynomialCondition_150 → CharZeroIntermediateFieldCondition_13 → PolynomialCastRingHomCondition_2 → PolynomialCastRingHomCondition_3

def NaturalRadicalNatAbsCondition_2 : Prop :=
  ∀ u v : ℤ, u ≠ 0 → v ≠ 0 →
    naturalRadical (u * v).natAbs * Int.gcd u v ≤ (u * v).natAbs ∧
      naturalRadical (u * v).natAbs ≤ naturalRadical u.natAbs * naturalRadical v.natAbs ∧
      naturalRadical (u ^ 2).natAbs = naturalRadical u.natAbs ∧ naturalRadical u.natAbs ≤ u.natAbs

def PolynomialMonicCondition_15 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → ∃ C : ℝ, ∀ x y : ℚ,
    y ^ 2 = Polynomial.aeval x f → ∃ b w : ℤ, (x.den : ℤ) = b ^ 2 ∧
      rangeNatDegree f x.num x.den = w ^ 2 ∧ |((b * w : ℤ) : ℝ)| ≤ C * (maxNumInProof_3 x : ℝ) ^ 2

def SeparableCondition_9 : Prop :=
  PolynomialCastRingHomCondition_3 → NaturalRadicalNatAbsCondition_2 → PolynomialMonicCondition_15 → PolynomialMonicCondition_10

def PolynomialMonicCondition_13 : Prop :=
  ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 3 → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ P : (weierstrassCurve_25 f).toAffine.Point, ∃ C : ℝ, ∀ n : ℕ,
      log (maxNumInProof_3 (toAffinePoint_7 (n • P)) : ℝ) ≤ C * ((n : ℝ) ^ 2 + 1)

def SeparableCondition_13 : Prop :=
  PolynomialMonicCondition_10 → PolynomialMonicCondition_13 → PolynomialMonicCondition_12

def SeparableCondition_7 : Prop :=
  PolynomialCastRingHomCondition_3 → NaturalRadicalNatAbsCondition_2 → PolynomialMonicCondition_15 → PolynomialMonicCondition_14

def SeparableCondition_6 : Prop := PolynomialCastRingHomCondition_3 → NaturalRadicalNatAbsCondition_2 → MvPolynomialEvalCondition_36

def PolynomialNatDegreeCondition_23 : Prop :=
  ∀ (φ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ∀ α : ℤ, PolynomialAevalCondition_5 φ α →
    ∀ i : ℕ, 1 ≤ i →
      ((polynomialInProof_50 φ i - Polynomial.C α).map (Int.castRingHom ℚ)).Separable ∧
        (polynomialInProof_50 φ i - Polynomial.C α).natDegree = d ^ i

def PolynomialNatDegreeCondition_27 : Prop :=
  ∀ (φ : Polynomial ℤ) (d : ℕ), 2 ≤ d → φ.natDegree = d → ∀ x₀ : ℤ, ∃ C : ℝ, ∀ n : ℕ,
    log (max |(((polynomialInProof_50 φ n).eval x₀ : ℤ) : ℝ)| 1) ≤ C * (d : ℝ) ^ n

def SeparableCondition_11 : Prop :=
  PolynomialCastRingHomCondition_3 → NaturalRadicalNatAbsCondition_2 → PolynomialNatDegreeCondition_23 → PolynomialNatDegreeCondition_27 → PolynomialNatDegreeCondition_29

def SeparableCondition_10 : Prop := PolynomialCastRingHomCondition_3 → NaturalRadicalNatAbsCondition_2 → PolynomialCastRingHomCondition_4

end DefsAppendTheory

end Corollaries
