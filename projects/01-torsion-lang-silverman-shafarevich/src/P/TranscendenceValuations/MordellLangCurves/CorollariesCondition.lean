module
public import P.DiophantineApplications.AbcStatementSettings.NoVanishingSubsum

@[expose] public section

namespace Corollaries.DerivationIsFractionRingTheory

open AbcStatement MvPolynomial NumberField Height IsDedekindDomain Module

def CorollariesCondition_595 {m : ℕ} (x : Fin m → ℚ) : Prop :=
  ∑ i, x i = 1 ∧ ∀ T : Finset (Fin m), T.Nonempty → ∑ i ∈ T, x i ≠ 0

noncomputable def heightOneSpectrumValuation_26 {m : ℕ} (y : Fin (m + 1) → ℚ) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 ℚ))
    (_ : ∃ b, v.valuation ℚ (∏ c, y c) < v.valuation ℚ (y b) ^ (m + 1)),
    Real.log (Ideal.absNorm v.asIdeal)

def LogHeightConsCondition {m : ℕ} (s : Set (Fin m → ℚ)) : Prop :=
  ∃ κ c : ℝ, 0 ≤ κ ∧ ∀ x ∈ s, CorollariesCondition_595 x →
    logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤
      κ * heightOneSpectrumValuation_26 (Fin.cons 1 x : Fin (m + 1) → ℚ) + c

noncomputable def matrixInProof_80 {K : Type} [Field K] [CharZero K] {r m : ℕ}
    (D : Fin r → Derivation ℚ K K) (y : Fin m → K) (I : Fin r → Fin m) : K :=
  (Matrix.of fun i k => D k (y (I i)) / y (I i)).det

noncomputable def intermediateFieldInProof_29 {K : Type} [Field K] [CharZero K] {ι : Type} (f : ι → K) :
    IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range fun p : ι × ι => f p.1 / f p.2)

def RingHomKerCondition_5 {m : ℕ} (P : Ideal (MvPolynomial (Fin m) ℚ)) {K : Type} [Field K]
    [CharZero K] (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K) : Prop :=
  RingHom.ker ψ = P ∧ ∀ z : K, ∃ a b, ψ b ≠ 0 ∧ z = ψ a / ψ b

def IsNoetherianRingIdealCondition_3 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (k : Type) [Field k] (Pt : Type)
    (ev : Pt → R →+* k) (B : Set Pt → Prop), B ∅ → (∀ s t, s ⊆ t → B t → B s) →
    (∀ s t, B s → B t → B (s ∪ t)) →
    (∀ P : Ideal R, P.IsPrime → ∃ G ∉ P, B {x | (∀ p ∈ P, ev x p = 0) ∧ ev x G ≠ 0}) →
    B Set.univ

def CorollariesCondition_540 : Prop :=
  ∀ (m : ℕ) (s t : Set (Fin m → ℚ)), LogHeightConsCondition s → LogHeightConsCondition t → LogHeightConsCondition (s ∪ t)

def UnivConditionSuccCondition : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), 1 ≤ m → ∑ i, a i = 0 → NoVanishingSubsum a →
    a 0 ≠ 0 ∧ CorollariesCondition_595 fun j => -(a j.succ : ℚ) / a 0

def UnivGcdCondition_4 : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), a 0 ≠ 0 → Finset.univ.gcd a = 1 → ∀ i,
    Real.log |(a i : ℝ)| ≤ logHeight (Fin.cons 1 fun j => -(a j.succ : ℚ) / a 0 : Fin (m + 1) → ℚ)

def ConsSuccCondition : Prop :=
  ∀ (m : ℕ) (a : Fin (m + 1) → ℤ), (∀ i, a i ≠ 0) →
    heightOneSpectrumValuation_26 (Fin.cons 1 fun j => -(a j.succ : ℚ) / a 0 : Fin (m + 1) → ℚ) ≤
      Real.log (naturalRadical (∏ i, a i).natAbs)

def IdealMvPolynomialCondition_45 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)), P.IsPrime →
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K),
      RingHomKerCondition_5 P ψ

def IdealMvPolynomialCondition_49 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), RingHomKerCondition_5 P ψ →
    IntermediateField.adjoin ℚ (Set.range fun j => ψ (X j)) = ⊤

def IdealMvPolynomialCondition_71 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), RingHomKerCondition_5 P ψ →
    ∀ A : Subalgebra ℚ K, A.FG → ∃ G ∉ P, ∀ x : Fin m → ℚ, (∀ p ∈ P, eval x p = 0) →
      eval x G ≠ 0 → ∃ φ : A →ₐ[ℚ] ℚ, ∀ p (hp : ψ p ∈ A), φ ⟨ψ p, hp⟩ = eval x p

def IdealMvPolynomialCondition_103 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), RingHomKerCondition_5 P ψ →
    ∀ (ι : Type) [Fintype ι] (f : ι → K), ∃ (num : ι → MvPolynomial (Fin m) ℚ)
      (den : MvPolynomial (Fin m) ℚ), den ∉ P ∧ ∀ i, ψ (num i) = f i * ψ den

def PairDegCondition : Prop :=
  ∀ (Q : Pair) (y : Fin (Q.M + 1) → ℚ), (∀ j, Q.g j = ∏ c, X c) → (∀ j, Q.deg j = Q.M + 1) →
    Nonempty (Fin Q.r) → Q.heightOneSpectrumValuation y = heightOneSpectrumValuation_26 y

def PairMatrixDetCondition : Prop :=
  ∀ (Q : Pair), (∀ j, Q.g j = ∏ c, X c) → ∀ w : Fin Q.n → Fin (Q.M + 1),
    Q.AevalConditionMatrixDetCondition 1 0 (Q.matrixDet fun i => Q.x (w i))

def IdealMvPolynomialCondition_89 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), RingHomKerCondition_5 P ψ → (∀ j, X j ∉ P) →
    ∀ (r : ℕ) (aevalEqPolynomial : Basis (Fin r) K (Derivation ℚ K K))
      (num : (Fin r → Fin m) → MvPolynomial (Fin m) ℚ) (den : MvPolynomial (Fin m) ℚ),
      den ∉ P → (∀ I, ψ (num I) = matrixInProof_80 aevalEqPolynomial (fun j => ψ (X j)) I * ψ den) →
      ∀ ε > (0 : ℝ), ∃ G ∉ P, ∃ C : ℝ, ∀ x : Fin m → ℚ, (∀ p ∈ P, eval x p = 0) →
        eval x G ≠ 0 → logHeight (fun I => eval x (num I)) ≤
          heightOneSpectrumValuation_26 (Fin.cons 1 x : Fin (m + 1) → ℚ) +
            ε * logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) + C

def PairConditionCondition_15 : Prop := PairCondition_2 → IdealMvPolynomialCondition_89

def CorollariesCondition_547 : Prop :=
  IdealMvPolynomialCondition_49 → IdealMvPolynomialCondition_71 → PairDegCondition → PairMatrixDetCondition →
    PairConditionCondition_15

def CharZeroDerivationCondition_19 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (s : Set K), (∀ a ∈ s, D a = 0) →
    ∀ z ∈ IntermediateField.adjoin ℚ s, D z = 0

def CharZeroIntermediateFieldCondition_63 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Finset K),
    IntermediateField.adjoin ℚ (s : Set K) = ⊤ → FiniteDimensional K (Derivation ℚ K K)

def CorollariesCondition_538 : Prop :=
  CharZeroDerivationCondition_19 → CharZeroIntermediateFieldCondition_63

def MatrixLinearIndependentCondition_7 : Prop :=
  ∀ (K : Type) [Field K] (m r : ℕ) (M : Matrix (Fin m) (Fin r) K), LinearIndependent K M.transpose →
    ∃ I : Fin r → Fin m, (M.submatrix I id).det ≠ 0

def CharZeroBasisCondition_4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (aevalEqPolynomial : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → (∀ j, y j ≠ 0) →
    ∃ I : Fin r → Fin m, matrixInProof_80 aevalEqPolynomial y I ≠ 0 ∧ ∃ del : Basis (Fin r) K (Derivation ℚ K K),
      ∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0

def CorollariesCondition_629 : Prop :=
  CharZeroDerivationCondition_19 → MatrixLinearIndependentCondition_7 → CharZeroBasisCondition_4

def CharZeroBasisCondition_5 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (aevalEqPolynomial : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K) (I : Fin r → Fin m) (del : Fin r → Derivation ℚ K K), (∀ j, y j ≠ 0) →
    matrixInProof_80 aevalEqPolynomial y I ≠ 0 → (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) →
    ∀ k j, del k (y j) / y j = matrixInProof_80 aevalEqPolynomial y (Function.update I k j) / matrixInProof_80 aevalEqPolynomial y I

def CharZeroDelCondition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K) (I : Fin r → Fin m)
    (del : Basis (Fin r) K (Derivation ℚ K K)), (∀ j, y j ≠ 0) →
    (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) → ∀ k k', ⁅del k, del k'⁆ = 0

def IsDomainIsFractionRingCondition_5 : Prop :=
  ∀ (E A L : Type) [Field E] [CommRing A] [IsDomain A] [Algebra E A] [Field L] [Algebra A L]
    [Algebra E L] [IsScalarTower E A L] [IsFractionRing A L] (D : Derivation E A A),
    ∃ D' : Derivation E L L, ∀ a, D' (algebraMap A L a) = algebraMap A L (D a)

def CharZeroFiniteDimensionalCondition_16 : Prop :=
  ∀ (E F L : Type) [Field E] [Field F] [Field L] [CharZero F] [Algebra E F] [Algebra F L]
    [Algebra E L] [IsScalarTower E F L] [FiniteDimensional F L] (D : Derivation E F F),
    ∃ D' : Derivation E L L, ∀ a, D' (algebraMap F L a) = algebraMap F L (D a)

def CharZeroIntermediateFieldCondition_57 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s : Finset K),
    IntermediateField.adjoin ℚ (s : Set K) = ⊤ → ∀ E : IntermediateField ℚ K,
      ¬ Algebra.IsAlgebraic E K → ∃ D : Derivation ℚ K K, D ≠ 0 ∧ ∀ e ∈ E, D e = 0

def CorollariesCondition_616 : Prop :=
  IsDomainIsFractionRingCondition_5 → CharZeroFiniteDimensionalCondition_16 → CharZeroIntermediateFieldCondition_57

def CharZeroDelCondition_4 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K)
    (del : Fin r → Derivation ℚ K K), (∀ j, y j ≠ 0) → (∀ k k', ⁅del k, del k'⁆ = 0) →
    ∀ c c' : Fin r → K, (∀ k j, ∑ i, c i * del i (del k (y j) / y j) = 0) →
      (∀ k j, ∑ i, c' i * del i (del k (y j) / y j) = 0) →
      ∀ k j, ∑ i, (∑ i', c' i' * del i' (c i)) * del i (del k (y j) / y j) = 0

def CharZeroDelCondition_2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (del : Fin r → Derivation ℚ K K)
    (W : Submodule K (Fin r → K)), W ≠ ⊥ →
    (∀ c ∈ W, ∀ c' ∈ W, (fun i => ∑ i', c' i' * del i' (c i)) ∈ W) →
    ∃ c ∈ W, (∃ k, c k = 1) ∧ ∀ i, ∑ i', c i' * del i' (c i) = 0

def UnivFilterCondition_9 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (m : ℕ) (w z : Fin m → K),
    (∀ t : ℕ, 1 ≤ t → ∑ j, w j ^ t * z j = 0) →
    ∀ v : K, v ≠ 0 → ∑ j ∈ Finset.univ.filter (fun j => w j = v), z j = 0

def CharZeroDelCondition_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (y : Fin m → K)
    (del : Fin r → Derivation ℚ K K) (I : Fin r → Fin m), (∀ j, y j ≠ 0) →
    (∀ k k', ⁅del k, del k'⁆ = 0) →
    (∀ k k', del k (y (I k')) = if k = k' then y (I k') else 0) → ∑ j, y j = 1 →
    ∀ c : Fin r → K, c ≠ 0 → (∀ k j, ∑ i, c i * del i (del k (y j) / y j) = 0) →
      ∃ T : Finset (Fin m), T.Nonempty ∧ ∑ j ∈ T, y j = 0

def CorollariesCondition_565 : Prop :=
  CharZeroDelCondition_4 → CharZeroDelCondition_2 → UnivFilterCondition_9 → CharZeroDelCondition_3

def CharZeroBasisCondition_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (m r : ℕ) (aevalEqPolynomial : Basis (Fin r) K (Derivation ℚ K K))
    (y : Fin m → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → ∑ j, y j = 1 →
    (∀ T : Finset (Fin m), T.Nonempty → ∑ j ∈ T, y j ≠ 0) →
    (∃ I, matrixInProof_80 aevalEqPolynomial y I ≠ 0) ∧ Algebra.IsAlgebraic (intermediateFieldInProof_29 (matrixInProof_80 aevalEqPolynomial y)) K

def CorollariesCondition_635 : Prop :=
  CharZeroBasisCondition_4 → CharZeroBasisCondition_5 → CharZeroDelCondition → CharZeroIntermediateFieldCondition_57 → CharZeroDelCondition_3 →
    CharZeroBasisCondition_3

def CharZeroIsAlgebraicCondition_8 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι] (f : ι → K) (i₀ : ι),
    f i₀ ≠ 0 → Algebra.IsAlgebraic (intermediateFieldInProof_29 f) K → ∀ z : K,
      ∃ (e d : ℕ) (A : Fin (d + 1) → MvPolynomial ι ℚ), (∀ t, (A t).IsHomogeneous e) ∧
        ∑ t, aeval f (A t) * z ^ (t : ℕ) = 0 ∧ aeval f (A (Fin.last d)) ≠ 0

def LastLogHeightCondition : Prop :=
  ∀ (d : ℕ) (c : Fin (d + 1) → ℚ) (z : ℚ), c (Fin.last d) ≠ 0 →
    ∑ t, c t * z ^ (t : ℕ) = 0 → logHeight₁ z ≤ logHeight c

def LogHeightConsCondition_2 : Prop :=
  ∀ (m : ℕ) (x : Fin m → ℚ),
    logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤ ∑ j, logHeight₁ (x j)

def SpaceAnalyticOnNhdCondition : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)) (K : Type) [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K), RingHomKerCondition_5 P ψ →
    ∀ (ι : Type) [Fintype ι] (f : ι → K) (i₀ : ι), f i₀ ≠ 0 →
      Algebra.IsAlgebraic (intermediateFieldInProof_29 f) K →
      ∀ (num : ι → MvPolynomial (Fin m) ℚ) (den : MvPolynomial (Fin m) ℚ), den ∉ P →
        (∀ i, ψ (num i) = f i * ψ den) → ∃ (e : ℕ) (C : ℝ), ∃ G ∉ P, ∀ x : Fin m → ℚ,
          (∀ p ∈ P, eval x p = 0) → eval x G ≠ 0 →
            logHeight (Fin.cons 1 x : Fin (m + 1) → ℚ) ≤
              e * logHeight (fun i => eval x (num i)) + C

def ArithmeticCondition_35 : Prop := CharZeroIsAlgebraicCondition_8 → LastLogHeightCondition → LogHeightConsCondition_2 → SpaceAnalyticOnNhdCondition

def IdealMvPolynomialCondition_35 : Prop :=
  ∀ (m : ℕ) (P : Ideal (MvPolynomial (Fin m) ℚ)), P.IsPrime →
    ∃ G ∉ P, LogHeightConsCondition {x | (∀ p ∈ P, eval x p = 0) ∧ eval x G ≠ 0}

def IsSquareCondition_4 : Prop := PairCondition_2 → IdealMvPolynomialCondition_35

def CorollariesCondition_568 : Prop :=
  IdealMvPolynomialCondition_45 → IdealMvPolynomialCondition_49 → CharZeroIntermediateFieldCondition_63 →
    CharZeroBasisCondition_3 → IdealMvPolynomialCondition_103 → PairConditionCondition_15 → SpaceAnalyticOnNhdCondition → IsSquareCondition_4

def CorollariesCondition_517 : Prop :=
  IsNoetherianRingIdealCondition_3 → CorollariesCondition_540 → UnivConditionSuccCondition → UnivGcdCondition_4 → ConsSuccCondition →
    IsSquareCondition_4 → PairConditionCondition_3

end Corollaries.DerivationIsFractionRingTheory
