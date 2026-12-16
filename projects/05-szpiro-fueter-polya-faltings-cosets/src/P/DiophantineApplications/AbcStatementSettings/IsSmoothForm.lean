module
public import P.DiophantineApplications.AbcStatementSettings.Pair

@[expose] public section

noncomputable section

namespace Corollaries.SubmoduleConditionDetCondition

open AbcStatement MvPolynomial

def FractionRingMvPolynomialCarrier_6 (m : ℕ) : Type := FractionRing (MvPolynomial (Fin m) ℚ)

instance (m : ℕ) : Field (FractionRingMvPolynomialCarrier_6 m) := inferInstanceAs (Field (FractionRing _))

instance (m : ℕ) : Algebra (MvPolynomial (Fin m) ℚ) (FractionRingMvPolynomialCarrier_6 m) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance (m : ℕ) : IsFractionRing (MvPolynomial (Fin m) ℚ) (FractionRingMvPolynomialCarrier_6 m) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance (m : ℕ) : CharZero (FractionRingMvPolynomialCarrier_6 m) :=
  (RingHom.charZero_iff (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) (FractionRingMvPolynomialCarrier_6 m))).1
    inferInstance

def consAlgebraMap (m : ℕ) : Fin (m + 1) → FractionRingMvPolynomialCarrier_6 m :=
  Fin.cons 1 fun i => algebraMap (MvPolynomial (Fin m) ℚ) (FractionRingMvPolynomialCarrier_6 m) (X i)

def IsSmoothFormImpl {n : ℕ} (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ x : Fin n → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i F) = 0) → x = 0

theorem valueNeZero_559 (m : ℕ) (b : Fin (m + 1)) : consAlgebraMap m b ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [consAlgebraMap]
  · simp only [consAlgebraMap, Fin.cons_succ, ne_eq]
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact X_ne_zero i

def pairInProof_25 (m N : ℕ)
    (aevalEqPolynomial : Module.Basis (Fin m) (FractionRingMvPolynomialCarrier_6 m) (Derivation ℚ (FractionRingMvPolynomialCarrier_6 m) (FractionRingMvPolynomialCarrier_6 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (consAlgebraMap m)) = ⊤)
    (hprop : aeval (consAlgebraMap m) F ≠ 0) : Pair where
  K := FractionRingMvPolynomialCarrier_6 m
  M := m
  x := consAlgebraMap m
  x_zero := rfl
  x_ne := valueNeZero_559 m
  hIntermediateFieldEqTop := hadj
  n := m
  aevalEqPolynomial := aevalEqPolynomial
  r := 1
  g := fun _ => F
  deg := fun _ => N
  homogeneous := fun _ => hF
  proper := ⟨0, hprop⟩

def modularFormInProof_2 (m e : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ) (i : Fin (m + 1)) :
    FractionRingMvPolynomialCarrier_6 m :=
  consAlgebraMap m i ^ e / aeval (consAlgebraMap m) F

def mvPolynomialDomain (P : Pair) (b : Fin (P.M + 1)) (G : MvPolynomial (Fin (P.M + 1)) ℤ) : P.chart b :=
  aeval (fun i => (⟨P.x i / P.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : P.chart b)) G

def MvPolynomialIsHomogeneousCondition_63 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → IsSmoothFormImpl F →
    ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∃ c > (0 : ℝ), ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → eval x F ≠ 0 → eval x G ≠ 0 →
        c * ((⨆ i, |x i| : ℤ) : ℝ) ^ ((N : ℝ) - n - ε) ≤ (naturalRadical (eval x F).natAbs : ℝ)

def MvPolynomialIsHomogeneousCondition_98 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → IsSmoothFormImpl F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → (eval x F = 1 ∨ eval x F = -1) → eval x G = 0

def PairConditionCondition_25 : Prop := PairCondition_2 → MvPolynomialIsHomogeneousCondition_63

def PairConditionCondition_29 : Prop := PairCondition_2 → MvPolynomialIsHomogeneousCondition_98

def BasisDerivationCondition_6 : Prop :=
  ∀ m : ℕ, ∃ aevalEqPolynomial : Module.Basis (Fin m) (FractionRingMvPolynomialCarrier_6 m)
      (Derivation ℚ (FractionRingMvPolynomialCarrier_6 m) (FractionRingMvPolynomialCarrier_6 m)),
    ∀ i j : Fin m, aevalEqPolynomial j (consAlgebraMap m i.succ) = if i = j then 1 else 0

def IntermediateFieldAdjoinCondition_19 : Prop :=
  ∀ m : ℕ, IntermediateField.adjoin ℚ (Set.range (consAlgebraMap m)) = ⊤

def MvPolynomialIsHomogeneousCondition_85 : Prop :=
  ∀ (m N : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ), F.IsHomogeneous N → F ≠ 0 →
    aeval (consAlgebraMap m) F ≠ 0

def BasisDerivationCondition_5 : Prop :=
  ∀ (m : ℕ) (aevalEqPolynomial : Module.Basis (Fin m) (FractionRingMvPolynomialCarrier_6 m)
      (Derivation ℚ (FractionRingMvPolynomialCarrier_6 m) (FractionRingMvPolynomialCarrier_6 m))),
    (∀ i j : Fin m, aevalEqPolynomial j (consAlgebraMap m i.succ) = if i = j then 1 else 0) → ∀ b : Fin (m + 1),
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        (Matrix.of fun l k => aevalEqPolynomial k (consAlgebraMap m (b.succAbove l) / consAlgebraMap m b)).det =
          s * (consAlgebraMap m b)⁻¹ ^ (m + 1)

def DerivationMvPolynomialCondition_5 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] (m : ℕ) (D : Fin m → Derivation ℚ K K) (t : Fin m → K)
    (P : Fin m → MvPolynomial (Fin m) ℚ), (∀ i, aeval t (P i) ≠ 0) →
      (Matrix.of fun i k => D k (aeval t (P i)) / aeval t (P i)).det =
        aeval t (Matrix.of fun i l => pderiv l (P i)).det *
          (Matrix.of fun l k => D k (t l)).det / ∏ i, aeval t (P i)

def BasisDerivationCondition_7 : Prop :=
  ∀ (m N : ℕ) (aevalEqPolynomial : Module.Basis (Fin m) (FractionRingMvPolynomialCarrier_6 m)
      (Derivation ℚ (FractionRingMvPolynomialCarrier_6 m) (FractionRingMvPolynomialCarrier_6 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (consAlgebraMap m)) = ⊤)
    (hprop : aeval (consAlgebraMap m) F ≠ 0), IsSmoothFormImpl F →
    ∀ (b : Fin (m + 1)) (q : PrimeSpectrum ((pairInProof_25 m N aevalEqPolynomial F hF hadj hprop).chart b)),
      mvPolynomialDomain _ b F ∈ q.asIdeal →
        ∃ l : Fin m, mvPolynomialDomain _ b (pderiv (b.succAbove l) F) ∉ q.asIdeal

def BasisDerivationCondition_3 : Prop :=
  ∀ (m N : ℕ) (aevalEqPolynomial : Module.Basis (Fin m) (FractionRingMvPolynomialCarrier_6 m)
      (Derivation ℚ (FractionRingMvPolynomialCarrier_6 m) (FractionRingMvPolynomialCarrier_6 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (consAlgebraMap m)) = ⊤)
    (hprop : aeval (consAlgebraMap m) F ≠ 0),
    (∀ i j : Fin m, aevalEqPolynomial j (consAlgebraMap m i.succ) = if i = j then 1 else 0) → IsSmoothFormImpl F →
      m + 1 ≤ N → ∀ i : Fin (m + 1),
        (pairInProof_25 m N aevalEqPolynomial F hF hadj hprop).AevalConditionMatrixDetCondition 1 0 (modularFormInProof_2 m (N - (m + 1)) F i)

def CorollariesCondition_535 : Prop :=
  BasisDerivationCondition_5 → DerivationMvPolynomialCondition_5 → BasisDerivationCondition_7 → BasisDerivationCondition_3

def SubalgebraMvPolynomialCondition_10 : Prop :=
  ∀ (m : ℕ) (A : Subalgebra ℚ (FractionRingMvPolynomialCarrier_6 m)), A.FG →
    ∃ (G : MvPolynomial (Fin (m + 1)) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ y : Fin (m + 1) → ℤ, eval y G ≠ 0 → y 0 ≠ 0 ∧ ∃ φ : A →ₐ[ℚ] ℚ,
        ∀ (i : Fin m) (h : consAlgebraMap m i.succ ∈ A), φ ⟨_, h⟩ = (y i.succ : ℚ) / y 0

def BasisDerivationCondition_4 : Prop :=
  ∀ (m N : ℕ) (aevalEqPolynomial : Module.Basis (Fin m) (FractionRingMvPolynomialCarrier_6 m)
      (Derivation ℚ (FractionRingMvPolynomialCarrier_6 m) (FractionRingMvPolynomialCarrier_6 m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (consAlgebraMap m)) = ⊤)
    (hprop : aeval (consAlgebraMap m) F ≠ 0) (y : Fin (m + 1) → ℤ),
    Finset.univ.gcd y = 1 → y 0 ≠ 0 → eval y F ≠ 0 →
      (pairInProof_25 m N aevalEqPolynomial F hF hadj hprop).heightOneSpectrumValuation (F := ℚ)
          (fun i => (y i : ℚ) / y 0) = Real.log (naturalRadical (eval y F).natAbs)

def UnivGcdCondition_11 : Prop :=
  ∀ (n e : ℕ) (y : Fin (n + 1) → ℤ) (s : ℚ), Finset.univ.gcd y = 1 → y 0 ≠ 0 → s ≠ 0 →
    Height.logHeight (fun i => ((y i : ℚ) / y 0) ^ e * s) = e * Real.log ((⨆ i, |y i| : ℤ) : ℝ)

def PairConditionCondition_26 : Prop :=
  PairCondition_2 → BasisDerivationCondition_6 → IntermediateFieldAdjoinCondition_19 → MvPolynomialIsHomogeneousCondition_85 →
    BasisDerivationCondition_3 → SubalgebraMvPolynomialCondition_10 → BasisDerivationCondition_4 → UnivGcdCondition_11 →
      MvPolynomialIsHomogeneousCondition_63

def CorollariesCondition_572 : Prop := MvPolynomialIsHomogeneousCondition_63 → MvPolynomialIsHomogeneousCondition_98

end Corollaries.SubmoduleConditionDetCondition
