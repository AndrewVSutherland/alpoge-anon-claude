module
public import P.ArithmeticVariants.ParameterDependence.ArithmeticExplicitInequalities2
public import P.DiophantineApplications.CrossRatioHeights.MvPolynomialNumberFieldCondition
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.PairMvPolynomialCondition

@[expose] public section

namespace Arithmetic.SuperellipticCurves.ExplicitInequalitiesImpl

open MvPolynomial

def arithmeticExplicitInequalities_2 (Q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => arithmeticExplicitInequalities_2 Q j + Q (arithmeticExplicitInequalities_2 Q j) * (Q (arithmeticExplicitInequalities_2 Q j) + 1)

def arithmeticExplicitInequalities_23 (m r : ℕ) : ℕ := (2 ^ (r + 1) + 1) ^ ((r + 1) ^ m)

def arithmeticExplicitInequalities (m r : ℕ) : ℕ := arithmeticExplicitInequalities_23 m r * r

def arithmeticExplicitInequalities_17 (k n s e J : ℕ) : ℕ := (k + 3) * (n + 2) * (J + 1) + (k + 2) * (n + 2) + s + e

def arithmeticExplicitInequalities_54 (G : ℕ → ℕ) (k n s e J : ℕ) : ℕ := G (arithmeticExplicitInequalities_17 k n s e J) + e

def rangeInProof_24 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N k e K : ℕ) : ℕ :=
  let m := arithmeticExplicitInequalities_44 N k K + 1
  let J := arithmeticExplicitInequalities_46 N k
  let Q := fun s => G (arithmeticExplicitInequalities_17 k m s e J)
  B e (arithmeticExplicitInequalities_34 N k e K (∑ j ∈ Finset.range (k + 1), arithmeticExplicitInequalities_54 G k m (arithmeticExplicitInequalities_2 Q j) e J)) +
    ∑ j ∈ Finset.range (k + 1), arithmeticExplicitInequalities (k + 1 + m) (Q (arithmeticExplicitInequalities_2 Q j))

noncomputable section

open NumberField Height IsDedekindDomain Real Module Arithmetic.SuperellipticCurves Arithmetic.V.EffectiveForm

def CharZeroMvPolynomialCondition_67 : Prop :=
  ∀ (Q : ℕ → ℕ) (k : ℕ) (F : Type) [Field F] [CharZero F] (ρ : Fin (k + 1) → F), ρ 0 = 1 →
    ∃ j ≤ k, ∃ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
      (∀ b, Bounded (arithmeticExplicitInequalities_2 Q j) (E b)) ∧ AevalPderivCondition T E ρ ∧
        ∀ H : MvPolynomial T ℤ, Bounded (Q (arithmeticExplicitInequalities_2 Q j)) H → aeval (fun t : T => ρ t) H = 0 → H = 0

def MvPolynomialBoundedDegreeCondition_13 : Prop :=
  ∀ (k n r : ℕ) (F : Type) [Field F] (ρ : Fin (k + 1) → F) (T : Finset (Fin (k + 1))),
    (∀ H : MvPolynomial T ℤ, Bounded r H → aeval (fun t : T => ρ t) H = 0 → H = 0) →
    ∀ Y : Finset F, arithmeticExplicitInequalities (k + 1 + n) r < Y.card → ∃ x : Fin n → F, (∀ i, x i ∈ Y) ∧
      ∀ H : MvPolynomial (T ⊕ Fin n) ℤ, Bounded r H → aeval (Sum.elim (fun t : T => ρ t) x) H = 0 → H = 0

def NumberFieldFinrankCondition_307 (G : ℕ → ℕ) : Prop :=
  ∀ (k n s e J : ℕ) (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
    InjectiveAevalIdentityCondition ρ → ∀ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, Bounded s (E b)) → AevalPderivCondition T E ρ → ∀ x : Fin n → L, (∀ i, aevalIdentity_39 ρ (x i) ≠ 0) →
      (∃ H : MvPolynomial (T ⊕ Fin n) ℤ, H ≠ 0 ∧ Bounded (G (arithmeticExplicitInequalities_17 k n s e J)) H ∧
        aeval (Sum.elim (fun t : T => ρ t) x) H = 0) ∨
      ∑ i, logHeightAevalIdentity ρ (x i) ≤ normFinrank_2 (heightOneSpectrum_7 ρ ∪ ⋃ i, heightOneSpectrum_9 ρ (x i)) +
        1 / ((J : ℝ) + 1) * (∑ i, logHeight₁ (x i) + logHeightInProof_4 ρ) + log |(discr L : ℝ)| +
          arithmeticExplicitInequalities_54 G k n s e J

def ArithmeticCondition_667 : Prop := ∀ G : ℕ → ℕ, Arithmetic.V.EffectiveLogDerivatives.MvPolynomialCardCondition_7 G G → NumberFieldFinrankCondition_307 G

def ArithmeticExplicitInequalities_21 : Prop :=
  ∀ (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ), NumberFieldFinrankCondition_307 G → CharZeroMvPolynomialCondition_67 → MvPolynomialBoundedDegreeCondition_13 → HyperbolicNumberFieldCondition_2 →
    Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl.NumberFieldFinrankCondition_99 B → HyperbolicCondition_3 (rangeInProof_24 G B)

end

end Arithmetic.SuperellipticCurves.ExplicitInequalitiesImpl
