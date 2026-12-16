import P.DiophantineApplications.PolynomialValueRadicals.Count

noncomputable section

namespace Arithmetic.LevelSeven.Field

open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.ExplicitInequalitiesImpl IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers

namespace PolynomialCertificates

def IsIntegralPolynomialCondition {L : Type} [Field L] [Algebra ℂ L] (x e : L) : Prop :=
  @IsIntegral (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra e

def MvPolynomialTotalDegreeCondition_54 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (B : ℕ) (e : L) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℂ, P.totalDegree ≤ B ∧ aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e

def BoundRangePolynomialCondition (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y e : L) : Prop :=
  MvPolynomialTotalDegreeCondition_54 n f x y (boundRange n) e ∧ ∃ r : Fin n → Polynomial ℂ, (∀ j, (r j).natDegree ≤ boundRange n) ∧
    e ^ n + ∑ j, Polynomial.aeval x (r j) * e ^ (j : ℕ) = 0

def PolynomialAevalCondition_4 (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y ϖ : L)
    (ε : Fin 4 → Fin 7 → L) : Prop :=
  ∃ (γ η : L) (E : Fin 4 → Fin 7 → Fin 4 → L), BoundRangePolynomialCondition n f x y γ ∧ BoundRangePolynomialCondition n f x y η ∧
    (∀ i a j, BoundRangePolynomialCondition n f x y (E i a j)) ∧ ϖ ^ n = Polynomial.aeval x f * γ ∧
    ∑ i, ∑ a, ε i a = 1 + Polynomial.aeval x f * η ∧
    ∀ i a, a ≠ 0 → ε i a * natDegreeNeEval c 1 x y i = ϖ * E i a 0 + Polynomial.aeval x f * E i a 1 ∧
      ε i a * ϖ ^ (a : ℕ) = natDegreeNeEval c 1 x y i * E i a 2 + Polynomial.aeval x f ^ 7 * E i a 3

def MvPolynomialPolynomialCondition_12 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y ϖ : L) (ε : Fin 4 → Fin 7 → L) :
    Prop :=
  ∃ (A U : MvPolynomial (Fin 2) ℂ) (r : Polynomial ℂ) (E : Fin 4 → Fin 7 → Fin 2 → L),
    (∀ i a j, BoundRangePolynomialCondition n f x y (E i a j)) ∧ A.totalDegree ≤ boundRange n ∧ U.totalDegree ≤ boundRange n ∧
    A.totalDegree + 2 * boundRangeBound_2 n < boundRangeBound_2 n * f.natDegree ∧ r.Monic ∧ r.natDegree ≤ boundRange n ∧
    aeval ![x, y] U * aeval ![x, y] A = Polynomial.aeval x r ∧
    ∀ i a, ε i a * aeval ![x, y] A = ϖ ^ (boundRangeBound_2 n / finInf a) * E i a 0 + Polynomial.aeval x f ^ boundRangeBound_2 n * E i a 1

def MultiplicativeCondition (n : ℕ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) :
    Prop :=
  ∃ (ϖ : L) (ε : Fin 4 → Fin 7 → L), BoundRangePolynomialCondition n f x y ϖ ∧ (∀ i a, BoundRangePolynomialCondition n f x y (ε i a)) ∧
    PolynomialAevalCondition_4 n c f x y ϖ ε ∧ MvPolynomialPolynomialCondition_12 n f x y ϖ ε

def MvPolynomialAevalCondition_44 (Φ : MvPolynomial (Fin 2) ℂ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℂ, aeval ![x, y] P = 0 → Φ ∣ P

def MvPolynomialSupportCondition_9 (n : ℕ) (Φ : MvPolynomial (Fin 2) ℂ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L]
    (x y : L) : Prop :=
  ∀ e, IsIntegralPolynomialCondition x e → ∃ P : MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < Φ.totalDegree) ∧
    aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e

def NumberFieldFinrankCondition_12 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e, IsIntegralPolynomialCondition x e → ∀ m : ℕ, ∃ e' w, IsIntegralPolynomialCondition x e' ∧ IsIntegralPolynomialCondition x w ∧ e = e' + Polynomial.aeval x f ^ m * w ∧
    MvPolynomialTotalDegreeCondition_54 n f x y ((m + 2 * n ^ 2) * f.natDegree + n) e'

def PolynomialMvPolynomialCondition_38 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e, IsIntegralPolynomialCondition x e → ∀ (G : Polynomial ℂ) (Q : MvPolynomial (Fin 2) ℂ) (B : ℕ), G ≠ 0 → Q.totalDegree ≤ B →
    aeval ![x, y] Q = Polynomial.aeval x G * (Polynomial.aeval x f ^ (2 * n ^ 2) * e) → MvPolynomialTotalDegreeCondition_54 n f x y B e

def MatrixConditionQuantitativeCondition (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ e (D : ℕ), IsIntegralPolynomialCondition x e → MvPolynomialTotalDegreeCondition_54 n f x y D e → n * (D + n) ≤ boundRange n → BoundRangePolynomialCondition n f x y e

def MvPolynomialAevalCondition_39 (n : ℕ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) : Prop :=
  ∀ A : MvPolynomial (Fin 2) ℂ, aeval ![x, y] A ≠ 0 → ∃ (U : MvPolynomial (Fin 2) ℂ) (r : Polynomial ℂ),
    r.Monic ∧ aeval ![x, y] U * aeval ![x, y] A = Polynomial.aeval x r ∧
    U.totalDegree ≤ 2 * n * (A.totalDegree + n) ∧ r.natDegree ≤ n * (A.totalDegree + n)

def subgroupInProof_10 (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L) (T : Finset (Valuation L Γ)) : Prop :=
  ∀ v, v ∈ T ↔ PlaceImpl ℂ v ∧ (∃ t, primrecSucc (v t) = 1) ∧ v (Polynomial.aeval x f) < 1

def InjOnRangeBoundCondition (c : Fin 4 → Fin 3 → ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ))
    (cl : Valuation L Γ → Fin 4 × Fin 7) : Prop :=
  ∀ v ∈ T, ((cl v).2 = 0 ∨ primrecSucc (v (natDegreeNeEval c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin 2 → L,
    (∀ j, v (g j) ≤ 1) → ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1

def PrimrecSuccPolynomialCondition_2 (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L) (T : Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w : L, IsIntegralPolynomialCondition x u → IsIntegralPolynomialCondition x w → ∀ m : ℕ, (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ primrecSucc (v w) ≤ primrecSucc (v u)) ∨
    (m : ℤ) * primrecSucc (v (Polynomial.aeval x f)) ≤ primrecSucc (v u)) →
    ∃ b c, IsIntegralPolynomialCondition x b ∧ IsIntegralPolynomialCondition x c ∧ u = w * b + Polynomial.aeval x f ^ m * c

def PrimrecSuccPolynomialCondition (Φ : MvPolynomial (Fin 2) ℂ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x : L)
    (T : Finset (Valuation L Γ)) : Prop :=
  (∀ v ∈ T, ∀ e, IsIntegralPolynomialCondition x e → v e ≤ 1) ∧ (∀ v ∈ T, primrecSucc (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
  ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
    ∃ e, IsIntegralPolynomialCondition x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ primrecSucc (v (e - τ v))

def IdealCardCondition (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ))
    (cl : Valuation L Γ → Fin 4 × Fin 7) : Prop :=
  ∃ A : MvPolynomial (Fin 2) ℂ, A.totalDegree + 2 * boundRangeBound_2 n < boundRangeBound_2 n * f.natDegree ∧ aeval ![x, y] A ≠ 0 ∧
    ∀ v ∈ T, ((boundRangeBound_2 n / finInf (cl v).2 : ℕ) : ℤ) ≤ primrecSucc (v (aeval ![x, y] A))

def WMembershipPrimrecSuccCondition (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L) (T : Finset (Valuation L Γ)) :
    Prop :=
  ∀ u w : L, IsIntegralPolynomialCondition x u → IsIntegralPolynomialCondition x w → ∀ m IntermediateFieldUnfoldInlCondition wMembership_2 : ℕ, MvPolynomialTotalDegreeCondition_54 n f x y IntermediateFieldUnfoldInlCondition u → MvPolynomialTotalDegreeCondition_54 n f x y wMembership_2 w → m ≤ boundRangeBound_2 n →
    IntermediateFieldUnfoldInlCondition + wMembership_2 ≤ 10 ^ 5 * n ^ 6 → (∀ v ∈ T, u = 0 ∨ (w ≠ 0 ∧ primrecSucc (v w) ≤ primrecSucc (v u)) ∨
      (m : ℤ) * primrecSucc (v (Polynomial.aeval x f)) ≤ primrecSucc (v u)) →
    ∃ b c, BoundRangePolynomialCondition n f x y b ∧ BoundRangePolynomialCondition n f x y c ∧ u = w * b + Polynomial.aeval x f ^ m * c

def PrimrecSuccCondition_5 (n : ℕ) (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (T : Finset (Valuation L Γ)) (cl : Valuation L Γ → Fin 4 × Fin 7) (ϖ : L) (ε : Fin 4 → Fin 7 → L) : Prop :=
  IsIntegralPolynomialCondition x ϖ ∧ MvPolynomialTotalDegreeCondition_54 n f x y (30 * n ^ 4) ϖ ∧ BoundRangePolynomialCondition n f x y ϖ ∧
  (∀ i a, IsIntegralPolynomialCondition x (ε i a) ∧ MvPolynomialTotalDegreeCondition_54 n f x y (1600 * n ^ 4) (ε i a) ∧ BoundRangePolynomialCondition n f x y (ε i a)) ∧
  ∀ v ∈ T, primrecSucc (v ϖ) = 1 ∧ ∀ i a, (cl v = (i, a) → ε i a = 1 ∨ (boundRangeBound_2 n : ℤ) ≤ primrecSucc (v (ε i a - 1))) ∧
    (cl v ≠ (i, a) → ε i a = 0 ∨ (boundRangeBound_2 n : ℤ) ≤ primrecSucc (v (ε i a)))

theorem sumEqAdd_21 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

theorem aevalEqSupport_20 {R L : Type} [CommRing R] [Field L] [Algebra R L] (x y : L)
    (Q : MvPolynomial (Fin 2) R) :
    aeval ![x, y] Q = ∑ s ∈ Q.support, algebraMap R L (Q.coeff s) * (x ^ (s 0) * y ^ (s 1)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp [Fin.prod_univ_two]

theorem addLeTotalDegree_4 {R : Type} [CommSemiring R] (Q : MvPolynomial (Fin 2) R)
    (s : Fin 2 →₀ ℕ) (hs : s ∈ Q.support) : s 0 + s 1 ≤ Q.totalDegree := by
  have := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem uEqAdd {R : Type} [CommRing R] [IsDedekindDomain R] {u w g : R} (hu : u ≠ 0)
    (hg : g ≠ 0) (h : ∀ P : IsDedekindDomain.HeightOneSpectrum R, g ∈ P.asIdeal →
      (w ≠ 0 ∧ multiplicity P.asIdeal (Ideal.span {w}) ≤ multiplicity P.asIdeal (Ideal.span {u})) ∨
      multiplicity P.asIdeal (Ideal.span {g}) ≤ multiplicity P.asIdeal (Ideal.span {u})) :
    ∃ b c, u = w * b + g * c := by
  have hgs : Ideal.span {g} ≠ ⊥ := by simpa using hg
  have hus : Ideal.span {u} ≠ ⊥ := by simpa using hu
  have hI : Ideal.span {w} ⊔ Ideal.span {g} ≠ ⊥ := ne_bot_of_le_ne_bot hgs le_sup_right
  have hdvd : Ideal.span {w} ⊔ Ideal.span {g} ∣ Ideal.span {u} := by
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hus,
      Multiset.le_iff_count]
    intro K
    by_cases hK : K ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {w} ⊔ Ideal.span {g})
    · have hpr : Prime K := UniqueFactorizationMonoid.prime_of_normalized_factor K hK
      have hKneImpl : K ≠ ⊥ := hpr.ne_zero
      let P : IsDedekindDomain.HeightOneSpectrum R := ⟨K, Ideal.isPrime_of_prime hpr, hKneImpl⟩
      change Multiset.count P.asIdeal _ ≤ Multiset.count P.asIdeal _
      rw [P.count_normalizedFactors_eq_multiplicity hI,
        P.count_normalizedFactors_eq_multiplicity hus]
      have hMultiplicityLeOfIdealGeIdentity := P.multiplicity_le_of_ideal_ge
        (le_sup_right : Ideal.span {g} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hgs
      by_cases hgPImpl : g ∈ P.asIdeal
      · rcases h P hgPImpl with ⟨hw, hwu⟩ | hgu
        · have hws : Ideal.span {w} ≠ ⊥ := by simpa using hw
          exact (P.multiplicity_le_of_ideal_ge
            (le_sup_left : Ideal.span {w} ≤ Ideal.span {w} ⊔ Ideal.span {g}) hws).trans hwu
        · exact hMultiplicityLeOfIdealGeIdentity.trans hgu
      · have h0 : multiplicity P.asIdeal (Ideal.span {g}) = 0 := by
          refine multiplicity_eq_zero_of_not_dvd ?_
          rw [Ideal.dvd_span_singleton]
          exact hgPImpl
        omega
    · rw [Multiset.count_eq_zero.mpr hK]
      exact Nat.zero_le _
  have hmem : u ∈ Ideal.span {w} ⊔ Ideal.span {g} :=
    Ideal.le_of_dvd hdvd (Ideal.mem_span_singleton_self u)
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨b, c, by rw [← hyz]; ring⟩

def toFunToLex_7 : ℤ →+ ℝ ×ₗ ℤ where
  toFun k := toLex (0, k)
  map_zero' := rfl
  map_add' a b := by
    rw [← toLex_add, Prod.mk_add_mk, add_zero]

def withZeroMultiplicative_6 : WithZero (Multiplicative ℤ) →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative toFunToLex_7)

theorem withZeroEqMultiplicative_2 (k : ℤ) :
    withZeroMultiplicative_6 (WithZero.exp k) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem primrecSuccEqWithZero (k : ℤ) : primrecSucc (withZeroMultiplicative_6 (WithZero.exp k)) = -k ∧
    logLeNatAbs (withZeroMultiplicative_6 (WithZero.exp k)) = 0 := by
  rw [withZeroEqMultiplicative_2]
  constructor
  · simp only [primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl
  · simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
    rfl

theorem monotoneInProof_59 : Monotone withZeroMultiplicative_6 := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]
    exact zero_le
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [← WithZero.exp_log ha, ← WithZero.exp_log hb] at hab ⊢
  rw [WithZero.exp_le_exp] at hab
  rw [withZeroEqMultiplicative_2, withZeroEqMultiplicative_2, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, hab⟩

theorem oneStrictBound_69 {a : WithZero (Multiplicative ℤ)} (ha : a < 1) : withZeroMultiplicative_6 a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [map_zero]
    exact zero_lt_one
  rw [← WithZero.exp_log ha0] at ha ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
  rw [← map_one withZeroMultiplicative_6, ← WithZero.exp_zero, withZeroEqMultiplicative_2, withZeroEqMultiplicative_2,
    WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, ha⟩

def valuationInProof_53 {R : Type} (L : Type) [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P : IsDedekindDomain.HeightOneSpectrum R) : Valuation L Γ :=
  (P.valuation L).map withZeroMultiplicative_6 monotoneInProof_59

theorem valuationStrictBound_30 {R L : Type} [CommRing R] [IsDedekindDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] (P : IsDedekindDomain.HeightOneSpectrum R) :
    (∀ g, logLeNatAbs (valuationInProof_53 L P g) = 0) ∧ (∃ t, primrecSucc (valuationInProof_53 L P t) = 1) ∧
    (∀ r : R, r ≠ 0 →
      primrecSucc (valuationInProof_53 L P (algebraMap R L r)) = multiplicity P.asIdeal (Ideal.span {r})) ∧
    (∀ r : R, r ∈ P.asIdeal → valuationInProof_53 L P (algebraMap R L r) < 1) ∧
    (∀ r : R, valuationInProof_53 L P (algebraMap R L r) ≤ 1) := by
  refine ⟨fun g => ?_, ?_, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [valuationInProof_53, Valuation.map_apply]
    rcases eq_or_ne (P.valuation L g) 0 with h | h
    · rw [h, map_zero]
      simp [logLeNatAbs]
    · rw [← WithZero.exp_log h]
      exact (primrecSuccEqWithZero _).2
  · obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer L
    refine ⟨π, ?_⟩
    rw [valuationInProof_53, Valuation.map_apply, hπ, (primrecSuccEqWithZero _).1]
    rfl
  · rw [valuationInProof_53, Valuation.map_apply, P.valuation_of_algebraMap,
      P.intValuation_eq_exp_neg_multiplicity hr, (primrecSuccEqWithZero _).1, neg_neg]
  · rw [valuationInProof_53, Valuation.map_apply]
    exact oneStrictBound_69 ((P.valuation_lt_one_iff_mem (K := L) r).mpr hr)
  · rw [valuationInProof_53, Valuation.map_apply, ← map_one withZeroMultiplicative_6]
    exact monotoneInProof_59 (P.valuation_le_one (K := L) r)

theorem primrecSuccIdentity_128 (r : ℝ) (k : ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  unfold primrecSucc
  rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe]
  simp

theorem multiplicativeIff_3 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem multiplicativeIff_8 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a < b := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  simp

theorem multiplicativeIdentity_35 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), a + b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp

theorem multiplicativeIdentity_5 :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_one]
  rfl

theorem multiplicativeIdentity_34 (γ : Γ) (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨⟨r, k⟩, rfl⟩ : ∃ q : ℝ × ℤ, u = Multiplicative.ofAdd (toLex q) :=
    ⟨ofLex (Multiplicative.toAdd u), by simp⟩
  have hr : r = 0 := by
    unfold logLeNatAbs at hl
    rw [dite_cond_eq_false (eq_false WithZero.coe_ne_zero), WithZero.unzero_coe] at hl
    simpa using hl
  subst hr
  rw [primrecSuccIdentity_128]
  simp

theorem multiplicativeIdentity_17 {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (g : L)
    (hg : g ≠ 0) : ∃ k : ℤ, v g =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), -k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ∧ primrecSucc (v g) = k :=
  ⟨primrecSucc (v g), multiplicativeIdentity_34 (v g) ((Valuation.ne_zero_iff v).mpr hg) (hvImpl g), rfl⟩

theorem primrecSuccIffMultiplicative {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (g : L)
    (M : ℤ) : (g = 0 ∨ M ≤ primrecSucc (v g)) ↔
      v g ≤ ((Multiplicative.ofAdd (toLex ((0 : ℝ), -M)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  by_cases hg : g = 0
  · subst hg
    simp
  · obtain ⟨k, hk, hk'⟩ := multiplicativeIdentity_17 hvImpl g hg
    rw [hk', hk, multiplicativeIff_3]
    simp only [hg, false_or]
    omega

theorem primrecSuccIdentity_19 {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0) :
    (∀ g : L, g ≠ 0 →
      v g = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -primrecSucc (v g))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)) ∧
    (∀ g h : L, g ≠ 0 → h ≠ 0 → primrecSucc (v (g * h)) = primrecSucc (v g) + primrecSucc (v h)) ∧
    (∀ g : L, g ≠ 0 → primrecSucc (v g⁻¹) = -primrecSucc (v g)) ∧
    (∀ g : L, g ≠ 0 → (v g ≤ 1 ↔ 0 ≤ primrecSucc (v g))) ∧
    (∀ g : L, g ≠ 0 → (v g < 1 ↔ 0 < primrecSucc (v g))) ∧
    (∀ g : L, g ≠ 0 → (v g = 1 ↔ primrecSucc (v g) = 0)) ∧
    (∀ g h : L, g ≠ 0 → h ≠ 0 → (v g ≤ v h ↔ primrecSucc (v h) ≤ primrecSucc (v g))) ∧
    (∀ (M : ℤ) (g h : L), (g = 0 ∨ M ≤ primrecSucc (v g)) → (h = 0 ∨ M ≤ primrecSucc (v h)) →
      g + h = 0 ∨ M ≤ primrecSucc (v (g + h))) ∧
    ∀ {ι : Type} (S : Finset ι) (g : ι → L) (M : ℤ), (∀ i ∈ S, g i = 0 ∨ M ≤ primrecSucc (v (g i))) →
      ∑ i ∈ S, g i = 0 ∨ M ≤ primrecSucc (v (∑ i ∈ S, g i)) := by
  refine ⟨fun g hg => multiplicativeIdentity_34 (v g) ((Valuation.ne_zero_iff v).mpr hg) (hvImpl g), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := multiplicativeIdentity_17 hvImpl g hg
    obtain ⟨l, hl, hl'⟩ := multiplicativeIdentity_17 hvImpl h hh
    rw [hk', hl', map_mul, hk, hl, multiplicativeIdentity_35, primrecSuccIdentity_128]
    ring
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := multiplicativeIdentity_17 hvImpl g hg
    obtain ⟨l, hl, hl'⟩ := multiplicativeIdentity_17 hvImpl g⁻¹ (inv_ne_zero hg)
    have h1 : v (g⁻¹ * g) = 1 := by rw [inv_mul_cancel₀ hg, map_one]
    rw [map_mul, hl, hk, multiplicativeIdentity_35, multiplicativeIdentity_5, WithZero.coe_inj,
      Multiplicative.ofAdd.injective.eq_iff, toLex_inj] at h1
    simp only [Prod.mk.injEq, true_and] at h1
    rw [hk', hl']
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := multiplicativeIdentity_17 hvImpl g hg
    rw [hk', hk, multiplicativeIdentity_5, multiplicativeIff_3]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := multiplicativeIdentity_17 hvImpl g hg
    rw [hk', hk, multiplicativeIdentity_5, multiplicativeIff_8]
    omega
  · intro g hg
    obtain ⟨k, hk, hk'⟩ := multiplicativeIdentity_17 hvImpl g hg
    rw [hk', hk, multiplicativeIdentity_5, WithZero.coe_inj, Multiplicative.ofAdd.injective.eq_iff, toLex_inj]
    simp only [Prod.mk.injEq, true_and]
    omega
  · intro g h hg hh
    obtain ⟨k, hk, hk'⟩ := multiplicativeIdentity_17 hvImpl g hg
    obtain ⟨l, hl, hl'⟩ := multiplicativeIdentity_17 hvImpl h hh
    rw [hk', hl', hk, hl, multiplicativeIff_3]
    omega
  · intro M g h hg hh
    exact (primrecSuccIffMultiplicative hvImpl _ M).2
      (v.map_add_le ((primrecSuccIffMultiplicative hvImpl g M).1 hg) ((primrecSuccIffMultiplicative hvImpl h M).1 hh))
  · intro ι S g M hS
    exact (primrecSuccIffMultiplicative hvImpl _ M).2
      (v.map_sum_le fun i hi => (primrecSuccIffMultiplicative hvImpl (g i) M).1 (hS i hi))

theorem evalEqNatDegree_4 {L : Type} [Field L] (v : Valuation L Γ) (g : Polynomial L) (z : L)
    (hc : ∀ i, v (g.coeff i) ≤ 1) (hl : v g.leadingCoeff = 1) (hz : 1 < v z) :
    v (g.eval z) = v z ^ g.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  have hlead : v (g.coeff g.natDegree * z ^ g.natDegree) = v z ^ g.natDegree := by
    rw [map_mul, map_pow, Polynomial.coeff_natDegree, hl, one_mul]
  rw [← hlead]
  apply Valuation.map_add_eq_of_lt_right
  rw [hlead]
  apply v.map_sum_lt (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hz)))
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow]
  calc v (g.coeff i) * v z ^ i ≤ v z ^ i := mul_le_of_le_one_left' (hc i)
    _ < v z ^ g.natDegree := pow_lt_pow_right₀ hz hi

theorem primrecSuccEqZero_108 : primrecSucc (0 : Γ) = 0 := by
  simp [primrecSucc]

theorem primrecSuccIdentity_68 {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0)
    {t : L} (ht0Impl : t ≠ 0) (j : ℕ) : primrecSucc (v (t ^ j)) = (j : ℤ) * primrecSucc (v t) := by
  obtain ⟨-, hA2, -⟩ := primrecSuccIdentity_19 hvImpl
  induction j with
  | zero =>
    have h1 := hA2 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h1
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ j ih =>
    rw [pow_succ, hA2 _ _ (pow_ne_zero _ ht0Impl) ht0Impl, ih]
    push_cast
    ring

theorem aevalEqCoeff_25 {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) ℤ) (D : ℕ) (u : R)
    (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D = (P.coeff (Finsupp.single 1 D) : R) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C ((P.coeff m : R) * u ^ (m 0)) * Polynomial.X ^ (m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm hNeInProof
      rw [if_neg]
      intro hD
      have h0 : m 0 = 0 := by have := hP m hm; omega
      apply hNeInProof
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]

theorem polynomialEqAeval_23 {K E : Type} [Field K] [Field E] [Algebra K E] (x' : K) (y : E)
    (P : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℤ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g : Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp

theorem primrecSuccIdentity_139 {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0)
    (g : L) (hg : g ≠ 0) (n : ℕ) : primrecSucc (v (g ^ n)) = n * primrecSucc (v g) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ((primrecSuccIdentity_19 hvImpl).2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ n ih =>
    rw [pow_succ, (primrecSuccIdentity_19 hvImpl).2.1 _ _ (pow_ne_zero n hg) hg, ih]
    push_cast
    ring

theorem primrecSuccBound_20 {L : Type} [Field L] {v v' : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0)
    (hv' : ∀ g, logLeNatAbs (v' g) = 0) (h : ∀ g, v g ≤ 1 → v' g ≤ 1) (g k : L) (hg : g ≠ 0) (hk : k ≠ 0)
    (hle : primrecSucc (v k) ≤ primrecSucc (v g)) : primrecSucc (v' k) ≤ primrecSucc (v' g) := by
  obtain ⟨-, m1, i1Impl, l1, -⟩ := primrecSuccIdentity_19 hvImpl
  obtain ⟨-, prodEqMul, i2Impl, l2Impl, -⟩ := primrecSuccIdentity_19 hv'
  have hk' : k⁻¹ ≠ 0 := inv_ne_zero hk
  have hgk : g * k⁻¹ ≠ 0 := mul_ne_zero hg hk'
  have h1 : v (g * k⁻¹) ≤ 1 := by
    rw [l1 _ hgk, m1 _ _ hg hk', i1Impl _ hk]
    omega
  have h2 := (l2Impl _ hgk).1 (h _ h1)
  rw [prodEqMul _ _ hg hk', i2Impl _ hk] at h2
  omega

theorem existsPushNot_2 {L : Type} [Field L] {v v' : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0)
    (hv' : ∀ g, logLeNatAbs (v' g) = 0) (ht : ∃ t, primrecSucc (v t) = 1) (ht' : ∃ t, primrecSucc (v' t) = 1) (hNeInProof : v ≠ v') :
    ∃ g, v g ≤ 1 ∧ 1 < v' g := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := ht
  obtain ⟨t', ht'⟩ := ht'
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at ht
  have hSubtypeDistinct_3 : t' ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at ht'
  obtain ⟨e1, -, i1Impl, l1, -⟩ := primrecSuccIdentity_19 hvImpl
  obtain ⟨e2, -, i2Impl, l2Impl, -⟩ := primrecSuccIdentity_19 hv'
  have hk : 0 ≤ primrecSucc (v' t) := (l2Impl t ht0Impl).1 (hcon t ((l1 t ht0Impl).2 (by omega)))
  have pos : ∀ g : L, g ≠ 0 → ∀ n : ℕ, primrecSucc (v g) = n → primrecSucc (v' g) = n * primrecSucc (v' t) := by
    intro g hg n hn
    have hp := pow_ne_zero n ht0Impl
    have q : primrecSucc (v (t ^ n)) = n := by rw [primrecSuccIdentity_139 hvImpl t ht0Impl, ht, mul_one]
    have a1 := primrecSuccBound_20 hvImpl hv' hcon g (t ^ n) hg hp (le_of_eq (q.trans hn.symm))
    have a2 := primrecSuccBound_20 hvImpl hv' hcon (t ^ n) g hp hg (le_of_eq (hn.trans q.symm))
    rw [primrecSuccIdentity_139 hv' t ht0Impl] at a1 a2
    exact le_antisymm a2 a1
  have key : ∀ g : L, g ≠ 0 → primrecSucc (v' g) = primrecSucc (v' t) * primrecSucc (v g) := by
    intro g hg
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (primrecSucc (v g))
    · rw [pos g hg n hn, hn]
      ring
    · have hi := pos g⁻¹ (inv_ne_zero hg) n (by rw [i1Impl g hg, hn, neg_neg])
      rw [i2Impl g hg] at hi
      rw [hn]
      linear_combination (-1 : ℤ) * hi
  have hk1Impl : primrecSucc (v' t) = 1 := by
    have := key t' hSubtypeDistinct_3
    rw [ht'] at this
    exact Int.eq_one_of_mul_eq_one_right hk this.symm
  apply hNeInProof
  apply Valuation.ext
  intro g
  by_cases hg : g = 0
  · simp [hg]
  · have e : primrecSucc (v' g) = primrecSucc (v g) := by rw [key g hg, hk1Impl, one_mul]
    rw [e1 g hg, e2 g hg, e]

theorem primrecSuccIdentity_172 {L : Type} [Field L] {u : Valuation L Γ} (hu : ∀ g, logLeNatAbs (u g) = 0)
    {z : L} (hz : z ≠ 0) (m : ℕ) : primrecSucc (u (z ^ m)) = m * primrecSucc (u z) := by
  induction m with
  | zero =>
    simpa using ((primrecSuccIdentity_19 hu).2.2.2.2.2.1 1 one_ne_zero).1 (map_one u)
  | succ k ih =>
    rw [pow_succ, (primrecSuccIdentity_19 hu).2.1 _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast; ring

theorem primrecSuccIdentity_196 {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0)
    {g : L} (hg : g ≠ 0) (k : ℕ) : primrecSucc (v (g ^ k)) = k * primrecSucc (v g) := by
  have subgroupZMod := primrecSuccIdentity_19 hvImpl
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact (subgroupZMod.2.2.2.2.2.1 1 one_ne_zero).1 (map_one v)
  | succ k ih =>
    rw [pow_succ, subgroupZMod.2.1 _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem primrecSuccIdentity_50 {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0)
    {g : L} (hg : g ≠ 0) (k : ℕ) : primrecSucc (v (g ^ k)) = k * primrecSucc (v g) := by
  obtain ⟨-, hmul, -⟩ := primrecSuccIdentity_19 hvImpl
  induction k with
  | zero =>
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ k ih =>
    rw [pow_succ, hmul _ _ (pow_ne_zero _ hg) hg, ih]
    push_cast
    ring

theorem primrecSuccIdentity_99 {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0)
    {g h : L} (hg : g ≠ 0) (hh : h ≠ 0) : primrecSucc (v (g / h)) = primrecSucc (v g) - primrecSucc (v h) := by
  obtain ⟨-, hmul, hinv, -⟩ := primrecSuccIdentity_19 hvImpl
  rw [div_eq_mul_inv, hmul _ _ hg (inv_ne_zero hh), hinv _ hh]
  ring

def multiplicativeOfAdd_2 (a : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem iffLexToLexLeToLex_2 {a b : ℤ} : multiplicativeOfAdd_2 a ≤ multiplicativeOfAdd_2 b ↔ a ≤ b := by
  simp [multiplicativeOfAdd_2, Prod.Lex.toLex_le_toLex]

theorem iffLexToLexLtToLex {a b : ℤ} : multiplicativeOfAdd_2 a < multiplicativeOfAdd_2 b ↔ a < b := by
  simp [multiplicativeOfAdd_2, Prod.Lex.toLex_lt_toLex]

theorem mulEqAdd_155 (a b : ℤ) : multiplicativeOfAdd_2 a * multiplicativeOfAdd_2 b = multiplicativeOfAdd_2 (a + b) := by
  simp only [multiplicativeOfAdd_2, ← WithZero.coe_mul, ← ofAdd_add]
  rw [show toLex ((0 : ℝ), a) + toLex ((0 : ℝ), b) = toLex ((0 : ℝ) + 0, a + b) from rfl, add_zero]

theorem oneIdentity_213 : multiplicativeOfAdd_2 0 = 1 := rfl

theorem primrecSuccIdentity_179 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) : γ = multiplicativeOfAdd_2 (-primrecSucc γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, not_false_eq_true, dite_eq_right,
    WithZero.unzero_coe] at hl ⊢
  simp only [neg_neg, multiplicativeOfAdd_2]
  congr 1
  have hu : u = Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd u)).1, (ofLex (Multiplicative.toAdd u)).2)) := rfl
  conv_lhs => rw [hu]
  rw [hl]

theorem tNeZero_6 {L : Type} [Field L] {v : Valuation L Γ}
    {t : L} (ht : primrecSucc (v t) = 1) : t ≠ 0 := by
  rintro rfl
  simp [primrecSucc] at ht

theorem sumEqPow_21 {L : Type} [Field L] {v : Valuation L Γ} {z : L} (hz : 1 < v z) {ι : Type}
    (s : Finset ι) (b : ι → L) (k : ι → ℕ) (i0 : ι) (hi0Impl : i0 ∈ s) (hb0Impl : v (b i0) = 1)
    (hb : ∀ i ∈ s, i ≠ i0 → k i < k i0 ∧ v (b i) ≤ 1) :
    v (∑ i ∈ s, b i * z ^ k i) = v z ^ k i0 := by
  rw [← Finset.add_sum_erase s _ hi0Impl]
  have hlead : v (b i0 * z ^ k i0) = v z ^ k i0 := by rw [map_mul, hb0Impl, one_mul, map_pow]
  rw [v.map_add_eq_of_lt_left, hlead]
  rw [hlead]
  apply v.map_sum_lt' (pow_pos (zero_lt_one.trans hz) _)
  intro i hi
  obtain ⟨hk, hbiImpl⟩ := hb i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  rw [map_mul, map_pow]
  calc v (b i) * v z ^ k i ≤ 1 * v z ^ k i := by gcongr
    _ = v z ^ k i := one_mul _
    _ < v z ^ k i0 := pow_lt_pow_right₀ hz hk

theorem finInfIdentity_4 (n : ℕ) (a : Fin 7) : boundRangeBound_2 n / finInf a = 84 / finInf a * (n ^ 2 + n + 1) := by
  unfold boundRangeBound_2
  generalize n ^ 2 + n + 1 = R
  fin_cases a <;> simp [finInf] <;> omega

theorem mulLtAdd_7 {R S de F n : ℕ} (hR : R = n ^ 2 + n + 1) (hde : de ≤ n) (h1 : 0 < de)
    (hs : S + 168 * de < 84 * de * F) :
    R * S < (84 * R * F - 2 * (84 * R) - 1 + 2 - de) * de ∧
      84 * R * F - 2 * (84 * R) - 1 + 2 * (84 * R) < 84 * R * F ∧ 3 ≤ F := by
  have hF : 3 ≤ F := by
    by_contra h
    push Not at h
    have : 84 * de * F ≤ 84 * de * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 3 := ⟨F - 3, by omega⟩
  have e0 : 84 * R * (G + 3) = 84 * (R * G) + 252 * R := by ring
  have e1 : 84 * de * (G + 3) = 84 * (de * G) + 252 * de := by ring
  rw [e1] at hs
  rw [e0]
  have hR1 : n ≤ R := by rw [hR]; omega
  have hAddEqBy_120 : de * de < R + de := by
    have : de * de ≤ n * n := Nat.mul_le_mul hde hde
    rw [hR]
    nlinarith
  refine ⟨?_, by omega, by omega⟩
  have e2 : 84 * (R * G) + 252 * R - 2 * (84 * R) - 1 + 2 - de =
      84 * (R * G) + 84 * R + 1 - de := by
    omega
  rw [e2]
  have hdle : de ≤ 84 * (R * G) + 84 * R + 1 := by omega
  zify [hdle]
  have hS : (S : ℤ) + 1 ≤ 84 * (de * G) + 84 * de := by
    exact_mod_cast (by omega : S + 1 ≤ 84 * (de * G) + 84 * de)
  have hAddIdentity_313 : (de : ℤ) * de < R + de := by exact_mod_cast hAddEqBy_120
  nlinarith [mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℤ) ≤ R)]

theorem wMembershipLeBoundRange {n d m IntermediateFieldUnfoldInlCondition wMembership_2 : ℕ} (hd : d ≤ 6 * n ^ 2) (hm : m ≤ boundRangeBound_2 n)
    (hB : IntermediateFieldUnfoldInlCondition + wMembership_2 ≤ 10 ^ 5 * n ^ 6) :
    n * (2 * n ^ 2 * d + IntermediateFieldUnfoldInlCondition + wMembership_2 + ((m + 2 * n ^ 2) * d + n) + n) ≤ boundRange n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  unfold boundRange
  unfold boundRangeBound_2 at hm
  have hmdImpl : m * d ≤ (84 * (n ^ 2 + n + 1)) * (6 * n ^ 2) := Nat.mul_le_mul hm hd
  have factorialInProof_2 : n ^ 2 * d ≤ n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul_left _ hd
  have p1 : n ≤ n ^ 6 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have p2 : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have p3Impl : n ^ 3 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have primrecGtPair : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hinImpl : 2 * n ^ 2 * d + IntermediateFieldUnfoldInlCondition + wMembership_2 + ((m + 2 * n ^ 2) * d + n) + n ≤ 101600 * n ^ 6 := by
    nlinarith
  calc n * (2 * n ^ 2 * d + IntermediateFieldUnfoldInlCondition + wMembership_2 + ((m + 2 * n ^ 2) * d + n) + n)
      ≤ n * (101600 * n ^ 6) := Nat.mul_le_mul_left _ hinImpl
    _ ≤ (9 * n) ^ 7 := by ring_nf; nlinarith [Nat.zero_le (n ^ 7)]

theorem primrecSuccIdentity_129 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [primrecSucc, ← WithZero.coe_mul, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem primrecSuccIff_71 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : logLeNatAbs a = logLeNatAbs b) :
    a ≤ b ↔ primrecSucc b ≤ primrecSucc a := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff, hl]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem primrecSuccIff_50 {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0) {g h : L}
    (hg : g ≠ 0) (hh : h ≠ 0) : v g ≤ v h ↔ primrecSucc (v h) ≤ primrecSucc (v g) :=
  primrecSuccIff_71 _ _ ((Valuation.ne_zero_iff v).2 hg) ((Valuation.ne_zero_iff v).2 hh)
    ((hvImpl g).trans (hvImpl h).symm)

theorem addEqPrimrecSucc {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0) {g h : L}
    {k : ℤ} (hg : g = 0 ∨ k ≤ primrecSucc (v g)) (hh : h = 0 ∨ k ≤ primrecSucc (v h)) :
    g + h = 0 ∨ k ≤ primrecSucc (v (g + h)) := by
  by_cases hg0 : g = 0
  · subst hg0
    simpa using hh
  by_cases listHeightLog : h = 0
  · subst listHeightLog
    simpa using hg
  by_cases hs : g + h = 0
  · exact Or.inl hs
  right
  have hg' := hg.resolve_left hg0
  have hh' := hh.resolve_left listHeightLog
  rcases le_max_iff.1 (v.map_add g h) with hm | hm
  · exact hg'.trans ((primrecSuccIff_50 hvImpl hs hg0).1 hm)
  · exact hh'.trans ((primrecSuccIff_50 hvImpl hs listHeightLog).1 hm)

theorem primrecSuccIdentity_110 {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0)
    (h1 : primrecSucc (v 1) = 0) {F e e' w τ : L} {k : ℕ} (hF : v F < 1) (hw : v w ≤ 1)
    (he : e = e' + F ^ k * w) (ha : e = τ ∨ (k : ℤ) ≤ primrecSucc (v (e - τ))) :
    e' = τ ∨ (k : ℤ) ≤ primrecSucc (v (e' - τ)) := by
  have hk : F ^ k * w = 0 ∨ (k : ℤ) ≤ primrecSucc (v (F ^ k * w)) := by
    by_cases h0 : F ^ k * w = 0
    · exact Or.inl h0
    right
    have iteratedDerivInProof_2 : F ^ k ≠ 0 := left_ne_zero_of_mul h0
    have hw0 : w ≠ 0 := right_ne_zero_of_mul h0
    rw [map_mul,
      primrecSuccIdentity_129 _ _ ((Valuation.ne_zero_iff v).2 iteratedDerivInProof_2) ((Valuation.ne_zero_iff v).2 hw0)]
    have hw' : 0 ≤ primrecSucc (v w) := by
      have := (primrecSuccIff_50 hvImpl hw0 one_ne_zero).1 (hw.trans_eq (map_one v).symm)
      rwa [h1] at this
    have hpowImpl : ∀ j : ℕ, F ^ j ≠ 0 → (j : ℤ) ≤ primrecSucc (v (F ^ j)) := by
      intro j
      induction j with
      | zero => intro _; rw [pow_zero, h1]; simp
      | succ j ih =>
        intro hj
        have hF0 : F ≠ 0 := fun h => hj (by simp [h])
        have hj' : F ^ j ≠ 0 := pow_ne_zero _ hF0
        rw [pow_succ, map_mul,
          primrecSuccIdentity_129 _ _ ((Valuation.ne_zero_iff v).2 hj') ((Valuation.ne_zero_iff v).2 hF0)]
        have hF1Impl : 1 ≤ primrecSucc (v F) := by
          by_contra hc
          have : v 1 ≤ v F := (primrecSuccIff_50 hvImpl one_ne_zero hF0).2 (by rw [h1]; omega)
          rw [map_one] at this
          exact absurd hF (not_lt.2 this)
        push_cast
        linarith [ih hj']
    linarith [hpowImpl k iteratedDerivInProof_2]
  have hsub : e' - τ = (e - τ) + -(F ^ k * w) := by rw [he]; ring
  have hg : e - τ = 0 ∨ (k : ℤ) ≤ primrecSucc (v (e - τ)) := by
    rcases ha with h | h
    · left; rw [h, sub_self]
    · right; exact h
  have hh : -(F ^ k * w) = 0 ∨ (k : ℤ) ≤ primrecSucc (v (-(F ^ k * w))) := by
    rcases hk with h | h
    · left; rw [h, neg_zero]
    · right; rwa [Valuation.map_neg]
  rcases addEqPrimrecSucc hvImpl hg hh with h | h
  · left
    rw [← hsub] at h
    exact sub_eq_zero.1 h
  · right
    rwa [← hsub] at h

theorem powBoundInProof_1061 {n d : ℕ} (hd : d ≤ 6 * n ^ 2) : (2 + 2 * n ^ 2) * d + n ≤ 30 * n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (2 + 2 * n ^ 2) * d + n ≤ (2 + 2 * n ^ 2) * (6 * n ^ 2) + n := by gcongr
    _ ≤ 30 * n ^ 4 := by nlinarith

theorem powBoundInProof_1260 {n d : ℕ} (hd : d ≤ 6 * n ^ 2) :
    (boundRangeBound_2 n + 2 * n ^ 2) * d + n ≤ 1600 * n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hd
    simp [hd]
  have h1 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have h3 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  calc (boundRangeBound_2 n + 2 * n ^ 2) * d + n ≤ (boundRangeBound_2 n + 2 * n ^ 2) * (6 * n ^ 2) + n := by gcongr
    _ ≤ 1600 * n ^ 4 := by unfold boundRangeBound_2; nlinarith

theorem powLeBoundRange {n C : ℕ} (hC : C ≤ 1600) : n * (C * n ^ 4 + n) ≤ boundRange n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h5 : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h2 : n ^ 2 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have h4 : C * n ^ 5 ≤ 1600 * n ^ 5 := Nat.mul_le_mul_right _ hC
  unfold boundRange
  rw [mul_pow]
  nlinarith

theorem primrecSuccEqOfLex_10 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [primrecSucc]

theorem ofLexIdentity (a : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [logLeNatAbs]

theorem primrecSuccIff_37 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hValueNonneg_24 : logLeNatAbs γ = 0) (hValueNonneg : logLeNatAbs δ = 0) :
    γ ≤ δ ↔ primrecSucc δ ≤ primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [ofLexIdentity] at hValueNonneg_24 hValueNonneg
  rw [primrecSuccEqOfLex_10, primrecSuccEqOfLex_10, WithZero.coe_le_coe, ← Multiplicative.toAdd_le,
    Prod.Lex.le_iff, hValueNonneg_24, hValueNonneg]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem primrecSuccIdentity_51 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul, primrecSuccEqOfLex_10, primrecSuccEqOfLex_10, primrecSuccEqOfLex_10, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem primrecSuccEqZero_120 : primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, primrecSuccEqOfLex_10, toAdd_one, ofLex_zero]
  rfl

def PrimrecSuccCondition_3 {L : Type} [Field L] (v : Valuation L Γ) (N : ℤ) (g : L) : Prop :=
  g = 0 ∨ N ≤ primrecSucc (v g)

theorem impLeTrans {L : Type} [Field L] {v : Valuation L Γ} {M N : ℤ} {g : L} (h : M ≤ N)
    (hg : PrimrecSuccCondition_3 v N g) : PrimrecSuccCondition_3 v M g :=
  hg.imp id fun h' => le_trans h h'

theorem primrecSuccBound_10 {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0) {g h : L}
    (hg : g ≠ 0) (hh : h ≠ 0) (hle : v g ≤ v h) : primrecSucc (v h) ≤ primrecSucc (v g) :=
  (primrecSuccIff_37 ((v.ne_zero_iff).2 hg) ((v.ne_zero_iff).2 hh) (hvImpl g) (hvImpl h)).1 hle

theorem inlZeroAdd {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0) {N : ℤ}
    {g h : L} (hg : PrimrecSuccCondition_3 v N g) (hh : PrimrecSuccCondition_3 v N h) : PrimrecSuccCondition_3 v N (g + h) := by
  by_cases hs : g + h = 0
  · exact Or.inl hs
  by_cases hg0 : g = 0
  · rw [hg0, zero_add]; exact hh
  by_cases listHeightLog : h = 0
  · rw [listHeightLog, add_zero]; exact hg
  have hg' : N ≤ primrecSucc (v g) := hg.resolve_left hg0
  have hh' : N ≤ primrecSucc (v h) := hh.resolve_left listHeightLog
  have hm := v.map_add g h
  rcases le_total (v g) (v h) with hle | hle
  · rw [max_eq_right hle] at hm
    exact Or.inr (le_trans hh' (primrecSuccBound_10 hvImpl hs listHeightLog hm))
  · rw [max_eq_left hle] at hm
    exact Or.inr (le_trans hg' (primrecSuccBound_10 hvImpl hs hg0 hm))

theorem inlNegZero {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {g : L}
    (hg : PrimrecSuccCondition_3 v N g) : PrimrecSuccCondition_3 v N (-g) := by
  rcases hg with hg | hg
  · exact Or.inl (by rw [hg, neg_zero])
  · exact Or.inr (by rw [Valuation.map_neg]; exact hg)

theorem subEqAddNeg_10 {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0) {N : ℤ}
    {g h : L} (hg : PrimrecSuccCondition_3 v N g) (hh : PrimrecSuccCondition_3 v N h) : PrimrecSuccCondition_3 v N (g - h) := by
  rw [sub_eq_add_neg]; exact inlZeroAdd hvImpl hg (inlNegZero hh)

theorem sumMembership_72 {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0) {N : ℤ}
    {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, PrimrecSuccCondition_3 v N (g i)) :
    PrimrecSuccCondition_3 v N (∑ i ∈ s, g i) :=
  Finset.sum_induction g (PrimrecSuccCondition_3 v N) (fun _ _ => inlZeroAdd hvImpl) (Or.inl rfl) hg

theorem inlZeroMul_2 {L : Type} [Field L] {v : Valuation L Γ} {M N : ℤ} {g h : L}
    (hg : PrimrecSuccCondition_3 v M g) (hh : PrimrecSuccCondition_3 v N h) : PrimrecSuccCondition_3 v (M + N) (g * h) := by
  by_cases hg0 : g = 0
  · exact Or.inl (by rw [hg0, zero_mul])
  by_cases listHeightLog : h = 0
  · exact Or.inl (by rw [listHeightLog, mul_zero])
  refine Or.inr ?_
  rw [v.map_mul, primrecSuccIdentity_51 ((v.ne_zero_iff).2 hg0) ((v.ne_zero_iff).2 listHeightLog)]
  exact add_le_add (hg.resolve_left hg0) (hh.resolve_left listHeightLog)

theorem inrPowZero_2 {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {g : L}
    (hg : PrimrecSuccCondition_3 v N g) (k : ℕ) : PrimrecSuccCondition_3 v (k * N) (g ^ k) := by
  induction k with
  | zero => exact Or.inr (by rw [pow_zero, v.map_one, primrecSuccEqZero_120]; simp)
  | succ k ih =>
    rw [pow_succ]
    have := inlZeroMul_2 ih hg
    rwa [show (k : ℤ) * N + N = ((k + 1 : ℕ) : ℤ) * N by push_cast; ring] at this

theorem inlInr_126 {L : Type} [Field L] {v : Valuation L Γ} (hvImpl : ∀ g, logLeNatAbs (v g) = 0) {g : L}
    (hg : v g ≤ 1) : PrimrecSuccCondition_3 v 0 g := by
  by_cases hg0 : g = 0
  · exact Or.inl hg0
  refine Or.inr ?_
  have := primrecSuccBound_10 hvImpl hg0 one_ne_zero (by rwa [v.map_one])
  rwa [v.map_one, primrecSuccEqZero_120] at this

theorem gNeZero_3 {L : Type} [Field L] {v : Valuation L Γ} {g : L} (h : primrecSucc (v g) ≠ 0) :
    g ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  exact h (by simp [primrecSucc])

theorem uEqPrimrecSucc {L : Type} [Field L] {v : Valuation L Γ} {N : ℤ} {u w F : L} {m : ℕ}
    (hu : PrimrecSuccCondition_3 v N u) (hm : (m : ℤ) * primrecSucc (v F) ≤ N) :
    u = 0 ∨ (w ≠ 0 ∧ primrecSucc (v w) ≤ primrecSucc (v u)) ∨ (m : ℤ) * primrecSucc (v F) ≤ primrecSucc (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inr (hm.trans h))

theorem uEqPrimrecSucc_2 {L : Type} [Field L] {v : Valuation L Γ} {u w F : L} {m : ℕ}
    (hu : PrimrecSuccCondition_3 v (primrecSucc (v w)) u) (hw : w ≠ 0) :
    u = 0 ∨ (w ≠ 0 ∧ primrecSucc (v w) ≤ primrecSucc (v u)) ∨ (m : ℤ) * primrecSucc (v F) ≤ primrecSucc (v u) :=
  hu.elim Or.inl fun h => Or.inr (Or.inl ⟨hw, h⟩)

theorem primrecSuccIdentity_111 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem primrecSuccIdentity_89 {γ : Γ} (hγ : γ ≠ 0) (k : ℕ) : primrecSucc (γ ^ k) = k * primrecSucc γ := by
  induction k with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one,
      ofLex_zero, Prod.snd_zero]
    simp
  | succ k ih =>
    rw [pow_succ, primrecSuccIdentity_111 (pow_ne_zero _ hγ) hγ, ih]
    push_cast
    ring

theorem evalEqCoeff_32 {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) ℤ) (u : R) (D : ℕ)
    (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P).coeff D =
      (P.coeff (Finsupp.single 1 D) : R) := by
  have hsum : eval₂ (Int.castRingHom (Polynomial R)) ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support, Polynomial.C ((P.coeff m : R) * u ^ m 0) * Polynomial.X ^ m 1 := by
    rw [eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      eq_intCast, Polynomial.C_mul, Polynomial.C_pow, map_intCast]
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' hNeInProof
      split_ifs with hD
      · exfalso
        apply hNeInProof
        have h0 : m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, Int.cast_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0 : m 0 = 0 := by have := hP m hm'; omega
      have : m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl

theorem addLeTotalDegree_12 {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ P.support) : m 0 + m 1 ≤ P.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this

theorem oneLeBoundRange {n D logDet : ℕ} (hD : D + 2 * boundRangeBound_2 n < boundRangeBound_2 n * logDet) (hf : logDet ≤ 6 * n ^ 2) :
    1 ≤ n ∧ D ≤ 1512 * n ^ 4 ∧ D ≤ boundRange n ∧ 2 * n * (D + n) ≤ boundRange n ∧ n * (D + n) ≤ boundRange n ∧
      boundRangeBound_2 n ≤ 252 * n ^ 2 := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hf
      simp [hf] at hD
    · exact h
  have h3 : boundRangeBound_2 n ≤ 252 * n ^ 2 := by
    unfold boundRangeBound_2
    nlinarith
  have hA : D ≤ 1512 * n ^ 4 := by
    have : boundRangeBound_2 n * logDet ≤ 252 * n ^ 2 * (6 * n ^ 2) := Nat.mul_le_mul h3 hf
    nlinarith
  have hPowEqPowLePowRight_2 : n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have hAlgebraMapEqMulLeMul : n ^ 5 ≤ n ^ 7 := Nat.pow_le_pow_right hn (by norm_num)
  have depInProof_131 : n ≤ n ^ 4 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
  have hnDImpl : boundRange n = 4782969 * n ^ 7 := by unfold boundRange; ring
  have hU : 2 * n * (D + n) ≤ 3026 * n ^ 5 := by
    have : D + n ≤ 1513 * n ^ 4 := by omega
    calc 2 * n * (D + n) ≤ 2 * n * (1513 * n ^ 4) := Nat.mul_le_mul_left _ this
      _ = 3026 * n ^ 5 := by ring
  refine ⟨hn, hA, ?_, ?_, ?_, h3⟩
  · rw [hnDImpl]; omega
  · rw [hnDImpl]; omega
  · rw [hnDImpl]
    have : n * (D + n) ≤ 2 * n * (D + n) := by nlinarith
    omega

theorem qDvdP {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hx : Transcendental ℂ x)
    {q : Polynomial (Polynomial ℂ)} (hq : Irreducible q)
    (hq0Impl : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y q = 0)
    {p : Polynomial (Polynomial ℂ)} (hp : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y p = 0) :
    q ∣ p := by
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) x).toRingHom :=
    transcendental_iff_injective.mp hx
  have hdegImpl : q.natDegree ≠ 0 := by
    intro h
    rw [Polynomial.natDegree_eq_zero] at h
    obtain ⟨r, rfl⟩ := h
    rw [Polynomial.eval₂_C] at hq0Impl
    have hr : r = 0 := hinj (by rw [hq0Impl, map_zero])
    exact hq.ne_zero (by rw [hr, Polynomial.C_0])
  have hprim : q.IsPrimitive := hq.isPrimitive hdegImpl
  rw [hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing (Polynomial ℂ))]
  have hIrreducibleIdentity : Irreducible (q.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hq
  by_contra hnd
  obtain ⟨A, B, hAB⟩ := (Irreducible.coprime_iff_not_dvd hIrreducibleIdentity).mpr hnd
  have hg : ((IsFractionRing.lift hinj : FractionRing (Polynomial ℂ) →+* L).comp
      (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))) = (Polynomial.aeval x).toRingHom :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap hinj r
  have h1 := congrArg (Polynomial.eval₂ (IsFractionRing.lift hinj) y) hAB
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_map,
    Polynomial.eval₂_map, hg, hq0Impl, hp, Polynomial.eval₂_one] at h1
  simp at h1

theorem aevalEqPolynomial_35 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (Q : MvPolynomial (Fin 2) ℂ) :
    aeval ![x, y] Q = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y
      ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [Polynomial.Bivariate.equivMvPolynomial_symm_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    fin_cases i
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
    · simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_1]

theorem hirrIrreducible {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hirr : Irreducible Φ) (hx : Transcendental ℂ x) (hΦ : aeval ![x, y] Φ = 0) : MvPolynomialAevalCondition_44 Φ x y := by
  intro P hPz
  have hirr' : Irreducible ((Polynomial.Bivariate.equivMvPolynomial ℂ).symm Φ) :=
    (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial ℂ).symm).mpr hirr
  rw [aevalEqPolynomial_35] at hΦ hPz
  have h := map_dvd (Polynomial.Bivariate.equivMvPolynomial ℂ) (qDvdP hx hirr' hΦ hPz)
  simpa using h

theorem aevalEqPolynomial_30 {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x y : L) :
    aeval ![x, y] (up f ℂ) = Polynomial.aeval x f := by
  have := Polynomial.aeval_algHom_apply ((MvPolynomial.aeval ![x, y]).restrictScalars ℤ)
    (X 0 : MvPolynomial (Fin 2) ℂ) f
  simpa [up] using this.symm

theorem aevalEqPolynomial_34 {L : Type} [Field L] [Algebra ℂ L] (r : Polynomial ℂ) (x y : L) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) r) = Polynomial.aeval x r := by
  have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x, y])
    (X 0 : MvPolynomial (Fin 2) ℂ) r
  simpa using this.symm

theorem aevalIdentity_617 {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) (x y : L)
    (i : Fin 4) :
    aeval ![x, y] (natDegreeNeEval c 1 (X 0 : MvPolynomial (Fin 2) ℂ) (X 1) i) = natDegreeNeEval c 1 x y i := by
  simp [natDegreeNeEval]

theorem polynomialLeNatDegree_4 (r : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) r).totalDegree ≤ r.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem oneLeN_2 {n : ℕ} {Φ : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible Φ)
    (hd : Φ.totalDegree ≤ n) : 1 ≤ n := by
  by_contra h0
  have h0Impl : Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.mp h0Impl] at hirr
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, C_0] at hirr
    exact hirr.ne_zero rfl
  · exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hq).map C)

theorem aevalEqPolynomial_27 {n : ℕ} {Φ : MvPolynomial (Fin 2) ℂ} {f : Polynomial ℤ} {L : Type} [Field L]
    [Algebra ℂ L] {x y e : L} (hZImpl : MvPolynomialAevalCondition_44 Φ x y) (he : BoundRangePolynomialCondition n f x y e) :
    ∃ P, sumsTailGt n f Φ (fun _ => True) P ∧
      aeval ![x, y] P = Polynomial.aeval x f ^ (2 * n ^ 2) * e := by
  obtain ⟨⟨P, hNatDegreeLeN, hP⟩, r, hrd, hreImpl⟩ := he
  refine ⟨P, ⟨⟨hNatDegreeLeN, fun _ => trivial⟩, r,
    fun j => ⟨(polynomialLeNatDegree_4 _).trans (hrd j), fun _ => trivial⟩, hZImpl _ ?_⟩, hP⟩
  simp only [map_add, map_sum, map_mul, map_pow, hP, aevalEqPolynomial_30, aevalEqPolynomial_34]
  generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
  have key : ∀ j : Fin n, Polynomial.aeval x (r j) * (φ * e) ^ (j : ℕ) * φ ^ (n - j) =
      φ ^ n * (Polynomial.aeval x (r j) * e ^ (j : ℕ)) := by
    intro j
    rw [← pow_mul_pow_sub φ j.2.le]
    ring
  rw [Finset.sum_congr rfl fun j _ => key j, ← Finset.mul_sum, mul_pow, ← mul_add, hreImpl, mul_zero]

theorem monicConditionGt {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : CardSubmoduleCondition_3 n c f Φ L x y) :
    MvPolynomialAevalCondition_44 Φ x y ∧ (MultiplicativeCondition n c f x y → MonicCondition n c f Φ fun _ => True) := by
  have hZImpl : MvPolynomialAevalCondition_44 Φ x y := hirrIrreducible hP.vanishingIdealEqIdeal.1 hP.field.2.1 hP.field.2.2.2.1
  refine ⟨hZImpl, fun h => ?_⟩
  obtain ⟨ϖ, ε, hϖ, hε, ⟨γ, η, E, hγ, hη, hE, hpowImpl, hsum, hrel⟩,
    ⟨A, U, r, E', hEImpl, hA, hU, hAN, hr, hrd, hSuppLogBound, hMvPolynomialIdentity_48⟩⟩ := h
  have hn := oneLeN_2 hP.vanishingIdealEqIdeal.1 hP.vanishingIdealEqIdeal.2
  obtain ⟨π, hAlgebraMapEqAeval_5, hπ⟩ := aevalEqPolynomial_27 hZImpl hϖ
  obtain ⟨g, hgW, hg⟩ := aevalEqPolynomial_27 hZImpl hγ
  obtain ⟨hh, hLogHeightIdentity, hhv⟩ := aevalEqPolynomial_27 hZImpl hη
  choose multiplicativeInProof_14 multiplicativeInProof_13 hMulNonnegIdentity_2 using fun i a => aevalEqPolynomial_27 hZImpl (hε i a)
  choose MulIdentityElimBoundCondition hNoetherian_3 hNoetherian using fun i a j => aevalEqPolynomial_27 hZImpl (hE i a j)
  choose mulIdentityEqMatrix hEInProof_27 hNB using fun i a j => aevalEqPolynomial_27 hZImpl (hEImpl i a j)
  refine ⟨π, g, hh, A, U, r, fun i a => ![multiplicativeInProof_14 i a, MulIdentityElimBoundCondition i a 0, MulIdentityElimBoundCondition i a 1, MulIdentityElimBoundCondition i a 2, MulIdentityElimBoundCondition i a 3, mulIdentityEqMatrix i a 0,
    mulIdentityEqMatrix i a 1], ?_⟩
  dsimp only
  refine ⟨?_, ?_, ⟨hA, fun _ => trivial⟩, ⟨hU, fun _ => trivial⟩, hAN, hr,
    ⟨(polynomialLeNatDegree_4 r).trans hrd, fun _ => trivial⟩, hZImpl _ ?_, hZImpl _ ?_, hZImpl _ ?_,
    fun i a => ⟨fun ha => ⟨hZImpl _ ?_, hZImpl _ ?_⟩, hZImpl _ ?_⟩⟩
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl <;> assumption
  · intro i a j
    fin_cases j <;> simp [multiplicativeInProof_13, hNoetherian_3, hEInProof_27]
  · simp only [map_sub, map_mul, aevalEqPolynomial_34, hSuppLogBound, sub_self]
  · simp only [map_sub, map_mul, map_pow, aevalEqPolynomial_30, hπ, hg]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    have hφ : φ ^ n = φ * φ ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    linear_combination φ ^ n * hpowImpl + Polynomial.aeval x f * γ * hφ
  · simp only [map_sub, map_mul, map_pow, map_sum, aevalEqPolynomial_30, hhv, Matrix.cons_val_zero, hMulNonnegIdentity_2]
    simp only [← Finset.mul_sum]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ * hsum
  · simp [aevalEqPolynomial_30, aevalIdentity_617, hπ, hMulNonnegIdentity_2, hNoetherian]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ 2 * (hrel i a ha).1
  · simp [aevalEqPolynomial_30, aevalIdentity_617, hπ, hMulNonnegIdentity_2, hNoetherian]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ ((a : ℕ) + 1) * (hrel i a ha).2
  · simp [aevalEqPolynomial_30, hπ, hMulNonnegIdentity_2, hNB]
    generalize Polynomial.aeval x f ^ (2 * n ^ 2) = φ
    linear_combination φ ^ (boundRangeBound_2 n / finInf a + 1) * hMvPolynomialIdentity_48 i a

def polynomialInProof_116 (Φ : MvPolynomial (Fin 2) ℂ) : Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] Φ

theorem polynomialEqMvPolynomial_10 {F : Type} [Field F] [Algebra ℂ F] (Φ : MvPolynomial (Fin 2) ℂ) (x y : F) :
    Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (polynomialInProof_116 Φ) =
      MvPolynomial.aeval ![x, y] Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    rw [polynomialInProof_116, MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
      Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp_all [polynomialInProof_116]
  | mul_X p i hp =>
    simp only [polynomialInProof_116, map_mul] at hp ⊢
    rw [Polynomial.eval₂_mul, hp]
    fin_cases i <;> simp

theorem polynomialIdentity_188 (Φ : MvPolynomial (Fin 2) ℂ) :
    polynomialInProof_116 (pderiv 1 Φ) = Polynomial.derivative (polynomialInProof_116 Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp [polynomialInProof_116, Polynomial.algebraMap_apply]
  | add p q hp hq => simp_all [polynomialInProof_116]
  | mul_X p i hp =>
    simp only [polynomialInProof_116, map_mul, Derivation.leibniz, map_add, smul_eq_mul] at hp ⊢
    rw [Polynomial.derivative_mul, hp]
    fin_cases i <;> simp [pderiv_X] <;> ring

theorem polynomialEqSupport_9 (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    (polynomialInProof_116 Φ).coeff j = ∑ m ∈ Φ.support,
      if m 1 = j then Polynomial.C (Φ.coeff m) * Polynomial.X ^ (m 0) else 0 := by
  conv_lhs => rw [polynomialInProof_116, MvPolynomial.as_sum Φ]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Polynomial.C_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h1 h2 h2
  · simp [Polynomial.smul_eq_C_mul]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem addLeTotalDegree_5 {Φ : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have := MvPolynomial.le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

theorem polynomialLeTotalDegree_3 (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    ((polynomialInProof_116 Φ).coeff j).natDegree ≤ Φ.totalDegree - j := by
  rw [polynomialEqSupport_9]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  split_ifs with h
  · have := addLeTotalDegree_5 hm
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · simp

theorem polynomialEqZero_26 (Φ : MvPolynomial (Fin 2) ℂ) (j : ℕ) (hj : Φ.totalDegree < j) :
    (polynomialInProof_116 Φ).coeff j = 0 := by
  rw [polynomialEqSupport_9]
  refine Finset.sum_eq_zero fun m hm => ?_
  have := addLeTotalDegree_5 hm
  rw [ite_eq_right (by omega)]

theorem polynomialIdentity_220 (Φ : MvPolynomial (Fin 2) ℂ) :
    (polynomialInProof_116 Φ).coeff Φ.totalDegree =
      Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [polynomialEqSupport_9]
  have key : ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := addLeTotalDegree_5 hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  by_cases hs : Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm hNeInProof
      rw [ite_eq_right fun h => hNeInProof (key m hm h)]
    · intro h; exact absurd hs h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]; simp
    · intro m hm
      rw [ite_eq_right fun h => hs (key m hm h ▸ hm)]

theorem aevalEqCoeff_21 (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).coeff Φ.totalDegree =
      Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, Polynomial.finsetSum_coeff]
  have key : ∀ m ∈ Φ.support, m 1 = Φ.totalDegree → m = Finsupp.single 1 Φ.totalDegree := by
    intro m hm h1
    have := addLeTotalDegree_5 hm
    ext i; fin_cases i <;> (simp [h1]; try omega)
  have term : ∀ m : Fin 2 →₀ ℕ, (MvPolynomial.aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (MvPolynomial.monomial m (Φ.coeff m))).coeff Φ.totalDegree =
      if m 1 = Φ.totalDegree then Φ.coeff m else 0 := by
    intro m
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, one_mul]
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  simp only [term]
  by_cases hs : Finsupp.single 1 Φ.totalDegree ∈ Φ.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
    · simp
    · intro m hm hNeInProof
      rw [ite_eq_right fun h => hNeInProof (key m (Finset.mem_filter.mp hm).1 h)]
    · intro h; exfalso; apply h
      refine Finset.mem_filter.mpr ⟨hs, ?_⟩
      simp [Finsupp.degree_single]
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hs]
    · intro m hm
      have hm' := (Finset.mem_filter.mp hm).1
      rw [ite_eq_right fun h => hs (key m hm' h ▸ hm')]

theorem totalDegreePos_5 {Φ : MvPolynomial (Fin 2) ℂ} (h : Irreducible Φ) :
    0 < Φ.totalDegree := by
  by_contra h0
  have h0Impl : Φ.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0Impl
  rw [h0Impl] at h
  by_cases ha : Φ.coeff 0 = 0
  · rw [ha, map_zero] at h; exact not_irreducible_zero h
  · exact h.not_isUnit ((isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C)

theorem coeffNeZero_25 {Φ : MvPolynomial (Fin 2) ℂ}
    (hinf : (aeval ![(1 : Polynomial ℂ), Polynomial.X]
      (homogeneousComponent Φ.totalDegree Φ)).natDegree = Φ.totalDegree)
    (hd : 0 < Φ.totalDegree) : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  have h0 : aeval ![(1 : Polynomial ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have := Polynomial.leadingCoeff_ne_zero.mpr h0
  rwa [Polynomial.leadingCoeff, hinf, aevalEqCoeff_21] at this

theorem polynomialEqTotalDegree_3 {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (polynomialInProof_116 Φ).natDegree = Φ.totalDegree := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact polynomialEqZero_26 Φ j (by exact_mod_cast hj)
  · rw [polynomialIdentity_220]; exact Polynomial.C_ne_zero.mpr hc

theorem polynomialIdentity_190 {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (polynomialInProof_116 Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree)) := by
  rw [Polynomial.leadingCoeff, polynomialEqTotalDegree_3 hc, polynomialIdentity_220]

theorem polynomialCoeff_5 {Φ : MvPolynomial (Fin 2) ℂ}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) :
    (Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) *
      polynomialInProof_116 Φ).Monic := by
  refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
  rw [polynomialIdentity_190 hc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]

theorem detLeMul_7 {k D : ℕ} (M : Matrix (Fin k) (Fin k) (Polynomial ℂ))
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ k * D := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => h _ _
    _ = k * D := by simp

theorem polynomialLeTotalDegree (Φ : MvPolynomial (Fin 2) ℂ) :
    ((polynomialInProof_116 Φ).resultant (Polynomial.derivative (polynomialInProof_116 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1)).natDegree ≤ (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree := by
  refine detLeMul_7 _ fun i j => ?_
  have hG : ∀ m, ((polynomialInProof_116 Φ).coeff m).natDegree ≤ Φ.totalDegree :=
    fun m => (polynomialLeTotalDegree_3 Φ m).trans (Nat.sub_le _ _)
  have hG' : ∀ m, ((Polynomial.derivative (polynomialInProof_116 Φ)).coeff m).natDegree ≤ Φ.totalDegree := by
    intro m
    rw [Polynomial.coeff_derivative]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have : ((m : Polynomial ℂ) + 1).natDegree = 0 := by
      rw [show ((m : Polynomial ℂ) + 1) = ((m + 1 : ℕ) : Polynomial ℂ) by push_cast; ring]
      exact Polynomial.natDegree_natCast _
    rw [this, add_zero]; exact hG _
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hG' _
    · simp
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hG _
    · simp

theorem polynomialEqZero_35 {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ}
    (hC : ElimCondition_2 c f Φ) (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (θ : ℂ)
    (h : Polynomial.aeval θ ((polynomialInProof_116 Φ).resultant (Polynomial.derivative (polynomialInProof_116 Φ))
      Φ.totalDegree (Φ.totalDegree - 1)) = 0) : Polynomial.aeval θ f = 0 := by
  set ev : Polynomial ℂ →+* ℂ := (Polynomial.aeval θ).toRingHom with logHeightLeFinrank
  set G := polynomialInProof_116 Φ with hG
  have hlc : ev G.leadingCoeff ≠ 0 := by
    rw [polynomialIdentity_190 hc, logHeightLeFinrank]
    simpa using hc
  have hdegImpl : (G.map ev).natDegree = Φ.totalDegree := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc, polynomialEqTotalDegree_3 hc]
  have h0 : (G.map ev).resultant (Polynomial.derivative (G.map ev)) Φ.totalDegree
      (Φ.totalDegree - 1) = 0 := by
    rw [Polynomial.derivative_map, Polynomial.resultant_map_map]; exact h
  rw [← hdegImpl, Polynomial.resultant_eq_prod_eval _ _ _ ?_ (IsAlgClosed.splits _)] at h0
  swap
  · exact (Polynomial.natDegree_derivative_le _).trans (by rw [hdegImpl])
  have hLeadingCoeffEqAlgebraMap : (G.map ev).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc]; exact hlc
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd (pow_eq_zero_iff'.mp h1).1 hLeadingCoeffEqAlgebraMap
  obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h1)
  have hNeInProof : G.map ev ≠ 0 := fun h => hLeadingCoeffEqAlgebraMap (by rw [h, Polynomial.leadingCoeff_zero])
  have oneLeExpExp := (Polynomial.mem_roots hNeInProof).mp hr
  have e1 : MvPolynomial.aeval ![θ, r] Φ = 0 := by
    have := polynomialEqMvPolynomial_10 Φ θ r
    rw [← Polynomial.eval_map] at this
    convert this.symm.trans oneLeExpExp using 2
  have e2 : MvPolynomial.aeval ![θ, r] (pderiv 1 Φ) = 0 := by
    have := polynomialEqMvPolynomial_10 (pderiv 1 Φ) θ r
    rw [polynomialIdentity_188, ← Polynomial.eval_map, ← Polynomial.derivative_map] at this
    convert this.symm.trans hr0 using 2
  have e1' : MvPolynomial.eval ![θ, r] Φ = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e1
  have e2' : MvPolynomial.eval ![θ, r] (pderiv 1 Φ) = 0 := by
    rw [← MvPolynomial.coe_aeval_eq_eval]; exact e2
  exact hC θ r e1' (Or.inl e2')

theorem polynomialDistinct_15 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} (hC : ElimCondition_2 c f Φ) (rEqZero : f.map (Int.castRingHom ℂ) ≠ 0)
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0)
    (hdn : (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ 2 * n ^ 2) :
    (polynomialInProof_116 Φ).resultant (Polynomial.derivative (polynomialInProof_116 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ≠ 0 ∧
    (polynomialInProof_116 Φ).resultant (Polynomial.derivative (polynomialInProof_116 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) ∣ (f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2) := by
  set R := (polynomialInProof_116 Φ).resultant (Polynomial.derivative (polynomialInProof_116 Φ)) Φ.totalDegree
      (Φ.totalDegree - 1) with hR
  set traceEqZero := f.map (Int.castRingHom ℂ) with hfc
  have hmem : ∀ θ : ℂ, R.IsRoot θ → θ ∈ traceEqZero.roots := by
    intro θ h
    have h' : Polynomial.aeval θ R = 0 := by
      rw [Polynomial.coe_aeval_eq_eval]; exact h
    have := polynomialEqZero_35 hC hc θ h'
    rw [Polynomial.mem_roots rEqZero, Polynomial.IsRoot, hfc, ← algebraMap_int_eq,
      Polynomial.eval_map_algebraMap]
    exact this
  have hR0Impl : R ≠ 0 := by
    intro h0
    obtain ⟨θ, hθ⟩ := Infinite.exists_notMem_finset traceEqZero.roots.toFinset
    exact hθ (Multiset.mem_toFinset.mpr (hmem θ (by rw [h0]; simp)))
  refine ⟨hR0Impl, ?_⟩
  refine Polynomial.Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) hR0Impl ?_
  rw [Multiset.le_iff_count]
  intro θ
  by_cases hθ : θ ∈ R.roots
  · have h2 := Multiset.one_le_count_iff_mem.mpr (hmem θ ((Polynomial.mem_roots hR0Impl).mp hθ))
    rw [Polynomial.roots_pow, Multiset.count_nsmul]
    calc Multiset.count θ R.roots ≤ Multiset.card R.roots := Multiset.count_le_card _ _
      _ ≤ R.natDegree := Polynomial.card_roots' _
      _ ≤ 2 * n ^ 2 := (polynomialLeTotalDegree Φ).trans hdn
      _ ≤ 2 * n ^ 2 * _ := Nat.le_mul_of_pos_right _ h2
  · rw [Multiset.count_eq_zero.mpr hθ]; exact Nat.zero_le _

theorem polynomialIdentity_221 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hx : Transcendental ℂ x)
    (hgen : ℂ⟮x, y⟯ = ⊤) (subalgebraInProof_8 : Polynomial (Polynomial ℂ)) (monicInProof_33 : subalgebraInProof_8.Monic)
    (polynomialEval_19 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y subalgebraInProof_8 = 0) (H : Polynomial (Polynomial ℂ))
    (polynomialEval_20 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom y H = 0) (e : L) (he : IsIntegralPolynomialCondition x e) :
    ∃ P : Polynomial (Polynomial ℂ), Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P =
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y (Polynomial.derivative H) * e := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have logHeightLeFinrank : ∀ P : Polynomial (Polynomial ℂ),
      Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P = Polynomial.aeval y P := fun P => rfl
  have : FaithfulSMul (Polynomial ℂ) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (transcendental_iff_injective.mp hx)
  let _ : Algebra (RatFunc ℂ) L := RatFunc.liftAlgebra ℂ L
  have : IsScalarTower (Polynomial ℂ) (RatFunc ℂ) L := RatFunc.isScalarTower_liftAlgebra ℂ L
  have hyA : IsIntegral (Polynomial ℂ) y := ⟨subalgebraInProof_8, monicInProof_33, polynomialEval_19⟩
  have hIsIntegralIdentity : IsIntegral (RatFunc ℂ) y := hyA.tower_top
  have aevalEqEvalEval : ∀ p : Polynomial ℂ, Polynomial.aeval x p ∈ (RatFunc ℂ)⟮y⟯ := by
    intro p
    have : Polynomial.aeval x p =
        algebraMap (RatFunc ℂ) L (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) := by
      rw [← IsScalarTower.algebraMap_apply]; rfl
    rw [this]; exact IntermediateField.algebraMap_mem _ _
  have htop : (RatFunc ℂ)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by rw [hgen]; trivial
    let E : IntermediateField ℂ L := ((RatFunc ℂ)⟮y⟯).toSubfield.toIntermediateField
      (fun q => by
        have h := aevalEqEvalEval (Polynomial.C q)
        rw [Polynomial.aeval_C] at h
        exact h)
    have hle : ℂ⟮x, y⟯ ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with rfl | hw
      · change w ∈ (RatFunc ℂ)⟮y⟯
        have h := aevalEqEvalEval Polynomial.X
        rwa [Polynomial.aeval_X] at h
      · rw [Set.mem_singleton_iff] at hw; subst hw
        change w ∈ (RatFunc ℂ)⟮w⟯
        exact IntermediateField.mem_adjoin_simple_self _ _
    exact hle hz
  have hadj : Algebra.adjoin (RatFunc ℂ) {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIsIntegralIdentity.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  have : FiniteDimensional (RatFunc ℂ) L := (PowerBasis.ofAdjoinEqTop hIsIntegralIdentity hadj).finite
  have hSpanGtWithLp := traceForm_dualSubmodule_adjoin (Polynomial ℂ) (RatFunc ℂ) hadj hyA
  have hSubmoduleIdentity_11 : e ∈ (Algebra.traceForm (RatFunc ℂ) L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Polynomial ℂ) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro w hw
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hw' : IsIntegral (Polynomial ℂ) w := adjoin_le_integralClosure hyA hw
    have hIsIntegralIdentity_3 : IsIntegral (Polynomial ℂ) (e * w) := IsIntegral.mul he hw'
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace hIsIntegralIdentity_3)
  rw [hSpanGtWithLp, Submodule.mem_smul_pointwise_iff_exists] at hSubmoduleIdentity_11
  obtain ⟨z, hz, hSubringMemDep⟩ := hSubmoduleIdentity_11
  have hsep : (minpoly (RatFunc ℂ) y).Separable := Algebra.IsSeparable.isSeparable (RatFunc ℂ) y
  have hNeInProof := hsep.aeval_derivative_ne_zero (minpoly.aeval (RatFunc ℂ) y)
  have hMinpolyIdentity := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc ℂ) hyA
  rw [hMinpolyIdentity, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at hNeInProof hSubringMemDep
  have hz' : Polynomial.aeval y (Polynomial.derivative (minpoly (Polynomial ℂ) y)) * e = z := by
    rw [← hSubringMemDep, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hNeInProof, one_mul]
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hyA (p := H) polynomialEval_20
  have subringIdentity_57 := minpoly.aeval (Polynomial ℂ) y
  have differentiableOnBall_4 : Polynomial.aeval y (Polynomial.derivative H) * e = Polynomial.aeval y h * z := by
    rw [hh, Polynomial.derivative_mul, map_add, map_mul, map_mul, subringIdentity_57, zero_mul, add_zero, ← hz']
    ring
  have hmem : Polynomial.aeval y h * z ∈ Algebra.adjoin (Polynomial ℂ) {y} :=
    Subalgebra.mul_mem _ (Polynomial.aeval_mem_adjoin_singleton _ _) hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  exact ⟨P, by rw [logHeightLeFinrank, logHeightLeFinrank]; exact hP.trans differentiableOnBall_4.symm⟩

theorem degreeOfEqZero_3 (a : Polynomial ℂ) :
    degreeOf 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) a) = 0 := by
  refine Nat.le_zero.mp ?_
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (degreeOf_add_le _ _ _).trans (max_le hp hq)
  | monomial k r =>
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_pow_le _ _ _).trans ?_
    rw [degreeOf_X]; simp

theorem supportEqPolynomial_2 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (Q : Polynomial (Polynomial ℂ))
    (d : ℕ) (hQ : Q.natDegree < d) : ∃ P : MvPolynomial (Fin 2) ℂ, (∀ m ∈ P.support, m 1 < d) ∧
      aeval ![x, y] P = Polynomial.eval₂ (Polynomial.aeval x).toRingHom y Q := by
  refine ⟨∑ j ∈ Finset.range d,
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Q.coeff j) * X 1 ^ j, ?_, ?_⟩
  · intro m hm
    have h1 : degreeOf 1 (∑ j ∈ Finset.range d,
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Q.coeff j) * X 1 ^ j) ≤ d - 1 := by
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j hj => ?_)
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOfEqZero_3, zero_add]
      refine (degreeOf_pow_le _ _ _).trans ?_
      rw [degreeOf_X, Finset.mem_range] at *
      simp only [↓reduceIte, mul_one]
      omega
    have := monomial_le_degreeOf 1 hm
    have hd : 0 < d := by omega
    omega
  · conv_rhs => rw [Polynomial.as_sum_range' Q d hQ]
    rw [Polynomial.eval₂_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval₂_monomial, map_mul, map_pow, MvPolynomial.aeval_X,
      ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    simp

theorem fieldInf {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : CardSubmoduleCondition_3 n c f Φ L x y) : MvPolynomialSupportCondition_9 n Φ f x y := by
  intro e he
  obtain ⟨-, hx, hgen, hΦ, -⟩ := hP.field
  have hd := totalDegreePos_5 hP.vanishingIdealEqIdeal.1
  have hc := coeffNeZero_25 (hP.inf _ rfl).1 hd
  have hTotalDegreeIdentity_7 : Φ.totalDegree ≤ n := hP.vanishingIdealEqIdeal.2
  have hdn : (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ 2 * n ^ 2 := by
    have h1 : Φ.totalDegree + (Φ.totalDegree - 1) ≤ 2 * n := by omega
    calc (Φ.totalDegree + (Φ.totalDegree - 1)) * Φ.totalDegree ≤ (2 * n) * n :=
          Nat.mul_le_mul h1 hTotalDegreeIdentity_7
      _ = 2 * n ^ 2 := by ring
  have rEqZero : f.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h
    have hf : f = 0 := (Polynomial.map_eq_zero_iff (Int.castRingHom ℂ).injective_int).mp h
    exact hP.cover.1.1.ne_zero (by rw [hf, Polynomial.map_zero])
  set φ : Polynomial ℂ →+* L := (Polynomial.aeval x).toRingHom with hφ
  set G := polynomialInProof_116 Φ with hG
  set subalgebraInProof_8 := Polynomial.C (Polynomial.C (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹) * G
    with monicInProof_33
  have hSubalgebraEqPolynomialCoeff : subalgebraInProof_8.Monic := polynomialCoeff_5 hc
  have polynomialEval_19 : Polynomial.eval₂ φ y G = 0 := by
    rw [hφ, hG, polynomialEqMvPolynomial_10]; exact hΦ
  have hPolynomialIdentity_50 : Polynomial.eval₂ φ y subalgebraInProof_8 = 0 := by rw [monicInProof_33, Polynomial.eval₂_mul, polynomialEval_19, mul_zero]
  obtain ⟨colIdentityMemValuationSubring, hP1⟩ := polynomialIdentity_221 hx hgen subalgebraInProof_8 hSubalgebraEqPolynomialCoeff hPolynomialIdentity_50 G polynomialEval_19 e he
  obtain ⟨hR0Impl, W, hW⟩ := polynomialDistinct_15 (n := n) hP.cover.2 rEqZero hc hdn
  have hRenameIdentity : G.natDegree = Φ.totalDegree := polynomialEqTotalDegree_3 hc
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant G
    (Polynomial.derivative G) (m := Φ.totalDegree) (n := Φ.totalDegree - 1) hRenameIdentity.le
    ((Polynomial.natDegree_derivative_le G).trans (by rw [hRenameIdentity])) (Or.inl (by omega))
  have hres := congrArg (Polynomial.eval₂ φ y) hpq
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, polynomialEval_19, zero_mul, zero_add,
    Polynomial.eval₂_C] at hres
  have hfx : Polynomial.aeval x f ^ (2 * n ^ 2) =
      φ ((f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2)) := by
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap]
  have key : Polynomial.aeval x f ^ (2 * n ^ 2) * e =
      Polynomial.eval₂ φ y (Polynomial.C W * q * colIdentityMemValuationSubring) := by
    rw [hfx, hW, map_mul, ← hres, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hP1]
    ring
  set BinaryPolynomialImpl := Polynomial.C W * q * colIdentityMemValuationSubring
  have hZeroLeIdentity_5 : subalgebraInProof_8 ≠ 1 := by
    intro h1; rw [h1, Polynomial.eval₂_one] at hPolynomialIdentity_50; exact one_ne_zero hPolynomialIdentity_50
  have hlt : (BinaryPolynomialImpl %ₘ subalgebraInProof_8).natDegree < Φ.totalDegree :=
    (Polynomial.natDegree_modByMonic_lt BinaryPolynomialImpl hSubalgebraEqPolynomialCoeff hZeroLeIdentity_5).trans_le
      ((Polynomial.natDegree_C_mul_le _ _).trans hRenameIdentity.le)
  have hmodImpl : Polynomial.eval₂ φ y (BinaryPolynomialImpl %ₘ subalgebraInProof_8) = Polynomial.eval₂ φ y BinaryPolynomialImpl := by
    conv_rhs => rw [← Polynomial.modByMonic_add_div BinaryPolynomialImpl subalgebraInProof_8]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hPolynomialIdentity_50, zero_mul, add_zero]
  obtain ⟨P, hPs, hPe⟩ := supportEqPolynomial_2 x y (BinaryPolynomialImpl %ₘ subalgebraInProof_8) Φ.totalDegree hlt
  exact ⟨P, hPs, by rw [hPe, hmodImpl, key]⟩

theorem monomialEqTotalDegree (P : MvPolynomial (Fin 2) ℂ) (D : ℕ) (hNatDegreeLeN : P.totalDegree ≤ D)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) : ∀ (k : ℕ) (m : Fin 2 →₀ ℕ) (a : ℂ) (B : ℕ), m 1 = k →
    m 0 + m 1 ≤ B → ∃ H R : MvPolynomial (Fin 2) ℂ, monomial m a = P * H + R ∧
      R.totalDegree ≤ B ∧ ∀ m' ∈ R.support, m' 1 < D := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m a B hk hB
  by_cases hlt : m 1 < D
  · refine ⟨0, monomial m a, by ring, ?_, ?_⟩
    · exact (totalDegree_monomial_le m a).trans ((sumEqAdd_21 m).le.trans hB)
    · intro m' hm'
      have := support_monomial_subset hm'
      rw [Finset.mem_singleton] at this
      rw [this]; exact hlt
  · rw [not_lt] at hlt
    set c0 := P.coeff (Finsupp.single 1 D) with hc0
    set m' := m - Finsupp.single 1 D with hm'
    have hm : m = m' + Finsupp.single 1 D :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hlt)).symm
    have hPderivIdentity : m' 0 = m 0 := by simp [hm']
    have hHmIdentity_2 : m' 1 = m 1 - D := by simp [hm']
    set PrImpl := P - monomial (Finsupp.single 1 D) c0 with primeInProof_32
    have hPEqDet : P = monomial (Finsupp.single 1 D) c0 + PrImpl := by rw [primeInProof_32]; ring
    have hkeyImpl : monomial m a = P * monomial m' (a / c0) -
        ∑ b ∈ PrImpl.support, monomial (m' + b) (a / c0 * PrImpl.coeff b) := by
      have h1 : PrImpl * monomial m' (a / c0) =
          ∑ b ∈ PrImpl.support, monomial (m' + b) (a / c0 * PrImpl.coeff b) := by
        conv_lhs => rw [PrImpl.as_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [monomial_mul_monomial, add_comm b m', mul_comm (PrImpl.coeff b)]
      rw [← h1, hPEqDet, add_mul, add_sub_cancel_right, monomial_mul_monomial,
        add_comm (Finsupp.single 1 D) m', ← hm, mul_div_cancel₀ a hc]
    have htermImpl : ∀ b ∈ PrImpl.support, ∃ H R : MvPolynomial (Fin 2) ℂ,
        monomial (m' + b) (a / c0 * PrImpl.coeff b) = P * H + R ∧ R.totalDegree ≤ B ∧
          ∀ m'' ∈ R.support, m'' 1 < D := by
      intro b hb
      have hBNotMemRoots : b ≠ Finsupp.single 1 D := by
        intro h
        rw [MvPolynomial.mem_support_iff, primeInProof_32, coeff_sub, coeff_monomial, if_pos h.symm, h, hc0,
          sub_self] at hb
        exact hb rfl
      have hbs : b ∈ P.support := by
        rw [MvPolynomial.mem_support_iff] at hb ⊢
        rwa [primeInProof_32, coeff_sub, coeff_monomial, if_neg (Ne.symm hBNotMemRoots), sub_zero] at hb
      have hbdImpl : b 0 + b 1 ≤ D := by
        have := le_totalDegree hbs
        rw [sumEqAdd_21] at this
        omega
      have hb1 : b 1 < D := by
        by_contra hcon
        apply hBNotMemRoots
        ext i
        fin_cases i
        · simp; omega
        · simp; omega
      refine ih ((m' + b) 1) ?_ _ _ B rfl ?_
      · simp only [Finsupp.add_apply]; omega
      · simp only [Finsupp.add_apply]; omega
    choose! rangeInProof_4 subalgebraEnd_3 computableInProof_142 hInsertNotMem hRs using htermImpl
    refine ⟨monomial m' (a / c0) - ∑ b ∈ PrImpl.support, rangeInProof_4 b, -∑ b ∈ PrImpl.support, subalgebraEnd_3 b, ?_, ?_, ?_⟩
    · rw [hkeyImpl, Finset.sum_congr rfl computableInProof_142, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    · rw [totalDegree_neg]
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => hInsertNotMem b hb)
    · intro m'' hHmIdentity
      rw [support_neg] at hHmIdentity
      obtain ⟨b, hb, hbmImpl⟩ := Finset.mem_biUnion.1 (support_sum hHmIdentity)
      exact hRs b hb m'' hbmImpl

theorem qEqTotalDegree (P : MvPolynomial (Fin 2) ℂ) (D : ℕ) (hNatDegreeLeN : P.totalDegree ≤ D)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) (Q : MvPolynomial (Fin 2) ℂ) :
    ∃ H R : MvPolynomial (Fin 2) ℂ, Q = P * H + R ∧ R.totalDegree ≤ Q.totalDegree ∧
      ∀ m ∈ R.support, m 1 < D := by
  have htermImpl : ∀ b ∈ Q.support, ∃ H R : MvPolynomial (Fin 2) ℂ,
      monomial b (Q.coeff b) = P * H + R ∧ R.totalDegree ≤ Q.totalDegree ∧
        ∀ m ∈ R.support, m 1 < D := by
    intro b hb
    have := le_totalDegree hb
    rw [sumEqAdd_21] at this
    exact monomialEqTotalDegree P D hNatDegreeLeN hc (b 1) b _ _ rfl this
  choose! rangeInProof_4 subalgebraEnd_3 computableInProof_142 hInsertNotMem hRs using htermImpl
  refine ⟨∑ b ∈ Q.support, rangeInProof_4 b, ∑ b ∈ Q.support, subalgebraEnd_3 b, ?_, ?_, ?_⟩
  · conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_congr rfl computableInProof_142, Finset.sum_add_distrib, ← Finset.mul_sum]
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => hInsertNotMem b hb)
  · intro m hm
    obtain ⟨b, hb, hbmImpl⟩ := Finset.mem_biUnion.1 (support_sum hm)
    exact hRs b hb m hbmImpl

theorem polynomialLeNatDegree_9 (p : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [Finset.mem_range] at hi
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]; omega

theorem valueEqZero_1055 (p : Polynomial ℂ) (m : Fin 2 →₀ ℕ)
    (hm : m ∈ (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).support) : m 1 = 0 := by
  rw [Polynomial.aeval_eq_sum_range] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hm)
  rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial] at hi
  have := support_monomial_subset hi
  rw [Finset.mem_singleton] at this
  rw [this]; simp

theorem aevalEqPolynomial_32 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (p : Polynomial ℂ) :
    aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = Polynomial.aeval x p := by
  rw [← Polynomial.aeval_algHom_apply, aeval_X]; simp

theorem kEqZero_3 (P K : MvPolynomial (Fin 2) ℂ) (D : ℕ)
    (hc : P.coeff (Finsupp.single 1 D) ≠ 0) (hdvd : P ∣ K) (hK : ∀ m ∈ K.support, m 1 < D) :
    K = 0 := by
  by_contra hK0
  obtain ⟨H, rfl⟩ := hdvd
  have hP0 : P ≠ 0 := fun h => hc (by simp [h])
  have hH0 : H ≠ 0 := fun h => hK0 (by rw [h, mul_zero])
  have hgeImpl : D ≤ degreeOf 1 (P * H) := by
    rw [degreeOf_mul_eq hP0 hH0]
    have := monomial_le_degreeOf 1 ((MvPolynomial.mem_support_iff).2 hc)
    simp at this
    omega
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hK0 (support_eq_empty.1 h))
  have hNNRealIdentity : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (hK m hm)
  have := (degreeOf_lt_iff hNNRealIdentity).2 hK
  omega

theorem aevalInProof_52 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hy : IsIntegralPolynomialCondition x y)
    (Q : MvPolynomial (Fin 2) ℂ) : IsIntegralPolynomialCondition x (aeval ![x, y] Q) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y at hy
  change IsIntegral (Polynomial ℂ) (aeval ![x, y] Q)
  have hx : IsIntegral (Polynomial ℂ) x := by
    have := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := Polynomial.X)
    rwa [show algebraMap (Polynomial ℂ) L Polynomial.X = x from Polynomial.aeval_X x] at this
  have hvImpl : ∀ i, IsIntegral (Polynomial ℂ) (![x, y] i) := by
    intro i; fin_cases i
    · exact hx
    · exact hy
  induction Q using MvPolynomial.induction_on with
  | C q =>
    have : aeval ![x, y] (C q) = algebraMap (Polynomial ℂ) L (Polynomial.C q) := by
      rw [aeval_C]; exact (Polynomial.aeval_C x q).symm
    rw [this]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hvImpl i)

theorem aevalPolynomial_7 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (P : MvPolynomial (Fin 2) ℂ)
    (D : ℕ) (hNatDegreeLeN : P.totalDegree ≤ D) (hc : P.coeff (Finsupp.single 1 D) ≠ 0)
    (hP : aeval ![x, y] P = 0) : IsIntegralPolynomialCondition x y := by
  obtain ⟨H, R, hQ, -, hR⟩ := qEqTotalDegree P D hNatDegreeLeN hc (X 1 ^ D)
  have hyDImpl : y ^ D = aeval ![x, y] R := by
    have := congrArg (aeval ![x, y]) hQ
    simpa [hP] using this
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  change IsIntegral (Polynomial ℂ) y
  refine ⟨Polynomial.X ^ D - ∑ b ∈ R.support,
    Polynomial.C (Polynomial.C (R.coeff b) * Polynomial.X ^ (b 0)) * Polynomial.X ^ (b 1),
    Polynomial.monic_X_pow_sub ?_, ?_⟩
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro b hb
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 (hR b hb))
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hyDImpl, Polynomial.eval₂_finsetSum, sub_eq_zero]
    conv_lhs => rw [R.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    change _ = Polynomial.aeval x (Polynomial.C (R.coeff b) * Polynomial.X ^ (b 0)) * y ^ (b 1)
    simp [mul_assoc]

theorem polynomialAeval_12 {L : Type} [Field L] [Algebra ℂ L] {x u v w : L} (hu : IsIntegralPolynomialCondition x u)
    (hvImpl : IsIntegralPolynomialCondition x v) (hw : IsIntegralPolynomialCondition x w) : IsIntegralPolynomialCondition x (u - v * w) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hu' : IsIntegral (Polynomial ℂ) u := hu
  have hv' : IsIntegral (Polynomial ℂ) v := hvImpl
  have hw' : IsIntegral (Polynomial ℂ) w := hw
  exact hu'.sub (hv'.mul hw')

theorem coeffNeZero_26 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hP : CardSubmoduleCondition_3 n c f Φ L x y) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  set t : Polynomial ℂ := aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) with ht
  obtain ⟨hdegImpl, hsep, -⟩ := hP.inf t ht
  have hNeInProof : t ≠ 0 := hsep.ne_zero
  have hlt : t.degree < Φ.totalDegree := by
    rw [ht, homogeneousComponent_apply, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hms, hmdImpl⟩ := hm
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hmdImpl
    have hm1 : m 1 < Φ.totalDegree := by
      by_contra hcon
      have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [MvPolynomial.mem_support_iff, this] at hms
      exact hms h0
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul,
      Polynomial.algebraMap_eq]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.2 hm1)
  rw [Polynomial.degree_eq_natDegree hNeInProof, hdegImpl] at hlt
  exact lt_irrefl _ hlt

theorem coeffFinsupp_3 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : CardSubmoduleCondition_3 n c f Φ L x y) (hZImpl : MvPolynomialAevalCondition_44 Φ x y) (hD : MvPolynomialSupportCondition_9 n Φ f x y) :
    NumberFieldFinrankCondition_12 n f x y ∧ PolynomialMvPolynomialCondition_38 n f x y := by
  have hc0 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := coeffNeZero_26 hP
  have hNatDegreeLeN : Φ.totalDegree ≤ Φ.totalDegree := le_rfl
  have polynomialAeval_27 : aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  have hDn : Φ.totalDegree ≤ n := hP.vanishingIdealEqIdeal.2
  have hy : IsIntegralPolynomialCondition x y := aevalPolynomial_7 Φ _ hNatDegreeLeN hc0 polynomialAeval_27
  have rEqZero : f ≠ 0 := by
    intro h; apply hP.cover.1.1.ne_zero; rw [h, Polynomial.map_zero]
  refine ⟨?_, ?_⟩
  · intro e he m
    obtain ⟨P0, hMultiplicative_27, hP0⟩ := hD e he
    set algebraMapIdentity_5 := f.map (Int.castRingHom ℂ) with hfq
    have hfx : Polynomial.aeval x algebraMapIdentity_5 = Polynomial.aeval x f := by
      rw [hfq, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
    have hPolynomialDistinct_13 : algebraMapIdentity_5 ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 rEqZero
    set g := algebraMapIdentity_5 ^ (m + 2 * n ^ 2) with hg
    have hg0 : g ≠ 0 := pow_ne_zero _ hPolynomialDistinct_13
    have hgd : g.natDegree = (m + 2 * n ^ 2) * f.natDegree := by
      rw [hg, Polynomial.natDegree_pow, hfq,
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
    set W : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) / g) * X 1 ^ (b 1)
      with hW
    set P' : MvPolynomial (Fin 2) ℂ := ∑ b ∈ P0.support, C (P0.coeff b) *
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) % g) * X 1 ^ (b 1)
      with hP'
    have hsplit : P0 = Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g * W + P' := by
      conv_lhs => rw [P0.as_sum]
      rw [hW, hP', Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hdivImpl : (Polynomial.X ^ (b 0) : Polynomial ℂ) =
          g * (Polynomial.X ^ (b 0) / g) + Polynomial.X ^ (b 0) % g :=
        (EuclideanDomain.div_add_mod _ _).symm
      have hX : (X 0 : MvPolynomial (Fin 2) ℂ) ^ (b 0) =
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g *
            Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) / g) +
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (Polynomial.X ^ (b 0) % g) := by
        rw [← map_mul, ← map_add, ← hdivImpl, map_pow, Polynomial.aeval_X]
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, hX]
      ring
    have coeffReverse : IsIntegralPolynomialCondition x (aeval ![x, y] W) := aevalInProof_52 hy W
    have hgx : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) g) =
        Polynomial.aeval x f ^ m * Polynomial.aeval x f ^ (2 * n ^ 2) := by
      rw [aevalEqPolynomial_32, hg, map_pow, hfx, ← pow_add]
    have hfm : IsIntegralPolynomialCondition x (Polynomial.aeval x f ^ m) := by
      have := aevalInProof_52 hy (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (algebraMapIdentity_5 ^ m))
      rwa [aevalEqPolynomial_32, map_pow, hfx] at this
    refine ⟨e - Polynomial.aeval x f ^ m * aeval ![x, y] W, aeval ![x, y] W,
      polynomialAeval_12 he hfm coeffReverse, coeffReverse, by ring, P', ?_, ?_⟩
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
      refine (totalDegree_mul _ _).trans ?_
      refine (add_le_add ((totalDegree_mul _ _).trans
        (add_le_add (totalDegree_C _).le (polynomialLeNatDegree_9 _))) (totalDegree_X_pow _ _).le).trans ?_
      have h1 : (Polynomial.X ^ (b 0) % g).natDegree ≤ g.natDegree := by
        by_cases hr : Polynomial.X ^ (b 0) % g = 0
        · rw [hr, Polynomial.natDegree_zero]; exact Nat.zero_le _
        · exact Polynomial.natDegree_le_natDegree (Polynomial.degree_mod_lt _ hg0).le
      have h2 := hMultiplicative_27 b hb
      rw [hgd] at h1
      generalize (m + 2 * n ^ 2) * f.natDegree = K at h1 ⊢
      omega
    · have := congrArg (aeval ![x, y]) hsplit
      rw [hP0, map_add, map_mul, hgx] at this
      linear_combination -this
  · intro e he G Q B hG hQ hQe
    obtain ⟨P0, hMultiplicative_27, hP0⟩ := hD e he
    obtain ⟨H, R, hQR, hInsertNotMem, hRs⟩ := qEqTotalDegree Φ _ hNatDegreeLeN hc0 Q
    have hAevalIdentity_88 := aevalEqPolynomial_32 x y G
    have hK : R - Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) G * P0 = 0 := by
      apply kEqZero_3 Φ _ Φ.totalDegree hc0
      · apply hZImpl
        have := congrArg (aeval ![x, y]) hQR
        rw [map_add, map_mul, polynomialAeval_27, zero_mul, zero_add, hQe] at this
        rw [map_sub, map_mul, hAevalIdentity_88, hP0, ← this, sub_self]
      · intro m hm
        rcases Finset.mem_union.1 (support_sub (Fin 2) _ _ hm) with h | h
        · exact hRs m h
        · obtain ⟨u, hu, v, hvImpl, rfl⟩ := Finset.mem_add.1 (support_mul _ _ h)
          rw [Finsupp.add_apply, valueEqZero_1055 G u hu, zero_add]
          exact hMultiplicative_27 v hvImpl
    have isOfFinAddOrderInProof_5 := sub_eq_zero.1 hK
    have hMulZeroDistinct : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) G ≠ 0 := by
      intro h0
      apply hG
      have : Polynomial.aeval x G = 0 := by rw [← hAevalIdentity_88, h0, map_zero]
      exact (transcendental_iff_injective.1 hP.field.2.1) (this.trans (map_zero _).symm)
    refine ⟨P0, ?_, hP0⟩
    by_cases hAevalDistinct_10 : P0 = 0
    · rw [hAevalDistinct_10, totalDegree_zero]; exact Nat.zero_le _
    · have := totalDegree_mul_of_isDomain hMulZeroDistinct hAevalDistinct_10
      rw [← isOfFinAddOrderInProof_5] at this
      omega

def polynomialInProof_115 (t : ℕ) : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C)
    (Polynomial.C Polynomial.X * Polynomial.X ^ t)

theorem polynomialEqCoeff_14 (t : ℕ) (g : Polynomial (Polynomial ℂ)) (N j : ℕ) :
    ((polynomialInProof_115 t g).coeff N).coeff j =
      if j * t ≤ N then (g.coeff j).coeff (N - j * t) else 0 := by
  have h2 : polynomialInProof_115 t g = ∑ k ∈ g.support, Polynomial.C (Polynomial.X ^ k) *
      (Polynomial.X ^ (k * t) * (g.coeff k).map Polynomial.C) := by
    rw [polynomialInProof_115, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, ← pow_mul, ← Polynomial.C_pow, Polynomial.coe_mapRingHom]
    ring
  have h3 : ∀ k, ((Polynomial.C (Polynomial.X ^ k) * (Polynomial.X ^ (k * t) *
      (g.coeff k).map Polynomial.C) : Polynomial (Polynomial ℂ)).coeff N).coeff j =
      if k = j ∧ k * t ≤ N then (g.coeff k).coeff (N - k * t) else 0 := by
    intro k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    by_cases h5 : k = j
    · subst h5
      by_cases h4 : k * t ≤ N
      · simp [h4, Polynomial.coeff_map]
      · simp [h4]
    · rw [if_neg (fun h : k = j ∧ k * t ≤ N => h5 h.1)]
      split_ifs with h6Impl h7
      · rw [Polynomial.coeff_map, Polynomial.coeff_C, if_neg (by omega)]
      · simp
      · rfl
  rw [h2, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
    Finset.sum_congr rfl fun k _ => h3 k]
  by_cases hj : j ∈ g.support
  · rw [Finset.sum_eq_single j (fun k _ hk => if_neg fun h => hk h.1) (fun h => absurd hj h)]
    simp
  · rw [Finset.sum_eq_zero fun k hk => if_neg fun h : k = j ∧ k * t ≤ N => hj (h.1 ▸ hk)]
    rw [Polynomial.notMem_support_iff.mp hj]; simp

theorem polynomialLeW (t W : ℕ) (g : Polynomial (Polynomial ℂ))
    (h : ∀ j, (g.coeff j).natDegree + j * t ≤ W ∨ g.coeff j = 0) :
    (polynomialInProof_115 t g).natDegree ≤ W := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  ext j
  rw [polynomialEqCoeff_14, Polynomial.coeff_zero]
  split_ifs with hjtImpl
  · rcases h j with h | h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [h, Polynomial.coeff_zero]
  · rfl

theorem coeffLePolynomial (t : ℕ) (g : Polynomial (Polynomial ℂ)) (j : ℕ) (hj : g.coeff j ≠ 0) :
    (g.coeff j).natDegree + j * t ≤ (polynomialInProof_115 t g).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  intro h0
  have := polynomialEqCoeff_14 t g ((g.coeff j).natDegree + j * t) j
  rw [h0, Polynomial.coeff_zero, if_pos (by omega), Nat.add_sub_cancel] at this
  exact hj (Polynomial.leadingCoeff_eq_zero.mp this.symm)

theorem polynomialNeZero_25 (t : ℕ) (g : Polynomial (Polynomial ℂ)) (hg : g ≠ 0) :
    polynomialInProof_115 t g ≠ 0 := by
  intro h0
  apply hg
  ext j k
  have := polynomialEqCoeff_14 t g (k + j * t) j
  rw [h0, if_pos (by omega), Nat.add_sub_cancel] at this
  simpa using this.symm

theorem detLeMul_4 {m : ℕ} (N : Matrix (Fin m) (Fin m) (Polynomial (Polynomial ℂ)))
    (W : ℕ) (h : ∀ i j, (N i j).natDegree ≤ W) : N.det.natDegree ≤ m * W := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (N (σ i) i).natDegree ≤ ∑ _i : Fin m, W := Finset.sum_le_sum fun i _ => h _ _
    _ = m * W := by simp

theorem charpolyEqZero_4 {L : Type} [Field L] [Algebra ℂ L] (x y z : L) {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) (Polynomial ℂ))
    (hM : ∀ j : Fin m, z * y ^ (j : ℕ) = ∑ i, Polynomial.aeval x (M j i) * y ^ (i : ℕ)) :
    M.charpoly.eval₂ (Polynomial.aeval x).toRingHom z = 0 := by
  set M' := M.map (Polynomial.aeval x).toRingHom with hM'
  set v : Fin m → L := fun i => y ^ (i : ℕ) with hv'
  have hvImpl : M'.mulVec v = z • v := by
    ext j
    show ∑ i, (Polynomial.aeval x) (M j i) * y ^ (i : ℕ) = z * y ^ (j : ℕ)
    exact (hM j).symm
  have hpowImpl : ∀ k : ℕ, (M' ^ k).mulVec v = z ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hvImpl, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have key : ∀ p : Polynomial L,
      (Polynomial.aeval M' p).mulVec v = (Polynomial.aeval z p) • v := by
    intro p
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mulVec, hpowImpl, smul_smul, smul_eq_mul]
  have h0 := key M'.charpoly
  rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec] at h0
  have h1 := congrFun h0 ⟨0, hm⟩
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, v, pow_zero, mul_one] at h1
  rw [hM', Matrix.charpoly_map, Polynomial.aeval_def, Polynomial.eval₂_map] at h1
  simpa using h1.symm

def PolynomialNatDegreeCondition_28 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m N : ℕ) (z : L) : Prop :=
  ∃ g : Fin m → Polynomial ℂ, (∀ i, (g i).natDegree ≤ N) ∧
    z = ∑ i, Polynomial.aeval x (g i) * y ^ (i : ℕ)

theorem multiplicativeInProof_9 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m N : ℕ) :
    PolynomialNatDegreeCondition_28 x y m N 0 :=
  ⟨0, fun i => by simp, by simp⟩

theorem hgPolynomial {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {z w : L}
    (hz : PolynomialNatDegreeCondition_28 x y m N z) (hw : PolynomialNatDegreeCondition_28 x y m N w) :
    PolynomialNatDegreeCondition_28 x y m N (z + w) := by
  obtain ⟨g, hg, rfl⟩ := hz
  obtain ⟨g', hg', rfl⟩ := hw
  refine ⟨g + g', fun i => (Polynomial.natDegree_add_le _ _).trans (max_le (hg i) (hg' i)), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem algebraMapInProof_145 {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {z : L} (q : ℂ)
    (hz : PolynomialNatDegreeCondition_28 x y m N z) : PolynomialNatDegreeCondition_28 x y m N (algebraMap ℂ L q * z) := by
  obtain ⟨g, hg, rfl⟩ := hz
  refine ⟨fun i => Polynomial.C q * g i,
    fun i => (Polynomial.natDegree_C_mul_le _ _).trans (hg i), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem sumMembership_83 {L : Type} [Field L] [Algebra ℂ L] {x y : L} {m N : ℕ} {ι : Type}
    (s : Finset ι) (F : ι → L) (h : ∀ i ∈ s, PolynomialNatDegreeCondition_28 x y m N (F i)) :
    PolynomialNatDegreeCondition_28 x y m N (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => hgPolynomial) (multiplicativeInProof_9 x y m N) h

theorem strongInductionOnPolynomialLe {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) :
    ∀ b a N, a + b ≤ N → PolynomialNatDegreeCondition_28 x y m N (x ^ a * y ^ b) := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro a N hab
  by_cases hb : b < m
  · refine ⟨fun i => if (i : ℕ) = b then Polynomial.X ^ a else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · rw [Polynomial.natDegree_X_pow]; omega
      · simp
    · rw [Finset.sum_eq_single ⟨b, hb⟩]
      · simp
      · intro i _ hi
        dsimp only
        rw [if_neg (fun h => hi (Fin.ext h))]
        simp
      · simp
  · replace hb : m ≤ b := Nat.le_of_not_lt hb
    have : x ^ a * y ^ b =
        ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (a + s 0) * y ^ (b - m + s 1)) := by
      have hb' : y ^ b = y ^ (b - m) * y ^ m := by rw [← pow_add, Nat.sub_add_cancel hb]
      rw [hb', hy, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pow_add, pow_add]
      ring
    rw [this]
    refine sumMembership_83 _ _ fun s hs => algebraMapInProof_145 _ (ih _ ?_ _ _ ?_)
    · have := (hS s hs).2
      omega
    · have := (hS s hs).1
      omega

theorem aevalInProof_60 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1)))
    (Q : MvPolynomial (Fin 2) ℂ) (N : ℕ) (hQ : Q.totalDegree ≤ N) :
    PolynomialNatDegreeCondition_28 x y m N (aeval ![x, y] Q) := by
  rw [aevalEqSupport_20]
  exact sumMembership_83 _ _ fun s hs => algebraMapInProof_145 _
    (strongInductionOnPolynomialLe x y m S cf hS hy _ _ _ ((addLeTotalDegree_4 Q s hs).trans hQ))

theorem aevalEqCoeff_24 (Φ : MvPolynomial (Fin 2) ℂ) :
    (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ).coeff
      Φ.totalDegree = Φ.coeff (Finsupp.single 1 Φ.totalDegree) := by
  set e := Φ.totalDegree
  set H := homogeneousComponent e Φ
  have htermImpl : ∀ s ∈ H.support, (Polynomial.C (H.coeff s) *
      (Polynomial.X ^ (s 1) : Polynomial ℂ)).coeff e =
      if s = Finsupp.single 1 e then Φ.coeff (Finsupp.single 1 e) else 0 := by
    intro s hs
    have hdegImpl : s 0 + s 1 = e := by
      have h1 := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_homogeneousComponent] at h1
      split_ifs at h1 with h2
      · rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h2
      · exact absurd rfl h1
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h3 : s = Finsupp.single 1 e
    · subst h3
      rw [if_pos rfl, if_pos (by simp), MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)]
      simp
    · rw [if_neg h3, if_neg]
      · simp
      · intro h4
        apply h3
        ext i
        fin_cases i <;> simp <;> omega
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  have hcongrImpl : ∀ s ∈ H.support, ((algebraMap ℂ (Polynomial ℂ)) (H.coeff s) *
      ∏ i, (![1, Polynomial.X] : Fin 2 → Polynomial ℂ) i ^ s i).coeff e =
      (Polynomial.C (H.coeff s) * (Polynomial.X ^ (s 1) : Polynomial ℂ)).coeff e := by
    intro s _
    congr 1
    simp [Fin.prod_univ_two]
  rw [Finset.sum_congr rfl hcongrImpl, Finset.sum_congr rfl htermImpl, Finset.sum_ite_eq']
  split_ifs with h5
  · rfl
  · have : H.coeff (Finsupp.single 1 e) = 0 := MvPolynomial.notMem_support_iff.mp h5
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos (by simp)] at this
    simp [this]

theorem totalDegreeEqAlgebraMap_2 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : CardSubmoduleCondition_3 n c f Φ L x y) :
    0 < Φ.totalDegree ∧ Φ.totalDegree ≤ n ∧
      ∃ (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ),
        (∀ t ∈ S, t 0 + t 1 ≤ Φ.totalDegree ∧ t 1 < Φ.totalDegree) ∧
        y ^ Φ.totalDegree = ∑ t ∈ S, algebraMap ℂ L (cf t) * (x ^ (t 0) * y ^ (t 1)) := by
  have hde : 0 < Φ.totalDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have h1 := hP.vanishingIdealEqIdeal.1
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0] at h1
    by_cases hc : Φ.coeff 0 = 0
    · rw [hc, MvPolynomial.C_0] at h1
      exact not_irreducible_zero h1
    · exact h1.not_isUnit ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
  refine ⟨hde, hP.vanishingIdealEqIdeal.2, ?_⟩
  have hlam : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    rw [← aevalEqCoeff_24]
    intro h0
    have h1 := (hP.inf _ rfl).1
    have h2 : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
        Polynomial ℂ) ≠ 0 := by
      intro h3
      rw [h3, Polynomial.natDegree_zero] at h1
      omega
    apply h2
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, h1]
    exact h0
  set e := Φ.totalDegree with he
  set t0 : Fin 2 →₀ ℕ := Finsupp.single 1 e with ht0Impl
  have hmem : t0 ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hlam
  have hrel := hP.field.2.2.2.1
  rw [aevalEqSupport_20, ← Finset.add_sum_erase _ _ hmem] at hrel
  have h00Impl : t0 0 = 0 := by simp [t0]
  have h01Impl : t0 1 = e := by simp [t0]
  rw [h00Impl, h01Impl, pow_zero, one_mul] at hrel
  have hl : algebraMap ℂ L (Φ.coeff t0) ≠ 0 := (map_ne_zero _).mpr hlam
  refine ⟨Φ.support.erase t0, fun u => -(Φ.coeff u) / Φ.coeff t0, ?_, ?_⟩
  · intro u hu
    have h1 := addLeTotalDegree_4 Φ u (Finset.mem_of_mem_erase hu)
    refine ⟨h1, lt_of_le_of_ne (by omega) fun h2 => Finset.ne_of_mem_erase hu ?_⟩
    ext i
    fin_cases i
    · simp [t0]
      omega
    · simp [t0, h2]
  · have h3 := eq_neg_of_add_eq_zero_left hrel
    have key : y ^ e = -(algebraMap ℂ L (Φ.coeff t0))⁻¹ * ∑ u ∈ Φ.support.erase t0,
        algebraMap ℂ L (Φ.coeff u) * (x ^ (u 0) * y ^ (u 1)) := by
      rw [neg_mul, ← mul_neg, ← h3, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
    rw [key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [map_div₀, map_neg]
    ring

theorem natDegreeEqPolynomial_9 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ)
    (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ) (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1)))
    (P : MvPolynomial (Fin 2) ℂ) :
    ∃ M : Matrix (Fin m) (Fin m) (Polynomial ℂ), (∀ i j, (M i j).natDegree ≤ P.totalDegree + m) ∧
      ∀ j : Fin m, aeval ![x, y] P * y ^ (j : ℕ) =
        ∑ i, Polynomial.aeval x (M j i) * y ^ (i : ℕ) := by
  have h : ∀ j : Fin m,
      PolynomialNatDegreeCondition_28 x y m (P.totalDegree + m) (aeval ![x, y] P * y ^ (j : ℕ)) := by
    intro j
    have h1 : aeval ![x, y] P * y ^ (j : ℕ) = aeval ![x, y] (P * MvPolynomial.X 1 ^ (j : ℕ)) := by
      simp
    rw [h1]
    refine aevalInProof_60 x y m S cf hS hy _ _ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine add_le_add le_rfl ((MvPolynomial.totalDegree_pow _ _).trans ?_)
    rw [MvPolynomial.totalDegree_X, mul_one]
    exact j.2.le
  choose g hg1 hg2 using h
  exact ⟨g, fun j i => hg1 j i, hg2⟩

theorem polynomialLeNatDegree_6 {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (t : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ t) (φ : Polynomial ℂ) :
    (polynomialInProof_115 t (M.charpoly.comp (Polynomial.C φ * Polynomial.X))).natDegree ≤
      m * (φ.natDegree + t) := by
  set ψ : Polynomial (Polynomial ℂ) →+* Polynomial (Polynomial ℂ) :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C φ * Polynomial.X) with hψ
  have h1 : polynomialInProof_115 t (M.charpoly.comp (Polynomial.C φ * Polynomial.X)) =
      ((polynomialInProof_115 t).comp ψ) M.charmatrix.det := rfl
  rw [h1, RingHom.map_det]
  apply detLeMul_4
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, map_sub]
  have hX : ((polynomialInProof_115 t).comp ψ Polynomial.X).natDegree ≤ φ.natDegree + t := by
    simp only [RingHom.comp_apply, ψ, polynomialInProof_115, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_mul_le.trans
      (add_le_add Polynomial.natDegree_map_le (Polynomial.natDegree_C_mul_X_pow_le _ _))
  have hC : ((polynomialInProof_115 t).comp ψ (Polynomial.C (M i j))).natDegree ≤ φ.natDegree + t := by
    simp only [RingHom.comp_apply, ψ, polynomialInProof_115, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_map_le.trans ((hM i j).trans (Nat.le_add_left _ _))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hC)
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    exact hX
  · rw [Matrix.diagonal_apply_ne _ hij, map_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _

theorem polynomialLeNatDegree_8 (g : Polynomial ℂ) :
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) g).totalDegree ≤ g.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)

theorem totalDegreeAeval_4 {n : ℕ} {L : Type} [Field L] [Algebra ℂ L] (x y : L) (m : ℕ) (hm : 0 < m)
    (hmn : m ≤ n) (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ)
    (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) : MvPolynomialAevalCondition_39 n x y := by
  intro A hA
  obtain ⟨M, hM1, hM2⟩ := natDegreeEqPolynomial_9 x y m S cf hS hy A
  set t := A.totalDegree + m with ht
  set SubmoduleCompletionIterateCondition := aeval ![x, y] A with hCoeffMemL
  have hχ := charpolyEqZero_4 x y SubmoduleCompletionIterateCondition hm M hM2
  have hmonImpl : M.charpoly.Monic := Matrix.charpoly_monic M
  have hdegImpl : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hwt := polynomialLeNatDegree_6 M t hM1 1
  rw [Polynomial.C_1, one_mul, Polynomial.comp_X, Polynomial.natDegree_one, zero_add] at hwt
  have hcoImpl : ∀ k, (M.charpoly.coeff k).natDegree ≤ m * t := by
    intro k
    by_cases hk : M.charpoly.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := coeffLePolynomial t M.charpoly k hk
      omega
  set j := M.charpoly.natTrailingDegree with hj
  have hj0 : M.charpoly.coeff j ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hmonImpl.ne_zero
  obtain ⟨h, hh⟩ : Polynomial.X ^ j ∣ M.charpoly := Polynomial.X_pow_dvd_iff.mpr fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hch : ∀ k, h.coeff k = M.charpoly.coeff (k + j) := by
    intro k
    rw [hh, Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
  have logHeightLeFinrank : Polynomial.eval₂ (Polynomial.aeval x).toRingHom SubmoduleCompletionIterateCondition h = 0 := by
    rw [hh, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hχ
    exact (mul_eq_zero.mp hχ).resolve_left (pow_ne_zero _ hA)
  rw [← Polynomial.X_mul_divX_add h, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at logHeightLeFinrank
  set h0 := h.coeff 0 with listHeightLog
  have hChartMonicDistinct : h0 ≠ 0 := by rw [listHeightLog, hch, zero_add]; exact hj0
  have hlc : h0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hChartMonicDistinct
  set ι : Polynomial ℂ →+* MvPolynomial (Fin 2) ℂ :=
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)).toRingHom with hι
  have hcomp : (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom.comp ι =
      (Polynomial.aeval x).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro q
      simp [ι]
    · simp [ι]
  refine ⟨MvPolynomial.C (-h0.leadingCoeff⁻¹) * (h.divX).eval₂ ι A,
    Polynomial.C h0.leadingCoeff⁻¹ * h0, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  · have h1 : aeval ![x, y] ((h.divX).eval₂ ι A) =
        Polynomial.eval₂ (Polynomial.aeval x).toRingHom SubmoduleCompletionIterateCondition h.divX := by
      have := Polynomial.hom_eval₂ h.divX ι
        (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom A
      rw [hcomp] at this
      exact this
    rw [map_mul, h1, MvPolynomial.aeval_C, map_mul, Polynomial.aeval_C]
    have h2 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom SubmoduleCompletionIterateCondition h.divX * SubmoduleCompletionIterateCondition =
        -Polynomial.aeval x h0 := by
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_left logHeightLeFinrank
    rw [mul_assoc, h2]
    simp only [map_neg, map_inv₀]
    ring
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hi1 : (h.divX).coeff i = M.charpoly.coeff (i + 1 + j) := by
      rw [Polynomial.coeff_divX, hch]
    have hi2Impl : i + 1 + j ≤ m := by
      rw [← hdegImpl]
      apply Polynomial.le_natDegree_of_ne_zero
      rw [← hi1]
      exact Polynomial.mem_support_iff.mp hi
    have hDivXIdentity : (ι ((h.divX).coeff i)).totalDegree ≤ m * t :=
      (polynomialLeNatDegree_8 _).trans (hi1 ▸ hcoImpl _)
    have hMemIccIdentity : (A ^ i).totalDegree ≤ m * t := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      exact Nat.mul_le_mul (by omega) (by omega)
    have hTotalDegreeEqMulLeMul : m * t ≤ n * (A.totalDegree + n) := Nat.mul_le_mul hmn (by omega)
    nlinarith
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have h3 : h0.natDegree ≤ m * t := by
      rw [listHeightLog, hch, zero_add]
      exact hcoImpl j
    exact h3.trans (Nat.mul_le_mul hmn (by omega))

theorem boundRangeLeTrans {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (hx : Transcendental ℂ x)
    (hf : f.map (Int.castRingHom ℂ) ≠ 0) (S : Finset (Fin 2 →₀ ℕ)) (cf : (Fin 2 →₀ ℕ) → ℂ)
    (hS : ∀ s ∈ S, s 0 + s 1 ≤ m ∧ s 1 < m)
    (hy : y ^ m = ∑ s ∈ S, algebraMap ℂ L (cf s) * (x ^ (s 0) * y ^ (s 1))) :
    MatrixConditionQuantitativeCondition n f x y := by
  intro e D he hN hD
  obtain ⟨P, hP1, hP2⟩ := hN
  have hn : 1 ≤ n := by omega
  have hDn : D ≤ boundRange n := le_trans (by nlinarith) hD
  refine ⟨⟨P, hP1.trans hDn, hP2⟩, ?_⟩
  obtain ⟨M, hM1, hM2⟩ := natDegreeEqPolynomial_9 x y m S cf hS hy P
  set t := P.totalDegree + m with ht
  set φ : Polynomial ℂ := (f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2) with hφ
  have hConstantCoeffEqZero : φ ≠ 0 := pow_ne_zero _ hf
  have sumSubtypeAddSumSubtype_2 : Polynomial.aeval x φ = Polynomial.aeval x f ^ (2 * n ^ 2) := by
    rw [hφ, map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  have hmonImpl : M.charpoly.Monic := Matrix.charpoly_monic M
  have hdegImpl : M.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  set g := M.charpoly.comp (Polynomial.C φ * Polynomial.X) with hg
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (Polynomial ℂ) L) :=
    transcendental_iff_injective.mp hx
  have _ : Module.IsTorsionFree (Polynomial ℂ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have hgeImpl : Polynomial.aeval e g = 0 := by
    rw [hg, Polynomial.aeval_comp]
    have h1 : Polynomial.aeval e (Polynomial.C φ * Polynomial.X) = aeval ![x, y] P := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hP2]
      show Polynomial.aeval x φ * e = _
      rw [sumSubtypeAddSumSubtype_2]
    rw [h1, Polynomial.aeval_def]
    exact charpolyEqZero_4 x y _ hm M hM2
  have hgm : g.coeff m = φ ^ m := by
    have h1 : M.charpoly.coeff m = 1 := by
      have := hmonImpl.coeff_natDegree
      rwa [hdegImpl] at this
    rw [hg, Polynomial.comp_C_mul_X_coeff, h1, one_mul]
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hgm
    exact pow_ne_zero _ hConstantCoeffEqZero hgm.symm
  have hNatDegreeMapOfLeadingCoeffNeZero : g.natDegree = m := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hMatrixBound_9
      rw [hg, Polynomial.comp_C_mul_X_coeff,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hgm]
      exact pow_ne_zero _ hConstantCoeffEqZero
  have hminImpl : minpoly (Polynomial ℂ) e ∣ g := minpoly.isIntegrallyClosed_dvd he hgeImpl
  have hme : (minpoly (Polynomial ℂ) e).Monic := minpoly.monic he
  set μ := minpoly (Polynomial ℂ) e with hμ
  obtain ⟨q, hq⟩ := hminImpl
  have hq0Impl : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hg0 hq
  have hMvPolynomialIdentity_28 : g.natDegree = μ.natDegree + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul hme.ne_zero hq0Impl]
  have hLeadingCoeffIdentity_6 : q.leadingCoeff = φ ^ m := by
    have := congrArg Polynomial.leadingCoeff hq
    rw [Polynomial.leadingCoeff_mul, hme.leadingCoeff, one_mul] at this
    rw [← this, Polynomial.leadingCoeff, hNatDegreeMapOfLeadingCoeffNeZero, hgm]
  have hupImpl := polynomialLeNatDegree_6 M t hM1 φ
  rw [← hg, hq, map_mul, Polynomial.natDegree_mul (polynomialNeZero_25 t _ hme.ne_zero)
    (polynomialNeZero_25 t _ hq0Impl)] at hupImpl
  have hNatDegreeIdentity_13 := coeffLePolynomial t q q.natDegree (by
    rw [← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0Impl)
  rw [← Polynomial.leadingCoeff, hLeadingCoeffIdentity_6, Polynomial.natDegree_pow] at hNatDegreeIdentity_13
  have hLogBound_61 : m = μ.natDegree + q.natDegree := by rw [← hNatDegreeMapOfLeadingCoeffNeZero, hMvPolynomialIdentity_28]
  have hPolynomialEqBy_12 : (polynomialInProof_115 t μ).natDegree ≤ μ.natDegree * t := by
    have e1 : m * (φ.natDegree + t) = m * φ.natDegree + μ.natDegree * t + q.natDegree * t := by
      rw [hLogBound_61]; ring
    nlinarith
  have hCoeffEqBy_34 : ∀ k, (μ.coeff k).natDegree ≤ m * t := by
    intro k
    by_cases hk : μ.coeff k = 0
    · rw [hk, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · have := coeffLePolynomial t μ k hk
      have : μ.natDegree * t ≤ m * t := Nat.mul_le_mul_right _ (by omega)
      omega
  have hNatDegreeIdentity_14 : μ.natDegree ≤ n := by omega
  set p := Polynomial.X ^ (n - μ.natDegree) * μ with hp
  have hpmon : p.Monic := (Polynomial.monic_X_pow _).mul hme
  have hpdeg : p.natDegree = n := by
    rw [hp, (Polynomial.monic_X_pow _).natDegree_mul hme, Polynomial.natDegree_X_pow]
    omega
  have hpe : Polynomial.aeval e p = 0 := by
    rw [hp, map_mul, minpoly.aeval, mul_zero]
  refine ⟨fun k => p.coeff k, fun k => ?_, ?_⟩
  · show (p.coeff k).natDegree ≤ boundRange n
    rw [hp, Polynomial.coeff_X_pow_mul']
    have hmt : m * t ≤ boundRange n := le_trans (Nat.mul_le_mul hmn (by omega)) hD
    split_ifs
    · exact (hCoeffEqBy_34 _).trans hmt
    · rw [Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · have hpn : p.coeff n = 1 := by rw [← hpdeg]; exact hpmon.coeff_natDegree
    rw [Polynomial.aeval_eq_sum_range, hpdeg, Finset.sum_range_succ, hpn, one_smul] at hpe
    have h2 : ∀ k ∈ Finset.range n,
        p.coeff k • e ^ k = Polynomial.aeval x (p.coeff k) * e ^ k := fun k _ =>
      Algebra.smul_def _ _
    rw [Finset.sum_congr rfl h2] at hpe
    rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.aeval x (p.coeff k) * e ^ k) n, add_comm]
    exact hpe

theorem coverNeZero {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} (hP : CardSubmoduleCondition_3 n c f Φ L x y) : MatrixConditionQuantitativeCondition n f x y ∧ MvPolynomialAevalCondition_39 n x y := by
  obtain ⟨hde, hdn, S, cf, hS, hy⟩ := totalDegreeEqAlgebraMap_2 hP
  have rEqZero : f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr rEqZero
  exact ⟨boundRangeLeTrans x y _ hde hdn hP.field.2.1 hf S cf hS hy,
    totalDegreeAeval_4 x y _ hde hdn S cf hS hy⟩

theorem isDedekindDomainIntegralClosure_4 {L : Type} [Field L] [Algebra ℂ L] [Algebra (Polynomial ℂ) L] {x y : L}
    (halg : ∀ g : (Polynomial ℂ), algebraMap (Polynomial ℂ) L g = Polynomial.aeval x g)
    (hx : Transcendental ℂ x) (hxy : ℂ⟮x, y⟯ = ⊤) (hy : IsAlgebraic ℂ⟮x⟯ y) :
    IsDedekindDomain (integralClosure (Polynomial ℂ) L) ∧
      IsFractionRing (integralClosure (Polynomial ℂ) L) L := by
  let e := RatFunc.algEquivOfTranscendental x hx
  let _ : Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (e.toRingHom.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ))).toAlgebra
  let e' : RatFunc ℂ ≃ₐ[(Polynomial ℂ)] ℂ⟮x⟯ :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective e.toRingHom (EquivLike.bijective e))
      (fun g => rfl)
  have : IsFractionRing (Polynomial ℂ) ℂ⟮x⟯ := IsLocalization.isLocalization_of_algEquiv _ e'
  have : IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L := IsScalarTower.of_algebraMap_eq (fun g => by
    rw [halg, RingHom.algebraMap_toAlgebra]
    show Polynomial.aeval x g = ((e (algebraMap (Polynomial ℂ) (RatFunc ℂ) g) : ℂ⟮x⟯) : L)
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    simp)
  have : FiniteDimensional ℂ⟮x⟯ L := by
    have h1 : FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional hy.isIntegral
    have h2 : ℂ⟮x⟯⟮y⟯ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z ∈ ℂ⟮x, y⟯ := hxy ▸ trivial
      have hle : ℂ⟮x, y⟯ ≤ (ℂ⟮x⟯⟮y⟯).restrictScalars ℂ := by
        rw [adjoin_le_iff]
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with h | h
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact IntermediateField.algebraMap_mem (ℂ⟮x⟯⟮y⟯) ⟨x, mem_adjoin_simple_self ℂ x⟩
        · rw [h, SetLike.mem_coe, mem_restrictScalars]
          exact mem_adjoin_simple_self _ _
      exact (mem_restrictScalars ℂ).mp (hle hz)
    rw [h2] at h1
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := ℂ⟮x⟯) (E := L)).toLinearEquiv
  exact ⟨integralClosure.isDedekindDomain (Polynomial ℂ) ℂ⟮x⟯ L,
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial ℂ) ℂ⟮x⟯ L _⟩

theorem isAlgebraicInProof_85 {L : Type} [Field L] [Algebra ℂ L] {x y : L} {P : MvPolynomial (Fin 2) ℂ}
    (hx : Transcendental ℂ x) (hP : P ≠ 0) (h0 : MvPolynomial.aeval ![x, y] P = 0) :
    IsAlgebraic ℂ⟮x⟯ y := by
  let algebraMapRatFunc : ℂ⟮x⟯ := ⟨x, mem_adjoin_simple_self ℂ x⟩
  let ρ : MvPolynomial (Fin 2) ℂ →+* Polynomial (ℂ⟮x⟯) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C algebraMapRatFunc, Polynomial.X]
  have key : ∀ (t : L) (Q : MvPolynomial (Fin 2) ℂ),
      Polynomial.eval₂ (algebraMap ℂ⟮x⟯ L) t (ρ Q) =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, t] Q := by
    intro t Q
    have h := MvPolynomial.eval₂_comp_left (Polynomial.eval₂RingHom (algebraMap ℂ⟮x⟯ L) t)
      (Polynomial.C.comp (algebraMap ℂ ℂ⟮x⟯)) ![Polynomial.C algebraMapRatFunc, Polynomial.X] Q
    rw [Polynomial.coe_eval₂RingHom] at h
    refine h.trans ?_
    congr 1
    · exact RingHom.ext fun c => by simp
    · funext i
      fin_cases i <;> simp [algebraMapRatFunc]
  refine ⟨ρ P, ?_, ?_⟩
  · intro hQ
    apply hP
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    let pr : (Polynomial ℂ) := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (v 1)] P
    have e1 : Polynomial.aeval x pr =
        MvPolynomial.eval₂ (algebraMap ℂ L) ![x, algebraMap ℂ L (v 1)] P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.aeval x).toRingHom Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    have h1 : Polynomial.aeval x pr = 0 := by
      rw [e1, ← key, hQ, Polynomial.eval₂_zero]
    have h2 : pr = 0 := by
      by_contra hNeInProof
      exact hx ⟨pr, hNeInProof, h1⟩
    have e2 : Polynomial.eval (v 0) pr = MvPolynomial.eval v P := by
      have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom (v 0)) Polynomial.C
        ![Polynomial.X, Polynomial.C (v 1)] P
      refine h.trans ?_
      show _ = MvPolynomial.eval₂ (RingHom.id ℂ) v P
      congr 1
      · exact RingHom.ext fun c => by simp
      · funext i
        fin_cases i <;> simp
    rw [← e2, h2, Polynomial.eval_zero]
  · rw [Polynomial.aeval_def, key, ← MvPolynomial.aeval_def]
    exact h0


theorem hcondAlg {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : CardSubmoduleCondition_3 n c f Φ L x y) (hT : subgroupInProof_10 f x T) : PrimrecSuccPolynomialCondition_2 f x T := by
  intro u w hu hw m hcondImpl
  let alg : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hx : Transcendental ℂ x := hP.field.2.1
  obtain ⟨hAddIdentity_17, hIsFractionRingEqHB⟩ :=
    isDedekindDomainIntegralClosure_4 (L := L) (y := y) (fun g => rfl) hx hP.field.2.2.1
      (isAlgebraicInProof_85 hx hP.vanishingIdealEqIdeal.1.ne_zero hP.field.2.2.2.1)
  have hfx : Polynomial.aeval x f =
      algebraMap (Polynomial ℂ) L (f.map (algebraMap ℤ ℂ)) :=
    (Polynomial.aeval_map_algebraMap ℂ x f).symm
  have hfint : IsIntegralPolynomialCondition x (Polynomial.aeval x f) := by
    rw [hfx]
    exact isIntegral_algebraMap
  by_cases hu0 : u = 0
  · exact ⟨0, 0, isIntegral_zero, isIntegral_zero, by simp [hu0]⟩
  let U : integralClosure (Polynomial ℂ) L := ⟨u, hu⟩
  let W : integralClosure (Polynomial ℂ) L := ⟨w, hw⟩
  let G : integralClosure (Polynomial ℂ) L := ⟨_, hfint⟩
  have hU0Impl : U ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have hG0Impl : G ≠ 0 := by
    intro h
    have h0 : Polynomial.aeval x f = 0 := congrArg Subtype.val h
    have rEqZero : f ≠ 0 := by
      rintro rfl
      have hs := hP.cover.1.1
      rw [Polynomial.map_zero] at hs
      exact Polynomial.not_separable_zero hs
    have hm0 : f.map (algebraMap ℤ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).mpr rEqZero
    exact hx ⟨_, hm0, (Polynomial.aeval_map_algebraMap ℂ x f).trans h0⟩
  obtain ⟨b, c, hbc⟩ := uEqAdd hU0Impl (pow_ne_zero m hG0Impl) (w := W) (fun P errInProof_16 => by
    have hAsIdealEqIsPrime : G ∈ P.asIdeal := P.isPrime.mem_of_pow_mem m errInProof_16
    obtain ⟨hlg, ⟨t, ht⟩, subgroupZMod_3, hlt, -⟩ := valuationStrictBound_30 (L := L) P
    have hvT : valuationInProof_53 L P ∈ T := by
      refine (hT _).mpr ⟨⟨hlg, fun q => ?_⟩, ⟨t, ht⟩, hlt G hAsIdealEqIsPrime⟩
      rcases eq_or_ne q 0 with rfl | hq
      · rw [map_zero, map_zero]
        simp [primrecSucc]
      have hAlgebraMapEqBy_40 : IsIntegralPolynomialCondition x (algebraMap ℂ L q) := by
        rw [← Polynomial.aeval_C x q]
        exact isIntegral_algebraMap
      have hAlgebraMapEqBy_65 : IsIntegralPolynomialCondition x (algebraMap ℂ L q⁻¹) := by
        rw [← Polynomial.aeval_C x q⁻¹]
        exact isIntegral_algebraMap
      let Q : integralClosure (Polynomial ℂ) L := ⟨_, hAlgebraMapEqBy_40⟩
      let Q' : integralClosure (Polynomial ℂ) L := ⟨_, hAlgebraMapEqBy_65⟩
      have hAddBound_19 : Q * Q' = 1 := by
        apply Subtype.ext
        change algebraMap ℂ L q * algebraMap ℂ L q⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hq, map_one]
      have hAevalGtElim : Q ≠ 0 := fun h => by
        rw [h, zero_mul] at hAddBound_19
        exact zero_ne_one hAddBound_19
      have h1 := subgroupZMod_3 Q hAevalGtElim
      change primrecSucc (valuationInProof_53 L P (algebraMap ℂ L q)) = _ at h1
      rw [h1, Nat.cast_eq_zero]
      refine multiplicity_eq_zero_of_not_dvd ?_
      rw [Ideal.dvd_span_singleton]
      exact fun h => P.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h (IsUnit.of_mul_eq_one _ hAddBound_19))
    rcases hcondImpl _ hvT with h | ⟨hw0, hwu⟩ | hfu
    · exact absurd h hu0
    · have hPolynomialGtAlgebraMap : W ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
      refine Or.inl ⟨hPolynomialGtAlgebraMap, ?_⟩
      have e1 := subgroupZMod_3 W hPolynomialGtAlgebraMap
      have e2 := subgroupZMod_3 U hU0Impl
      change primrecSucc (valuationInProof_53 L P w) = _ at e1
      change primrecSucc (valuationInProof_53 L P u) = _ at e2
      rw [e1, e2] at hwu
      exact_mod_cast hwu
    · refine Or.inr ?_
      have e1 := subgroupZMod_3 G hG0Impl
      have e2 := subgroupZMod_3 U hU0Impl
      change primrecSucc (valuationInProof_53 L P (Polynomial.aeval x f)) = _ at e1
      change primrecSucc (valuationInProof_53 L P u) = _ at e2
      rw [e1, e2] at hfu
      rw [← Ideal.span_singleton_pow, FiniteMultiplicity.multiplicity_pow P.prime
        (FiniteMultiplicity.of_prime_left P.prime (by simpa using hG0Impl))]
      exact_mod_cast hfu)
  refine ⟨b, c, b.2, c.2, ?_⟩
  have h := congrArg Subtype.val hbc
  simpa using h

theorem algebraMapEqOne_9 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    (q : ℂ) (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 :=
  ((primrecSuccIdentity_19 hvImpl.1).2.2.2.2.2.1 _ ((map_ne_zero (algebraMap ℂ L)).mpr hq)).mpr (hvImpl.2 q)

theorem algebraMapLeOne_47 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    (q : ℂ) : v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (algebraMapEqOne_9 hvImpl q hq).le

theorem polynomialEqCastRingHom {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x : L) :
    Polynomial.aeval x f = ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).eval x := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
  congr 2
  exact RingHom.ext_int _ _

theorem polynomialIdentity_105 {L : Type} [Field L] [Algebra ℂ L] (f : Polynomial ℤ) (x : L) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem castRingHomSeparable_7 {f : Polynomial ℤ} (hf : (f.map (Int.castRingHom ℚ)).Separable) :
    (f.map (Int.castRingHom ℂ)).Separable := by
  have h := hf.map (f := algebraMap ℚ ℂ)
  rwa [Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℂ)] at h

theorem oneBound_339 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (hvImpl : PlaceImpl ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) (e : L) (he : IsIntegralPolynomialCondition x e) : v e ≤ 1 := by
  classical
  have hq := algebraMapLeOne_47 hvImpl
  have hx : v x ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have hfq : f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
    have key := evalEqNatDegree_4 v ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)) x
      (fun i => by rw [Polynomial.coeff_map]; exact hq _)
      (by
        rw [Polynomial.leadingCoeff_map]
        exact algebraMapEqOne_9 hvImpl _ (Polynomial.leadingCoeff_ne_zero.mpr hfq)) hcon
    rw [← polynomialEqCastRingHom] at key
    have h1 : (1 : Γ) ≤ v x ^ ((f.map (Int.castRingHom ℂ)).map (algebraMap ℂ L)).natDegree :=
      one_le_pow_of_one_le' hcon.le _
    rw [← key] at h1
    exact absurd hfx (not_lt.mpr h1)
  have hP : ∀ P : Polynomial ℂ, v (Polynomial.aeval x P) ≤ 1 := by
    intro P
    rw [Polynomial.aeval_eq_sum_range]
    apply Valuation.map_sum_le
    intro i _
    rw [Algebra.smul_def, map_mul, map_pow]
    exact mul_le_one' (hq _) (pow_le_one' hx _)
  obtain ⟨p, hpmImpl, hpe⟩ := he
  have hPolynomialIdentity_27 : Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 := hpe
  by_contra hcon
  rw [not_le] at hcon
  have key := evalEqNatDegree_4 v (p.map (Polynomial.aeval x).toRingHom) e
    (fun i => by rw [Polynomial.coeff_map]; exact hP _)
    (by rw [(hpmImpl.map _).leadingCoeff, map_one]) hcon
  rw [← Polynomial.eval₂_eq_eval_map, hPolynomialIdentity_27, map_zero] at key
  exact (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hcon))) key.symm

theorem polynomialNeZero_23 {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : Transcendental ℂ x)
    {c : Polynomial ℂ} (hc : c ≠ 0) : Polynomial.aeval x c ≠ 0 :=
  fun h => hc (transcendental_iff.mp hx c h)

theorem primrecSuccIdentity_138 {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (hx : Transcendental ℂ x) (hvImpl : PlaceImpl ℂ v) {a b : Polynomial ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primrecSucc (v (Polynomial.aeval x (a * b))) =
      primrecSucc (v (Polynomial.aeval x a)) + primrecSucc (v (Polynomial.aeval x b)) := by
  rw [map_mul]
  exact (primrecSuccIdentity_19 hvImpl.1).2.1 _ _ (polynomialNeZero_23 hx ha) (polynomialNeZero_23 hx hb)

theorem primrecSuccEqZero_118 {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) {c : Polynomial ℂ} (hc : IsUnit c) : primrecSucc (v (Polynomial.aeval x c)) = 0 := by
  obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.mp hc
  rw [Polynomial.aeval_C]
  exact hvImpl.2 r

theorem polynomialLeOne_6 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (hvImpl : PlaceImpl ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) (q : Polynomial ℂ) : v (Polynomial.aeval x q) ≤ 1 :=
  oneBound_339 hf hvImpl hfx (Polynomial.aeval x q)
    (@isIntegral_algebraMap (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra q)

theorem primrecSuccNonpos_6 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (hvImpl : PlaceImpl ℂ v)
    (hfx : v (Polynomial.aeval x f) < 1) {a b : Polynomial ℂ} (hab : IsCoprime a b)
    (ha : 0 < primrecSucc (v (Polynomial.aeval x a))) : primrecSucc (v (Polynomial.aeval x b)) ≤ 0 := by
  by_contra hb
  push Not at hb
  obtain ⟨u, w, h⟩ := hab
  have hA := primrecSuccIdentity_19 hvImpl.1
  have hNeInProof : ∀ q : Polynomial ℂ, 0 < primrecSucc (v (Polynomial.aeval x q)) →
      Polynomial.aeval x q ≠ 0 := by
    intro q hq h0
    rw [h0, map_zero, primrecSuccEqZero_108] at hq
    exact lt_irrefl 0 hq
  have key : ∀ q r : Polynomial ℂ, 0 < primrecSucc (v (Polynomial.aeval x q)) →
      v (Polynomial.aeval x (r * q)) < 1 := by
    intro q r hq
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (polynomialLeOne_6 hf hvImpl hfx r))
      ((hA.2.2.2.2.1 _ (hNeInProof q hq)).mpr hq)
  have h1 := Valuation.map_add_lt v (key a u ha) (key b w hb)
  have h2 : Polynomial.aeval x (u * a) + Polynomial.aeval x (w * b) = 1 := by
    rw [← map_add, h, map_one]
  rw [h2, map_one] at h1
  exact lt_irrefl _ h1

theorem primrecSuccDivisibility_2 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {v : Valuation L Γ} (hf : (f.map (Int.castRingHom ℂ)).Separable) (hx : Transcendental ℂ x)
    (hvImpl : PlaceImpl ℂ v) (hfx : v (Polynomial.aeval x f) < 1) (c : Polynomial ℂ) :
    primrecSucc (v (Polynomial.aeval x f)) ∣ primrecSucc (v (Polynomial.aeval x c)) := by
  have hA := primrecSuccIdentity_19 hvImpl.1
  have hstalk := polynomialIdentity_105 f x
  have hF0 : f.map (Int.castRingHom ℂ) ≠ 0 := hf.ne_zero
  have hpos : 0 < primrecSucc (v (Polynomial.aeval x (f.map (Int.castRingHom ℂ)))) := by
    rw [hstalk]
    exact (hA.2.2.2.2.1 _ (by rw [← hstalk]; exact polynomialNeZero_23 hx hF0)).mp hfx
  have hex : ∀ g : Polynomial ℂ, 0 < primrecSucc (v (Polynomial.aeval x g)) →
      ∃ p, Prime p ∧ p ∣ g ∧ 0 < primrecSucc (v (Polynomial.aeval x p)) := by
    intro g
    refine UniqueFactorizationMonoid.induction_on_prime (P := fun g : Polynomial ℂ =>
      0 < primrecSucc (v (Polynomial.aeval x g)) → ∃ p, Prime p ∧ p ∣ g ∧
        0 < primrecSucc (v (Polynomial.aeval x p))) g ?_ ?_ ?_
    · intro h
      rw [map_zero, map_zero, primrecSuccEqZero_108] at h
      exact absurd h (lt_irrefl 0)
    · intro u hu h
      rw [primrecSuccEqZero_118 hvImpl hu] at h
      exact absurd h (lt_irrefl 0)
    · intro a q ha hq ih h
      rw [primrecSuccIdentity_138 hx hvImpl hq.ne_zero ha] at h
      by_cases hq' : 0 < primrecSucc (v (Polynomial.aeval x q))
      · exact ⟨q, hq, dvd_mul_right q a, hq'⟩
      · obtain ⟨p, hp, hpa, hp'⟩ := ih (by omega)
        exact ⟨p, hp, dvd_mul_of_dvd_right hpa q, hp'⟩
  obtain ⟨p, hp, ⟨g, hg⟩, hpp⟩ := hex _ hpos
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hF0 hg
  have hpg : ¬ p ∣ g := by
    rintro ⟨k, rfl⟩
    exact hp.not_isUnit (hf.squarefree p ⟨k, by rw [hg]; ring⟩)
  have hg1 := primrecSuccNonpos_6 hf hvImpl hfx
    ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpg) hpp
  have hg2 := (hA.2.2.2.1 _ (polynomialNeZero_23 hx hg0)).mp (polynomialLeOne_6 hf hvImpl hfx g)
  rw [← hstalk, hg, primrecSuccIdentity_138 hx hvImpl hp.ne_zero hg0,
    show primrecSucc (v (Polynomial.aeval x g)) = 0 by omega, add_zero]
  refine UniqueFactorizationMonoid.induction_on_prime (P := fun c : Polynomial ℂ =>
    primrecSucc (v (Polynomial.aeval x p)) ∣ primrecSucc (v (Polynomial.aeval x c))) c ?_ ?_ ?_
  · show primrecSucc (v (Polynomial.aeval x p)) ∣ primrecSucc (v (Polynomial.aeval x 0))
    rw [map_zero, map_zero, primrecSuccEqZero_108]
    exact dvd_zero _
  · intro u hu
    show primrecSucc (v (Polynomial.aeval x p)) ∣ primrecSucc (v (Polynomial.aeval x u))
    rw [primrecSuccEqZero_118 hvImpl hu]
    exact dvd_zero _
  · intro a q ha hq ih
    show primrecSucc (v (Polynomial.aeval x p)) ∣ primrecSucc (v (Polynomial.aeval x (q * a)))
    rw [primrecSuccIdentity_138 hx hvImpl hq.ne_zero ha]
    refine dvd_add ?_ ih
    by_cases hpq : p ∣ q
    · obtain ⟨r, rfl⟩ := hpq
      have hr : IsUnit r := (hq.irreducible.isUnit_or_isUnit rfl).resolve_left hp.not_isUnit
      rw [primrecSuccIdentity_138 hx hvImpl hp.ne_zero hr.ne_zero, primrecSuccEqZero_118 hvImpl hr, add_zero]
    · have h1 := primrecSuccNonpos_6 hf hvImpl hfx
        ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hpq) hpp
      have h2 := (hA.2.2.2.1 _ (polynomialNeZero_23 hx hq.ne_zero)).mp (polynomialLeOne_6 hf hvImpl hfx q)
      rw [show primrecSucc (v (Polynomial.aeval x q)) = 0 by omega]
      exact dvd_zero _

theorem primrecSuccDivisibility_4 {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (k : ℕ)
    (hk : ∀ c : Polynomial ℂ, (k : ℤ) ∣ primrecSucc (v (Polynomial.aeval x c))) (q : ℂ⟮x⟯) (hq : q ≠ 0) :
    (k : ℤ) ∣ primrecSucc (v (q : L)) := by
  obtain ⟨-, hA2, hA3, -⟩ := primrecSuccIdentity_19 hvImpl
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := ℂ) (α := x) (q : L)).1 q.2
  have hq' : (q : L) ≠ 0 := by simpa using hq
  have hs : Polynomial.aeval x s ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, div_zero]
  have hr : Polynomial.aeval x r ≠ 0 := by
    intro h
    apply hq'
    rw [hrs, h, zero_div]
  rw [hrs, div_eq_mul_inv, hA2 _ _ hr (inv_ne_zero hs), hA3 _ hs]
  exact dvd_add (hk r) (dvd_neg.2 (hk s))

theorem kLeFinrank_3 {L : Type} [Field L] [Algebra ℂ L] {x : L} {v : Valuation L Γ}
    (hvImpl : ∀ g, logLeNatAbs (v g) = 0) (hfin : FiniteDimensional ℂ⟮x⟯ L) (k : ℕ)
    (hk : ∀ c : Polynomial ℂ, (k : ℤ) ∣ primrecSucc (v (Polynomial.aeval x c))) (t : L) (ht : primrecSucc (v t) = 1) :
    k ≤ finrank ℂ⟮x⟯ L := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · exact Nat.zero_le _
  obtain ⟨-, hA2, -, -, -, -, -, -, hASImpl⟩ := primrecSuccIdentity_19 hvImpl
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at ht
    simp [primrecSucc] at ht
  have hli : LinearIndependent ℂ⟮x⟯ (fun j : Fin k => t ^ (j : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hNeInProof
    push Not at hNeInProof
    simp only [IntermediateField.smul_def, smul_eq_mul] at hg
    let o : Fin k → ℤ := fun j => primrecSucc (v ((g j : L) * t ^ (j : ℕ)))
    have hSneImpl : (Finset.univ.filter (fun j => g j ≠ 0)).Nonempty := by
      obtain ⟨i, hi⟩ := hNeInProof
      exact ⟨i, by simp [hi]⟩
    obtain ⟨i0, hByIdentity_297, hi0Impl⟩ := (Finset.univ.filter (fun j => g j ≠ 0)).exists_min_image o hSneImpl
    have hValuationIdentityIdentity_3 : g i0 ≠ 0 := by simpa using hByIdentity_297
    have hMapZeroDistinct_6 : (g i0 : L) ≠ 0 := by simpa using hValuationIdentityIdentity_3
    have hordImpl : ∀ j, g j ≠ 0 → ∃ m : ℤ, o j = k * m + ((j : ℕ) : ℤ) := by
      intro j hj
      have hj' : (g j : L) ≠ 0 := by simpa using hj
      obtain ⟨m, hm⟩ := primrecSuccDivisibility_4 hvImpl k hk (g j) hj
      refine ⟨m, ?_⟩
      simp only [o]
      rw [hA2 _ _ hj' (pow_ne_zero _ ht0Impl), hm, primrecSuccIdentity_68 hvImpl ht0Impl, ht, mul_one]
    have hgt : ∀ j ∈ Finset.univ.erase i0, g j = 0 ∨ o i0 + 1 ≤ o j := by
      intro j hj
      by_cases hgjImpl : g j = 0
      · exact Or.inl hgjImpl
      right
      have hle := hi0Impl j (by simp [hgjImpl])
      have hji : j ≠ i0 := Finset.ne_of_mem_erase hj
      rcases lt_or_eq_of_le hle with h | h
      · omega
      · exfalso
        obtain ⟨m0, hm0⟩ := hordImpl i0 hValuationIdentityIdentity_3
        obtain ⟨m1, hm1⟩ := hordImpl j hgjImpl
        rw [hm0, hm1] at h
        have h0 : ((i0 : ℕ) : ℤ) < k := by exact_mod_cast i0.2
        have h1 : ((j : ℕ) : ℤ) < k := by exact_mod_cast j.2
        have h0Impl : (0 : ℤ) ≤ ((i0 : ℕ) : ℤ) := Int.natCast_nonneg _
        have h1Impl : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
        have hd : m0 - m1 = 0 := by
          by_contra hd
          rcases lt_or_gt_of_ne hd with hd | hd
          · have : (k : ℤ) * (m0 - m1) ≤ -k := by nlinarith
            nlinarith
          · have : (k : ℤ) ≤ k * (m0 - m1) := by nlinarith
            nlinarith
        have hMaxEqDivLtOne : m0 = m1 := by linarith
        rw [hMaxEqDivLtOne] at h
        exact hji (Fin.ext (by omega))
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => (g j : L) * t ^ (j : ℕ))
      (Finset.mem_univ i0)
    have hrestImpl := hASImpl (Finset.univ.erase i0) (fun j => (g j : L) * t ^ (j : ℕ)) (o i0 + 1) (by
      intro j hj
      rcases hgt j hj with h | h
      · left
        simp [h]
      · exact Or.inr h)
    rw [← hsplit] at hg
    rcases hrestImpl with h | h
    · rw [h, add_zero] at hg
      exact mul_ne_zero hMapZeroDistinct_6 (pow_ne_zero _ ht0Impl) hg
    · have heq := eq_neg_of_add_eq_zero_left hg
      have ho : o i0 = primrecSucc (v (∑ j ∈ Finset.univ.erase i0, (g j : L) * t ^ (j : ℕ))) := by
        simp only [o]
        rw [heq, Valuation.map_neg]
      linarith
  simpa using hli.fintype_card_le_finrank

theorem aevalEqAlgebraMap_55 {R : Type} [CommRing R] [Algebra ℂ R] (P : MvPolynomial (Fin 2) ℂ) (D : ℕ)
    (u : R) (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
      (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
        algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P = ∑ m ∈ P.support,
      Polynomial.C (algebraMap ℂ R (P.coeff m) * u ^ (m 0)) * Polynomial.X ^ (m 1) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul, Polynomial.C_pow, mul_assoc, Polynomial.algebraMap_apply]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega)
  · rw [hsum, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm hNeInProof
      rw [if_neg]
      intro hD
      have h0 : m 0 = 0 := by have := hP m hm; omega
      apply hNeInProof
      ext i
      fin_cases i <;> simp [h0, hD]
    · intro hm
      rw [MvPolynomial.notMem_support_iff] at hm
      simp [hm]

theorem polynomialEqAeval_25 {K E : Type} [Field K] [Field E] [Algebra ℂ K] [Algebra ℂ E] [Algebra K E]
    [IsScalarTower ℂ K E] (x' : K) (y : E) (P : MvPolynomial (Fin 2) ℂ) :
    Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
      aeval ![algebraMap K E x', y] P := by
  rw [show Polynomial.aeval y (aeval ![Polynomial.C x', Polynomial.X] P) =
    ((Polynomial.aeval y).restrictScalars ℂ) (aeval ![Polynomial.C x', Polynomial.X] P) from rfl,
    MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g : Fin 2 → E => aeval g P) (funext fun i => ?_)
  fin_cases i <;> simp

theorem finiteDimensionalLeTotalDegree {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : CardSubmoduleCondition_3 n c f Φ L x y) : FiniteDimensional ℂ⟮x⟯ L ∧ finrank ℂ⟮x⟯ L ≤ Φ.totalDegree := by
  obtain ⟨-, -, hxy, hΦ, -⟩ := hP.field
  have hmonImpl : ∀ m ∈ Φ.support, m 0 + m 1 ≤ Φ.totalDegree := fun m hm => by
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  have hNNRealIdentity : 0 < Φ.totalDegree := by
    rcases Nat.eq_zero_or_pos Φ.totalDegree with h0 | h0
    · exfalso
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hC, aeval_C] at hΦ
      have hc : Φ.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap ℂ L).injective).mp hΦ
      have : Φ = 0 := by rw [hC, hc, map_zero]
      exact hP.vanishingIdealEqIdeal.1.ne_zero this
    · exact h0
  have hc0 : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
    intro h0
    have hhom : ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support,
        m 0 + m 1 ≤ Φ.totalDegree := fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with hdegImpl
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdegImpl; omega
      · exact absurd rfl hm
    obtain ⟨-, hcoImpl⟩ := aevalEqAlgebraMap_55 (homogeneousComponent Φ.totalDegree Φ) Φ.totalDegree
      (1 : ℂ) hhom
    have htop : aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) =
        aeval ![Polynomial.C (1 : ℂ), Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) := by
      rw [map_one]
    have hnd := (hP.inf _ rfl).1
    have hNeInProof : aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hnd; omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hNeInProof
    rw [Polynomial.leadingCoeff, hnd, htop, hcoImpl, coeff_homogeneousComponent,
      Finsupp.degree_single, if_pos rfl, h0] at hlc
    exact hlc (by simp)
  obtain ⟨hDegreeEqWithBot, hTotalDegreeAdjoinSimple⟩ := aevalEqAlgebraMap_55 Φ Φ.totalDegree (AdjoinSimple.gen ℂ x) hmonImpl
  have hAevalGtElim : aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ ≠ 0 := fun h => by
    rw [h, Polynomial.coeff_zero] at hTotalDegreeAdjoinSimple
    exact hc0 ((map_eq_zero_iff _ (algebraMap ℂ ℂ⟮x⟯).injective).mp hTotalDegreeAdjoinSimple.symm)
  have hyQ :
      Polynomial.aeval y (aeval ![Polynomial.C (AdjoinSimple.gen ℂ x), Polynomial.X] Φ) = 0 := by
    rw [polynomialEqAeval_25, AdjoinSimple.algebraMap_gen]
    exact hΦ
  have hint : IsIntegral ℂ⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, hAevalGtElim, hyQ⟩
  have hdegImpl : (minpoly ℂ⟮x⟯ y).natDegree ≤ Φ.totalDegree :=
    (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℂ⟮x⟯ y hAevalGtElim hyQ)).trans hDegreeEqWithBot
  have htop : IntermediateField.adjoin ℂ⟮x⟯ {y} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ ℂ⟮x, y⟯ := by
      rw [hxy]
      exact IntermediateField.mem_top
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hz
    exact hz
  have hfd := IntermediateField.adjoin.finiteDimensional hint
  have hfr := IntermediateField.adjoin.finrank hint
  rw [htop] at hfd hfr
  rw [IntermediateField.finrank_top'] at hfr
  exact ⟨IntermediateField.topEquiv.toLinearEquiv.finiteDimensional, hfr ▸ hdegImpl⟩

theorem isAlgebraicPolynomial_2 {L : Type} [Field L] [Algebra ℂ L] {x : L}
    (hfin : FiniteDimensional ℂ⟮x⟯ L) (g : L) :
    @IsAlgebraic (Polynomial ℂ) L _ _ (Polynomial.aeval x).toRingHom.toAlgebra g := by
  letI algebraMapIdeal : Algebra (Polynomial ℂ) ℂ⟮x⟯ :=
    (Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x)).toRingHom.toAlgebra
  letI iA : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  have hcoImpl : ∀ p : Polynomial ℂ,
      algebraMap ℂ⟮x⟯ L (algebraMap (Polynomial ℂ) ℂ⟮x⟯ p) = Polynomial.aeval x p := by
    intro p
    show ((Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℂ x) p : ℂ⟮x⟯) : L) = _
    convert IntermediateField.AdjoinSimple.coe_aeval_gen_apply (F := ℂ) (α := x) p
  have : IsScalarTower (Polynomial ℂ) ℂ⟮x⟯ L :=
    IsScalarTower.of_algebraMap_eq fun p => (hcoImpl p).symm
  have : Algebra.IsAlgebraic (Polynomial ℂ) ℂ⟮x⟯ := ⟨fun k => by
    obtain ⟨r, s, hk⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℂ) (α := x) (k : L)).1 k.2
    by_cases hs : Polynomial.aeval x s = 0
    · have hk0Impl : k = 0 := Subtype.ext (by simp [hk, hs])
      rw [hk0Impl]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C s * Polynomial.X - Polynomial.C r, ?_, ?_⟩
      · intro h
        apply hs
        have h1 := congrArg (fun q => Polynomial.coeff q 1) h
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero, ite_true] at h1
        simp at h1
        simp [h1]
      · apply (algebraMap ℂ⟮x⟯ L).injective
        simp only [Polynomial.aeval_C,
          Polynomial.aeval_X, map_sub, map_mul, hcoImpl, map_zero]
        have hk' : algebraMap ℂ⟮x⟯ L k = Polynomial.aeval x r / Polynomial.aeval x s := hk
        rw [hk']
        field_simp
        ring⟩
  have := hfin
  have hg : IsAlgebraic ℂ⟮x⟯ g := (IsIntegral.of_finite ℂ⟮x⟯ g).isAlgebraic
  exact hg.restrictScalars (Polynomial ℂ)

theorem existsPolynomialAeval_3 {L : Type} [Field L] [Algebra ℂ L] {x : L} (hx : Transcendental ℂ x)
    (hfin : FiniteDimensional ℂ⟮x⟯ L) (g : L) :
    ∃ a s : L, IsIntegralPolynomialCondition x a ∧ IsIntegralPolynomialCondition x s ∧ s ≠ 0 ∧ g = a / s := by
  let iA : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  obtain ⟨y, hy, hint⟩ := (isAlgebraicPolynomial_2 hfin g).exists_integral_multiple
  have hyx : Polynomial.aeval x y ≠ 0 := fun h =>
    hy ((transcendental_iff_injective.1 hx) (by simpa using h))
  refine ⟨y • g, Polynomial.aeval x y, hint, ?_, hyx, ?_⟩
  · show IsIntegral (Polynomial ℂ) (algebraMap (Polynomial ℂ) L y)
    exact isIntegral_algebraMap
  · rw [Algebra.smul_def]
    show g = Polynomial.aeval x y * g / Polynomial.aeval x y
    field_simp


theorem primrecSuccDistinct_6 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : CardSubmoduleCondition_3 n c f Φ L x y) (hT : subgroupInProof_10 f x T) :
    Polynomial.aeval x f ≠ 0 ∧ (∀ v ∈ T, ∀ e, IsIntegralPolynomialCondition x e → v e ≤ 1) ∧
      (∀ v ∈ T, primrecSucc (v (Polynomial.aeval x f)) ≤ Φ.totalDegree) ∧
      ∀ g : L, ∃ a s : L, IsIntegralPolynomialCondition x a ∧ IsIntegralPolynomialCondition x s ∧ s ≠ 0 ∧ g = a / s := by
  have hx : Transcendental ℂ x := hP.field.2.1
  have hsep := castRingHomSeparable_7 hP.cover.1.1
  have hfx : Polynomial.aeval x f ≠ 0 := by
    intro h0
    apply hx
    refine ⟨f.map (Int.castRingHom ℂ), hsep.ne_zero, ?_⟩
    rw [polynomialIdentity_105]
    exact h0
  obtain ⟨hfin, hrank⟩ := finiteDimensionalLeTotalDegree hP
  refine ⟨hfx, fun v hvImpl e he => oneBound_339 hsep ((hT v).1 hvImpl).1 ((hT v).1 hvImpl).2.2 e he, ?_,
    existsPolynomialAeval_3 hx hfin⟩
  intro v hvImpl
  obtain ⟨hplImpl, ⟨t, ht⟩, hlt⟩ := (hT v).1 hvImpl
  have hA := primrecSuccIdentity_19 hplImpl.1
  have hpos : 0 < primrecSucc (v (Polynomial.aeval x f)) := (hA.2.2.2.2.1 _ hfx).1 hlt
  have hk := kLeFinrank_3 hplImpl.1 hfin (primrecSucc (v (Polynomial.aeval x f))).toNat
    (fun c => by
      rw [Int.toNat_of_nonneg hpos.le]
      exact primrecSuccDivisibility_2 hsep hx hplImpl hlt c) t ht
  omega

theorem algebraMapEqOne_22 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : subgroupInProof_10 f x T) {u : Valuation L Γ} (hu : u ∈ T) (c : ℂ)
    (hc : c ≠ 0) : u (algebraMap ℂ L c) = 1 := by
  obtain ⟨⟨hlg, subgroupZMod_3⟩, -, -⟩ := (hT u).1 hu
  exact ((primrecSuccIdentity_19 hlg).2.2.2.2.2.1 _ ((map_ne_zero _).2 hc)).2 (subgroupZMod_3 c)

theorem oneBound_288 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : subgroupInProof_10 f x T) {u : Valuation L Γ} (hu : u ∈ T) (q : ℕ) :
    u (q : L) ≤ 1 := by
  rcases eq_or_ne q 0 with h | h
  · simp [h]
  · rw [show (q : L) = algebraMap ℂ L (q : ℂ) by simp]
    exact (algebraMapEqOne_22 hT hu _ (by exact_mod_cast h)).le

theorem polynomialAeval_20 {L : Type} [Field L] [Algebra ℂ L] {x a s : L} (ha : IsIntegralPolynomialCondition x a)
    (hs : IsIntegralPolynomialCondition x s) (q : ℕ) : IsIntegralPolynomialCondition x (a + (q : L) * s) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold IsIntegralPolynomialCondition at ha hs ⊢
  have hq : IsIntegral (Polynomial ℂ) (q : L) := by
    have h := isIntegral_algebraMap (R := Polynomial ℂ) (A := L) (x := (q : Polynomial ℂ))
    have e : algebraMap (Polynomial ℂ) L (q : Polynomial ℂ) = (q : L) := map_natCast _ _
    rwa [e] at h
  exact IsIntegral.add ha (IsIntegral.mul hq hs)


theorem existsHfvHv {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : subgroupInProof_10 f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : PrimrecSuccPolynomialCondition_2 f x T) (hI : ∀ v ∈ T, ∀ e, IsIntegralPolynomialCondition x e → v e ≤ 1)
    (hValuationIdentity : ∀ g : L, ∃ a s : L, IsIntegralPolynomialCondition x a ∧ IsIntegralPolynomialCondition x s ∧ s ≠ 0 ∧ g = a / s)
    {v v' : Valuation L Γ} (hvImpl : v ∈ T) (hv' : v' ∈ T) (hNeInProof : v ≠ v') :
    ∃ β, IsIntegralPolynomialCondition x β ∧ v β = 1 ∧ v' β < 1 := by
  classical
  obtain ⟨⟨hlv, -⟩, htv, hfv⟩ := (hT v).1 hvImpl
  obtain ⟨⟨formHeightInProof_20, -⟩, hHfvHv, hfv'⟩ := (hT v').1 hv'
  obtain ⟨g, hg, hg'⟩ := existsPushNot_2 hlv formHeightInProof_20 htv hHfvHv hNeInProof
  obtain ⟨a, s, ha, hs, hs0, rfl⟩ := hValuationIdentity g
  let supportLeLog : Valuation L Γ → Finset ℕ := fun u =>
    (Finset.range (T.card + 1)).filter (fun q => u (a / s + (q : L)) < 1)
  have hUnivGtGood : ∀ u ∈ T, (supportLeLog u).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one]
    intro q hq q' hq'
    simp only [supportLeLog, Finset.mem_filter] at hq hq'
    by_contra hqqImpl
    have h1 : u ((q : L) - q') < 1 := by
      have e : (q : L) - q' = (a / s + q) - (a / s + q') := by ring
      rw [e]; exact Valuation.map_sub_lt u hq.2 hq'.2
    have h2 : u ((q : L) - q') = 1 := by
      have e : (q : L) - q' = algebraMap ℂ L ((q : ℂ) - q') := by
        rw [map_sub, map_natCast, map_natCast]
      rw [e]
      exact algebraMapEqOne_22 hT hu _ (sub_ne_zero.2 (by exact_mod_cast hqqImpl))
    exact absurd h2 (ne_of_lt h1)
  obtain ⟨q, hqr, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T.biUnion supportLeLog)
    (t := Finset.range (T.card + 1)) (by
      calc (T.biUnion supportLeLog).card ≤ T.card * 1 := Finset.card_biUnion_le_card_mul _ _ _ hUnivGtGood
        _ < _ := by simp)
  have hq1Impl : ∀ u ∈ T, ¬ u (a / s + q) < 1 := by
    intro u hu h
    exact hq (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨hqr, h⟩⟩)
  set z : L := a / s + q with hz
  have hz0Impl : z ≠ 0 := by
    intro h; apply hq1Impl v hvImpl; rw [h, map_zero]; exact zero_lt_one
  have hzvImpl : v z = 1 :=
    le_antisymm ((Valuation.map_add v _ _).trans (max_le hg (oneBound_288 hT hvImpl q)))
      (not_lt.1 (hq1Impl v hvImpl))
  have hByIdentity_706 : 1 < v' z := by
    rw [hz, Valuation.map_add_eq_of_lt_left v' (lt_of_le_of_lt (oneBound_288 hT hv' q) hg')]
    exact hg'
  set w : L := a + (q : L) * s with hw
  have hwz : w = s * z := by rw [hw, hz]; field_simp
  have hw0 : w ≠ 0 := by rw [hwz]; exact mul_ne_zero hs0 hz0Impl
  have hwI : IsIntegralPolynomialCondition x w := polynomialAeval_20 ha hs q
  set m : ℕ := 1 + (primrecSucc (v s)).toNat + (primrecSucc (v' s)).toNat with hm
  obtain ⟨b, c, hb, hc, hsbImpl⟩ := hM s w hs hwI m (by
    intro u hu
    right; left
    refine ⟨hw0, ?_⟩
    obtain ⟨⟨hlu, -⟩, -, -⟩ := (hT u).1 hu
    have subgroupZMod := primrecSuccIdentity_19 hlu
    rw [hwz, subgroupZMod.2.1 _ _ hs0 hz0Impl]
    have : ¬ 0 < primrecSucc (u z) := fun h => hq1Impl u hu ((subgroupZMod.2.2.2.2.1 _ hz0Impl).2 h)
    omega)
  have hfm : ∀ u ∈ T, primrecSucc (u s) < m → u (Polynomial.aeval x f ^ m * c) < u s := by
    intro u hu hlt
    obtain ⟨⟨hlu, -⟩, -, hfu⟩ := (hT u).1 hu
    have subgroupZMod := primrecSuccIdentity_19 hlu
    have hf1 : 0 < primrecSucc (u (Polynomial.aeval x f)) := (subgroupZMod.2.2.2.2.1 _ hfx).1 hfu
    have hpowImpl := primrecSuccIdentity_172 hlu hfx m
    have hmle : (m : ℤ) ≤ m * primrecSucc (u (Polynomial.aeval x f)) :=
      le_mul_of_one_le_right (Nat.cast_nonneg m) hf1
    have hlt' : u (Polynomial.aeval x f ^ m) < u s := by
      refine lt_of_not_ge fun h => ?_
      have := (subgroupZMod.2.2.2.2.2.2.1 _ _ hs0 (pow_ne_zero _ hfx)).1 h
      omega
    calc u (Polynomial.aeval x f ^ m * c) = u (Polynomial.aeval x f ^ m) * u c := map_mul _ _ _
      _ ≤ u (Polynomial.aeval x f ^ m) * 1 := mul_le_mul_right (hI u hu c hc) _
      _ = u (Polynomial.aeval x f ^ m) := mul_one _
      _ < u s := hlt'
  refine ⟨b, hb, ?_, ?_⟩
  · have h1 : v (w * b) = v s := by
      have e : w * b = s + -(Polynomial.aeval x f ^ m * c) := by rw [hsbImpl]; ring
      rw [e, Valuation.map_add_eq_of_lt_left v
        (by rw [Valuation.map_neg]; exact hfm v hvImpl (by omega))]
    rw [map_mul, hwz, map_mul, hzvImpl, mul_one] at h1
    have hvs : v s ≠ 0 := (Valuation.ne_zero_iff v).2 hs0
    exact mul_left_cancel₀ hvs (h1.trans (mul_one _).symm)
  · rcases eq_or_ne b 0 with hb0Impl | hb0Impl
    · rw [hb0Impl, map_zero]; exact zero_lt_one
    have subgroupZMod := primrecSuccIdentity_19 formHeightInProof_20
    have h1 : v' (w * b) ≤ v' s := by
      have e : w * b = s - Polynomial.aeval x f ^ m * c := by rw [hsbImpl]; ring
      rw [e]
      exact (Valuation.map_sub v' _ _).trans (max_le le_rfl (hfm v' hv' (by omega)).le)
    have h2 := (subgroupZMod.2.2.2.2.2.2.1 _ _ (mul_ne_zero hw0 hb0Impl) hs0).1 h1
    rw [subgroupZMod.2.1 _ _ hw0 hb0Impl, hwz, subgroupZMod.2.1 _ _ hs0 hz0Impl] at h2
    have h3 : primrecSucc (v' z) < 0 := by
      have : ¬ 0 ≤ primrecSucc (v' z) := fun h => absurd ((subgroupZMod.2.2.2.1 _ hz0Impl).2 h) (not_le.2 hByIdentity_706)
      omega
    exact (subgroupZMod.2.2.2.2.1 _ hb0Impl).2 (by omega)

theorem unfoldPolynomial_3 {L : Type} [Field L] [Algebra ℂ L] {x a b : L} (ha : IsIntegralPolynomialCondition x a)
    (hb : IsIntegralPolynomialCondition x b) : IsIntegralPolynomialCondition x (a * b) := by
  unfold IsIntegralPolynomialCondition at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul (R := Polynomial ℂ) ha hb

theorem unfoldPolynomial_5 {L : Type} [Field L] [Algebra ℂ L] {x a : L} (ha : IsIntegralPolynomialCondition x a) (k : ℕ) :
    IsIntegralPolynomialCondition x (a ^ k) := by
  unfold IsIntegralPolynomialCondition at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow (R := Polynomial ℂ) ha k

theorem prodMembership_19 {L : Type} [Field L] [Algebra ℂ L] {x : L} {ι : Type} {S : Finset ι}
    {g : ι → L} (h : ∀ i ∈ S, IsIntegralPolynomialCondition x (g i)) : IsIntegralPolynomialCondition x (∏ i ∈ S, g i) := by
  unfold IsIntegralPolynomialCondition at *
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.prod (R := Polynomial ℂ) g h

theorem primrecSuccIdentity_91 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} {D : ℕ} (hT : subgroupInProof_10 f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : PrimrecSuccPolynomialCondition_2 f x T) (hI : ∀ v ∈ T, ∀ e, IsIntegralPolynomialCondition x e → v e ≤ 1)
    (hD : ∀ v ∈ T, primrecSucc (v (Polynomial.aeval x f)) ≤ D)
    (hβ : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, IsIntegralPolynomialCondition x β ∧ v β = 1 ∧ v' β < 1)
    {v : Valuation L Γ} (hvImpl : v ∈ T) (M : ℕ) :
    ∃ ε, IsIntegralPolynomialCondition x ε ∧ (ε = 1 ∨ (M : ℤ) ≤ primrecSucc (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M : ℤ) ≤ primrecSucc (v' ε) := by
  classical
  obtain ⟨mvPolynomialInProof_37, -, hvf⟩ := (hT v).1 hvImpl
  have hvl : ∀ g, logLeNatAbs (v g) = 0 := mvPolynomialInProof_37.1
  have hlg : ∀ v' ∈ T, ∀ g, logLeNatAbs (v' g) = 0 := fun v' hv' => ((hT v').1 hv').1.1
  have hβ' : ∀ v' : Valuation L Γ, ∃ β : L,
      v' ∈ T → v' ≠ v → IsIntegralPolynomialCondition x β ∧ v β = 1 ∧ v' β < 1 := by
    intro v'
    by_cases h : v' ∈ T ∧ v' ≠ v
    · obtain ⟨β, h1⟩ := hβ v hvImpl v' h.1 (Ne.symm h.2)
      exact ⟨β, fun _ _ => h1⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose B hB using hβ'
  have hBe : ∀ v' ∈ T.erase v, IsIntegralPolynomialCondition x (B v') ∧ v (B v') = 1 ∧ v' (B v') < 1 := fun v' h =>
    hB v' (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h)
  have hB0 : ∀ v' ∈ T.erase v, B v' ≠ 0 := by
    intro v' h h0
    have := (hBe v' h).2.1
    rw [h0, map_zero] at this
    exact zero_ne_one this
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = M * D + M := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : L, P = ∏ v' ∈ T.erase v, B v' := ⟨_, rfl⟩
  have hIsIntegralIdentity_12 : IsIntegralPolynomialCondition x P := hPdef ▸ prodMembership_19 (fun v' h => (hBe v' h).1)
  have hMultiplicative_4 : v P = 1 := by
    rw [hPdef, map_prod]
    exact Finset.prod_eq_one (fun v' h => (hBe v' h).2.1)
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, map_zero] at hMultiplicative_4
    exact zero_ne_one hMultiplicative_4
  have hXDistinct : ∀ v' ∈ T, v' ≠ v → 1 ≤ primrecSucc (v' P) := by
    intro v' logInProof_174 hNeInProof
    have hmem : v' ∈ T.erase v := Finset.mem_erase.2 ⟨hNeInProof, logInProof_174⟩
    have hR0Impl : ∏ v'' ∈ (T.erase v).erase v', B v'' ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun v'' h => hB0 v'' (Finset.mem_of_mem_erase h))
    have factorialInProof_189 : v' (∏ v'' ∈ (T.erase v).erase v', B v'') ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one
        (fun v'' h => hI v' logInProof_174 _ (hBe v'' (Finset.mem_of_mem_erase h)).1)
    have subgroupZMod := primrecSuccIdentity_19 (hlg v' logInProof_174)
    rw [hPdef, ← Finset.mul_prod_erase _ _ hmem, subgroupZMod.2.1 _ _ (hB0 v' hmem) hR0Impl]
    have h1 := (subgroupZMod.2.2.2.2.1 _ (hB0 v' hmem)).1 (hBe v' hmem).2.2
    have h2 := (subgroupZMod.2.2.2.1 _ hR0Impl).1 factorialInProof_189
    omega
  obtain ⟨w, hw⟩ : ∃ w : L, w = P ^ K := ⟨_, rfl⟩
  have hIsIntegralIdentity_10 : IsIntegralPolynomialCondition x w := hw ▸ unfoldPolynomial_5 hIsIntegralIdentity_12 K
  have hw0 : w ≠ 0 := hw ▸ pow_ne_zero _ hP0
  have hvw : v w = 1 := by rw [hw, map_pow, hMultiplicative_4, one_pow]
  have hMultiplicative_2 := primrecSuccIdentity_19 hvl
  have hPrimrecSuccIdentity_7 : primrecSucc (v w) = 0 := (hMultiplicative_2.2.2.2.2.2.1 _ hw0).1 hvw
  have hwo : ∀ v' ∈ T, v' ≠ v → (K : ℤ) ≤ primrecSucc (v' w) := by
    intro v' logInProof_174 hNeInProof
    rw [hw, primrecSuccIdentity_196 (hlg v' logInProof_174) hP0]
    exact le_mul_of_one_le_right (Nat.cast_nonneg K) (hXDistinct v' logInProof_174 hNeInProof)
  have hKM : (M : ℤ) ≤ K := by
    rw [hK]
    push_cast
    nlinarith [Int.natCast_nonneg M, Int.natCast_nonneg D]
  obtain ⟨b, c, hb, hc, heq⟩ := hM w (w ^ 2) hIsIntegralIdentity_10 (unfoldPolynomial_5 hIsIntegralIdentity_10 2) M (by
    intro v' logInProof_174
    rcases eq_or_ne v' v with rfl | hNeInProof
    · right; left
      refine ⟨pow_ne_zero _ hw0, ?_⟩
      rw [map_pow, hvw, one_pow]
    · right; right
      have h1 := hwo v' logInProof_174 hNeInProof
      have hd := hD v' logInProof_174
      have h2 : (M : ℤ) * primrecSucc (v' (Polynomial.aeval x f)) ≤ M * D :=
        mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg M)
      have h3 : (M : ℤ) * D ≤ K := by rw [hK]; push_cast; omega
      omega)
  refine ⟨w * b, unfoldPolynomial_3 hIsIntegralIdentity_10 hb, ?_, ?_⟩
  · have key : (w * b - 1) * w = -(Polynomial.aeval x f ^ M * c) := by
      linear_combination (-1 : L) * heq
    by_cases hc0 : Polynomial.aeval x f ^ M * c = 0
    · left
      rw [hc0, neg_zero] at key
      have := (mul_eq_zero.1 key).resolve_right hw0
      exact sub_eq_zero.1 this
    · right
      have hε0 : w * b - 1 ≠ 0 := by
        intro h
        rw [h, zero_mul] at key
        exact hc0 (neg_eq_zero.1 key.symm)
      have rEqZero : Polynomial.aeval x f ^ M ≠ 0 := left_ne_zero_of_mul hc0
      have hCoeffEqPosOfNeZero : c ≠ 0 := right_ne_zero_of_mul hc0
      have hk := congrArg (fun g => primrecSucc (v g)) key
      simp only [Valuation.map_neg] at hk
      rw [hMultiplicative_2.2.1 _ _ hε0 hw0, hMultiplicative_2.2.1 _ _ rEqZero hCoeffEqPosOfNeZero, hPrimrecSuccIdentity_7,
        primrecSuccIdentity_196 hvl hfx M] at hk
      have hfacInProof : 0 < primrecSucc (v (Polynomial.aeval x f)) := (hMultiplicative_2.2.2.2.2.1 _ hfx).1 hvf
      have hSumEqFinsumNonneg : 0 ≤ primrecSucc (v c) := (hMultiplicative_2.2.2.2.1 _ hCoeffEqPosOfNeZero).1 (hI v hvImpl c hc)
      have : (M : ℤ) ≤ M * primrecSucc (v (Polynomial.aeval x f)) :=
        le_mul_of_one_le_right (Int.natCast_nonneg M) hfacInProof
      omega
  · intro v' logInProof_174 hNeInProof
    by_cases hb0Impl : b = 0
    · left
      rw [hb0Impl, mul_zero]
    · right
      have subgroupZMod := primrecSuccIdentity_19 (hlg v' logInProof_174)
      rw [subgroupZMod.2.1 _ _ hw0 hb0Impl]
      have h1 := hwo v' logInProof_174 hNeInProof
      have h2 := (subgroupZMod.2.2.2.1 _ hb0Impl).1 (hI v' logInProof_174 b hb)
      omega

theorem bEqPrimrecSucc {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} {D : ℕ} (hT : subgroupInProof_10 f x T) (hfx : Polynomial.aeval x f ≠ 0)
    (hM : PrimrecSuccPolynomialCondition_2 f x T) (hI : ∀ v ∈ T, ∀ e, IsIntegralPolynomialCondition x e → v e ≤ 1)
    (hD : ∀ v ∈ T, primrecSucc (v (Polynomial.aeval x f)) ≤ D)
    (hValuationIdentity : ∀ g : L, ∃ a s : L, IsIntegralPolynomialCondition x a ∧ IsIntegralPolynomialCondition x s ∧ s ≠ 0 ∧ g = a / s)
    (hε : ∀ v ∈ T, ∀ M : ℕ, ∃ ε, IsIntegralPolynomialCondition x ε ∧ (ε = 1 ∨ (M : ℤ) ≤ primrecSucc (v (ε - 1))) ∧
      ∀ v' ∈ T, v' ≠ v → ε = 0 ∨ (M : ℤ) ≤ primrecSucc (v' ε))
    {v : Valuation L Γ} (hvImpl : v ∈ T) (τ : L) (hτ : v τ ≤ 1) (M : ℕ) :
    ∃ b, IsIntegralPolynomialCondition x b ∧ (b = τ ∨ (M : ℤ) ≤ primrecSucc (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M : ℤ) ≤ primrecSucc (v' b) := by
  classical
  obtain ⟨a, s, ha, hs, hs0, tendstoAtTop_25⟩ := hValuationIdentity τ
  by_cases ha0 : a = 0
  · refine ⟨0, (by
      letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact isIntegral_zero),
    Or.inl ?_, fun _ _ _ => Or.inl rfl⟩
    rw [tendstoAtTop_25, ha0, zero_div]
  have hplImpl : ∀ w ∈ T, ∀ g, logLeNatAbs (w g) = 0 := fun w hw => ((hT w).1 hw).1.1
  have hint : ∀ w ∈ T, ∀ e, IsIntegralPolynomialCondition x e → e ≠ 0 → 0 ≤ primrecSucc (w e) := fun w hw e he he0 =>
    ((primrecSuccIdentity_19 (hplImpl w hw)).2.2.2.1 e he0).1 (hI w hw e he)
  have hf1 : ∀ w ∈ T, 1 ≤ primrecSucc (w (Polynomial.aeval x f)) := by
    intro w hw
    have := ((primrecSuccIdentity_19 (hplImpl w hw)).2.2.2.2.1 _ hfx).1 ((hT w).1 hw).2.2
    omega
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℕ, S0 = ∑ w ∈ T, (primrecSucc (w s)).toNat := ⟨_, rfl⟩
  have hsS : ∀ w ∈ T, primrecSucc (w s) ≤ S0 := by
    intro w hw
    have h1 : (primrecSucc (w s)).toNat ≤ S0 := hS0 ▸
      Finset.single_le_sum (f := fun w => (primrecSucc (w s)).toNat) (fun _ _ => Nat.zero_le _) hw
    have h2 := Int.self_le_toNat (primrecSucc (w s))
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = M + S0 + 1 := ⟨_, rfl⟩
  obtain ⟨ε, hIccEqNNReal, hSubMemPow, hε0⟩ := hε v hvImpl (m * D + M + S0 + 1)
  obtain ⟨-, hIdxIdentity, -, hMultiplicative_18, hMultiplicative_15, -, -, htailInProof_4, -⟩ := primrecSuccIdentity_19 (hplImpl v hvImpl)
  have inlInProof_57 : τ ≠ 0 := by rw [tendstoAtTop_25]; exact div_ne_zero ha0 hs0
  have hPrimrecSuccIdentity_17 : 0 ≤ primrecSucc (v τ) := (hMultiplicative_18 τ inlInProof_57).1 hτ
  have hasImpl : primrecSucc (v s) ≤ primrecSucc (v a) := by
    have := primrecSuccIdentity_99 (hplImpl v hvImpl) ha0 hs0
    rw [← tendstoAtTop_25] at this
    omega
  have hValuationEqBy_21 : v ε = 1 := by
    rcases hSubMemPow with h | h
    · rw [h, map_one]
    · by_cases h0 : ε - 1 = 0
      · rw [sub_eq_zero.mp h0, map_one]
      · have hlt : v (ε - 1) < 1 := (hMultiplicative_15 _ h0).2
          (lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos _)) h)
        have := Valuation.map_one_add_of_lt v hlt
        rwa [add_sub_cancel] at this
  have hcondImpl : ∀ w ∈ T, a * ε = 0 ∨ (s ≠ 0 ∧ primrecSucc (w s) ≤ primrecSucc (w (a * ε))) ∨
      (m : ℤ) * primrecSucc (w (Polynomial.aeval x f)) ≤ primrecSucc (w (a * ε)) := by
    intro w hw
    by_cases hwv : w = v
    · rw [hwv]
      refine Or.inr (Or.inl ⟨hs0, ?_⟩)
      rw [Valuation.map_mul, hValuationEqBy_21, mul_one]
      exact hasImpl
    · rcases hε0 w hw hwv with h0 | hgeImpl
      · left
        rw [h0, mul_zero]
      · by_cases hZeroMemDistinct : ε = 0
        · left
          rw [hZeroMemDistinct, mul_zero]
        right; right
        rw [(primrecSuccIdentity_19 (hplImpl w hw)).2.1 a ε ha0 hZeroMemDistinct]
        have h1 := hint w hw a ha ha0
        have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
        push_cast at hgeImpl
        linarith
  obtain ⟨b, c, hb, hc, hbc⟩ := hM (a * ε) s
    (by
      letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
      exact IsIntegral.mul ha hIccEqNNReal) hs m hcondImpl
  have hbe : b = (a * ε - Polynomial.aeval x f ^ m * c) / s := by
    rw [eq_div_iff hs0, hbc]
    ring
  have htail : ∀ w ∈ T, -(Polynomial.aeval x f ^ m * c / s) = 0 ∨
      (M : ℤ) ≤ primrecSucc (w (-(Polynomial.aeval x f ^ m * c / s))) := by
    intro w hw
    by_cases hc0 : c = 0
    · left
      rw [hc0, mul_zero, zero_div, neg_zero]
    right
    have hF0 : Polynomial.aeval x f ^ m ≠ 0 := pow_ne_zero _ hfx
    rw [Valuation.map_neg, primrecSuccIdentity_99 (hplImpl w hw) (mul_ne_zero hF0 hc0) hs0,
      (primrecSuccIdentity_19 (hplImpl w hw)).2.1 _ _ hF0 hc0, primrecSuccIdentity_50 (hplImpl w hw) hfx]
    have h1 := hint w hw c hc hc0
    have h2 := mul_le_mul_of_nonneg_left (hf1 w hw) (Nat.cast_nonneg (α := ℤ) m)
    have h3 := hsS w hw
    have h4 : (m : ℤ) = M + S0 + 1 := by rw [hm]; push_cast; ring
    linarith
  refine ⟨b, hb, ?_, ?_⟩
  ·
    have hsplit : b - τ = τ * (ε - 1) + -(Polynomial.aeval x f ^ m * c / s) := by
      rw [hbe, tendstoAtTop_25]
      ring
    have hOneBound_24 : τ * (ε - 1) = 0 ∨ (M : ℤ) ≤ primrecSucc (v (τ * (ε - 1))) := by
      by_cases h0 : ε - 1 = 0
      · left
        rw [h0, mul_zero]
      right
      rcases hSubMemPow with h | h
      · exact absurd (sub_eq_zero.mpr h) h0
      rw [hIdxIdentity _ _ inlInProof_57 h0]
      have h4 : 0 ≤ (m : ℤ) * (D : ℤ) := by positivity
      have h5 : (0 : ℤ) ≤ S0 := Nat.cast_nonneg _
      push_cast at h
      linarith
    rcases htailInProof_4 M _ _ hOneBound_24 (htail v hvImpl) with h | h
    · left
      rw [← hsplit] at h
      exact sub_eq_zero.mp h
    · right
      rwa [hsplit]
  ·
    intro w hw hwv
    obtain ⟨-, hMultiplicative_21, -, -, -, -, -, hMultiplicative_9, -⟩ := primrecSuccIdentity_19 (hplImpl w hw)
    have hsplit : b = a * ε / s + -(Polynomial.aeval x f ^ m * c / s) := by
      rw [hbe]
      ring
    have hOneBound_24 : a * ε / s = 0 ∨ (M : ℤ) ≤ primrecSucc (w (a * ε / s)) := by
      rcases hε0 w hw hwv with h | h
      · left
        rw [h, mul_zero, zero_div]
      by_cases hZeroMemDistinct : ε = 0
      · left
        rw [hZeroMemDistinct, mul_zero, zero_div]
      right
      rw [primrecSuccIdentity_99 (hplImpl w hw) (mul_ne_zero ha0 hZeroMemDistinct) hs0, hMultiplicative_21 _ _ ha0 hZeroMemDistinct]
      have h1 := hint w hw a ha ha0
      have h2 := mul_le_mul_of_nonneg_left (hD w hw) (Nat.cast_nonneg (α := ℤ) m)
      have h3 := hsS w hw
      have h4 : 0 ≤ (m : ℤ) * (D : ℤ) := by positivity
      push_cast at h
      linarith
    rw [hsplit]
    exact hMultiplicative_9 M _ _ hOneBound_24 (htail w hw)

theorem primrecSuccIdentity_96 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L}
    {T : Finset (Valuation L Γ)} (hT : subgroupInProof_10 f x T)
    (hb : ∀ v ∈ T, ∀ τ : L, v τ ≤ 1 → ∀ M : ℕ, ∃ b, IsIntegralPolynomialCondition x b ∧ (b = τ ∨ (M : ℤ) ≤ primrecSucc (v (b - τ))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (M : ℤ) ≤ primrecSucc (v' b)) :
    ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, IsIntegralPolynomialCondition x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ primrecSucc (v (e - τ v)) := by
  intro τ m hτ
  have hb' : ∀ v ∈ T, ∃ b, IsIntegralPolynomialCondition x b ∧ (b = τ v ∨ (m : ℤ) ≤ primrecSucc (v (b - τ v))) ∧
      ∀ v' ∈ T, v' ≠ v → b = 0 ∨ (m : ℤ) ≤ primrecSucc (v' b) := fun v hvImpl => hb v hvImpl (τ v) (hτ v hvImpl) m
  choose! coeffEqSign hbIImpl hSubmoduleDepIdentity_2 hbo using hb'
  refine ⟨∑ v ∈ T, coeffEqSign v, ?_, ?_⟩
  · letI : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
    exact IsIntegral.sum (R := Polynomial ℂ) _ fun v hvImpl => hbIImpl v hvImpl
  · intro v hvImpl
    have hlg : ∀ g, logLeNatAbs (v g) = 0 := ((hT v).mp hvImpl).1.1
    have hA := primrecSuccIdentity_19 hlg
    have hsplit : ∑ v' ∈ T, coeffEqSign v' - τ v = (coeffEqSign v - τ v) + ∑ v' ∈ T.erase v, coeffEqSign v' := by
      rw [← Finset.add_sum_erase T coeffEqSign hvImpl]; ring
    have hrestImpl : ∑ v' ∈ T.erase v, coeffEqSign v' = 0 ∨ (m : ℤ) ≤ primrecSucc (v (∑ v' ∈ T.erase v, coeffEqSign v')) :=
      hA.2.2.2.2.2.2.2.2 _ _ _ fun v' hv' =>
        hbo v' (Finset.mem_of_mem_erase hv') v hvImpl (Finset.ne_of_mem_erase hv').symm
    have hOneBound_24 : coeffEqSign v - τ v = 0 ∨ (m : ℤ) ≤ primrecSucc (v (coeffEqSign v - τ v)) := by
      rcases hSubmoduleDepIdentity_2 v hvImpl with h | h
      · exact Or.inl (sub_eq_zero.mpr h)
      · exact Or.inr h
    rcases hA.2.2.2.2.2.2.2.1 (m : ℤ) _ _ hOneBound_24 hrestImpl with h | h
    · exact Or.inl (sub_eq_zero.mp (hsplit ▸ h))
    · exact Or.inr (hsplit ▸ h)

theorem primrecSuccIdentity_121 {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x : L} {T : Finset (Valuation L Γ)}
    {D : ℕ} (hT : subgroupInProof_10 f x T) (hfx : Polynomial.aeval x f ≠ 0) (hM : PrimrecSuccPolynomialCondition_2 f x T)
    (hI : ∀ v ∈ T, ∀ e, IsIntegralPolynomialCondition x e → v e ≤ 1) (hD : ∀ v ∈ T, primrecSucc (v (Polynomial.aeval x f)) ≤ D)
    (hValuationIdentity : ∀ g : L, ∃ a s : L, IsIntegralPolynomialCondition x a ∧ IsIntegralPolynomialCondition x s ∧ s ≠ 0 ∧ g = a / s) :
    ∀ (τ : Valuation L Γ → L) (m : ℕ), (∀ v ∈ T, v (τ v) ≤ 1) →
      ∃ e, IsIntegralPolynomialCondition x e ∧ ∀ v ∈ T, e = τ v ∨ (m : ℤ) ≤ primrecSucc (v (e - τ v)) := by
  have hβ : ∀ v ∈ T, ∀ v' ∈ T, v ≠ v' → ∃ β, IsIntegralPolynomialCondition x β ∧ v β = 1 ∧ v' β < 1 :=
    fun v hvImpl v' hv' hNeInProof => existsHfvHv hT hfx hM hI hValuationIdentity hvImpl hv' hNeInProof
  have hε := fun v (hvImpl : v ∈ T) (M : ℕ) => primrecSuccIdentity_91 hT hfx hM hI hD hβ hvImpl M
  exact primrecSuccIdentity_96 hT fun v hvImpl τ hτ M => bEqPrimrecSucc hT hfx hM hI hD hValuationIdentity hε hvImpl τ hτ M

theorem oneStrictBound_97 {γ : Γ} (hl : logLeNatAbs γ = 0) (ho : 1 ≤ primrecSucc γ) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · rw [primrecSuccIdentity_179 h0 hl, ← oneIdentity_213, iffLexToLexLtToLex]; omega

theorem algebraMapEqOne_37 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {c : ℂ} (hc : c ≠ 0) : v (algebraMap ℂ L c) = 1 := by
  have h0 : v (algebraMap ℂ L c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero (algebraMap ℂ L)).mpr hc
  rw [primrecSuccIdentity_179 h0 (hvImpl.1 _), hvImpl.2 c, neg_zero, oneIdentity_213]

theorem algebraMapLeOne_20 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    (c : ℂ) : v (algebraMap ℂ L c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact zero_le_one
  · exact le_of_eq (algebraMapEqOne_37 hvImpl hc)

theorem polynomialLeOne_10 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {x : L} (hx : v x ≤ 1) (h : Polynomial ℂ) : v (Polynomial.aeval x h) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (algebraMapLeOne_20 hvImpl _) (pow_le_one' hx i)

theorem algebraMapLtOne_47 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (z : L)
    (s : Multiset ℂ) (h : v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1) :
    ∃ β ∈ s, v (z - algebraMap ℂ L β) < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul] at h
    by_cases ha : v (z - algebraMap ℂ L a) < 1
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · push Not at ha
      have hs : v ((s.map fun β => z - algebraMap ℂ L β).prod) < 1 := by
        by_contra hs
        push Not at hs
        exact absurd h (not_lt.mpr ((le_of_eq (one_mul 1).symm).trans (mul_le_mul' ha hs)))
      obtain ⟨β, hβ, hvImpl⟩ := ih hs
      exact ⟨β, Multiset.mem_cons_of_mem hβ, hvImpl⟩

theorem algebraMapLtOne_45 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {f : Polynomial ℤ} (hf : f ≠ 0) {x : L} (hfx : v (Polynomial.aeval x f) < 1) :
    ∃ α : ℂ, v (x - algebraMap ℂ L α) < 1 := by
  set F := f.map (Int.castRingHom ℂ) with hF
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hf
  have hprodImpl := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := F))
  have hx : Polynomial.aeval x f = algebraMap ℂ L F.leadingCoeff *
      (F.roots.map fun β => x - algebraMap ℂ L β).prod := by
    rw [← Polynomial.aeval_map_algebraMap ℂ x f, algebraMap_int_eq, ← hF]
    conv_lhs => rw [← hprodImpl]
    simp [map_multiset_prod, Multiset.map_map]
  rw [hx, map_mul, algebraMapEqOne_37 hvImpl (Polynomial.leadingCoeff_ne_zero.mpr hF0), one_mul] at hfx
  obtain ⟨α, _, hα⟩ := algebraMapLtOne_47 v x _ hfx
  exact ⟨α, hα⟩

theorem algebraMapLtOne_16 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {x e : L} {α : ℂ} (hx : v x ≤ 1) (he1 : v e ≤ 1) (hxa : v (x - algebraMap ℂ L α) < 1)
    (he : IsIntegralPolynomialCondition x e) : ∃ β : ℂ, v (e - algebraMap ℂ L β) < 1 := by
  obtain ⟨p, hpmImpl, hp⟩ := he
  change Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p = 0 at hp
  set q := p.map (Polynomial.evalRingHom α) with hq
  have hqm : q.Monic := hpmImpl.map _
  have htermImpl : ∀ c : Polynomial ℂ, (Polynomial.aeval x).toRingHom c -
      ((algebraMap ℂ L).comp (Polynomial.evalRingHom α)) c = (x - algebraMap ℂ L α) *
        Polynomial.aeval x ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) := by
    intro c
    have hr : (Polynomial.X - Polynomial.C α) *
        ((c - Polynomial.C (c.eval α)) /ₘ (Polynomial.X - Polynomial.C α)) =
          c - Polynomial.C (c.eval α) :=
      Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (by simp)
    have h2 := congrArg (Polynomial.aeval x) hr
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h2
    rw [h2]
    simp
  have hdiff : Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p -
      Polynomial.aeval e q = ∑ i ∈ Finset.range (p.natDegree + 1), (x - algebraMap ℂ L α) *
        (Polynomial.aeval x ((p.coeff i - Polynomial.C ((p.coeff i).eval α)) /ₘ
          (Polynomial.X - Polynomial.C α)) * e ^ i) := by
    rw [hq, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul, htermImpl, mul_assoc]
  have finsuppSingle_53 : v (Polynomial.aeval e q) < 1 := by
    have hle : v (Polynomial.eval₂ (Polynomial.aeval x).toRingHom e p - Polynomial.aeval e q) ≤
        v (x - algebraMap ℂ L α) := by
      rw [hdiff]
      apply v.map_sum_le
      intro i _
      rw [map_mul]
      apply mul_le_of_le_one_right'
      rw [map_mul, map_pow]
      exact mul_le_one' (polynomialLeOne_10 hvImpl hx _) (pow_le_one' he1 i)
    rw [hp, zero_sub, Valuation.map_neg] at hle
    exact lt_of_le_of_lt hle hxa
  have hprodImpl := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqm
    (IsAlgClosed.card_roots_eq_natDegree (p := q))
  have logHeightLeFinrank : Polynomial.aeval e q = (q.roots.map fun β => e - algebraMap ℂ L β).prod := by
    conv_lhs => rw [← hprodImpl]
    simp [map_multiset_prod, Multiset.map_map]
  rw [logHeightLeFinrank] at finsuppSingle_53
  obtain ⟨β, _, hβ⟩ := algebraMapLtOne_47 v e _ finsuppSingle_53
  exact ⟨β, hβ⟩

theorem sumDistinct_14 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : CardSubmoduleCondition_3 n c f Φ L x y) (hT : subgroupInProof_10 f x T) (hI : PrimrecSuccPolynomialCondition Φ f x T) :
    ∀ v ∈ T, ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) → ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1 := by
  intro v hvImpl g hg
  have hvT := (hT v).mp hvImpl
  have hplImpl := hvT.1
  have hxI : IsIntegralPolynomialCondition x x := by
    unfold IsIntegralPolynomialCondition
    refine ⟨Polynomial.X - Polynomial.C Polynomial.X, Polynomial.monic_X_sub_C _, ?_⟩
    change Polynomial.eval₂ (Polynomial.aeval x).toRingHom x _ = 0
    simp
  have hx : v x ≤ 1 := hI.1 v hvImpl x hxI
  have hf : f ≠ 0 := by
    intro h0
    have := hP.cover.1.1.ne_zero
    rw [h0, Polynomial.map_zero] at this
    exact this rfl
  obtain ⟨α, hα⟩ := algebraMapLtOne_45 hplImpl hf hvT.2.2
  have res : ∀ h : L, v h ≤ 1 → ∃ β : ℂ, v (h - algebraMap ℂ L β) < 1 := by
    intro h hh
    obtain ⟨e, he, hE⟩ := hI.2.2 (fun v' => if v' = v then h else 0) 1 (by
      intro v' _
      split_ifs with hv'
      · subst hv'; exact hh
      · rw [map_zero]; exact zero_le_one)
    have h1 : v (e - h) < 1 := by
      rcases hE v hvImpl with h' | h' <;> rw [if_pos rfl] at h'
      · rw [h', sub_self, map_zero]; exact zero_lt_one
      · exact oneStrictBound_97 (hplImpl.1 _) (by exact_mod_cast h')
    obtain ⟨β, hβ⟩ := algebraMapLtOne_16 hplImpl hx (hI.1 v hvImpl e he) hα he
    refine ⟨β, ?_⟩
    have hs : h - algebraMap ℂ L β = (e - algebraMap ℂ L β) - (e - h) := by ring
    rw [hs]
    exact lt_of_le_of_lt (v.map_sub _ _) (max_lt hβ h1)
  obtain ⟨c0, hc0⟩ := res (g 0) (hg 0)
  obtain ⟨c1, hc1⟩ := res (g 1) (hg 1)
  by_cases hz : c0 = 0 ∧ c1 = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp at this
    · rw [hz.1, map_zero, sub_zero] at hc0
      simpa [Fin.sum_univ_two] using hc0
  · refine ⟨![c1, -c0], ?_, ?_⟩
    · intro h0
      apply hz
      have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      simp at e0 e1
      exact ⟨e1, e0⟩
    · have hs : ∑ j, ![c1, -c0] j • g j = algebraMap ℂ L c1 * (g 0 - algebraMap ℂ L c0) -
          algebraMap ℂ L c0 * (g 1 - algebraMap ℂ L c1) := by
        simp only [Fin.sum_univ_two, Algebra.smul_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_neg]
        ring
      rw [hs]
      refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (algebraMapLeOne_20 hplImpl c1)) hc0
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (algebraMapLeOne_20 hplImpl c0)) hc1

theorem primrecSuccIdentity_104 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) {g : L} (hg : g ≠ 0) : v g = multiplicativeOfAdd_2 (-primrecSucc (v g)) :=
  primrecSuccIdentity_179 ((Valuation.ne_zero_iff v).mpr hg) (hvImpl.1 g)

theorem algebraMapEqOne_64 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) {q : ℂ} (hq : q ≠ 0) : v (algebraMap ℂ L q) = 1 := by
  rw [primrecSuccIdentity_104 hvImpl ((map_ne_zero _).mpr hq), hvImpl.2 q, neg_zero, oneIdentity_213]

theorem algebraMapLeOne_35 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) (q : ℂ) : v (algebraMap ℂ L q) ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · exact (algebraMapEqOne_64 hvImpl hq).le

theorem powIdentity_748 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) {t : L} (ht : primrecSucc (v t) = 1) (k : ℕ) :
    v t ^ k = multiplicativeOfAdd_2 (-k) := by
  induction k with
  | zero => simp [oneIdentity_213]
  | succ k ih =>
    rw [pow_succ, ih, primrecSuccIdentity_104 hvImpl (tNeZero_6 ht), ht, mulEqAdd_155]
    congr 1
    push_cast
    ring

theorem powIdentityPowOneLe {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) {t : L} (ht : primrecSucc (v t) = 1) {z : L} (hz : v z < 1) :
    v z ≤ v t := by
  by_cases z0 : z = 0
  · simp [z0]
  have h := powIdentity_748 hvImpl ht 1
  rw [pow_one] at h
  rw [primrecSuccIdentity_104 hvImpl z0, ← oneIdentity_213, iffLexToLexLtToLex] at hz
  rw [h, primrecSuccIdentity_104 hvImpl z0, iffLexToLexLeToLex_2]
  push_cast
  omega

theorem primrecSuccBound_11 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) {t : L} (ht : primrecSucc (v t) = 1) {z : L} (z0 : z ≠ 0) {k : ℕ}
    (h : v z ≤ v t ^ k) : (k : ℤ) ≤ primrecSucc (v z) := by
  rw [powIdentity_748 hvImpl ht, primrecSuccIdentity_104 hvImpl z0, iffLexToLexLeToLex_2] at h
  omega

def submoduleInProof_617 {L : Type} [Field L] [Algebra ℂ L] (v : Valuation L Γ) (hvImpl : PlaceImpl ℂ v) (t : L)
    (k : ℕ) : Submodule ℂ L where
  carrier := {z | v z ≤ v t ^ k}
  add_mem' := fun {a b} ha hb => (v.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' := fun q z hz => by
    show v (q • z) ≤ _
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (algebraMapLeOne_35 hvImpl q)).trans hz

theorem finrankBound_114 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (hvImpl : PlaceImpl ℂ v) {t : L}
    (ht : primrecSucc (v t) = 1) (hm : ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e : D →ₗ[ℂ] L) (m : ℕ) :
    finrank ℂ ((submoduleInProof_617 v hvImpl t m).comap e) ≤
      finrank ℂ ((submoduleInProof_617 v hvImpl t (m + 1)).comap e) + 1 := by
  set U := (submoduleInProof_617 v hvImpl t m).comap e
  set U' := (submoduleInProof_617 v hvImpl t (m + 1)).comap e
  have hut := tNeZero_6 ht
  let W : Submodule ℂ U := U'.comap U.subtype
  have h1 := Submodule.finrank_quotient_add_finrank W
  have h2 : finrank ℂ W ≤ finrank ℂ U' := by
    rw [← Submodule.finrank_map_subtype_eq U W]
    exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr le_rfl)
  by_contra hlt
  push Not at hlt
  have hq : 2 ≤ finrank ℂ (U ⧸ W) := by omega
  let b := Module.finBasis ℂ (U ⧸ W)
  let w : Fin 2 → U ⧸ W := fun j => b (Fin.castLE hq j)
  have hw : LinearIndependent ℂ w := b.linearIndependent.comp _ (Fin.castLE_injective hq)
  choose u hu using fun j => Submodule.Quotient.mk_surjective W (w j)
  let g : Fin 2 → L := fun j => e (u j) / t ^ m
  have hg : ∀ j, v (g j) ≤ 1 := by
    intro j
    have hmem : v (e (u j)) ≤ v t ^ m := (u j).2
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hmem zero_le
  obtain ⟨q, hq0Impl, hqv⟩ := hm g hg
  have hsum : ((∑ j, q j • u j : U) : D) ∈ U' := by
    show v (e _) ≤ v t ^ (m + 1)
    have he : e ((∑ j, q j • u j : U) : D) = t ^ m * ∑ j, q j • g j := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Finset.mul_sum, g]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, mul_div_cancel₀ _ (pow_ne_zero _ hut)]
    rw [he, map_mul, map_pow, pow_succ]
    gcongr
    exact powIdentityPowOneLe hvImpl ht hqv
  have hz : ∑ j, q j • w j = 0 := by
    have hW : (∑ j, q j • u j : U) ∈ W := hsum
    calc ∑ j, q j • w j = W.mkQ (∑ j, q j • u j : U) := by
          simp only [map_sum, map_smul, Submodule.mkQ_apply, hu]
      _ = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hW
  exact hq0Impl (funext (Fintype.linearIndependent_iff.mp hw q hz))

theorem finrankBound_115 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} {D : Type}
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] (hvImpl : PlaceImpl ℂ v) {t : L}
    (ht : primrecSucc (v t) = 1) (hm : ∀ g : Fin 2 → L, (∀ j, v (g j) ≤ 1) →
      ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) (e : D →ₗ[ℂ] L)
    (hint : ∀ d, v (e d) ≤ 1) (k : ℕ) :
    finrank ℂ D ≤ finrank ℂ ((submoduleInProof_617 v hvImpl t k).comap e) + k := by
  induction k with
  | zero =>
    have h0 : (submoduleInProof_617 v hvImpl t 0).comap e = ⊤ := by
      ext d
      simp only [Submodule.mem_comap, Submodule.mem_top, iff_true]
      show v (e d) ≤ v t ^ 0
      rw [pow_zero]
      exact hint d
    rw [h0, finrank_top]
    simp
  | succ k ih =>
    have h := finrankBound_114 hvImpl ht hm e k
    omega

theorem finrankBound_123 {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D] {ι : Type}
    (T : Finset ι) (P : ι → Submodule ℂ D) (c : ι → ℕ)
    (h : ∀ i ∈ T, finrank ℂ D ≤ finrank ℂ (P i) + c i) :
    finrank ℂ D ≤ finrank ℂ ↥(T.inf P) + ∑ i ∈ T, c i := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, finrank_top]
    simp
  | @insert a T ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (P a) (T.inf P)
    have h4 := Submodule.finrank_le (P a ⊔ T.inf P)
    omega

theorem oneBound_463 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {f : Polynomial ℤ} (hf : 0 < f.natDegree) {x : L} (h : v (Polynomial.aeval x f) < 1) :
    v x ≤ 1 := by
  by_contra hx
  push Not at hx
  have rEqZero : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hf
  have hd := sumEqPow_21 hx (Finset.range (f.natDegree + 1)) (fun i => (f.coeff i : L)) id
    f.natDegree (by simp) ?_ ?_
  · rw [Polynomial.aeval_eq_sum_range] at h
    simp only [zsmul_eq_mul, id] at h hd
    rw [hd] at h
    exact absurd h (not_lt.mpr (one_le_pow₀ hx.le))
  · show v ((f.coeff f.natDegree : ℤ) : L) = 1
    rw [← map_intCast (algebraMap ℂ L)]
    refine algebraMapEqOne_64 hvImpl ?_
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr rEqZero
  · intro i hi _
    simp only [Finset.mem_range] at hi
    refine ⟨by simp only [id]; omega, ?_⟩
    show v ((f.coeff i : ℤ) : L) ≤ 1
    rw [← map_intCast (algebraMap ℂ L)]
    exact algebraMapLeOne_35 hvImpl _

theorem aevalEqSupport_18 {L : Type} [Field L] [Algebra ℂ L] (Φ : MvPolynomial (Fin 2) ℂ)
    (x y : L) :
    aeval ![x, y] Φ = ∑ m ∈ Φ.support, (algebraMap ℂ L (Φ.coeff m) * x ^ m 0) * y ^ m 1 := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

theorem oneBound_391 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ} (hvImpl : PlaceImpl ℂ v)
    {Φ : MvPolynomial (Fin 2) ℂ} {x y : L} (hx : v x ≤ 1) (h0 : aeval ![x, y] Φ = 0)
    (hm : Finsupp.single 1 Φ.totalDegree ∈ Φ.support) : v y ≤ 1 := by
  by_contra hy
  push Not at hy
  have hd := sumEqPow_21 hy Φ.support (fun m => algebraMap ℂ L (Φ.coeff m) * x ^ m 0)
    (fun m => m 1) (Finsupp.single 1 Φ.totalDegree) hm ?_ ?_
  · have hpos : 0 < v y ^ Φ.totalDegree := pow_pos (zero_lt_one.trans hy) _
    rw [← aevalEqSupport_18, h0, map_zero, Finsupp.single_eq_same] at hd
    exact hpos.ne hd
  · have h00Impl : (Finsupp.single (1 : Fin 2) Φ.totalDegree) 0 = 0 := by simp
    simp only [h00Impl, pow_zero, mul_one]
    exact algebraMapEqOne_64 hvImpl (MvPolynomial.mem_support_iff.mp hm)
  · intro m hm' hNeInProof
    have htd := le_totalDegree hm'
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
    refine ⟨?_, ?_⟩
    · show m 1 < (Finsupp.single 1 Φ.totalDegree) 1
      rw [Finsupp.single_eq_same]
      by_contra hc
      apply hNeInProof
      ext i
      fin_cases i <;> simp <;> omega
    · rw [map_mul, map_pow]
      exact mul_le_one' (algebraMapLeOne_35 hvImpl _) (pow_le_one' hx _)

theorem finsuppMemSupport_8 {Φ : MvPolynomial (Fin 2) ℂ}
    (h : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree)
    (hde : 0 < Φ.totalDegree) : Finsupp.single 1 Φ.totalDegree ∈ Φ.support := by
  by_contra hn
  have hallImpl : ∀ m ∈ (homogeneousComponent Φ.totalDegree Φ).support, m 1 < Φ.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with hdegImpl
    · have hSupportEqMvPolynomial_3 : m ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hm
      have htd := le_totalDegree hSupportEqMvPolynomial_3
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
      by_contra hc
      apply hn
      convert hSupportEqMvPolynomial_3
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl hm
  have hle : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree ≤ Φ.totalDegree - 1 := by
    rw [aeval_def, eval₂_eq']
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    have := hallImpl m hm
    calc _ ≤ (algebraMap ℂ (Polynomial ℂ)
            ((homogeneousComponent Φ.totalDegree Φ).coeff m)).natDegree
          + (Polynomial.X ^ m 1 : Polynomial ℂ).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + m 1 := add_le_add (by simp) (Polynomial.natDegree_X_pow_le _)
      _ ≤ Φ.totalDegree - 1 := by omega
  omega

theorem degreeOfBound_3 (Φ Q : MvPolynomial (Fin 2) ℂ) (hΦ : Φ ≠ 0) (hQ : Q ≠ 0) :
    degreeOf 1 Φ ≤ degreeOf 1 (Φ * Q) := by
  have key : ∀ P : MvPolynomial (Fin 2) ℂ,
      degreeOf 1 P = (finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P)).natDegree := by
    intro P
    rw [natDegree_finSuccEquiv]
    have h := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    exact h.symm
  have hNeInProof : ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 →
      finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P) ≠ 0 := by
    intro P hP
    rw [map_ne_zero_iff _ (finSuccEquiv ℂ 1).injective]
    exact (map_ne_zero_iff _ (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective)).mpr hP
  rw [key Φ, key (Φ * Q), map_mul, map_mul, Polynomial.natDegree_mul (hNeInProof Φ hΦ) (hNeInProof Q hQ)]
  omega

theorem gEqZero_21 {L : Type} [Field L] [Algebra ℂ L] {Φ : MvPolynomial (Fin 2) ℂ} {x y : L}
    (hZImpl : MvPolynomialAevalCondition_44 Φ x y) {de : ℕ} (hde : 0 < de) (hdegImpl : Finsupp.single 1 de ∈ Φ.support)
    (I : Finset (ℕ × ℕ)) (hI : ∀ p ∈ I, p.2 < de) (g : I → ℂ)
    (hg : ∑ p, g p • (x ^ p.1.1 * y ^ p.1.2) = 0) : g = 0 := by
  set P : MvPolynomial (Fin 2) ℂ :=
    ∑ p : I, monomial (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) (g p) with hPdef
  have hcoefImpl : ∀ p : I, P.coeff (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2) = g p := by
    intro p
    rw [hPdef, coeff_sum, Finset.sum_eq_single p]
    · rw [coeff_monomial, if_pos rfl]
    · intro b _ hb
      rw [coeff_monomial, if_neg]
      intro h
      apply hb
      have h0 := congrArg (fun m => m 0) h
      have h1 := congrArg (fun m => m 1) h
      simp at h0 h1
      exact Subtype.ext (Prod.ext h0 h1)
    · intro h
      exact absurd (Finset.mem_univ p) h
  have heval : aeval ![x, y] P = 0 := by
    rw [← hg, hPdef, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [aeval_monomial, Algebra.smul_def,
      Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    simp
  by_contra hNeInProof
  have hP : P ≠ 0 := by
    intro h
    apply hNeInProof
    funext p
    rw [← hcoefImpl p, h]
    simp
  obtain ⟨Q, hQ⟩ := hZImpl P heval
  have hAevalGtElim : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hP hQ
  have mvPowerSeriesConstantCoeff_4 : Φ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hQ
    exact hP hQ
  have h1 := degreeOfBound_3 _ _ mvPowerSeriesConstantCoeff_4 hAevalGtElim
  rw [← hQ] at h1
  have h2 : de ≤ degreeOf 1 Φ := by simpa using le_degreeOf_of_mem_support 1 hdegImpl
  have h3 : degreeOf 1 P < de := by
    rw [degreeOf_lt_iff hde]
    intro m hm
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (support_sum hm)
    have hm' := support_monomial_subset hp
    rw [Finset.mem_singleton] at hm'
    subst hm'
    simpa using hI p.1 p.2
  omega

theorem totalDegreeHarith {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7}
    (hP : CardSubmoduleCondition_3 n c f Φ L x y) (hT : subgroupInProof_10 f x T) (hm : InjOnRangeBoundCondition c x y T cl)
    (hs : ∑ v ∈ T, 84 / finInf (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree) :
    IdealCardCondition n f x y T cl := by
  obtain ⟨R, hR⟩ : ∃ R, R = n ^ 2 + n + 1 := ⟨_, rfl⟩
  have hMulNonneg_5 : 0 < Φ.totalDegree := by
    by_contra h
    have h0 : Φ.totalDegree = 0 := by omega
    rw [h0] at hs
    simp at hs
  have hden : Φ.totalDegree ≤ n := hP.vanishingIdealEqIdeal.2
  have hN : boundRangeBound_2 n = 84 * R := by rw [hR]; rfl
  obtain ⟨harith, hHarithHmapSpan, hmapSpan⟩ := mulLtAdd_7 hR hden hMulNonneg_5 hs
  have hsupp := finsuppMemSupport_8 (hP.inf _ rfl).1 hMulNonneg_5
  have hZImpl := (monicConditionGt hP).1
  have h0 : aeval ![x, y] Φ = 0 := hP.field.2.2.2.1
  set de := Φ.totalDegree with totalDegreeInProof_7
  set M := 84 * R * f.natDegree - 2 * (84 * R) - 1 with hMdefImpl
  let I : Finset (ℕ × ℕ) := Finset.range (M + 2 - de) ×ˢ Finset.range de
  let e : (I → ℂ) →ₗ[ℂ] L := Fintype.linearCombination ℂ (fun p : I => x ^ p.1.1 * y ^ p.1.2)
  have hinj : ∀ g, e g = 0 → g = 0 := fun g hg =>
    gEqZero_21 hZImpl hMulNonneg_5 hsupp I
      (fun p hp => Finset.mem_range.mp (Finset.mem_product.mp hp).2) g hg
  have hplImpl : ∀ v ∈ T, PlaceImpl ℂ v ∧ (∃ t, primrecSucc (v t) = 1) ∧ v (Polynomial.aeval x f) < 1 :=
    fun v hvImpl => (hT v).mp hvImpl
  let tt : Valuation L Γ → L := fun v => if h : ∃ t, primrecSucc (v t) = 1 then h.choose else 0
  have httImpl : ∀ v ∈ T, primrecSucc (v (tt v)) = 1 := fun v hvImpl => by
    simp only [tt, dif_pos (hplImpl v hvImpl).2.1]
    exact (hplImpl v hvImpl).2.1.choose_spec
  have hint : ∀ v ∈ T, ∀ g, v (e g) ≤ 1 := by
    intro v hvImpl g
    have hvx := oneBound_463 (hplImpl v hvImpl).1 (by omega : 0 < f.natDegree) (hplImpl v hvImpl).2.2
    have hvy := oneBound_391 (hplImpl v hvImpl).1 hvx h0 hsupp
    rw [Fintype.linearCombination_apply]
    apply v.map_sum_le
    intro p _
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (algebraMapLeOne_35 (hplImpl v hvImpl).1 _)
      (mul_le_one' (pow_le_one' hvx _) (pow_le_one' hvy _))
  let K : Valuation L Γ → ℕ := fun v => boundRangeBound_2 n / finInf (cl v).2
  let P : T → Submodule ℂ (I → ℂ) := fun v =>
    (submoduleInProof_617 v.1 (hplImpl v.1 v.2).1 (tt v.1) (K v.1)).comap e
  have hcod := finrankBound_123 T.attach P (fun v => K v.1) (fun v _ =>
    finrankBound_115 (hplImpl v.1 v.2).1 (httImpl v.1 v.2) (hm v.1 v.2).2 e (hint v.1 v.2) (K v.1))
  have hFieldEqPow : ∑ v ∈ T.attach, K v.1 = R * ∑ v ∈ T, 84 / finInf (cl v).2 := by
    rw [Finset.sum_attach T (fun v => K v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [K, finInfIdentity_4, ← hR]
    ring
  have hfr : finrank ℂ (I → ℂ) = (M + 2 - de) * de := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_product,
      Finset.card_range, Finset.card_range]
  have hNeInProof : T.attach.inf P ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hcod
    omega
  obtain ⟨g, hgmem, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
  set A : MvPolynomial (Fin 2) ℂ := ∑ p : I, C (g p) * X 0 ^ p.1.1 * X 1 ^ p.1.2 with hAEqAdd
  have logHeightLeFinrank : aeval ![x, y] A = e g := by
    simp [hAEqAdd, e, Fintype.linearCombination_apply, Algebra.smul_def, map_sum, mul_assoc]
  refine ⟨A, ?_, ?_, ?_⟩
  · have hA : A.totalDegree ≤ M := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_)
      have hp := Finset.mem_product.mp p.2
      rw [Finset.mem_range, Finset.mem_range] at hp
      calc _ ≤ (C (g p) * X 0 ^ p.1.1 : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1 ^ p.1.2 : MvPolynomial (Fin 2) ℂ).totalDegree := totalDegree_mul _ _
        _ ≤ (C (g p) : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 0 ^ p.1.1 : MvPolynomial (Fin 2) ℂ).totalDegree
            + (X 1 ^ p.1.2 : MvPolynomial (Fin 2) ℂ).totalDegree := by
          gcongr
          exact totalDegree_mul _ _
        _ = p.1.1 + p.1.2 := by simp [totalDegree_C, totalDegree_X_pow]
        _ ≤ M := by omega
    rw [hN]
    omega
  · rw [logHeightLeFinrank]
    exact fun h => hg0 (hinj g h)
  · intro v hvImpl
    have hmem : g ∈ P ⟨v, hvImpl⟩ := SetLike.le_def.mp
      (Finset.inf_le (f := P) (Finset.mem_attach T ⟨v, hvImpl⟩)) hgmem
    have hle : v (e g) ≤ v (tt v) ^ K v := hmem
    rw [logHeightLeFinrank]
    exact primrecSuccBound_11 (hplImpl v hvImpl).1 (httImpl v hvImpl) (fun h => hg0 (hinj g h)) hle

theorem polynomialLeNatDegree_7 (f : Polynomial ℤ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f).totalDegree ≤ f.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

theorem natDegreeWMembership {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y u w b e : L} {m IntermediateFieldUnfoldInlCondition wMembership_2 BbImpl : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (hN : PolynomialMvPolynomialCondition_38 n f x y) (he : IsIntegralPolynomialCondition x e)
    (hu : MvPolynomialTotalDegreeCondition_54 n f x y IntermediateFieldUnfoldInlCondition u) (hw : MvPolynomialTotalDegreeCondition_54 n f x y wMembership_2 w) (hb : MvPolynomialTotalDegreeCondition_54 n f x y BbImpl b)
    (heq : u = w * b + Polynomial.aeval x f ^ m * e) :
    MvPolynomialTotalDegreeCondition_54 n f x y (2 * n ^ 2 * f.natDegree + IntermediateFieldUnfoldInlCondition + wMembership_2 + BbImpl) e := by
  obtain ⟨ComapIdentityIsGaloisCondition, hAsIdealIff, hu⟩ := hu
  obtain ⟨submoduleInProof_12, hMvPolynomialEqZero_2, hw⟩ := hw
  obtain ⟨PbImpl, hPb, hb⟩ := hb
  have hupImpl : aeval ![x, y] (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) =
      Polynomial.aeval x f := by
    have h := Polynomial.aeval_algHom_apply ((aeval ![x, y]).restrictScalars ℤ)
      (X 0 : MvPolynomial (Fin 2) ℂ) f
    simpa using h.symm
  refine hN e he ((f.map (Int.castRingHom ℂ)) ^ (m + 2 * n ^ 2))
    ((Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f) ^ (2 * n ^ 2) * ComapIdentityIsGaloisCondition - submoduleInProof_12 * PbImpl) _
    (pow_ne_zero _ hf) ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h1 := (totalDegree_pow (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) f)
        (2 * n ^ 2)).trans (Nat.mul_le_mul_left (2 * n ^ 2) (polynomialLeNatDegree_7 f))
      linarith
    · refine (totalDegree_mul _ _).trans ((Nat.add_le_add hMvPolynomialEqZero_2 hPb).trans ?_)
      generalize 2 * n ^ 2 * f.natDegree = K
      omega
  · rw [map_sub, map_mul, map_mul, map_pow, hupImpl, hu, hw, hb, map_pow, ← algebraMap_int_eq,
      Polynomial.aeval_map_algebraMap, heq]
    ring

theorem wMembershipHw {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    {T : Finset (Valuation L Γ)} (hf : f.map (Int.castRingHom ℂ) ≠ 0)
    (hdegImpl : f.natDegree ≤ 6 * n ^ 2) (hM : PrimrecSuccPolynomialCondition_2 f x T) (hR : NumberFieldFinrankCondition_12 n f x y)
    (hN : PolynomialMvPolynomialCondition_38 n f x y) (hW : MatrixConditionQuantitativeCondition n f x y) : WMembershipPrimrecSuccCondition n f x y T := by
  intro u w hu hw m IntermediateFieldUnfoldInlCondition wMembership_2 hNu complexInProof_7 hm hB hloc
  obtain ⟨b₀, c₀, hb₀, hc₀, huw⟩ := hM u w hu hw m hloc
  obtain ⟨b, w', hb, hw', hbw, hMulIdentityEqSqrt⟩ := hR b₀ hb₀ m
  have hc : IsIntegralPolynomialCondition x (c₀ + w * w') := by
    let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
    exact hc₀.add (hw.mul hw')
  have heq : u = w * b + Polynomial.aeval x f ^ m * (c₀ + w * w') := by
    rw [huw, hbw]; ring
  have hNBound_5 := natDegreeWMembership hf hN hc hNu complexInProof_7 hMulIdentityEqSqrt heq
  have hc' := wMembershipLeBoundRange hdegImpl hm hB
  refine ⟨b, c₀ + w * w', hW _ _ hb hMulIdentityEqSqrt ?_, hW _ _ hc hNBound_5 hc', heq⟩
  refine le_trans (Nat.mul_le_mul_left n ?_) hc'
  omega

theorem multiplicativeInProof_3 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y e : L}
    {B B' : ℕ} (h : MvPolynomialTotalDegreeCondition_54 n f x y B e) (hB : B ≤ B') : MvPolynomialTotalDegreeCondition_54 n f x y B' e := by
  obtain ⟨P, hP, hE⟩ := h
  exact ⟨P, hP.trans hB, hE⟩


theorem coverNatDegreeMap {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} (hP : CardSubmoduleCondition_3 n c f Φ L x y) (hT : subgroupInProof_10 f x T) (hM : PrimrecSuccPolynomialCondition_2 f x T)
    (hI : PrimrecSuccPolynomialCondition Φ f x T) (hR : NumberFieldFinrankCondition_12 n f x y) (hN : PolynomialMvPolynomialCondition_38 n f x y) (hW : MatrixConditionQuantitativeCondition n f x y)
    (cl : Valuation L Γ → Fin 4 × Fin 7) :
    WMembershipPrimrecSuccCondition n f x y T ∧ ∃ (ϖ : L) (ε : Fin 4 → Fin 7 → L), PrimrecSuccCondition_5 n f x y T cl ϖ ε := by
  have hsep := hP.cover.1.1
  have hdegImpl : f.natDegree ≤ 6 * n ^ 2 := hP.cover.1.2.1
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    have hq : f.map (Int.castRingHom ℚ) ≠ 0 := hsep.ne_zero
    have rEqZero : f ≠ 0 := fun h => hq (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).2 rEqZero
  refine ⟨wMembershipHw hf hdegImpl hM hR hN hW, ?_⟩
  have hplImpl : ∀ v ∈ T, (∀ g, logLeNatAbs (v g) = 0) ∧ primrecSucc (v 1) = 0 := fun v hvImpl => by
    obtain ⟨hp, -, -⟩ := (hT v).1 hvImpl
    exact ⟨hp.1, by simpa using hp.2 1⟩
  have hfv : ∀ v ∈ T, v (Polynomial.aeval x f) < 1 := fun v hvImpl => ((hT v).1 hvImpl).2.2
  let τ : Valuation L Γ → L := fun v => if h : ∃ t, primrecSucc (v t) = 1 then h.choose else 0
  have hτ : ∀ v ∈ T, primrecSucc (v (τ v)) = 1 := fun v hvImpl => by
    have h := ((hT v).1 hvImpl).2.1
    simp only [τ]
    split_ifs with h'
    · exact h'.choose_spec
    · exact absurd h h'
  have inlInProof_57 : ∀ v ∈ T, τ v ≠ 0 := fun v hvImpl h => by
    have := hτ v hvImpl
    rw [h, map_zero] at this
    simp [primrecSucc] at this
  have hτ1 : ∀ v ∈ T, v (τ v) ≤ 1 := fun v hvImpl =>
    ((primrecSuccIff_50 (hplImpl v hvImpl).1 (inlInProof_57 v hvImpl) one_ne_zero).2
      (by rw [(hplImpl v hvImpl).2, hτ v hvImpl]; norm_num)).trans_eq (map_one v)
  obtain ⟨e, he, hSingleIdentityDivisibility⟩ := hI.2.2 τ 2 hτ1
  obtain ⟨ϖ, w, hϖ, hw, hee, hnum⟩ := hR e he 2
  have hValuationEqWithZero_2 : ∀ v ∈ T, primrecSucc (v ϖ) = 1 := by
    intro v hvImpl
    rcases primrecSuccIdentity_110 (hplImpl v hvImpl).1 (hplImpl v hvImpl).2 (hfv v hvImpl) (hI.1 v hvImpl w hw) hee (hSingleIdentityDivisibility v hvImpl)
      with h | h
    · rw [h]
      exact hτ v hvImpl
    · have hNeInProof : ϖ - τ v ≠ 0 := by
        intro h0
        rw [h0, map_zero] at h
        simp [primrecSucc] at h
      have hlt : v (ϖ - τ v) < v (τ v) := by
        rw [← not_le, primrecSuccIff_50 (hplImpl v hvImpl).1 (inlInProof_57 v hvImpl) hNeInProof, hτ v hvImpl]
        push_cast at h
        omega
      have := Valuation.map_add_eq_of_lt_right v hlt
      rw [sub_add_cancel] at this
      rw [this]
      exact hτ v hvImpl
  let σ : Fin 4 → Fin 7 → Valuation L Γ → L := fun i a v => if cl v = (i, a) then 1 else 0
  have hσ1 : ∀ i a, ∀ v ∈ T, v (σ i a v) ≤ 1 := by
    intro i a v _
    simp only [σ]
    split_ifs <;> simp
  have hE : ∀ i a, ∃ e', IsIntegralPolynomialCondition x e' ∧ MvPolynomialTotalDegreeCondition_54 n f x y ((boundRangeBound_2 n + 2 * n ^ 2) * f.natDegree + n) e' ∧
      ∀ v ∈ T, e' = σ i a v ∨ (boundRangeBound_2 n : ℤ) ≤ primrecSucc (v (e' - σ i a v)) := by
    intro i a
    obtain ⟨e, he, hSingleIdentityDivisibility⟩ := hI.2.2 (σ i a) (boundRangeBound_2 n) (hσ1 i a)
    obtain ⟨e', w, heImpl, hw, hee, hnum⟩ := hR e he (boundRangeBound_2 n)
    exact ⟨e', heImpl, hnum, fun v hvImpl =>
      primrecSuccIdentity_110 (hplImpl v hvImpl).1 (hplImpl v hvImpl).2 (hfv v hvImpl) (hI.1 v hvImpl w hw) hee (hSingleIdentityDivisibility v hvImpl)⟩
  choose ε hSubMemPow hε2 hPowEqMinLeRight using hE
  have hNormEqNormPow : MvPolynomialTotalDegreeCondition_54 n f x y (30 * n ^ 4) ϖ := multiplicativeInProof_3 hnum (powBoundInProof_1061 hdegImpl)
  have hMulEqMulLeMulOfNonnegRight_3 : ∀ i a, MvPolynomialTotalDegreeCondition_54 n f x y (1600 * n ^ 4) (ε i a) :=
    fun i a => multiplicativeInProof_3 (hε2 i a) (powBoundInProof_1260 hdegImpl)
  refine ⟨ϖ, ε, hϖ, hNormEqNormPow, hW ϖ _ hϖ hNormEqNormPow (powLeBoundRange (by norm_num)),
    fun i a => ⟨hSubMemPow i a, hMulEqMulLeMulOfNonnegRight_3 i a, hW _ _ (hSubMemPow i a) (hMulEqMulLeMulOfNonnegRight_3 i a) (powLeBoundRange (by norm_num))⟩,
    fun v hvImpl => ⟨hValuationEqWithZero_2 v hvImpl, fun i a => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · have := hPowEqMinLeRight i a v hvImpl
    simpa only [σ, h, ↓reduceIte] using this
  · have := hPowEqMinLeRight i a v hvImpl
    simpa only [σ, h, ↓reduceIte, sub_zero] using this

theorem polynomialAeval_24 {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : IsIntegralPolynomialCondition x g)
    (hh : IsIntegralPolynomialCondition x h) : IsIntegralPolynomialCondition x (g + h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.add hg hh

theorem polynomialAeval_22 {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : IsIntegralPolynomialCondition x g)
    (hh : IsIntegralPolynomialCondition x h) : IsIntegralPolynomialCondition x (g * h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.mul hg hh

theorem polynomialAeval_23 {L : Type} [Field L] [Algebra ℂ L] {x g h : L} (hg : IsIntegralPolynomialCondition x g)
    (hh : IsIntegralPolynomialCondition x h) : IsIntegralPolynomialCondition x (g - h) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sub hg hh

theorem polynomialAeval_14 {L : Type} [Field L] [Algebra ℂ L] {x g : L} (hg : IsIntegralPolynomialCondition x g) (k : ℕ) :
    IsIntegralPolynomialCondition x (g ^ k) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.pow hg k

theorem polynomialAeval_21 {L : Type} [Field L] [Algebra ℂ L] (x : L) (p : Polynomial ℂ) :
    IsIntegralPolynomialCondition x (Polynomial.aeval x p) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact isIntegral_algebraMap (x := p)

theorem polynomialAevalPolynomial {L : Type} [Field L] [Algebra ℂ L] (x : L) (k : ℤ) : IsIntegralPolynomialCondition x (k : L) := by
  have := polynomialAeval_21 x (k : Polynomial ℂ)
  rwa [map_intCast] at this

theorem sumMembership_96 {L : Type} [Field L] [Algebra ℂ L] {x : L} {ι : Type} (s : Finset ι)
    (g : ι → L) (hg : ∀ i ∈ s, IsIntegralPolynomialCondition x (g i)) : IsIntegralPolynomialCondition x (∑ i ∈ s, g i) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  exact IsIntegral.sum _ hg

theorem polynomialAevalMapZero {L : Type} [Field L] [Algebra ℂ L] (x : L) : IsIntegralPolynomialCondition x 0 := by
  have := polynomialAeval_21 x 0
  rwa [map_zero] at this

theorem oneLeTotalDegree {Φ : MvPolynomial (Fin 2) ℂ} (hi : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  have h0 : Φ.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.1 h0] at hi
  by_cases hq : Φ.coeff 0 = 0
  · rw [hq, C_0] at hi; exact not_irreducible_zero hi
  · exact hi.not_isUnit ((Ne.isUnit hq).map C)

theorem polynomialLeNatDegree_5 (p : Polynomial ℂ) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (totalDegree_smul_le _ _).trans ?_
  rw [totalDegree_X_pow]
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)

theorem aevalEqPolynomial_11 {L : Type} [Field L] [Algebra ℂ L] (x y : L) (f : Polynomial ℤ) (k : ℕ) :
    aeval ![x, y]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^ k) =
      Polynomial.aeval x f ^ k := by
  rw [map_pow, ← Polynomial.aeval_algHom_apply, aeval_X, ← algebraMap_int_eq,
    Polynomial.aeval_map_algebraMap]
  simp

theorem polynomialIdentity_143 {L : Type} [Field L] [Algebra ℂ L] (x : L) (f : Polynomial ℤ) (k : ℕ) :
    Polynomial.aeval x (f.map (Int.castRingHom ℂ) ^ k) = Polynomial.aeval x f ^ k := by
  rw [map_pow, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem multiplicativeInProof_6 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y e : L} {B B' : ℕ} (hB : B ≤ B') (h : MvPolynomialTotalDegreeCondition_54 n f x y B e) : MvPolynomialTotalDegreeCondition_54 n f x y B' e := by
  obtain ⟨P, hP, hPe⟩ := h
  exact ⟨P, hP.trans hB, hPe⟩

theorem totalDegreeAddMaxLe {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B : ℕ} (hg : MvPolynomialTotalDegreeCondition_54 n f x y B g) (hh : MvPolynomialTotalDegreeCondition_54 n f x y B h) :
    MvPolynomialTotalDegreeCondition_54 n f x y B (g + h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P + Q, (totalDegree_add _ _).trans (max_le hP hQ), by rw [map_add, hPe, hQe]; ring⟩

theorem totalDegreeSubMaxLe_3 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B : ℕ} (hg : MvPolynomialTotalDegreeCondition_54 n f x y B g) (hh : MvPolynomialTotalDegreeCondition_54 n f x y B h) :
    MvPolynomialTotalDegreeCondition_54 n f x y B (g - h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le hP hQ), by rw [map_sub, hPe, hQe]; ring⟩

theorem totalDegreeZeroZeroLe {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (B : ℕ) : MvPolynomialTotalDegreeCondition_54 n f x y B 0 :=
  ⟨0, by rw [totalDegree_zero]; exact Nat.zero_le _, by rw [map_zero, mul_zero]⟩

theorem sumMembership_63 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    {B : ℕ} {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, MvPolynomialTotalDegreeCondition_54 n f x y B (g i)) :
    MvPolynomialTotalDegreeCondition_54 n f x y B (∑ i ∈ s, g i) :=
  Finset.sum_induction g (MvPolynomialTotalDegreeCondition_54 n f x y B) (fun _ _ => totalDegreeAddMaxLe)
    (totalDegreeZeroZeroLe x y B) hg

theorem totalDegreeNatDegree_2 {n : ℕ} (f : Polynomial ℤ) {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (Q : MvPolynomial (Fin 2) ℂ) :
    MvPolynomialTotalDegreeCondition_54 n f x y (Q.totalDegree + 2 * n ^ 2 * f.natDegree) (aeval ![x, y] Q) := by
  refine ⟨Q * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) (f.map (Int.castRingHom ℂ)) ^
      (2 * n ^ 2),
    (totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _), ?_⟩
  · refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact (polynomialLeNatDegree_5 _).trans (Polynomial.natDegree_map_le)
  · rw [map_mul, aevalEqPolynomial_11, mul_comm]

theorem castRingHomPowNeZero {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g h : L} {B B' : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hN : PolynomialMvPolynomialCondition_38 n f x y)
    (hgh : IsIntegralPolynomialCondition x (g * h)) (hg : MvPolynomialTotalDegreeCondition_54 n f x y B g) (hh : MvPolynomialTotalDegreeCondition_54 n f x y B' h) :
    MvPolynomialTotalDegreeCondition_54 n f x y (B + B') (g * h) := by
  obtain ⟨P, hP, hPe⟩ := hg
  obtain ⟨Q, hQ, hQe⟩ := hh
  refine hN _ hgh (f.map (Int.castRingHom ℂ) ^ (2 * n ^ 2)) (P * Q) _
    (pow_ne_zero _ hf) ((totalDegree_mul _ _).trans (Nat.add_le_add hP hQ)) ?_
  rw [map_mul, hPe, hQe, polynomialIdentity_143]
  ring

theorem succPowSucc_34 {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L]
    {x y g : L} {B : ℕ} (hf : f.map (Int.castRingHom ℂ) ≠ 0) (hN : PolynomialMvPolynomialCondition_38 n f x y) (hgIImpl : IsIntegralPolynomialCondition x g)
    (hg : MvPolynomialTotalDegreeCondition_54 n f x y B g) (k : ℕ) : MvPolynomialTotalDegreeCondition_54 n f x y ((k + 1) * B) (g ^ (k + 1)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have := castRingHomPowNeZero hf hN
      (by rw [← pow_succ]; exact polynomialAeval_14 hgIImpl _) ih hg
    rw [← pow_succ] at this
    convert this using 2
    ring

theorem zeroPow {n : ℕ} {f : Polynomial ℤ} {L : Type} [Field L] [Algebra ℂ L] (x y : L)
    (hn : 1 ≤ n) : BoundRangePolynomialCondition n f x y 0 := by
  refine ⟨totalDegreeZeroZeroLe x y _, fun _ => 0, fun _ => by simp, ?_⟩
  simp [zero_pow (by omega : n ≠ 0)]

theorem addLeTotalDegree_8 {Φ : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ} (hm : m ∈ Φ.support) :
    m 0 + m 1 ≤ Φ.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this

theorem coeffNeZero_30 {Φ : MvPolynomial (Fin 2) ℂ} (hi : Irreducible Φ)
    (ht : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).natDegree = Φ.totalDegree) :
    Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0 := by
  intro h0
  have hde := oneLeTotalDegree hi
  have hcoefImpl : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) :
      Polynomial ℂ).coeff Φ.totalDegree = 0 := by
    simp only [homogeneousComponent_apply, map_sum, aeval_monomial, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' := addLeTotalDegree_8 (Finset.mem_filter.1 hm).1
    by_cases h1 : m 1 = Φ.totalDegree
    · have : m = Finsupp.single 1 Φ.totalDegree := by
        ext i; fin_cases i <;> simp <;> omega
      rw [this, h0]
      simp
    · simp [Polynomial.coeff_X_pow, Ne.symm h1]
  have : (aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) : Polynomial ℂ) = 0 := by
    rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, ht, hcoefImpl]
  rw [this, Polynomial.natDegree_zero] at ht
  omega

theorem polynomialAeval_25 {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hc : Φ.coeff (Finsupp.single 1 Φ.totalDegree) ≠ 0) (h0 : aeval ![x, y] Φ = 0) : IsIntegralPolynomialCondition x y := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  refine ⟨∑ m ∈ Φ.support, Polynomial.C (Polynomial.C
    ((Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ * Φ.coeff m) * Polynomial.X ^ (m 0)) *
    Polynomial.X ^ (m 1), ?_, ?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one Φ.totalDegree
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := addLeTotalDegree_8 hm; omega)
    · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (Finsupp.single 1 Φ.totalDegree)]
      · have e1 : (Finsupp.single 1 Φ.totalDegree : Fin 2 →₀ ℕ) 1 = Φ.totalDegree := by simp
        have e0 : (Finsupp.single 1 Φ.totalDegree : Fin 2 →₀ ℕ) 0 = 0 := by simp
        rw [e1, e0, Polynomial.coeff_C_mul_X_pow]
        simp only [↓reduceIte, pow_zero, mul_one]
        rw [inv_mul_cancel₀ hc, map_one]
      · intro m hm hNeInProof
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.2 (fun h => ?_)]
        exfalso
        have := addLeTotalDegree_8 hm
        exact hNeInProof (by ext i; fin_cases i <;> simp <;> omega)
      · intro hn
        exact absurd (MvPolynomial.mem_support_iff.2 hc) hn
  · have hs : aeval ![x, y] Φ =
        ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (x ^ (m 0) * y ^ (m 1)) := by
      rw [aeval_def, eval₂_eq']
      simp [Fin.prod_univ_two]
    rw [hs] at h0
    rw [Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      RingHom.algebraMap_toAlgebra]
    calc _ = algebraMap ℂ L (Φ.coeff (Finsupp.single 1 Φ.totalDegree))⁻¹ *
          ∑ m ∈ Φ.support, algebraMap ℂ L (Φ.coeff m) * (x ^ (m 0) * y ^ (m 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, Polynomial.aeval_C,
            map_pow, Polynomial.aeval_X]
          ring
      _ = 0 := by rw [h0, mul_zero]

theorem aevalIdentity_636 {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) (x y : L)
    (i : Fin 4) :
    natDegreeNeEval c 1 x y i = aeval ![x, y] (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1 :
      MvPolynomial (Fin 2) ℂ) := by
  simp [natDegreeNeEval]

theorem mvPolynomialLeOne_22 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (C (c i 0 : ℂ) + C (c i 1 : ℂ) * X 0 + C (c i 2 : ℂ) * X 1 :
      MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 := by
  have h1 : ∀ (q : ℂ) (j : Fin 2), (C q * X j : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1 :=
    fun q j =>
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  refine (totalDegree_add _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le ?_ (h1 _ _))) (h1 _ _))
  rw [totalDegree_C]; exact Nat.zero_le _

theorem polynomialAevalPolynomial_2 {L : Type} [Field L] [Algebra ℂ L] (c : Fin 4 → Fin 3 → ℤ) {x y : L}
    (hy : IsIntegralPolynomialCondition x y) (i : Fin 4) : IsIntegralPolynomialCondition x (natDegreeNeEval c 1 x y i) := by
  have hx : IsIntegralPolynomialCondition x x := by
    have := polynomialAeval_21 x Polynomial.X
    rwa [Polynomial.aeval_X] at this
  have h1 : IsIntegralPolynomialCondition x 1 := by
    have := polynomialAeval_21 x 1
    rwa [map_one] at this
  unfold natDegreeNeEval
  exact polynomialAeval_24 (polynomialAeval_24 (polynomialAeval_22 (polynomialAevalPolynomial x _) h1)
    (polynomialAeval_22 (polynomialAevalPolynomial x _) hx))
    (polynomialAeval_22 (polynomialAevalPolynomial x _) hy)

theorem natDegreeMulLeMulLeft {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7} {ϖ : L}
    {ε : Fin 4 → Fin 7 → L} (hP : CardSubmoduleCondition_3 n c f Φ L x y) (hT : subgroupInProof_10 f x T) (hm : InjOnRangeBoundCondition c x y T cl)
    (hI : PrimrecSuccPolynomialCondition Φ f x T) (evenIffTwoDvd : WMembershipPrimrecSuccCondition n f x y T) (hN : PolynomialMvPolynomialCondition_38 n f x y) (hp : PrimrecSuccCondition_5 n f x y T cl ϖ ε) :
    PolynomialAevalCondition_4 n c f x y ϖ ε := by
  have hn : 1 ≤ n := (oneLeTotalDegree hP.vanishingIdealEqIdeal.1).trans hP.vanishingIdealEqIdeal.2
  have hφ : 2 * n ^ 2 * f.natDegree ≤ 12 * n ^ 4 := by
    have := Nat.mul_le_mul_left (2 * n ^ 2) hP.cover.1.2.1
    nlinarith
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    have rEqZero : f ≠ 0 := fun h => hP.cover.1.1.ne_zero (by rw [h, Polynomial.map_zero])
    exact (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 rEqZero
  have hLeTransIdentity : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ hn
  have hPowEqPowLePowRight_223 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hPowEqPowLePowRight_203 : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
  have hnN : 7 * n ≤ boundRangeBound_2 n := by unfold boundRangeBound_2; nlinarith
  obtain ⟨hByIdentity_150, hNormEqNormPow, -, hSubMemIdentity, hTvImpl⟩ := hp
  have hy : IsIntegralPolynomialCondition x y := polynomialAeval_25 (coeffNeZero_30 hP.vanishingIdealEqIdeal.1 (hP.inf _ rfl).1) hP.field.2.2.2.1
  have hMultiplicative : ∀ i, IsIntegralPolynomialCondition x (natDegreeNeEval c 1 x y i) := polynomialAevalPolynomial_2 c hy
  have hPowIdentity_683 : ∀ i, MvPolynomialTotalDegreeCondition_54 n f x y (1 + 12 * n ^ 4) (natDegreeNeEval c 1 x y i) := fun i => by
    rw [aevalIdentity_636]
    exact multiplicativeInProof_6 (Nat.add_le_add (mvPolynomialLeOne_22 c i) hφ)
      (totalDegreeNatDegree_2 f x y _)
  have hByIdentity_621 : IsIntegralPolynomialCondition x 1 := by
    have := polynomialAeval_21 x 1
    rwa [map_one] at this
  have hLogEqBy_13 : MvPolynomialTotalDegreeCondition_54 n f x y (1600 * n ^ 4) 1 := by
    have := totalDegreeNatDegree_2 (n := n) f x y 1
    rw [map_one, totalDegree_one, zero_add] at this
    exact multiplicativeInProof_6 (by omega) this
  have hplImpl : ∀ v ∈ T, ∀ g, logLeNatAbs (v g) = 0 := fun v hvImpl => ((hT v).1 hvImpl).1.1
  have hfo : ∀ v ∈ T, primrecSucc (v (Polynomial.aeval x f)) ≤ n := fun v hvImpl =>
    (hI.2.1 v hvImpl).trans (by exact_mod_cast hP.vanishingIdealEqIdeal.2)
  have hOneStrictBound_5 : ∀ v ∈ T, PrimrecSuccCondition_3 v 1 ϖ := fun v hvImpl => Or.inr (hTvImpl v hvImpl).1.ge
  have hz : ∀ v ∈ T, ∀ e, IsIntegralPolynomialCondition x e → PrimrecSuccCondition_3 v 0 e := fun v hvImpl e he =>
    inlInr_126 (hplImpl v hvImpl) (hI.1 v hvImpl e he)
  obtain ⟨_b, γ, _hb, hγ, hNumberFieldEqBy⟩ := evenIffTwoDvd (ϖ ^ n) 0 (polynomialAeval_14 hByIdentity_150 n)
    (polynomialAevalMapZero x) 1 (n * (30 * n ^ 4)) 0
    (by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact succPowSucc_34 hf hN hByIdentity_150 hNormEqNormPow k)
    (totalDegreeZeroZeroLe x y 0) (by unfold boundRangeBound_2; nlinarith) (by nlinarith)
    (fun v hvImpl => uEqPrimrecSucc (inrPowZero_2 (hOneStrictBound_5 v hvImpl) n)
      (by have := hfo v hvImpl; push_cast; linarith))
  have hsum : ∀ v ∈ T, PrimrecSuccCondition_3 v (boundRangeBound_2 n) ((∑ i, ∑ a, ε i a) - 1) := by
    intro v hvImpl
    have h1 : ∑ i : Fin 4, ∑ a : Fin 7, (if (i, a) = cl v then (1 : L) else 0) = 1 := by
      rw [← Fintype.sum_prod_type' (fun i a => if (i, a) = cl v then (1 : L) else 0)]
      simp
    have h2 : (∑ i, ∑ a, ε i a) - 1 =
        ∑ i, ∑ a, (ε i a - if (i, a) = cl v then (1 : L) else 0) := by
      simp only [Finset.sum_sub_distrib, h1]
    rw [h2]
    refine sumMembership_72 (hplImpl v hvImpl) _ _ fun i _ => sumMembership_72 (hplImpl v hvImpl) _ _ fun a _ => ?_
    by_cases h : (i, a) = cl v
    · simp only [h, ↓reduceIte]
      rcases ((hTvImpl v hvImpl).2 i a).1 h.symm with h1 | h1
      · exact Or.inl (by rw [h1, sub_self])
      · exact Or.inr h1
    · simp only [h, ↓reduceIte, sub_zero]
      exact ((hTvImpl v hvImpl).2 i a).2 (Ne.symm h)
  obtain ⟨_b', η, hHsTHZ, hη, lamInProof_91⟩ := evenIffTwoDvd ((∑ i, ∑ a, ε i a) - 1) 0
    (polynomialAeval_23
      (sumMembership_96 _ _ fun i _ => sumMembership_96 _ _ fun a _ => (hSubMemIdentity i a).1) hByIdentity_621)
    (polynomialAevalMapZero x) 1 (1600 * n ^ 4) 0
    (totalDegreeSubMaxLe_3 (sumMembership_63 _ _ fun i _ => sumMembership_63 _ _ fun a _ =>
      (hSubMemIdentity i a).2.1) hLogEqBy_13)
    (totalDegreeZeroZeroLe x y 0) (by unfold boundRangeBound_2; nlinarith) (by nlinarith)
    (fun v hvImpl => uEqPrimrecSucc (hsum v hvImpl) (by have := hfo v hvImpl; push_cast; linarith))
  have hE : ∀ i a, ∃ e : Fin 4 → L, (∀ j, BoundRangePolynomialCondition n f x y (e j)) ∧ (a ≠ 0 →
      ε i a * natDegreeNeEval c 1 x y i = ϖ * e 0 + Polynomial.aeval x f * e 1 ∧
      ε i a * ϖ ^ (a : ℕ) = natDegreeNeEval c 1 x y i * e 2 + Polynomial.aeval x f ^ 7 * e 3) := by
    intro i a
    by_cases ha : a = 0
    · exact ⟨0, fun _ => zeroPow x y hn, fun h => absurd ha h⟩
    have ha1Impl : (1 : ℤ) ≤ ((a : ℕ) : ℤ) := by
      have : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
      omega
    have hLtSuccIffIdentity : (a : ℕ) ≤ 6 := Nat.lt_succ_iff.1 a.isLt
    obtain ⟨k, hk⟩ : ∃ k, (a : ℕ) = k + 1 := ⟨(a : ℕ) - 1, by omega⟩
    have hpowN : MvPolynomialTotalDegreeCondition_54 n f x y (180 * n ^ 4) (ϖ ^ (a : ℕ)) := by
      rw [hk]
      exact multiplicativeInProof_6 (by nlinarith) (succPowSucc_34 hf hN hByIdentity_150 hNormEqNormPow k)
    have hclImpl : ∀ v ∈ T, cl v = (i, a) → primrecSucc (v (natDegreeNeEval c 1 x y i)) = ((a : ℕ) : ℤ) := by
      intro v hvImpl h
      have hl := (hm v hvImpl).1
      rw [h] at hl
      exact hl.resolve_left ha
    obtain ⟨b1Impl, c1, hb1, hc1, h1⟩ := evenIffTwoDvd (ε i a * natDegreeNeEval c 1 x y i) ϖ
      (polynomialAeval_22 (hSubMemIdentity i a).1 (hMultiplicative i)) hByIdentity_150 1 (1600 * n ^ 4 + (1 + 12 * n ^ 4)) (30 * n ^ 4)
      (castRingHomPowNeZero hf hN (polynomialAeval_22 (hSubMemIdentity i a).1 (hMultiplicative i)) (hSubMemIdentity i a).2.1 (hPowIdentity_683 i))
      hNormEqNormPow (by unfold boundRangeBound_2; nlinarith) (by nlinarith) (fun v hvImpl => by
        refine uEqPrimrecSucc_2 ?_ (gNeZero_3 (v := v) (by rw [(hTvImpl v hvImpl).1]; norm_num))
        rw [(hTvImpl v hvImpl).1]
        by_cases h : cl v = (i, a)
        · refine impLeTrans (by linarith) (inlZeroMul_2 (hz v hvImpl _ (hSubMemIdentity i a).1)
            (Or.inr (hclImpl v hvImpl h).ge : PrimrecSuccCondition_3 v ((a : ℕ) : ℤ) (natDegreeNeEval c 1 x y i)))
        · refine impLeTrans ?_
            (inlZeroMul_2 (((hTvImpl v hvImpl).2 i a).2 h) (hz v hvImpl _ (hMultiplicative i)))
          have : 7 * (n : ℤ) ≤ boundRangeBound_2 n := by exact_mod_cast hnN
          linarith)
    obtain ⟨b2Impl, c2, hb2, hc2Impl, h2⟩ := evenIffTwoDvd (ε i a * ϖ ^ (a : ℕ)) (natDegreeNeEval c 1 x y i)
      (polynomialAeval_22 (hSubMemIdentity i a).1 (polynomialAeval_14 hByIdentity_150 _)) (hMultiplicative i) 7
      (1600 * n ^ 4 + 180 * n ^ 4) (1 + 12 * n ^ 4)
      (castRingHomPowNeZero hf hN (polynomialAeval_22 (hSubMemIdentity i a).1 (polynomialAeval_14 hByIdentity_150 _))
        (hSubMemIdentity i a).2.1 hpowN) (hPowIdentity_683 i)
      (by unfold boundRangeBound_2; nlinarith) (by nlinarith) (fun v hvImpl => by
        by_cases h : cl v = (i, a)
        · refine uEqPrimrecSucc_2 ?_ (gNeZero_3 (v := v) (by rw [hclImpl v hvImpl h]; omega))
          rw [hclImpl v hvImpl h]
          refine impLeTrans (by linarith) (inlZeroMul_2 (hz v hvImpl _ (hSubMemIdentity i a).1)
            (inrPowZero_2 (hOneStrictBound_5 v hvImpl) (a : ℕ)))
        · refine uEqPrimrecSucc (impLeTrans ?_ (inlZeroMul_2 (((hTvImpl v hvImpl).2 i a).2 h)
            (inrPowZero_2 (hOneStrictBound_5 v hvImpl) (a : ℕ)))) (le_refl _)
          have := hfo v hvImpl
          have : 7 * (n : ℤ) ≤ boundRangeBound_2 n := by exact_mod_cast hnN
          push_cast
          linarith)
    refine ⟨![b1Impl, c1, b2Impl, c2], fun j => ?_, fun _ => ⟨?_, ?_⟩⟩
    · fin_cases j
      · exact hb1
      · exact hc1
      · exact hb2
      · exact hc2Impl
    · rw [h1, pow_one]; rfl
    · rw [h2]; rfl
  choose E hE using hE
  refine ⟨γ, η, E, hγ, hη, fun i a j => (hE i a).1 j, ?_, ?_, fun i a ha => (hE i a).2 ha⟩
  · linear_combination hNumberFieldEqBy
  · linear_combination lamInProof_91

theorem primrecSuccNonneg_51 {L : Type} [Field L] [Algebra ℂ L] {v : Valuation L Γ}
    (hvImpl : PlaceImpl ℂ v) {g : L} (hg : v g ≤ 1) : 0 ≤ primrecSucc (v g) := by
  by_cases h0 : v g = 0
  · simp [primrecSucc, h0]
  obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.1 h0
  have hl := hvImpl.1 g
  rw [← ht] at hg hl ⊢
  have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h1, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one, Prod.Lex.le_iff,
    ofLex_zero] at hg
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases hg with hg | ⟨-, hg⟩
  · rw [hl] at hg
    exact absurd hg (lt_irrefl _)
  · simp only [Prod.snd_zero] at hg
    omega

theorem aevalEqAlgebraMap_53 {R : Type} [CommRing R] [Algebra ℂ R] (P : MvPolynomial (Fin 2) ℂ)
    (u : R) (D : ℕ) (hP : ∀ m ∈ P.support, m 0 + m 1 ≤ D) :
    (aeval ![Polynomial.C u, Polynomial.X] P).natDegree ≤ D ∧
    (aeval ![Polynomial.C u, Polynomial.X] P).coeff D =
      algebraMap ℂ R (P.coeff (Finsupp.single 1 D)) := by
  have hsum : aeval ![Polynomial.C u, Polynomial.X] P =
      ∑ m ∈ P.support,
        Polynomial.C (algebraMap ℂ R (P.coeff m) * u ^ m 0) * Polynomial.X ^ m 1 := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.algebraMap_apply, Polynomial.C_mul, Polynomial.C_pow]
    simp
    ring
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := hP m hm; omega), ?_⟩
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : Finsupp.single 1 D ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 D)]
    · simp
    · intro m hm' hNeInProof
      split_ifs with hD
      · exfalso
        apply hNeInProof
        have h0 : m 0 = 0 := by have := hP m hm'; omega
        ext i
        fin_cases i <;> simp [h0, hD]
      · rfl
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
    apply Finset.sum_eq_zero
    intro m hm'
    split_ifs with hD
    · exfalso
      apply hm
      have h0 : m 0 = 0 := by have := hP m hm'; omega
      have : m = Finsupp.single 1 D := by
        ext i
        fin_cases i <;> simp [h0, hD]
      rwa [← this]
    · rfl

theorem polynomialAeval_16 {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ}
    {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hP : CardSubmoduleCondition_3 n c f Φ L x y) : IsIntegralPolynomialCondition x y := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold IsIntegralPolynomialCondition
  set D := Φ.totalDegree with hD
  have hc0 : Φ.coeff (Finsupp.single 1 D) ≠ 0 := by
    intro h0
    have hdegImpl : Finsupp.degree (Finsupp.single (1 : Fin 2) D) = D := by simp
    have htop := aevalEqAlgebraMap_53 (R := ℂ) (homogeneousComponent D Φ) 1 D (fun m hm => by
      rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
      split_ifs at hm with h
      · rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
        omega
      · exact absurd rfl hm)
    rw [Polynomial.C_1] at htop
    obtain ⟨hnd, hsep, -⟩ := hP.inf _ rfl
    rw [coeff_homogeneousComponent, ite_eq_left_iff.2 (fun h => absurd hdegImpl h),
      Algebra.algebraMap_self_apply, h0] at htop
    rw [← hD] at hnd hsep
    have h2 : (aeval ![1, Polynomial.X] (homogeneousComponent D Φ) :
        Polynomial ℂ).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, hnd]
      exact htop.2
    rw [Polynomial.leadingCoeff_eq_zero] at h2
    exact Polynomial.not_separable_zero (h2 ▸ hsep)
  let ι : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
    aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  have hι : Polynomial.aeval y (ι Φ) = aeval ![x, y] Φ := by
    have hh : (Polynomial.aeval y : Polynomial (Polynomial ℂ) →ₐ[Polynomial ℂ] L).toRingHom.comp
        ι.toRingHom = (aeval ![x, y] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] L).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [ι, RingHom.algebraMap_toAlgebra]
      · intro i
        fin_cases i <;> simp [ι, RingHom.algebraMap_toAlgebra]
    exact congrArg (fun φ => φ Φ) hh
  obtain ⟨hle, hcoImpl⟩ := aevalEqAlgebraMap_53 (R := Polynomial ℂ) Φ Polynomial.X D
    (fun m hm => addLeTotalDegree_12 hm)
  have hNeInProof : (ι Φ).coeff D ≠ 0 := by
    simp only [ι]
    rw [hcoImpl, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
    simpa using hc0
  have hnatImpl : (ι Φ).natDegree = D := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hNeInProof
  have hlc : (ι Φ).leadingCoeff = Polynomial.C (Φ.coeff (Finsupp.single 1 D)) := by
    rw [Polynomial.leadingCoeff, hnatImpl]
    simp only [ι]
    rw [hcoImpl, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hint := isIntegral_leadingCoeff_smul (ι Φ) y (by rw [hι]; exact hP.field.2.2.2.1)
  rw [hlc] at hint
  have := hint.smul (Polynomial.C (Φ.coeff (Finsupp.single 1 D))⁻¹)
  rwa [smul_smul, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, one_smul] at this

theorem aevalInProof_39 {L : Type} [Field L] [Algebra ℂ L] {x y : L} (hy : IsIntegralPolynomialCondition x y)
    (A : MvPolynomial (Fin 2) ℂ) : IsIntegralPolynomialCondition x (aeval ![x, y] A) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold IsIntegralPolynomialCondition at hy ⊢
  have hx : IsIntegral (Polynomial ℂ) x := by
    have : algebraMap (Polynomial ℂ) L Polynomial.X = x := by simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  induction A using MvPolynomial.induction_on with
  | C q =>
    have : algebraMap (Polynomial ℂ) L (Polynomial.C q) =
        aeval ![x, y] (C q : MvPolynomial (Fin 2) ℂ) := by
      simp [RingHom.algebraMap_toAlgebra]
    rw [← this]
    exact isIntegral_algebraMap
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    refine hp.mul ?_
    fin_cases i <;> simpa

theorem polynomialAeval_19 {L : Type} [Field L] [Algebra ℂ L] {x e e' : L} (h : IsIntegralPolynomialCondition x e)
    (h' : IsIntegralPolynomialCondition x e') : IsIntegralPolynomialCondition x (e * e') := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold IsIntegralPolynomialCondition at h h' ⊢
  exact h.mul h'

theorem polynomialAeval_15 {L : Type} [Field L] [Algebra ℂ L] {x e : L} (h : IsIntegralPolynomialCondition x e) (k : ℕ) :
    IsIntegralPolynomialCondition x (e ^ k) := by
  let _ : Algebra (Polynomial ℂ) L := (Polynomial.aeval x).toRingHom.toAlgebra
  unfold IsIntegralPolynomialCondition at h ⊢
  exact h.pow k

theorem coverAeval {n : ℕ} {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ : MvPolynomial (Fin 2) ℂ} {L : Type} [Field L]
    [Algebra ℂ L] {x y : L} {T : Finset (Valuation L Γ)} {cl : Valuation L Γ → Fin 4 × Fin 7} {ϖ : L}
    {ε : Fin 4 → Fin 7 → L} (hP : CardSubmoduleCondition_3 n c f Φ L x y) (hT : subgroupInProof_10 f x T) (hI : PrimrecSuccPolynomialCondition Φ f x T)
    (evenIffTwoDvd : WMembershipPrimrecSuccCondition n f x y T) (hN : PolynomialMvPolynomialCondition_38 n f x y) (hA : IdealCardCondition n f x y T cl) (hNo : MvPolynomialAevalCondition_39 n x y)
    (hp : PrimrecSuccCondition_5 n f x y T cl ϖ ε) : MvPolynomialPolynomialCondition_12 n f x y ϖ ε := by
  obtain ⟨A, hAevalEqMulLeMulRight, hA0Impl, hAv⟩ := hA
  obtain ⟨U, r, hr, hSuppLogBound, hSubmoduleDepEqHQ, hReflectEqNatDegreeReflectLe⟩ := hNo A hA0Impl
  obtain ⟨hByIdentity_150, ⟨hMultiplicative_23, hMultiplicative_16, hMultiplicative_12⟩, -, hε, hvImpl⟩ := hp
  obtain ⟨hn, hDA, hCover_15, hCover_24, hCover_16, hNBound_4⟩ := oneLeBoundRange hAevalEqMulLeMulRight hP.cover.1.2.1
  have hAI : IsIntegralPolynomialCondition x (aeval ![x, y] A) := aevalInProof_39 (polynomialAeval_16 hP) A
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hAevalEqMulLeMulRight
  have hfm : f.map (Int.castRingHom ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).2 rEqZero
  have hPolynomialIdentity_26 : Polynomial.aeval x (f.map (Int.castRingHom ℂ)) = Polynomial.aeval x f := by
    rw [← algebraMap_int_eq]
    exact Polynomial.aeval_map_algebraMap ℂ x f
  have key : ∀ i a, ∃ e0 e1 : L, BoundRangePolynomialCondition n f x y e0 ∧ BoundRangePolynomialCondition n f x y e1 ∧
      ε i a * aeval ![x, y] A = ϖ ^ (boundRangeBound_2 n / finInf a) * e0 + Polynomial.aeval x f ^ boundRangeBound_2 n * e1 := by
    intro i a
    obtain ⟨hIccEqNNReal, ⟨hEmptyCarrierSubring, hPε, hMultiplicative_13⟩, -⟩ := hε i a
    have hm1 : 1 ≤ finInf a := by fin_cases a <;> simp [finInf]
    have hPowEqPowLtPowLeft : finInf a ≤ 7 := by fin_cases a <;> simp [finInf]
    have hUnfoldIdentity_31 : 84 ≤ boundRangeBound_2 n := by unfold boundRangeBound_2; omega
    generalize hk : boundRangeBound_2 n / finInf a = k
    have hk1Impl : 1 ≤ k := by
      rw [← hk]
      exact (Nat.le_div_iff_mul_le hm1).2 (by omega)
    have hkN : k ≤ boundRangeBound_2 n := hk ▸ Nat.div_le_self _ _
    have hNBound_6 : MvPolynomialTotalDegreeCondition_54 n f x y (k * (30 * n ^ 4)) (ϖ ^ k) := by
      refine hN (ϖ ^ k) (polynomialAeval_15 hByIdentity_150 k)
        ((f.map (Int.castRingHom ℂ)) ^ (2 * n ^ 2 * (k - 1))) (hMultiplicative_23 ^ k) _
        (pow_ne_zero _ hfm) ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hMultiplicative_16)) ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [map_pow, hMultiplicative_12, map_pow, hPolynomialIdentity_26, Nat.add_sub_cancel]
      ring
    have isUnitSubmoduleSubfield : MvPolynomialTotalDegreeCondition_54 n f x y (1600 * n ^ 4 + A.totalDegree) (ε i a * aeval ![x, y] A) :=
      ⟨hEmptyCarrierSubring * A, (totalDegree_mul _ _).trans (Nat.add_le_add_right hPε _),
        by rw [map_mul, hMultiplicative_13]; ring⟩
    have hsum : 1600 * n ^ 4 + A.totalDegree + k * (30 * n ^ 4) ≤ 10 ^ 5 * n ^ 6 := by
      have hLe_16 : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by norm_num)
      have hPowEqBy_13 : k * (30 * n ^ 4) ≤ 7560 * n ^ 6 := by
        calc k * (30 * n ^ 4) ≤ (252 * n ^ 2) * (30 * n ^ 4) :=
              Nat.mul_le_mul_right _ (hkN.trans hNBound_4)
          _ = 7560 * n ^ 6 := by ring
      omega
    have hvalImpl : ∀ v ∈ T, ε i a * aeval ![x, y] A = 0 ∨
        (ϖ ^ k ≠ 0 ∧ primrecSucc (v (ϖ ^ k)) ≤ primrecSucc (v (ε i a * aeval ![x, y] A))) ∨
        ((boundRangeBound_2 n : ℕ) : ℤ) * primrecSucc (v (Polynomial.aeval x f)) ≤ primrecSucc (v (ε i a * aeval ![x, y] A)) := by
      intro v hvT
      by_cases hu : ε i a * aeval ![x, y] A = 0
      · exact Or.inl hu
      right; left
      have hLeftNeZeroOfMulDistinct : ε i a ≠ 0 := left_ne_zero_of_mul hu
      obtain ⟨hOneStrictBound_5, hclImpl⟩ := hvImpl v hvT
      have hElimEqWithZero_2 : v ϖ ≠ 0 := by
        intro h
        rw [h] at hOneStrictBound_5
        simp [primrecSucc] at hOneStrictBound_5
      have hValuationDistinct_25 : ϖ ≠ 0 := (Valuation.ne_zero_iff v).1 hElimEqWithZero_2
      refine ⟨pow_ne_zero _ hValuationDistinct_25, ?_⟩
      have hOverBound : PlaceImpl ℂ v := ((hT v).1 hvT).1
      rw [map_pow, primrecSuccIdentity_89 hElimEqWithZero_2, hOneStrictBound_5, map_mul,
        primrecSuccIdentity_111 ((Valuation.ne_zero_iff v).2 hLeftNeZeroOfMulDistinct) ((Valuation.ne_zero_iff v).2 hA0Impl)]
      have hε0 : 0 ≤ primrecSucc (v (ε i a)) := primrecSuccNonneg_51 hOverBound (hI.1 v hvT _ hIccEqNNReal)
      have hCoefEqSumNonneg := hAv v hvT
      by_cases hc : cl v = (i, a)
      · rw [hc] at hCoefEqSumNonneg
        simp only at hCoefEqSumNonneg
        rw [hk] at hCoefEqSumNonneg
        push_cast
        linarith
      · rcases (hclImpl i a).2 hc with h | h
        · exact absurd h hLeftNeZeroOfMulDistinct
        · have hk' : (k : ℤ) ≤ boundRangeBound_2 n := by exact_mod_cast hkN
          have : (0 : ℤ) ≤ ((boundRangeBound_2 n / finInf (cl v).2 : ℕ) : ℤ) := by positivity
          push_cast
          linarith
    obtain ⟨e0, e1, he0, he1, he⟩ := evenIffTwoDvd _ _ (polynomialAeval_19 hIccEqNNReal hAI)
      (polynomialAeval_15 hByIdentity_150 k) (boundRangeBound_2 n) _ _ isUnitSubmoduleSubfield hNBound_6 le_rfl hsum hvalImpl
    exact ⟨e0, e1, he0, he1, he⟩
  choose subalgebraInProof_4 E1Impl hE0 hE1 hE using key
  refine ⟨A, U, r, fun i a j => ![subalgebraInProof_4 i a, E1Impl i a] j, ?_, hCover_15, hSubmoduleDepEqHQ.trans hCover_24, hAevalEqMulLeMulRight, hr,
    hReflectEqNatDegreeReflectLe.trans hCover_16, hSuppLogBound, ?_⟩
  · intro i a j
    fin_cases j
    · exact hE0 i a
    · exact hE1 i a
  · intro i a
    simpa using hE i a

end PolynomialCertificates

theorem fieldInfCoeffFinsupp : CharZeroIsAlgClosedCondition_9 := by
  intro n c f Φ L _ _ x y hP naturalInProof_44
  obtain ⟨T, cl, hT, hclImpl, hs⟩ := naturalInProof_44
  have hA := PolynomialCertificates.monicConditionGt hP
  have hD := PolynomialCertificates.fieldInf hP
  obtain ⟨hR, hN⟩ := PolynomialCertificates.coeffFinsupp_3 hP hA.1 hD
  obtain ⟨hW, hNo⟩ := PolynomialCertificates.coverNeZero hP
  have hM := PolynomialCertificates.hcondAlg hP hT
  obtain ⟨hfx, hI0, hR0Impl, hValuationIdentity⟩ := PolynomialCertificates.primrecSuccDistinct_6 hP hT
  have hI : PolynomialCertificates.PrimrecSuccPolynomialCondition Φ f x T := ⟨hI0, hR0Impl, PolynomialCertificates.primrecSuccIdentity_121 hT hfx hM hI0 hR0Impl hValuationIdentity⟩
  have hres := PolynomialCertificates.sumDistinct_14 hP hT hI
  have hm : PolynomialCertificates.InjOnRangeBoundCondition c x y T cl := fun v hvImpl => ⟨hclImpl v hvImpl, hres v hvImpl⟩
  have hC := PolynomialCertificates.totalDegreeHarith hP hT hm hs
  obtain ⟨evenIffTwoDvd, ϖ, ε, hp⟩ := PolynomialCertificates.coverNatDegreeMap hP hT hM hI hR hN hW cl
  exact hA.2 ⟨ϖ, ε, hp.2.2.1, fun i a => (hp.2.2.2.1 i a).2.2,
    PolynomialCertificates.natDegreeMulLeMulLeft hP hT hm hI evenIffTwoDvd hN hp, PolynomialCertificates.coverAeval hP hT hI evenIffTwoDvd hN hC hNo hp⟩

end Arithmetic.LevelSeven.Field
