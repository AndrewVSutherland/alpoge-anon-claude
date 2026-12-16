import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def LowStepFtopData (S : Set R) (y : R⸨X⸩) : Prop := ∀ n, y.coeff n ∈ S

def CoeffCondition_10 (S : Set R) (k M : ℕ) (y : R⸨X⸩) : Prop := ∀ w : ℕ, w ≤ M → y.coeff ((w : ℤ) - k) ∈ S

def small (g : ℕ) : ℕ := ((4 * g + 2) ^ 4).factorial

def CardCondition_8 (g : ℕ) (S : Finset ℕ) : Prop := S.card = g ∧ ∀ i ∈ S, 1 ≤ i ∧ i < 2 * g

def MvPolynomialPolynomialConstBallData.matrixNth (C : MvPolynomialPolynomialConstBallData R g) (Φ : R⸨X⸩ → R⸨X⸩) (S : Finset ℕ) : R :=
  (Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.cardLeDistBound) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))).det

def MvPolynomialAevalCondition_4 (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) : Prop := MvPolynomial.aeval ![y, z] F = 0 ∧
  ∀ m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support, m 0 * a + m 1 * b < a * b

def SubmoduleLenCondition (g : ℕ) (A : Subalgebra R R⸨X⸩) (y : ℕ → R⸨X⸩) : Prop := y (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 ∧
  ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), y j ∈ A ∧ CoeffCondition_2 j (y j)

def CoeffCoeffConditionCondition : Prop := ∀ (R : Type) [CommRing R] (μ : Rˣ) (u : R⸨X⸩), u.coeff 1 = μ → (∀ n < 1, u.coeff n = 0) →
  ∃! Φ, CoeffCondition_4 μ Φ ∧ Φ (single 1 1) = u

def CoeffConditionAlgEquivCondition : Prop := ∀ (R : Type) [CommRing R], CoeffCondition_4 (1 : Rˣ) AlgEquiv.refl ∧ ∀ μ : Rˣ,
  (∃ Φ, CoeffCondition_4 μ Φ ∧ ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) ∧ ∀ Φ, CoeffCondition_4 μ Φ → CoeffCondition_4 μ⁻¹ Φ.symm ∧
    (∀ ν Ψ, CoeffCondition_4 ν Ψ → CoeffCondition_4 (μ * ν) (Φ.trans Ψ)) ∧
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), ∃ Φ', CoeffCondition_4 (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) ∧
    ∀ I : Ideal R, LowStepFtopData I (Φ (single 1 1) - single 1 1) → ∀ y, LowStepFtopData I (Φ y - y) ∧
      LowStepFtopData (I ^ 2 : Ideal R) (Φ y - y - (Φ (single 1 1) - single 1 1) * LaurentSeries.derivative R y)

def SubmonoidMatrixSubmoduleIdealData : Prop := ∀ (R : Type) [CommRing R] (a : ℕ) (y : R⸨X⸩), 0 < a → IsUnit (a : R) → CoeffCondition_2 a y →
  ∃! Φ, CoeffCondition_4 1 Φ ∧ Φ y = single (-(a : ℤ)) 1

def IsAdmissibleCoeffCondition : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : MvPolynomialPolynomialConstBallData R g), C.IsAdmissibleImpl →
  (∀ y : R⸨X⸩, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l) ∧ (∀ j ≥ 2 * g, CoeffCondition_2 j (C.f j)) ∧
  (∀ C' : MvPolynomialPolynomialConstBallData R g, C'.IsAdmissibleImpl → C'.cardLeDistBound = C.cardLeDistBound → C'.ring = C.ring → C' = C) ∧
  C.ring = Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) ∧
  (∀ μ : Rˣ, ∃ C' Φ, C'.IsAdmissibleImpl ∧ C.OrderTacticData μ C' ∧ C.subsemiringDep C' μ Φ ∧ (∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) ∧
    C'.arithmeticEqMvPolynomial = C.arithmeticEqMvPolynomial ∧ (C.SubMatrixLowRelEqCases → C'.SubMatrixLowRelEqCases) ∧ (C.ValuationSubringMvPolynomial → C'.ValuationSubringMvPolynomial)) ∧
  (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).IsAdmissibleImpl ∧ (C.map ρ).arithmeticEqMvPolynomial = ρ C.arithmeticEqMvPolynomial ∧
    (C.SubMatrixLowRelEqCases → (C.map ρ).SubMatrixLowRelEqCases) ∧ (∀ y ∈ C.ring, y.map ρ ∈ (C.map ρ).ring) ∧
    ∀ C' μ Φ Φ', C'.IsAdmissibleImpl → C.subsemiringDep C' μ Φ → CoeffCondition_4 (Units.map (ρ : R →* R') μ) Φ' →
      (∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) → (C.map ρ).subsemiringDep (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ') ∧
  ∀ (R₀ : Type) [CommRing R₀] (ρ : R₀ →+* R), Function.Injective ρ → (∀ j w, C.c j w ∈ ρ.range) →
    ∃ C₀ : MvPolynomialPolynomialConstBallData R₀ g, C₀.IsAdmissibleImpl ∧ C₀.map ρ = C ∧ (C.SubMatrixLowRelEqCases → C₀.SubMatrixLowRelEqCases) ∧ (C.ValuationSubringMvPolynomial → C₀.ValuationSubringMvPolynomial)

def PhaseMapZeroEvenPhaseData : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : MvPolynomialPolynomialConstBallData R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ),
  C.IsAdmissibleImpl → CoeffCondition_4 μ Φ → CardCondition_8 g S → (IsUnit (C.matrixNth Φ S) ↔ ∃ C' : MvPolynomialPolynomialConstBallData R g, C'.IsAdmissibleImpl ∧ C'.cardLeDistBound = S ∧ C.subsemiringDep C' μ Φ)

def SubalgebraOrderCondition : Prop := ∀ (K : Type) [Field K] (g : ℕ) (A : Subalgebra K K⸨X⸩),
  ((∀ f ∈ A, f.order ≤ 0) → {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g →
    ∃ C : MvPolynomialPolynomialConstBallData K g, C.IsAdmissibleImpl ∧ C.ValuationSubringMvPolynomial ∧ C.ring = A) ∧
  ∀ C : MvPolynomialPolynomialConstBallData K g, C.IsAdmissibleImpl → C.ring = A → (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g ∧
    ∀ (a : ℕ) (y : A), CoeffCondition_2 a y.1 → 0 < a → Module.Finite (Algebra.adjoin K {y}) A ∧
      Module.finrank (Algebra.adjoin K {y}) A = a

def CoprimeCoeffConditionCondition : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (y z : R⸨X⸩), 0 < a → 0 < b → a.Coprime b → CoeffCondition_2 a y →
  CoeffCondition_2 b z → (∀ F F', MvPolynomialAevalCondition_4 a b y z F → MvPolynomialAevalCondition_4 a b y z F' → F = F') ∧
  (∀ F (S : Subring R), MvPolynomialAevalCondition_4 a b y z F → CoeffCondition_10 S a (a * b) y → CoeffCondition_10 S b (a * b) z → ∀ m, F.coeff m ∈ S) ∧
  (∀ F G, MvPolynomialAevalCondition_4 a b y z F → MvPolynomial.aeval ![y, z] G = 0 → F ∣ G) ∧
  ∀ (g : ℕ) (C : MvPolynomialPolynomialConstBallData R g), IsDomain R → C.IsAdmissibleImpl → y ∈ C.ring → z ∈ C.ring → ∃ F, MvPolynomialAevalCondition_4 a b y z F

def Pair : Prop := ∀ (R : Type) [CommRing R] (S : Subring R) (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R),
  0 < a → IsUnit (a : S) → CoeffCondition_2 a y → CoeffCondition_2 b z → MvPolynomialAevalCondition_4 a b y z F → (∀ m, F.coeff m ∈ S) → LowStepFtopData S y →
    LowStepFtopData S z

def CharZeroAbsoluteValueCondition_8 : Prop := ∀ (E : Type) [Field E] [CharZero E] (v : AbsoluteValue E ℝ) (a b : ℕ) (y z : E⸨X⸩)
  (F : MvPolynomial (Fin 2) E) (B : ℝ), 0 < a → 0 < b → a.Coprime b → CoeffCondition_2 a y → CoeffCondition_2 b z →
  MvPolynomialAevalCondition_4 a b y z F → 0 < B → (∀ w : ℕ, v (y.coeff ((w : ℤ) - a)) ≤ B ^ w) →
  (∀ w ≤ a * b, v (z.coeff ((w : ℤ) - b)) ≤ B ^ w) → ∀ w : ℕ,
    (1 ≤ v a → v (z.coeff ((w : ℤ) - b)) ≤ (B * 2 ^ 2 ^ (a * b + 5)) ^ w) ∧
    (IsNonarchimedean v → v (z.coeff ((w : ℤ) - b)) * v a ^ (2 * w) ≤ B ^ w)

def GenerateImpl : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (S : Subring R) (g : ℕ) (C : MvPolynomialPolynomialConstBallData R g), 0 < g →
  IsUnit (small g : S) → C.IsAdmissibleImpl →
  (∀ y, SubmoduleLenCondition g C.ring y → (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), CoeffCondition_10 S j ((4 * g + 2) ^ 2) (y j)) →
    (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), LowStepFtopData S (y j)) ∧ ∀ h ∈ C.ring, (∀ n < -(2 * g : ℤ), h.coeff n = 0) →
      CoeffCondition_10 S (2 * g) (2 * g * (2 * g + 1)) h → LowStepFtopData S h) ∧
  (C.SubMatrixLowRelEqCases → (∀ p ∈ rangeIccInProof g, C.c p.1 p.2 ∈ S) → ∀ j w, C.c j w ∈ S)

def CharZeroAbsoluteValueCondition_12 : Prop := ∀ (E : Type) [Field E] [CharZero E] (v : AbsoluteValue E ℝ) (g : ℕ) (C : MvPolynomialPolynomialConstBallData E g), 0 < g →
  C.IsAdmissibleImpl → C.SubMatrixLowRelEqCases → (∀ p ∈ icc_3 g, v (C.c p.1 p.2) ≤ 1) → ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ w : ℕ,
    ((∀ a : ℕ, 0 < a → 1 ≤ v a) → v (C.c j w) ≤ (2 ^ 2 ^ (4 * g + 4) ^ 2) ^ w) ∧
    (IsNonarchimedean v → v (C.c j w) * v (small g) ^ (2 * w) ≤ 1)

end Arithmetic.MilnorWood.GenusImpl
