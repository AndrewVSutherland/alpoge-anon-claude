import P.PointedCurveHeights.CurvesDiscsAndForms.IsForm

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def ex (s : ℕ) : ℕ := (s + 2) ^ (s + 2)

def Bd (ν : RingSeminorm R) (s : ℕ) (y : R⸨X⸩) : Prop :=
  (∀ n < -(s : ℤ), y.coeff n = 0) ∧ ∀ w : ℕ, ν (y.coeff ((w : ℤ) - s)) ≤ 2 ^ (s * (w + 1))

def SupportCondition (a b : ℕ) (F : MvPolynomial (Fin 2) R) : Prop := ∀ m ∈ (F - X 1 ^ a + X 0 ^ b).support, m 0 * a + m 1 * b < a * b

def SupportConditionAevalCondition (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) : Prop := SupportCondition a b F ∧
  ∀ i j : ℕ, (aeval ![y, z] F).coeff (-(i * a + j * b : ℕ) : ℤ) = 0

structure MvPolynomialPolynomialConstBallData.AnalyticAtSubringCondition (C : MvPolynomialPolynomialConstBallData R g) : Prop where
  base : C.f 0 = 1 ∧ (∀ j ∈ C.cardLeDistBound, C.f j = 0) ∧ C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1
  chain : ∀ j ∈ Set.Icc (2 * g) (4 * g), CoeffCondition_2 (j + 1) (C.f (j + 1)) ∧ ∃ F, MvPolynomialAevalCondition_4 j (j + 1) (C.f j) (C.f (j + 1)) F
  low : ∀ h < 2 * g, CoeffCondition_2 (2 * g + 1) (C.f (2 * g + 1) + C.f h) ∧
    ∃ F, MvPolynomialAevalCondition_4 (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1) + C.f h) F
  high : ∀ j > 4 * g + 1, C.f j = C.f (2 * g) * C.f (j - 2 * g) -
    ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) • C.f l

def MvPolynomialPolynomialConstBallData.sumMemSubmodule_2 (C : MvPolynomialPolynomialConstBallData R g) (i j : ℕ) : R⸨X⸩ :=
  C.f i * C.f j - ∑ l ∈ Finset.range (8 * g + 3), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l

def MvPolynomialPolynomialConstBallData.MvPolynomialAevalCondition_29 (C : MvPolynomialPolynomialConstBallData R g) (t : R) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) (d : R) : Prop :=
  ∃ (F₁ F₂ F₃ : MvPolynomial (Fin 2) R) (y : R⸨X⸩), SupportConditionAevalCondition (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁ ∧
    SupportConditionAevalCondition (4 * g + 2) (4 * g + 3) (C.instMulIdentityCard fun h => b h) (C.instMulIdentityCard fun h => b' h) F₂ ∧
    y = t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) ∧ SupportConditionAevalCondition (4 * g ^ 2 - 1) (13 * (4 * g ^ 2 - 1) + 1) y
      (aeval ![C.instMulIdentityCard fun h => b h, C.instMulIdentityCard fun h => b' h] (pderiv 1 F₂) + y * C.f (12 * (4 * g ^ 2 - 1) + 1)) F₃ ∧
    d = F₃.coeff 0

def SurjectiveAevalCondition : Prop := (∀ (R σ : Type) [CommRing R] (γ : σ → R), Function.Surjective (aeval γ : MvPolynomial σ ℤ → R) →
    ∃ ν : RingSeminorm R, ν 1 ≤ 1 ∧ (∀ i, ν (γ i) ≤ 2) ∧
      ∀ (a : R) (s : ℕ), ν a ≤ 2 ^ s → ∃ P, Bounded (s + 1) P ∧ aeval γ P = a) ∧
  ∀ (σ : Type) (N s : ℕ) (P : MvPolynomial (Option σ) ℤ), Bounded s P → ∃ P₀ : MvPolynomial σ ℤ, Bounded (s * (N + 1)) P₀ ∧
    ∀ (R : Type) [CommRing R] (x : σ → R) (t : R), N * t = 1 → aeval x P₀ = N ^ s * aeval (fun o => o.elim t x) P

def SmoothHypersurfacesEffectiveForm : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R), ν 1 ≤ 1 →
  (∀ (s : ℕ) (n : ℤ) (a : R), -(s : ℤ) ≤ n → ν a ≤ 2 ^ s → Bd ν s (single n a)) ∧
  (∀ s y, Bd ν s y → (∀ s' ≥ s, Bd ν s' y) ∧ Bd ν s (-y) ∧ Bd ν (2 * s + 1) (LaurentSeries.derivative R y) ∧
    (∀ a : R, ν a ≤ 2 ^ s → Bd ν (2 * s) (a • y)) ∧ (∀ z, Bd ν s z → Bd ν (2 * s + 1) (y * z)) ∧
    ∀ n ≤ (s : ℤ), ν (y.coeff n) ≤ 2 ^ ex s) ∧
  (∀ (ι : Type) (A : Finset ι) (y : ι → R⸨X⸩) (s : ℕ), A.card ≤ 2 ^ s → (∀ i ∈ A, Bd ν s (y i)) →
    Bd ν (2 * s) (∑ i ∈ A, y i)) ∧
  (∀ (s : ℕ) y z (F : MvPolynomial (Fin 2) R), Bd ν s y → Bd ν s z → F.totalDegree ≤ s → (∀ m, ν (F.coeff m) ≤ 2 ^ s) →
    Bd ν (ex (ex s)) (aeval ![y, z] F)) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (s : ℕ), Fintype.card ι ≤ s → (∀ i j, ν (M i j) ≤ 2 ^ s) →
    ν M.det ≤ 2 ^ ex s ∧ ∀ i j, ν (M.adjugate i j) ≤ 2 ^ ex s

def ArithmeticFixedDegreeCarrier_3 : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (y z : R⸨X⸩), 0 < a → 0 < b → a.Coprime b → CoeffCondition_2 a y →
  CoeffCondition_2 b z → (∃! F, SupportConditionAevalCondition a b y z F) ∧ ∀ F, SupportConditionAevalCondition a b y z F →
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R') (y' z' : R'⸨X⸩), CoeffCondition_2 a y' → CoeffCondition_2 b z' → (∀ w ≤ a * b,
      y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)) ∧ z'.coeff ((w : ℤ) - b) = ρ (z.coeff ((w : ℤ) - b))) →
        SupportConditionAevalCondition a b y' z' (map ρ F)) ∧
    (∀ t : R, a * t = 1 → CoeffCondition_2 ((a - 1) * b) (t • aeval ![y, z] (pderiv 1 F))) ∧
    ∀ (ν : RingSeminorm R) (s : ℕ), ν 1 ≤ 1 → Bd ν s y → Bd ν s z → a * b ≤ s → ∀ m, ν (F.coeff m) ≤ 2 ^ ex^[3] s

def MvPolynomialCoeffConditionCondition : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (t : R) (y : R⸨X⸩) (F : MvPolynomial (Fin 2) R), 0 < a →
  0 < b → a * t = 1 → CoeffCondition_2 a y → SupportCondition a b F → (∃! z, CoeffCondition_2 b z ∧ MvPolynomialAevalCondition_4 a b y z F) ∧
    ∀ z (ν : RingSeminorm R) (s : ℕ), CoeffCondition_2 b z → MvPolynomialAevalCondition_4 a b y z F → ν 1 ≤ 1 → ν t ≤ 2 ^ s → Bd ν s y → a * b ≤ s →
      (∀ m, ν (F.coeff m) ≤ 2 ^ s) → Bd ν (ex^[3] s) z

def SmallIsDomainCondition : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (S : Finset ℕ) (t : R) (x : ℕ × ℤ → R), 0 < g → CardCondition_8 g S →
  small g * t = 1 → ∃ C : MvPolynomialPolynomialConstBallData R g, C.cardLeDistBound = S ∧ (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).AnalyticAtSubringCondition ∧
      ∀ C' : MvPolynomialPolynomialConstBallData R' g, IsDomain R' → C'.IsAdmissibleImpl → C'.SubMatrixLowRelEqCases → C'.cardLeDistBound = S → (∀ p ∈ rangeIccInProof g, C'.c p.1 p.2 = ρ (x p)) →
        C.map ρ = C') ∧
    ∀ ν : RingSeminorm R, ν 1 ≤ 1 → ν t ≤ 2 → (∀ p, ν (x p) ≤ 2) → ∀ j, Bd ν (ex^[20 * (g + j + 1)] g) (C.f j)

def TendstoIioCondition : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] (m : ι → L⸨X⸩) (w : ι → ℕ) (h : L⸨X⸩) (e : ℕ)
  (A : Matrix ι ι L⸨X⸩), (∃ i, m i ≠ 0) → (∀ i, h * m i = ∑ j, A i j * m j) →
  (∀ i j n, (A i j).coeff n ≠ 0 → (w j : ℤ) - w i - e ≤ n ∧ n ≤ 0) → h.order ≤ Fintype.card ι * e

def LamIdentityAbcStatementCondition : Prop := ∀ (L : Type) [Field L] (g : ℕ) (C : MvPolynomialPolynomialConstBallData L g), 0 < g → C.AnalyticAtSubringCondition →
  ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, (C.sumMemSubmodule_2 i j).order ≤ ex (ex (4 * g))

def CoeffIsAdmissibleCondition : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : MvPolynomialPolynomialConstBallData R g), 0 < g → CardCondition_8 g C.cardLeDistBound → C.AnalyticAtSubringCondition →
  (∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ C.cardLeDistBound → i ∉ C.cardLeDistBound → (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0) →
  (∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, C.sumMemSubmodule_2 i j = 0) → C.IsAdmissibleImpl

def RangeRangeIccCondition : Prop := ∀ (g N : ℕ) (S : Finset ℕ) (co : Fin N → ℕ × ℤ), 0 < g → CardCondition_8 g S →
  Set.range co = rangeIccInProof g → ∃ (R : Type) (_ : CommRing R) (t : R) (C : MvPolynomialPolynomialConstBallData R g), small g * t = 1 ∧ C.IsAdmissibleImpl ∧ C.cardLeDistBound = S ∧
    Function.Surjective (aeval (fun o : Option (Fin N) => o.elim t (C.imLmEqReLm co)) : MvPolynomial _ ℤ → R) ∧
    (∀ (L : Type) [Field L] (D : MvPolynomialPolynomialConstBallData L g), (small g : L) ≠ 0 → D.IsAdmissibleImpl → D.SubMatrixLowRelEqCases → D.cardLeDistBound = S → ∃ ρ, C.map ρ = D) ∧
    ∀ (R' : Type) [CommRing R'] (ρ : R →+* R') (ν : RingSeminorm R'), ν 1 ≤ 1 → ν (ρ t) ≤ 2 →
      (∀ p, ν (ρ (C.imLmEqReLm co p)) ≤ 2) → ∀ j, Bd ν (ex^[20 * (g + j + 1)] g) ((C.map ρ).f j)

def RingSeminormCoeffConditionCondition : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R) (a s : ℕ) (t : R) (y z : R⸨X⸩)
  (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), 0 < a → a ≤ s → a * t = 1 → ν 1 ≤ 1 → ν t ≤ 2 ^ s → CoeffCondition_4 1 Φ → Φ y = single (-(a : ℤ)) 1 →
    Bd ν s y → Bd ν s z → Bd ν (ex^[6] s) (Φ z)

def RingSeminormIsAdmissibleCondition : Prop := ∀ (R : Type) [CommRing R] (ν : RingSeminorm R) (g s : ℕ) (t : R) (C C' : MvPolynomialPolynomialConstBallData R g)
  (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), ν 1 ≤ 1 → 4 * g + 2 ≤ s → C.IsAdmissibleImpl → C'.IsAdmissibleImpl → C.subsemiringDep C' 1 Φ → C.matrixNth Φ C'.cardLeDistBound * t = 1 →
  ν t ≤ 2 ^ s → (∀ j ≤ 4 * g + 1, Bd ν s (Φ (C.f j))) →
    (∀ j ≤ 4 * g + 1, Bd ν (ex^[9 * (g + 1)] s) (C'.f j)) ∧ ν C'.arithmeticEqMvPolynomial ≤ 2 ^ ex^[9 * (g + 2)] s

def IsAlgClosedSmallCondition : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (g : ℕ) (C : MvPolynomialPolynomialConstBallData L g) (t : L), 0 < g →
  (small g : L) ≠ 0 → (2 * g : ℕ) * t = 1 → C.IsAdmissibleImpl → (IsIntegrallyClosed C.ring ↔ ∃ b b' d,
    (∀ h, b h ≤ (4 * g + 2) ^ 4) ∧ (∀ h, b' h ≤ (4 * g + 2) ^ 4) ∧ C.MvPolynomialAevalCondition_29 t b b' d ∧ d ≠ 0)

def powLeAck_2 (g : ℕ) : ℕ := ex^[ex^[9] g] g

def InjectiveRangeCondition_7 (P : ∀ (g : ℕ) {N : ℕ}, Finset ℕ → (Fin N → ℕ × ℤ) → Prop) : Prop :=
  ∀ (g N : ℕ) (S : Finset ℕ) (co : Fin N → ℕ × ℤ), 0 < g → CardCondition_8 g S → Function.Injective co →
    Set.range co = rangeIccInProof g → P g S co

def MvPolynomialBoundedDegreeCondition_18 : Prop := InjectiveRangeCondition_7 fun g {N} S co => ∃ E : Fin (powLeAck_2 g) → MvPolynomial (Fin N) ℤ,
  (∀ i, Bounded (powLeAck_2 g) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
    (∀ i, aeval x (E i) = 0) ↔ ∃ C : MvPolynomialPolynomialConstBallData L g, C.IsFormImpl S ∧ C.imLmEqReLm co = x

def MvPolynomialBoundedDegreeCondition_19 : Prop := InjectiveRangeCondition_7 fun g {N} S co => ∃ δ : Fin (powLeAck_2 g) → MvPolynomial (Fin N) ℤ,
  (∀ l, Bounded (powLeAck_2 g) (δ l)) ∧ ∀ (R : Type) [CommRing R] (D : MvPolynomialPolynomialConstBallData R g), IsUnit (small g : R) → D.IsAdmissibleImpl → D.SubMatrixLowRelEqCases →
    D.cardLeDistBound = S → D.IsAlgClosedCondition fun l => aeval (D.imLmEqReLm co) (δ l)

def MvPolynomialBoundedDegreeCondition_21 : Prop := InjectiveRangeCondition_7 fun g {N} S₀ co => ∀ S, CardCondition_8 g S →
  ∃ P : Fin (powLeAck_2 g) → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ, (∀ i, Bounded (powLeAck_2 g) (P i)) ∧
    ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (C : MvPolynomialPolynomialConstBallData L g), C.IsFormImpl S₀ →
      ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
        ((∃ D, (C.map ρ).SmoothMatrixMembershipCondition S b D ∧ D.imLmEqReLm co = z) ↔
          ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
        {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ C.imLmEqReLm co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

end Arithmetic.MilnorWood.GenusImpl
