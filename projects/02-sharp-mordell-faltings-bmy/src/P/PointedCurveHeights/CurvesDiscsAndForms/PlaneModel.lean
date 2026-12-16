import P.PointedCurveHeights.CurvesDiscsAndForms.IsSmoothForm
import P.PointedCurveHeights.CurvesDiscsAndForms.IsForm

noncomputable section

open NumberField MvPolynomial Matrix MeasureTheory
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves
open GenusImpl

variable {R : Type} [CommRing R]

abbrev SubfieldWittVectorCondition (R : Type) [CommRing R] : Type := MvPolynomial (Fin 3) R

def genusImpl (δ : ℕ) : ℕ := (δ - 1).choose 2

def valueImpl (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : SubfieldWittVectorCondition R) : R := aeval (fun m => G.coeff m) Δ

def evalLeUniv {A : Type} [CommRing A] [Algebra R A] (G : SubfieldWittVectorCondition R) (x : Fin 3 → A) (i : Fin 3) : A := aeval x (pderiv i G)

def IsHomogeneousSupportCondition (δ : ℕ) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) : Prop := Δ.IsHomogeneous (3 * (δ - 1) ^ 2) ∧
  ∑ m ∈ Δ.support, (Δ.coeff m).natAbs ≤ 2 ^ (3 * δ) ^ 5 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] (G : SubfieldWittVectorCondition L),
    G.IsHomogeneous δ → (valueImpl Δ G = 0 ↔ ∃ x ≠ (0 : Fin 3 → L), evalLeUniv G x = 0)

def FormallyUnramifiedIdealCondition (G : SubfieldWittVectorCondition R) : Prop := ∀ (L : Type) [Field L] [Algebra R L] (x y : Fin 3 → L) (i : Fin 3), x i ≠ 0 → y i = 0 →
  aeval x G = 0 → evalLeUniv G x = 0 → (∀ j ≠ i, ∑ k, aeval x (pderiv k (pderiv j G)) * y k = 0) → y = 0

def AevalCoeffCondition (G : SubfieldWittVectorCondition R) (x : Fin 3 → R) (X : Fin 3 → R⸨X⸩) (ρ : R⸨X⸩) : Prop := aeval X G = 0 ∧
  (∀ i, (X i).coeff 0 = x i ∧ ∀ n < 0, (X i).coeff n = 0) ∧ (∀ n < 0, ρ.coeff n = 0) ∧ IsUnit (ρ.coeff 0) ∧
    X ⨯₃ (fun i => LaurentSeries.derivative R (X i)) = ρ • evalLeUniv G X

def RelIndexCondition (X : Fin 3 → R⸨X⸩) (y : R⸨X⸩) : Prop := ∀ l : Fin 3 → R, ∑ i, l i * (X i).coeff 0 = 0 →
  ∃ (n : ℕ) (H : SubfieldWittVectorCondition R), H.IsHomogeneous n ∧ y * (∑ i, l i • X i) ^ n = aeval X H

def funcGtCardIdentity (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ := Algebra.adjoin R {y | RelIndexCondition X y}

def IsHomogeneousIsSmoothFormCondition_2 (δ : ℕ) (G : SubfieldWittVectorCondition R) (X : Fin 3 → R⸨X⸩) : Prop := G.IsHomogeneous δ ∧ IsSmoothFormImpl G ∧
  G.coeff (Finsupp.single 2 δ) = 1 ∧ X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ ∃ ρ, AevalCoeffCondition G ![0, 1, 0] X ρ

def IsAlgClosedIsHomogeneousCondition : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L],
  (∀ (a b : ℕ) (G H : SubfieldWittVectorCondition L), 0 < a → 0 < b → G.IsHomogeneous a → H.IsHomogeneous b →
    ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0) ∧
  ∀ (m : ℕ) (F q : Fin 3 → SubfieldWittVectorCondition L), (∀ i, (F i).IsHomogeneous m) → (∀ x, (∀ i, eval x (F i) = 0) → x = 0) →
    (∀ i, (q i).totalDegree < m) → ∑ i, q i * F i = 0 → q = 0

def MatrixDetCondition_8 : Prop := ∀ (L : Type) [Field L] (A : Matrix (Fin 3) (Fin 3) (SubfieldWittVectorCondition L)),
  (∀ A', A' *ᵥ X = A *ᵥ X → A'.det - A.det ∈ Ideal.span (Set.range (A *ᵥ X))) ∧
    ∀ e : ℕ, (∀ i, X i ^ e ∈ Ideal.span (Set.range (A *ᵥ X))) → A.det ∉ Ideal.span (Set.range (A *ᵥ X))

def NumberFieldFinrankCondition_15 : Prop := ∀ δ, 2 ≤ δ → ∃ Δ, IsHomogeneousSupportCondition δ Δ

def SubmoduleConditionDetCondition : Prop := ∀ δ Δ, 3 ≤ δ → IsHomogeneousSupportCondition δ Δ → ∀ (R : Type) [CommRing R] (G : SubfieldWittVectorCondition R) (x : Fin 3 → R) (i : Fin 3)
  (I : Ideal R), G.IsHomogeneous δ → x i = 1 → (∀ j, evalLeUniv G x j ∈ I) → (eval x G = 0 → valueImpl Δ G ∈ I ^ 2) ∧
    ∀ (y : Fin 3 → R) (k : Fin 3), eval x G ∈ I → y i = 0 → y k = 1 →
      (∀ j ≠ i, ∑ k, eval x (pderiv k (pderiv j G)) * y k ∈ I) → valueImpl Δ G ∈ I ^ 2

def MvPolynomialIsHomogeneousCondition_25 : Prop := ∀ δ Δ, 3 ≤ δ → IsHomogeneousSupportCondition δ Δ → ∀ (G : SubfieldWittVectorCondition ℂ) (x : Fin 3 → ℂ), G.IsHomogeneous δ →
  (∀ m, ‖G.coeff m‖ ≤ 1) → ‖valueImpl Δ G‖ ≤ 2 ^ (3 * δ) ^ 5 ∧
    (‖x‖ = 1 → eval x G = 0 → ‖valueImpl Δ G‖ ≤ 2 ^ (3 * δ) ^ 7 * ‖evalLeUniv G x‖ ^ 2)

def ValuationSubringTranscendentalPair : Prop := ∀ δ Δ, 3 ≤ δ → IsHomogeneousSupportCondition δ Δ → ∀ (O : Type) [CommRing O] [IsLocalRing O]
  [Finite (IsLocalRing.ResidueField O)] (G : SubfieldWittVectorCondition O), G.IsHomogeneous δ →
    valueImpl Δ G ∉ IsLocalRing.maximalIdeal O ^ 2 → FormallyUnramifiedIdealCondition (map (IsLocalRing.residue O) G)

def IsDomainIsDiscreteValuationRing : Prop := ∀ δ Δ, 3 ≤ δ → IsHomogeneousSupportCondition δ Δ → ∀ (O E : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Field E] [Algebra O E] [IsFractionRing O E] (G : SubfieldWittVectorCondition O) (x : Fin 3 → E)
  (X : Fin 3 → E⸨X⸩) (ρ c : E⸨X⸩) (i : Fin 3), G.IsHomogeneous δ → valueImpl Δ G ≠ 0 → x ≠ 0 →
  AevalCoeffCondition (map (algebraMap O E) G) x X ρ → c ≠ 0 → (∀ j, LowStepFtopData (algebraMap O E).range (c * X j)) →
    (x i ^ (δ - 3) * ρ.coeff 0) ^ 2 * algebraMap O E (valueImpl Δ G) ∈ (algebraMap O E).range ∧
      (FormallyUnramifiedIdealCondition (map (IsLocalRing.residue O) G) → x i ^ (δ - 3) * ρ.coeff 0 ∈ (algebraMap O E).range)

def MeasurableSetAnalyticAtCondition : Prop := ∀ (δ : ℕ) (G : SubfieldWittVectorCondition ℂ) (U : Set ℂ) (X : ℂ → Fin 3 → ℂ), 2 ≤ δ → G.IsHomogeneous δ → IsSmoothFormImpl G →
  IsOpen U → DifferentiableOn ℂ X U → (∀ s ∈ U, eval (X s) G = 0 ∧ X s ≠ 0 ∧ ∀ s' ∈ U, X s ⨯₃ X s' = 0 → s = s') →
    ∫⁻ s in U, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤ 100 * δ

def IsHomogeneousIsSmoothFormCondition : Prop := ∀ (δ a n : ℕ) (G H H' : SubfieldWittVectorCondition ℂ) (x : Fin 3 → ℂ) (X : Fin 3 → ℂ⸨X⸩) (ρ c y z : ℂ⸨X⸩) (m : ℝ),
  3 ≤ δ → G.IsHomogeneous δ → IsSmoothFormImpl G → x ≠ 0 → AevalCoeffCondition G x X ρ → CoeffCondition_2 a y → CoeffCondition_2 (a + 1) z →
  LowStepFtopData {w | ‖w‖ ≤ 1} y → LowStepFtopData {w | ‖w‖ ≤ 1} z → c ≠ 0 → (∀ j, c * X j ∈ Algebra.adjoin ℂ {y, z}) →
  H.IsHomogeneous n → H'.IsHomogeneous n → aeval X H' ≠ 0 → y * aeval X H' = z * aeval X H →
  (∀ w : Fin 3 → ℂ, ‖w‖ = 1 → eval w G = 0 → m ≤ ‖evalLeUniv G w‖) → ‖x‖ ^ (δ - 3) * ‖ρ.coeff 0‖ * m ≤ 10 ^ 4 * δ

def IsHomogeneousEvalCondition_3 : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] (G : SubfieldWittVectorCondition R), G.IsHomogeneous δ →
  (eval ![0, 1, 0] G = 0 → IsUnit (evalLeUniv G (![0, 1, 0] : Fin 3 → R) 2) →
    ∃ X ρ, X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ AevalCoeffCondition G ![0, 1, 0] X ρ) ∧ ∀ x X ρ, AevalCoeffCondition G x X ρ →
  (∀ y, y ∈ funcGtCardIdentity X ↔ RelIndexCondition X y) ∧
  (∀ (R' : Type) [CommRing R'] (φ : R →+* R'), AevalCoeffCondition (map φ G) (φ ∘ x) (fun i => (X i).map φ) (ρ.map φ)) ∧
  (∀ μ Φ, CoeffCondition_4 μ Φ → (funcGtCardIdentity X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = funcGtCardIdentity (Φ ∘ X) ∧
    ∃ ρ', AevalCoeffCondition G x (Φ ∘ X) ρ' ∧ ρ'.coeff 0 = μ * ρ.coeff 0) ∧
  (∀ (M : GL (Fin 3) R) (c : Rˣ) (G' : SubfieldWittVectorCondition R), G = C (c : R) * aeval (M.1.map C *ᵥ MvPolynomial.X) G' →
    funcGtCardIdentity (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = funcGtCardIdentity X ∧
      ∃ ρ', AevalCoeffCondition G' (M.1 *ᵥ x) (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) ρ') ∧
  (IsField R → x ≠ 0 → evalLeUniv G x ≠ 0 → ∀ X' ρ', AevalCoeffCondition G x X' ρ' →
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), CoeffCondition_4 μ Φ ∧ (funcGtCardIdentity X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = funcGtCardIdentity X')

def IsAlgClosedIdealCondition_2 : Prop := ∀ (δ : ℕ) (O : Type) [CommRing O] [IsLocalRing O] (G : SubfieldWittVectorCondition O) (x : Fin 3 → O),
  G.IsHomogeneous δ → IsSmoothFormImpl G → eval x G = 0 → (∃ i, IsUnit (x i)) → IsUnit ((δ + 2).factorial : O) →
    ∃ (M : GL (Fin 3) O) (c : Oˣ) (X : Fin 3 → O⸨X⸩), M.1 *ᵥ ![0, 1, 0] = x ∧
      IsHomogeneousIsSmoothFormCondition_2 δ (C (c : O) * aeval (M.1.map C *ᵥ MvPolynomial.X) G) X

def FamCardCondition : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] [IsDomain R] (G : SubfieldWittVectorCondition R) X, IsHomogeneousIsSmoothFormCondition_2 δ G X →
  ∀ n (H : SubfieldWittVectorCondition R), H.IsHomogeneous n → aeval X H = 0 → G ∣ H

def SubmoduleFieldSubmoduleOfCarrier : Prop := ∀ (δ : ℕ) (R : Type) [CommRing R] (G : SubfieldWittVectorCondition R) X, IsHomogeneousIsSmoothFormCondition_2 δ G X → ∃ θ : ℕ → Fin (genusImpl δ) → R,
  ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : R →+* R'),
    (∀ c : ℕ →₀ R', (c.sum fun n a => a • (φ ∘ θ n)) = 0 ↔
      ∃ y ∈ funcGtCardIdentity fun i => (X i).map φ, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) ∧
    (∀ y ∈ funcGtCardIdentity fun i => (X i).map φ, (∀ n ≤ 0, y.coeff n = 0) → y = 0) ∧
    (IsField R' → Submodule.span R' (Set.range fun n => φ ∘ θ n) = ⊤)

def PlaneModelImpl : Prop := ∀ (δ : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsLocalRing O] (G : SubfieldWittVectorCondition O) X, IsHomogeneousIsSmoothFormCondition_2 δ G X →
  ∃ D : MvPolynomialPolynomialConstBallData O (genusImpl δ), D.IsAdmissibleImpl ∧ ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'),
    (D.map φ).ring = funcGtCardIdentity fun i => (X i).map φ

def IsAlgClosedIsIntegrallyClosed : Prop := ∀ (δ : ℕ) (L : Type) [Field L] (G : SubfieldWittVectorCondition L) X, IsHomogeneousIsSmoothFormCondition_2 δ G X →
  (IsAlgClosed L → IsIntegrallyClosed (funcGtCardIdentity X)) ∧ ∃ c ≠ (0 : L⸨X⸩), ∀ i, c * X i ∈ funcGtCardIdentity X

def IsDomainIsIntegrallyClosedCondition_2 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (g : ℕ) (D : MvPolynomialPolynomialConstBallData R g), 0 < g →
  IsUnit (small g : R) → D.IsAdmissibleImpl → D.IsAlgClosedCondition (fun _ : Unit => 1) → Algebra.Smooth R D.ring

def NumberFieldCondition_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (w : FinitePlace F)
  (O : Subring F) (D : MvPolynomialPolynomialConstBallData O g) (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), 0 < g → (∀ a, a ∈ O ↔ w a ≤ 1) → w (small g) = 1 → D.IsAdmissibleImpl →
  D.IsAlgClosedCondition (fun _ : Unit => 1) → CoeffCondition_4 μ Φ → A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring → GoodReduction g A w.1

def CellData : Prop := ∀ δ Δ, 3 ≤ δ → IsHomogeneousSupportCondition δ Δ → ∀ (F : Type) [Field F] [NumberField F] (G : SubfieldWittVectorCondition F)
  (x : Fin 3 → F), G.IsHomogeneous δ → IsSmoothFormImpl G → eval x G = 0 → x ≠ 0 → ∃ X ρ, AevalCoeffCondition G x X ρ ∧
    IsPointedCurve (genusImpl δ) (funcGtCardIdentity X) ∧ (∀ (w : FinitePlace F) (a : F), w (small (genusImpl δ)) = 1 →
      (∀ m, w (a * G.coeff m) ≤ 1) → w (valueImpl Δ (C a * G)) = 1 → GoodReduction (genusImpl δ) (funcGtCardIdentity X) w.1) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (v : AbsoluteValue E ℝ) (ι : funcGtCardIdentity X →ₐ[F] E⸨X⸩) μ, IsDisc (genusImpl δ) v ι μ →
      ∃ (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩) (n : ℕ) (H H' : SubfieldWittVectorCondition E),
        AevalCoeffCondition (map (algebraMap F E) G) (algebraMap F E ∘ x) X' ρ' ∧ ρ'.coeff 0 = μ * algebraMap F E (ρ.coeff 0) ∧
        CoeffCondition_2 (2 * genusImpl δ) y ∧ CoeffCondition_2 (2 * genusImpl δ + 1) z ∧ LowStepFtopData {w | v w ≤ 1} y ∧ LowStepFtopData {w | v w ≤ 1} z ∧ c ≠ 0 ∧
        (∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) ∧ H.IsHomogeneous n ∧ H'.IsHomogeneous n ∧ aeval X' H' ≠ 0 ∧
        y * aeval X' H' = z * aeval X' H

def GenusMaxCondition : Prop := ∀ (δ r : ℕ) (ε B : ℝ), 3 ≤ δ → 0 ≤ ε → ε ≤ 1 → PointHeightAt (genusImpl δ) r ε B →
  NumberFieldFinrankCondition_68 δ r (3 * (δ - 1) ^ 2 * ε) (max B 0 + r * (2 * (3 * δ) ^ 7 + 2 * small (genusImpl δ)))

def EffectiveCaseTorsionCondition : Prop := AckCondition_4 → AckCondition_10 ∧ ArithmeticCondition_103

end Arithmetic.MilnorWood.PlaneCurves
