import P.SiegelModularVarieties.TangentSpaceHeights.GermPosLog
import P.SiegelModularVarieties.LieNormalizers.ClsSubfield
import P.SiegelModularVarieties.UniformizingMaps.ContainsSpecialLinear
import P.SiegelThetaBounds.ThetaNullValues.SubIffHscalarCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z
open Matrix MvPolynomial Filter Topology Metric
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5)
open OptimalSubvarieties (Over OverEvalCondition)
open OptimalSubvarieties.ThetaGaloisOrbits (UltrafilterNumberFieldPosGermData sInfAlg)
variable {s : ℕ} {κ : Type}

abbrev CsImpl (s : ℕ) := Fin s → ℂ
def mulIdentity_9 (A : CsImpl s → Fin s → CsImpl s) : List (Fin s) → (CsImpl s → ℂ) → CsImpl s → ℂ
  | [], f => f
  | a :: l, f => fun p => fderiv ℂ (mulIdentity_9 A l f) p (A p a)
def FrameValuationCondition (A : CsImpl s → Fin s → CsImpl s) (i : ℕ) (f : CsImpl s → ℂ) (p : CsImpl s) (x : ℝ) : Prop := ∀ l : List (Fin s), l.length ≤ i → ‖mulIdentity_9 A l f p‖ ≤ x
abbrev ColDetAbsoluteValueColData (s i : ℕ) := {ν : Fin s → Fin (i + 1) // ∑ a, (ν a : ℕ) ≤ i}
def matrixNeNatAbs {i : ℕ} (ν : ColDetAbsoluteValueColData s i) : List (Fin s) := (List.finRange s).flatMap fun a => List.replicate (ν.1 a) a
def pderivDivisibility {i : ℕ} (A : CsImpl s → Fin s → CsImpl s) (f : ColDetAbsoluteValueColData s i → CsImpl s → ℂ) (p : CsImpl s) : ℂ := (of fun ν μ => mulIdentity_9 A (matrixNeNatAbs ν) (f μ) p).det
def hasFDerivAtIdentity (s : ℕ) : CsImpl s → Fin s → CsImpl s := fun _ a => Pi.single a 1
abbrev Yv (η : κ → ℂ) : Set (κ → ℂ) := zeroLocus ℂ (idealMvPolynomial_5 AlgebraicNumbersImpl η)
def MvPolynomialMemEvalIsPrimeData (η : κ → ℂ) (I : Fin s → κ) : Prop :=
  AlgebraicIndependent ℚ (η ∘ I) ∧ ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range (η ∘ I))) (η j)
variable [Fintype κ]
def mvPowerSeries_2 (η : κ → ℂ) (I : Fin s → κ) (β : CsImpl s → κ → ℂ) (w : CsImpl s) : Prop :=
  AnalyticAt ℂ β w ∧ ∀ᶠ w' in 𝓝 w, β w' ∈ Yv η ∧ β w' ∘ I = w'
def MvPolynomialEvalCondition_26 {ι : Type} (η : κ → ℂ) (I : Fin s → κ) (J : ι → κ) : Prop :=
  ∃ (h : MvPolynomial κ ℂ) (Ξ : (CsImpl s → κ → ℂ) → CsImpl s → ℂ) (m i e : ℕ) (C : ℝ), eval η h ≠ 0 ∧
    (∀ β w, mvPowerSeries_2 η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → FrameValuationCondition A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e) ∧
    ∀ β, mvPowerSeries_2 η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0

def SubmoduleIsConnectedCondition : Prop := ∀ s i, ∃ m : ℕ, ∀ (A : CsImpl s → Fin s → CsImpl s) (h : CsImpl s → ℂ) (f : ColDetAbsoluteValueColData s i → CsImpl s → ℂ) p, AnalyticAt ℂ A p →
  AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
    pderivDivisibility A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (ColDetAbsoluteValueColData s i) * pderivDivisibility (hasFDerivAtIdentity s) f p
def AnalyticAtAnalyticOnNhdCondition : Prop := ∀ i N, ∃ c : ℕ, ∀ s (A : CsImpl s → Fin s → CsImpl s) p (z : CsImpl s → CsImpl N) (r B x : ℝ), AnalyticAt ℂ A p →
  AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x →
  (∀ F : CsImpl N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) →
    (∀ j, FrameValuationCondition A i (fun w => z w j - z p j) p x) → FrameValuationCondition A i (fun w => F (z w)) p ((2 * B * x / r) ^ c)) ∧
  ∀ U : CsImpl N → CsImpl N, AnalyticOnNhd ℂ U (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖U v‖ ≤ B) → r ≤ ‖(fderiv ℂ U (z p)).det‖ →
    (∀ j, FrameValuationCondition A i (fun w => U (z w) j) p x) → ∀ j, FrameValuationCondition A i (fun w => z w j - z p j) p ((2 * B * x / r) ^ c)
def MinpolyIdentityPderivDivisibility : Prop := ∀ s N ρ (e : Fin ρ → CsImpl s → ℂ) (z : CsImpl s → CsImpl N) p, (∀ a, AnalyticAt ℂ (e a) p) → AnalyticAt ℂ z p →
  Function.Injective (fderiv ℂ z p) → (∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) →
  ∃ (i ρ' : ℕ) (σ : ColDetAbsoluteValueColData s i ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
    pderivDivisibility (hasFDerivAtIdentity s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) p ≠ 0
def ValuationConditionSubCondition : Prop := ∀ s (κ : Type) [Fintype κ] (η : κ → ℂ) (I : Fin s → κ), MvPolynomialMemEvalIsPrimeData η I → ∃ h, eval η h ≠ 0 ∧
  ∀ y ∈ Yv η, eval y h ≠ 0 → ∃ β, mvPowerSeries_2 η I β (y ∘ I) ∧ (∀ᶠ y' in 𝓝 y, y' ∈ Yv η → y' = β (y' ∘ I)) ∧
    ∀ P, (∀ᶠ w in 𝓝 (y ∘ I), eval (β w) P = 0) → P ∈ idealMvPolynomial_5 AlgebraicNumbersImpl η
def IdealMvPolynomialCondition_28 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) h (f : (κ → ℂ) → ℂ) (N : ℕ) (C : ℝ), P.IsPrime →
  h ∉ P → (∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ N ∧
    ∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ zeroLocus ℂ P → f y' = F y') →
  ∃ a b, b ∉ P ∧ ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → eval y h ≠ 0 ∧ f y = eval y a / eval y b
def IsAlgClosedMvPolynomialCondition_2 : Prop := ∀ (κ : Type) [Fintype κ], (∀ (P : Ideal (MvPolynomial κ ℂ)) h, P.IsPrime → h ∉ P →
    zeroLocus ℂ P ⊆ closure {y ∈ zeroLocus ℂ P | eval y h ≠ 0}) ∧ ∀ E : Set (κ → ℂ), IsClosed E →
  (∀ e ∈ E, ∃ h, eval e h ≠ 0 ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ E), eval z h ≠ 0 → z ∈ E) →
    zeroLocus ℂ (vanishingIdeal ℂ E) ⊆ E
def AlgebraicNumbersEvalCondition : Prop := ∀ (κ : Type) [Fintype κ] (η : κ → ℂ) P,
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ AlgebraicNumbersImpl, σ a = a) → eval (fun j => σ (η j)) P = 0) → P ∈ idealMvPolynomial_5 AlgebraicNumbersImpl η
def MvPolynomialAlgebraicNumbers_2 : Prop := ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (E : Set (κ → ℂ)) (f : ι → MvPolynomial κ ℤ),
  (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ AlgebraicNumbersImpl, σ a = a) → ∀ e ∈ E, (fun j => σ (e j)) ∈ E) →
  (∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ E), ∃ i, aeval z (f i) ≠ 0) → ∃ N : ℕ, 0 < N ∧ ∀ O : ValuationSubring ℂ,
    O.valuation (N : ℂ) = 1 → ∀ e ∈ E, (∀ j, e j ∈ O) → ∃ i, O.valuation (aeval e (f i)) = 1
def NumberFieldValuationSubringCondition_3 : Prop := ∀ (k : OptimalSubvarieties.ThetaGaloisOrbits.snocLast) [NumberField k] (p : ℕ) (O : ValuationSubring ℂ) σ, p.Prime → O.valuation (p : ℂ) < 1 →
  SiegelModularVarieties.GaloisOrbitLemmas.IsAlgebraicValuationCondition O σ → (∃ a ∈ k, σ a ≠ a) → (p : ℤ) ∣ NumberField.discr k
def IdealMvPolynomialCondition_7 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) a b (R : Set κ), P.IsPrime → b ∉ P →
  (∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 → (∀ j ∈ R, ‖y j‖ ≤ B) → ‖eval y a / eval y b‖ ≤ C) →
  ∃ Q : Polynomial (MvPolynomial R ℂ), Q.Monic ∧ ∀ y ∈ zeroLocus ℂ P, eval y b ≠ 0 →
    Q.eval₂ (eval fun j : R => y j) (eval y a / eval y b) = 0
def IntermediateFieldIsAlgClosed : Prop := ∀ (κ τ : Type) [Fintype κ] [Fintype τ] (η : κ → ℂ) a b (g : τ → MvPolynomial κ ℚ) (R : τ → Set κ),
  a ∉ idealMvPolynomial_5 AlgebraicNumbersImpl η → b ∉ idealMvPolynomial_5 AlgebraicNumbersImpl η → (∀ t, ∃ Q : Polynomial (MvPolynomial (R t) ℂ), Q.Monic ∧ ∀ y ∈ Yv η, eval y b ≠ 0 →
    Q.eval₂ (eval fun j : R t => y j) (eval y a * aeval y (g t) / eval y b) = 0) →
  ∃ x ∈ Subfield.closure (Set.range η), x ≠ 0 ∧ ∃ r, 0 < r ∧ ∀ t, IsIntegral (Algebra.adjoin ℚ (η '' R t)) (x * aeval η (g t) ^ r)
def IdealIdentityAlgebraicNumbers : Prop := ∀ (S : UltrafilterNumberFieldPosGermData) s (κ ι : Type) [Fintype κ] [Fintype ι] (ξ : κ → ∀ m, S.k m) (η : κ → ℂ) (I : Fin s → κ)
  (J : ι → κ), (∀ a, S.idealIdentity (ξ (I a)) ∈ S.idealMvPowerSeries) → OverEvalCondition AlgebraicNumbersImpl S.𝒰 (fun m j => (ξ j m : ℂ)) η → MvPolynomialMemEvalIsPrimeData η I → (∃ c, η (J c) = 1) → MvPolynomialEvalCondition_26 η I J →
    ∀ ε > 0, ∀ᶠ m in (S.𝒰 : Filter ℕ), sInfAlg (fun c => (ξ (J c) m : ℂ)) ≤ ε * S.h m
def SubmoduleFieldAnalyticAtCondition : Prop := OptimalSubvarieties.ThetaGaloisOrbits.SubfieldDerivationCondition → OptimalSubvarieties.ThetaGaloisOrbits.U1Impl → OptimalSubvarieties.ThetaGaloisOrbits.submoduleField → SiegelModularVarieties.F.colIdentityMemValuationSubring → ValuationConditionSubCondition → IdealMvPolynomialCondition_28 → IdealMvPolynomialCondition_7 → IntermediateFieldIsAlgClosed → IdealIdentityAlgebraicNumbers
def AnalyticAtCondition_13 : Prop := ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ) p,
  (∀ i, AnalyticAt ℂ (f i) p) → AnalyticAt ℂ h p → (∀ᶠ x in 𝓝 p, (∀ i, f i x = 0) → h x = 0) →
    ∃ (N : ℕ) (C : ℝ), ∀ᶠ x in 𝓝 p, ‖h x‖ ^ N ≤ C * ∑ i, ‖f i x‖

end PureShimura.Z
