import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.SiegelModularVarieties.AnalyticZeroLoci.SubmoduleFieldHscalarCondition
import P.SiegelModularVarieties.AnalyticZeroLoci.InvMem
import P.SiegelModularVarieties.TangentSpaceHeights.IdealValuationSubringCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z
open PureShimura PureShimura.Z PureShimura.H Matrix MvPolynomial Filter Topology Metric
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5 totalDegreeEqAeval)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10 Indep)
open PureShimura.AutomorphicForms (StarCastGtCondition cardEqT)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg logDiscr_2)
open Module (finrank)
section
variable {s : ℕ} {κ K : Type} [Field K] (R : ℕ)
def rowInProof (w : Fin s → K) (z : K) : Prop := ∃ Q : MvPolynomial (Option (Fin s)) ℤ, submoduleInProof_10 Q R (2 ^ R) ∧
  aeval (fun o : Option _ => o.elim z w) Q = 0 ∧ aeval (fun o : Option _ => o.elim z w) (pderiv none Q) ≠ 0
variable (η : κ → ℂ) (I : Fin s → κ)
def submoduleInProof_22 : Prop := AlgebraicIndependent ℚ (η ∘ I) ∧ ∀ j, rowInProof R (η ∘ I) (η j)
def subringInProof_21 (a b : MvPolynomial κ ℂ) (S : Set κ) (Q : Polynomial (MvPolynomial S ℂ)) : Prop := Q.Monic ∧
  ∀ y ∈ Yv η, eval y b ≠ 0 → Q.eval₂ (eval fun j : S => y j) (eval y a / eval y b) = 0
def MvPolynomialEvalCondition_31 [Fintype κ] {ι : Type} (J : ι → κ) : Prop :=
  ∃ (h : MvPolynomial κ ℂ) (Ξ : (CsImpl s → κ → ℂ) → CsImpl s → ℂ) (m i e : ℕ) (C : ℝ), m + i + e ≤ R ∧ eval η h ≠ 0 ∧
    (∀ β w, mvPowerSeries_2 η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → FrameValuationCondition A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e) ∧
    ∀ β, mvPowerSeries_2 η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0
end
def UniformBoundsCondition (P : ∀ {s : ℕ} {κ : Type} [Fintype κ], (κ → ℂ) → (Fin s → κ) → ℕ → Prop) : Prop :=
  ∀ (s : ℕ) (κ : Type) [Fintype κ] (η : κ → ℂ) (I : Fin s → κ) (R : ℕ), ContainsSpecialLinearImpl R → Fintype.card κ ≤ R → submoduleInProof_22 R η I → P η I R

def AlgebraicNumbersIsAlgebraicCondition : Prop := ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (f : ℕ → ℕ) (R : ℕ), ContainsSpecialLinearImpl R → (∀ j, IsAlgebraic ℚ (x j)) → (∀ n, A 1 n ≤ f n) →
  ∃ i ≤ 2 ^ Fintype.card κ, ∃ (s : ℕ) (I : Fin s → κ) (η : κ → ℂ), submoduleInProof_22 (A 1 (f^[i] R)) η I ∧ x ∈ Yv η ∧ Indep (x ∘ I) (f^[i + 1] R)
def IndepCondition_2 : Prop := UniformBoundsCondition fun η I R => ∀ z : ℂ, SubmoduleMatrixCondition ℂ R η z → rowInProof (A 5 R) (η ∘ I) z
def ProofCondition : Prop := UniformBoundsCondition fun {s κ} _ η I R => ∀ (ι : Type) [Fintype ι] (π : ι → κ) (I' : Fin s → ι), π ∘ I' = I →
  ∀ x ∈ Yv (η ∘ π), Indep (x ∘ I') (A 1 R) → ∃ y ∈ Yv η, y ∘ π = x
def SubalgebraEndCondition_2 : Prop := UniformBoundsCondition fun η I R => ∀ x ∈ Yv η, Indep (x ∘ I) (A 9 R) → Eqv intermediateFieldInProof_2 R () x () η
def IsAlgClosedMvPolynomialCondition : Prop := UniformBoundsCondition fun η _ R => ∃ τ : ℂ ≃+* ℂ, (∀ a ∈ AlgebraicNumbersImpl, τ a = a) ∧ ∀ j, ‖τ (η j)‖ ≤ A 1 R
def AlgebraicNumbersIdealCondition : Prop := UniformBoundsCondition fun η _ R => idealMvPolynomial_5 AlgebraicNumbersImpl η = Ideal.span {f ∈ idealMvPolynomial_5 AlgebraicNumbersImpl η | matrixInProof_9 (A 11 R) f}

def NumberFieldSubmoduleCondition_6 : Prop := UniformBoundsCondition fun η _ R => ∀ a b (C : ℝ), b ∉ idealMvPolynomial_5 AlgebraicNumbersImpl η →
  (∀ y ∈ Yv η, eval y b ≠ 0 → ‖eval y a / eval y b‖ ≤ C * (1 + ‖y‖) ^ R) →
  ∃ a' b', a'.totalDegree ≤ A 2 R ∧ b'.totalDegree ≤ A 2 R ∧ b' ∉ idealMvPolynomial_5 AlgebraicNumbersImpl η ∧ a * b' - a' * b ∈ idealMvPolynomial_5 AlgebraicNumbersImpl η
def TotalDegreeSubringCondition : Prop := UniformBoundsCondition fun η _ R => ∀ a b S Q, a.totalDegree ≤ R → b.totalDegree ≤ R → subringInProof_21 η a b S Q →
  ∃ Q', subringInProof_21 η a b S Q' ∧ Q'.natDegree ≤ A 20 R ∧ ∀ i, (Q'.coeff i).totalDegree ≤ A 20 R
def MvPolynomialCardCondition_35 : Prop := UniformBoundsCondition fun {_ κ} _ η _ R => ∀ (τ : Type) [Fintype τ] a b (g : τ → MvPolynomial κ ℂ) (S : τ → Set κ),
  Fintype.card τ ≤ R → a.totalDegree ≤ R → b.totalDegree ≤ R → a * b ∉ idealMvPolynomial_5 AlgebraicNumbersImpl η →
  (∀ t, matrixInProof_9 R (g t) ∧ ∃ Q, subringInProof_21 η (a * g t) b (S t) Q) → ∃ a' b', matrixInProof_9 (A 40 R) a' ∧ matrixInProof_9 (A 40 R) b' ∧ a' * b' ∉ idealMvPolynomial_5 AlgebraicNumbersImpl η ∧
    ∀ t, ∃ Q, subringInProof_21 η (a' * g t) b' (S t) Q ∧ Q.natDegree ≤ A 40 R ∧ ∀ i, matrixInProof_9 (A 40 R) (Q.coeff i)
def SubringPderivGtCondition : Prop := ∀ (k : snocLast) (σ : Type) [Fintype σ] (R : ℕ) (Q : Polynomial (MvPolynomial σ ℂ)) (v : AbsoluteValue k ℝ) (s : ℝ)
  (y : σ → k) (ω : k), ContainsSpecialLinearImpl R → Fintype.card σ ≤ R → (∀ z : ℂ, IsAlgebraicSubringCondition R z → z ∈ k) → Q.Monic → Q.natDegree ≤ R → (∀ i, matrixInProof_9 R (Q.coeff i)) →
  0 ≤ s → (∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) → (∀ j, v (y j) ≤ 1) → Q.eval₂ (eval fun j => (y j : ℂ)) ω = 0 →
    v (R.factorial * ω) ≤ Real.exp (A 1 R * s)
def CharZeroDerivationCondition_26 : Prop := ∀ (K κ : Type) [Field K] [CharZero K] [Fintype κ] (s R : ℕ) (δ : Fin s → Derivation ℚ K K) (e : κ → K) (I : Fin s → κ),
  ContainsSpecialLinearImpl R → Fintype.card κ ≤ R → IsPrimeMvPolynomialCondition.mvPolynomialInProof_2 δ (Set.range e ∪ Set.range e⁻¹) (e ∘ I) → (∀ j, rowInProof R (e ∘ I) (e j)) → ∀ n ≤ R,
  let L := IsPrimeMvPolynomialCondition.Ls δ (Set.range e ∪ Set.range e⁻¹) n
  L.ncard ≤ A 1 R ∧ ∀ q ∈ L, ∃ a b : MvPolynomial κ ℤ, matrixInProof_9 (A 1 R) a ∧ matrixInProof_9 (A 1 R) b ∧ aeval e b ≠ 0 ∧ q * aeval e b = aeval e a
def IdealIdentityAlgebraicNumbers : Prop := UniformBoundsCondition fun {_ κ} _ η I R => ∀ (ι : Type) [Fintype ι] (J : ι → κ) (k : snocLast) [NumberField k] (y : κ → k),
  Fintype.card ι ≤ R → (∀ a, I a ∈ Set.range J) → (∃ c, η (J c) = 1) → MvPolynomialEvalCondition_31 R η I J → (fun j => (y j : ℂ)) ∈ Yv η →
  Indep (y ∘ I) (A 70 R) → (∀ z : ℂ, IsAlgebraicSubringCondition (A 60 R) z → z ∈ k) → sInfAlg (fun c => (y (J c) : ℂ)) ≤ A 70 R * (logDiscr_2 k + finrank ℚ k)
def SubmoduleFieldAnalyticAtCondition : Prop := MixedSiegelBounds.H.MvPolynomialContainsSpecialLinear_2 (SiegelOptimalBounds.iteratedTower 20) → MixedSiegelBounds.H.NumberFieldContainsSpecialLinear → IndepCondition_2 → ProofCondition → NumberFieldSubmoduleCondition_6 → MvPolynomialCardCondition_35 → SubringPderivGtCondition → CharZeroDerivationCondition_26 → IdealIdentityAlgebraicNumbers

def NumberFieldSubfieldCondition : Prop := ∀ (ι : Type) (b : ι → ℂ) (i₀ : ι) (S : ℕ), Summable b → b i₀ ≠ 0 → ∑' i, ‖b i‖ ≤ S * ‖b i₀‖ →
  ∃ j, 0 < j ∧ j ≤ 8 * S ^ 2 ∧ ∑' i, b i ^ j ≠ 0
def AnalyticAtInjectiveCondition_4 : Prop := ∀ s N ρ (e : Fin ρ → CsImpl s → ℂ) (z : CsImpl s → CsImpl N) p, (∀ a, AnalyticAt ℂ (e a) p) → AnalyticAt ℂ z p →
  Function.Injective (fderiv ℂ z p) → (∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) →
  ∃ᶠ q in 𝓝 p, ∃ (ρ' : ℕ) (σ : ColDetAbsoluteValueColData s ρ ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
    pderivDivisibility (hasFDerivAtIdentity s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) q ≠ 0
def AnalyticAtPderivDivisibility : Prop := ∀ s i, ∃ m ≤ A 1 (s + i), ∀ (A : CsImpl s → Fin s → CsImpl s) (h : CsImpl s → ℂ) (f : ColDetAbsoluteValueColData s i → CsImpl s → ℂ) p, AnalyticAt ℂ A p →
  AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
    pderivDivisibility A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (ColDetAbsoluteValueColData s i) * pderivDivisibility (hasFDerivAtIdentity s) f p
def SubmoduleSubmoduleCastGtCondition : Prop := ∀ (D : Dt) (c : MatrixIsOpenConvexIsConnectedData D) U y₁, D.SubSubmoduleCondition U y₁ → ∃ ρ ≤ A 1 D.n, ∃ g : Fin ρ → FlipCondition D.n ℂ,
  (∀ b : Fin ρ → ℂ, (∀ x ∈ D.submoduleSubmodule U y₁, ∑ a, b a * D.castGt (g a) x = 0) → b = 0) ∧ ∀ y₂ ∈ D.submoduleSubmodule U y₁,
    ∀ s i ρ' (σ : ColDetAbsoluteValueColData s i ≃ Fin ρ ⊕ Fin ρ') P, ∃ C : ℝ, ∃ e ≤ A 2 (s + i + D.n), ∀ y ∈ D.submoduleSubmodule U y₁, ∃ t, StarCastGtCondition D t ∧ t * t = 1 ∧ t *ᵥ y₂ = y ∧
      ∀ z w A (x : ℝ), AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.submoduleSubmodule U y₁) → 1 ≤ x →
        (∀ j, FrameValuationCondition A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd y₂ j) w x) → ‖pderivDivisibility A (mvPolynomialIffEval c g P σ z) w‖ ^ 2 ≤ C * cardEqT D y * x ^ e
section
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData)
def zMembership_4 (M M' : ℕ) (α : FlipCondition D.n ℚ) (u : (Fin (C.r M) → ℂ) × (Fin (C.r M') → ℂ)) : Prop :=
  ∃ x ∈ D.X, SiegelModularVarieties.IdealIndRenameBindData (C.θ M x) u.1 ∧ SiegelModularVarieties.IdealIndRenameBindData (C.θ M' (valuationStrictBound D α x)) u.2
structure ZMembershipSubMembershipAnalyticAt (b M : ℕ) {a : ℕ} (𝒜 : Fin (a + 1) → FlipCondition D.n ℚ) : Prop where
  lv : MatrixZModCondition M 𝒜 ∧ 𝒜 0 = 1
  sz : M + a + C.r M + C.r 3 + D.n ≤ b ∧ IsAlgebraicSubringCondition b (C.ζ M) ∧ IsAlgebraicSubringCondition b (C.ζ 3)
  differentiableOnGtEval : (∀ i, ElimCardValuationSubringCondition b (zMembership_4 C M 3 (𝒜 i))) ∧ ∀ γ ∈ D.subMembership 3, ElimCardValuationSubringCondition b (zMembership_4 C M M (algebraMapIffMul γ))
structure ArithmeticAbelianHeightsDualData (c : MatrixIsOpenConvexIsConnectedData D) (F : ℕ → ℕ) (R : ℕ) : Prop where
  sz : ContainsSpecialLinearImpl R ∧ D.n + C.r 3 ≤ R ∧ ∃ k ≤ R, ∀ i, D.subringInProof_4 3 k fun y => C.θ 3 y i
  con : ∀ y ∈ D.X, 1 ≤ R * (1 + ‖y‖) ^ R * cardEqT D y ∧ ∃ γ ∈ D.subMembership 3, castSubsemiringDep D (C.θ 3) (C.𝒯 3) y * ‖arithmeticAction γ y‖ ≤ R
  mul : ∃ e ≤ R, ∃ u : D.subMembership 3 → ℝ, Summable u ∧ ∑' γ, u γ ≤ R ∧ ∀ y ∈ D.X, ∀ γ : D.subMembership 3, cardEqT D (arithmeticAction γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
  detIdentity_11 : ∃ v₁ ∈ c.Ω, ∃ ε > (0 : ℝ), ∃ e ≤ R, ∀ t r, StarCastGtCondition D t → r = ε * castSubsemiringDep D (C.θ 3) (C.𝒯 3) (t *ᵥ c.pt v₁) ^ e →
    ∃ i₀, ∃ I : Fin c.N → _, r ≤ 1 ∧ (∀ i, ‖totalDegreeEqAeval (C.θ 3) i₀ (t *ᵥ c.pt v₁) i‖ ≤ 1) ∧
      AnalyticOnNhd ℂ (fun v => totalDegreeEqAeval (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖totalDegreeEqAeval (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      r ≤ ‖(fderiv ℂ (fun v => totalDegreeEqAeval (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) v₁).det‖
  dep : ∀ m, ∃ q ≤ F (R + m), ∃ a > (0 : ℝ), 0 < q ∧ ∀ y ∈ D.X, ∃ α, SubalgebraEndFilterRelData D q α ∧
    a * castSubsemiringDep D (C.θ 3) (C.𝒯 3) y ≤ castSubsemiringDep D (C.θ 3) (C.𝒯 3) (valuationStrictBound D α y) ^ m
  fin : ∀ q, 0 < q → ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → FlipCondition D.n ℚ), ZMembershipSubMembershipAnalyticAt C (F (R + q)) M 𝒜 ∧
    ∀ α, SubalgebraEndFilterRelData D q α → ∃ i, ∃ δ ∈ D.subMembership 3, α = algebraMapIffMul δ * 𝒜 i
end
def SubmoduleCompletionCondition_8 (P : ∀ {D : Dt}, D.BaseBaseIsAlgebraicYData → MatrixIsOpenConvexIsConnectedData D → (ℕ → ℕ) → ℕ → Prop) : Prop :=
  ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) c F R, submoduleCompletion F → ArithmeticAbelianHeightsDualData C c F R → P C c F R
def AnaCondition : Prop := SubmoduleCompletionCondition_8 fun {D} C c F R => ∀ v₁ ∈ c.Ω, ∀ i m : ℕ, ∃ (q e : ℕ) (B : ℝ), 0 < q ∧ q + e ≤ F^[3] (R + i + m) ∧ ∀ t, StarCastGtCondition D t →
  ∃ (α : FlipCondition D.n ℚ) (i₀ : _), SubalgebraEndFilterRelData D q α ∧ (∀ j, ‖totalDegreeEqAeval (C.θ 3) i₀ (valuationStrictBound D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
    ∀ s (A : CsImpl s → Fin s → CsImpl s) (v : CsImpl s → CsImpl c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
      (∀ j, FrameValuationCondition A i (fun w' => totalDegreeEqAeval (C.θ 3) i₀ (valuationStrictBound D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
        (∀ j, FrameValuationCondition A i (fun w' => v w' j - v₁ j) w x') ∧ castSubsemiringDep D (C.θ 3) (C.𝒯 3) (t *ᵥ c.pt v₁) * x' ^ m ≤ B * x ^ e
def AlgebraicNumbersCondition_4 : Prop := SubmoduleCompletionCondition_8 fun {D} C _ F R => ∀ p₁ ∈ D.X, ∀ (c₁ : _) (s X : ℕ) (I : Fin s → _), C.θ 3 p₁ c₁ ≠ 0 → ‖p₁‖ ≤ X →
  MvPolynomialMemEvalIsPrimeData (totalDegreeEqAeval (C.θ 3) c₁ p₁) I → ∃ p ∈ D.X, C.θ 3 p c₁ ≠ 0 ∧ idealMvPolynomial_5 AlgebraicNumbersImpl (totalDegreeEqAeval (C.θ 3) c₁ p) = idealMvPolynomial_5 AlgebraicNumbersImpl (totalDegreeEqAeval (C.θ 3) c₁ p₁) ∧
    ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → FlipCondition D.n ℚ) (c₀ : _), ZMembershipSubMembershipAnalyticAt C (F^[9] R) M 𝒜 ∧ C.θ M p c₀ ≠ 0 ∧
      MvPolynomialEvalCondition_31 (F^[9] (R + X)) (subringMembership C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun c => .inr (0, c₁, c)
def AnaConditionCondition : Prop := NumberFieldSubfieldCondition → AnalyticAtInjectiveCondition_4 → AnalyticAtPderivDivisibility → SubmoduleSubmoduleCastGtCondition → AnaCondition → AlgebraicNumbersCondition_4

def ValuationSubringCondition_4 (P : ∀ {D : Dt} (_ : D.BaseBaseIsAlgebraicYData) (_ _ : ℕ) {a : ℕ}, (Fin (a + 1) → FlipCondition D.n ℚ) → Prop) : Prop :=
  ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) b M a (𝒜 : Fin (a + 1) → FlipCondition D.n ℚ), ContainsSpecialLinearImpl b → ZMembershipSubMembershipAnalyticAt C b M 𝒜 → P C b M 𝒜
def SubringContainsSpecialLinear_5 : Prop := ValuationSubringCondition_4 fun {D} C b M _ 𝒜 => ∀ c₁, (ElimCardValuationSubringCondition (A 3 b) fun u => ∃ x ∈ D.X, C.θ 3 x c₁ ≠ 0 ∧ totalDegreeEqAeval (C.θ 3) c₁ x = u) ∧
  ∀ p ∈ D.X, C.θ 3 p c₁ ≠ 0 → ∀ c₀ j, SubmoduleMatrixCondition ℂ (A 7 b) (totalDegreeEqAeval (C.θ 3) c₁ p) (subringMembership C M 𝒜 c₀ p j)
def SubMembershipNotInPrimeCondition : Prop := ValuationSubringCondition_4 fun {D} C b M _ _ => Ab (A 30 b) fun _ O => ∀ x ∈ D.X, ∀ γ ∈ D.subMembership 3, ∀ c₀, ¬ notInPrime C x O → C.θ M x c₀ ≠ 0 →
  C.θ M (arithmeticAction γ x) c₀ ≠ 0 → (∀ i, totalDegreeEqAeval (C.θ M) c₀ x i ∈ O ∧ O.valuation (totalDegreeEqAeval (C.θ M) c₀ (arithmeticAction γ x) i - totalDegreeEqAeval (C.θ M) c₀ x i) < 1) → γ ∈ D.subMembership M
def NumberFieldSubalgebraCondition_22 : Prop := ValuationSubringCondition_4 fun {D} C b M _ 𝒜 => ∀ y (k : snocLast) [NumberField k] (r : ℝ), C.subalgebraInProof k y → ToMultisetCondition C k y r → ∀ x ∈ D.X,
  SiegelModularVarieties.IdealIndRenameBindData (C.θ 3 y) (C.θ 3 x) → ∀ c₀, ∃ (k' : snocLast) (_ : NumberField k'), (∀ j, subringMembership C M 𝒜 c₀ x j ∈ k') ∧ (∀ z : ℂ, IsAlgebraicSubringCondition b z → z ∈ k') ∧
    logDiscr_2 k' + finrank ℚ k' ≤ (finrank ℚ k + 2) ^ A 33 b * (r + 1)
def NumberFieldSubalgebraCondition : Prop := SubmoduleCompletionCondition_8 fun C _ F R => ∃ c ≤ mvPolynomialPolynomial (casesZero F) R, ∀ y (k : snocLast) [NumberField k] (r : ℝ), C.subalgebraInProof k y → ToMultisetCondition C k y r →
  C.DerivationMvPolynomialCondition k y ((finrank ℚ k + 2) ^ c * (r + 1))
def YUConditionMatrixConditionCondition : Prop := AlgebraicNumbersIsAlgebraicCondition → IndepCondition_2 → ProofCondition → SubalgebraEndCondition_2 → IsAlgClosedMvPolynomialCondition → IdealIdentityAlgebraicNumbers → AlgebraicNumbersCondition_4 → SubringContainsSpecialLinear_5 → NumberFieldSubalgebraCondition_22 → NumberFieldSubalgebraCondition
end PureShimuraBounds.Z
