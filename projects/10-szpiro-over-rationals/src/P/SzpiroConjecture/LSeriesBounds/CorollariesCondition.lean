module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition
public import P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr

@[expose] public section

namespace Corollaries

open AbcStatement Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def DifferentiableLSeriesCondition (a : ℕ → ℤ) (G : ℂ → ℂ) : Prop :=
  Differentiable ℂ G ∧ ∀ s : ℂ, 2 < s.re → G s = LSeries (fun n => (a n : ℂ)) s

def CorollariesCondition_16 {M : ℕ} (f : CuspForm (Gamma0 M) 2) : Prop :=
  ∃ w : ℤˣ, ∀ τ τ' : ℍ, (M : ℂ) * τ * τ' = -1 → f τ' = ((w : ℤ) : ℂ) * M * (τ : ℂ) ^ 2 * f τ

def NatAbsMinCondition {M : ℕ} (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ) : Prop :=
  (θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) ∨ (θ = 1 / 4 ∧ CorollariesCondition_16 f)

open scoped Classical in
noncomputable def limUnderAtTop_3 (W : WeierstrassCurve ℚ) (P : W.toAffine.Point) : ℝ :=
  limUnder atTop fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m

open scoped Classical in
noncomputable def canonicalHeightsPoly (W : WeierstrassCurve ℚ) {k : ℕ} (P : Fin k → W.toAffine.Point) : ℝ :=
  (Matrix.of fun i j => (limUnderAtTop_3 W (P i + P j) - limUnderAtTop_3 W (P i) - limUnderAtTop_3 W (P j)) / 2).det

open scoped Classical in
noncomputable def cardTorsion (W : WeierstrassCurve ℚ) : ℕ :=
  Nat.card (AddCommGroup.torsion W.toAffine.Point)

open scoped Classical in
def WeierstrassCurvePeriodPairCondition_12 : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), IsGloballyMinimalCastRingHom W L f →
    DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G → NatAbsMinCondition f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C * (M : ℝ) ^ (1 / 2 + θ + δ) * twoCubicInProof (W.map (Int.castRingHom ℝ)) *
          canonicalHeightsPoly (W.baseChange ℚ) P

def WeierstrassCurvePeriodPairCondition_21 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), IsGloballyMinimalCastRingHom W L f →
    DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G → NatAbsMinCondition f G θ →
    ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p r) → n ≠ 0 →
        (n : ℝ) ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ)

open scoped Classical in
def WeierstrassCurvePeriodPairCondition_22 : Prop :=
  ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), IsGloballyMinimalCastRingHom W L f →
    DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G → NatAbsMinCondition f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      twoCubicInProof (W.map (Int.castRingHom ℝ)) * canonicalHeightsPoly (W.baseChange ℚ) P ≤
        ‖iteratedDeriv k G 1‖ / k.factorial * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, limUnderAtTop_3 (W.baseChange ℚ) (Q i) ≤ C * (M : ℝ) ^ (1 / 2 + θ + δ)

open scoped Classical in
def WeierstrassCurveIsGloballyMinimal_9 : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      c * log (maxInProof_4 (W.map (Int.castRingHom ℂ))) ^ k ≤ canonicalHeightsPoly (W.baseChange ℚ) P

def QualitativeNaturalAbcCondition_4 : Prop := QualitativeNaturalAbc → WeierstrassCurvePeriodPairCondition_12 ∧ WeierstrassCurvePeriodPairCondition_21 ∧ WeierstrassCurvePeriodPairCondition_22 ∧ WeierstrassCurveIsGloballyMinimal_9

def CuspFormMellinConvergentCondition : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → QExpansionCoeffCondition f a →
    (∃ G, DifferentiableLSeriesCondition a G) ∧ ∀ G, DifferentiableLSeriesCondition a G → ∀ s : ℂ,
      MellinConvergent (fun t : ℝ => f (ofComplex (Complex.I * t))) s ∧
      G s = (2 * π : ℂ) ^ s / Complex.Gamma s * mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s

def InjectiveDistConditionCondition : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → QExpansionCoeffCondition f a →
    DivisorsCardCondition a → ∀ (σ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M)

def LiftCondition_42 : Prop := HasSumPeriodicCondition → CuspFormENNRealCondition → MeasurableSetOfComplexCondition → CuspFormCondition_2 → InjectiveDistConditionCondition

def GammaExpCondition_2 : Prop :=
  ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖(Complex.Gamma s)⁻¹‖ ≤ exp (C * (1 + |s.im|))

def CuspFormExpCondition_2 : Prop :=
  ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → QExpansionCoeffCondition f a →
    DivisorsCardCondition a → DifferentiableLSeriesCondition a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (C * (1 + |s.im| + log M))

def CorollariesCondition_250 : Prop := CuspFormMellinConvergentCondition → InjectiveDistConditionCondition → GammaExpCondition_2 → CuspFormExpCondition_2

def DifferentiableExpCondition_7 : Prop :=
  ∀ A δ : ℝ, 0 < δ → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G →
    (∀ s : ℂ, 1 < s.re → G s ≠ 0) → (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (A * (1 + |s.im| + m))) →
      ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ C * exp (δ * m)

def CuspFormIteratedDerivCondition_2 : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ)
    (θ : ℝ), 1 ≤ M → QExpansionCoeffCondition f a → a 1 = 1 → DivisorsCardCondition a → DifferentiableLSeriesCondition a G →
    NatAbsMinCondition f G θ → ‖iteratedDeriv r G 1‖ ≤ C * (M : ℝ) ^ (θ + δ)

def CuspFormCondition_5 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C ρ : ℝ, 0 < ρ ∧ ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ),
    1 ≤ M → QExpansionCoeffCondition f a → DivisorsCardCondition a → DifferentiableLSeriesCondition a G → CorollariesCondition_16 f →
      ∀ s : ℂ, ‖s - 1‖ ≤ ρ → ‖G s‖ ≤ C * (M : ℝ) ^ (1 / 4 + δ)

def CorollariesCondition_174 : Prop := CuspFormMellinConvergentCondition → DivisorsCardCondition_2 → CuspFormCondition_5

def CorollariesCondition_199 : Prop := CuspFormExpCondition_2 → DifferentiableExpCondition_7 → CuspFormCondition_5 → CuspFormIteratedDerivCondition_2

def WeierstrassCurveCuspFormCondition_2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M l : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M →
    PrimeCardZModCondition W a → QExpansionCoeffCondition f a → DifferentiableLSeriesCondition a G → l.Prime → ¬ l ∣ M → ¬ (l : ℤ) ∣ W.Δ →
      ∃ γ ∈ Gamma0 M, ((l + 1 - cardZMod W l : ℤ) : ℂ) * G 1 = periodicQParam a (γ • I) - periodicQParam a I

def CorollariesCondition_265 : Prop := CuspFormMellinConvergentCondition → CuspFormAnalyticOnNhdCondition → WeierstrassCurveCuspFormCondition_2

def PrimeLogCondition : Prop :=
  ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ C * log (2 * M)

def CorollariesCondition_172 : Prop :=
  WeierstrassCurveIsGloballyMinimal → WeierstrassCurveCondition → WeierstrassCurvePrimeCondition → WeierstrassCurveCuspFormCondition → WeierstrassCurvePeriodPairCondition_5 → WeierstrassCurveCuspFormCondition_2 →
    PrimeLogCondition → CuspFormIteratedDerivCondition_2 → WeierstrassCurveIsGloballyMinimal_8 → WeierstrassCurvePeriodPairCondition_21

def MatrixIsSymmCondition_4 : Prop :=
  ∀ (k : ℕ) (B : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ), B.IsSymm → 0 < μ →
    (∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ∑ i, ∑ j, B i j * v i * v j) →
      ∃ U : GL (Fin k) ℤ, ∏ l, ∑ i, ∑ j, B i j * U l i * U l j ≤ (4 / 3) ^ (k * (k - 1) / 2) * B.det

open scoped Classical in
def WeierstrassCurveIsGloballyMinimal_11 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W → ∃ (A B : ℤ)
    (e : (W.baseChange ℚ).toAffine.Point ≃+ ShortWeierstrassPoint A B), negCubicDiscr A B ≠ 0 ∧ IsScalingMinimal A B ∧
      c * log (maxInProof_4 (W.map (Int.castRingHom ℂ))) ≤ logCurveHeight A B ∧
      ∀ P, limUnderAtTop_3 (W.baseChange ℚ) P = filterLimUnder (e P)

def CorollariesCondition_121 : Prop := WeierstrassCurveIsGloballyMinimal_2 → TendstoNaiveHeightCondition → WeierstrassCurveIsGloballyMinimal_11

def CorollariesCondition_168 : Prop :=
  WeierstrassCurveIsGloballyMinimal_11 → CorollariesCondition_25 → PrimeConditionIsOfFinAddOrder → MatrixIsSymmCondition_4 → WeierstrassCurveIsGloballyMinimal_9

def CorollariesCondition_108 : Prop :=
  WeierstrassCurveIsGloballyMinimal → WeierstrassCurveCondition → WeierstrassCurveCuspFormCondition → CuspFormIteratedDerivCondition_2 → WeierstrassCurveIsGloballyMinimal_8 →
    WeierstrassCurveIsGloballyMinimal_11 → IsOfFinAddOrderCardCondition_2 → WeierstrassCurveIsGloballyMinimal_9 → WeierstrassCurvePeriodPairCondition_12

def CorollariesCondition_242 : Prop :=
  WeierstrassCurvePeriodPairCondition_12 → WeierstrassCurveMaxCondition → WeierstrassCurveIsGloballyMinimal_11 → CorollariesCondition_25 → PrimeConditionIsOfFinAddOrder → MatrixIsSymmCondition_4 →
    WeierstrassCurvePeriodPairCondition_22

end Corollaries
