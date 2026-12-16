module
public import P.SzpiroConjecture.LSeriesBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def WeierstrassCurvePeriodPairCondition_15 : Prop :=
  ∀ (r : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), IsGloballyMinimalCastRingHom W L f →
    DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G → NatAbsMinCondition f G θ → ∀ Ω : ℝ,
      (Ω = twoCubicInProof (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) →
        ‖iteratedDeriv r G 1‖ ≤
          C * (M : ℝ) ^ (θ + δ) * maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω

def CorollariesCondition_253 : Prop :=
  WeierstrassCurveIsGloballyMinimal → WeierstrassCurveCondition → CuspFormIteratedDerivCondition_2 → WeierstrassCurveMaxCondition → WeierstrassCurvePeriodPairCondition_3 → WeierstrassCurvePeriodPairCondition_15

def WeierstrassCurvePeriodPairCondition_25 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2), IsGloballyMinimalCastRingHom W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ PeriodicQParamLatticeCondition (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        mulActionOrbitRel (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C * (M : ℝ) ^ (1 + δ) * maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def CorollariesCondition_391 : Prop :=
  WeierstrassCurveIsGloballyMinimal → WeierstrassCurveCondition → WeierstrassCurvePeriodPairCondition_5 → CuspFormPeriodPairCondition → CuspFormCondition_2 →
    WeierstrassCurvePeriodPairCondition_4 → WeierstrassCurvePeriodPairCondition_25

open scoped Classical in
def WeierstrassCurveIsGloballyMinimal_20 : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, limUnderAtTop_3 (W.baseChange ℚ) (Q i) ≤ C * canonicalHeightsPoly (W.baseChange ℚ) P

def CorollariesCondition_106 : Prop :=
  WeierstrassCurveIsGloballyMinimal_11 → CorollariesCondition_25 → PrimeConditionIsOfFinAddOrder → MatrixIsSymmCondition_4 → WeierstrassCurveIsGloballyMinimal_20

open scoped Classical in
def WeierstrassCurveToAffineCondition_4 : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → 1 ≤ cardTorsion W ∧
    (∀ P : W.toAffine.Point, Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop
      (nhds (limUnderAtTop_3 W P))) ∧
    ∀ x y h, (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point).naiveHeight =
      log (max |(x.num : ℝ)| x.den)

def WeierstrassCurvePeriodPairCondition_23 : Prop :=
  ∀ (W : WeierstrassCurve ℝ) (L : PeriodPair) (Ω : ℝ), CorollariesCondition_2 (W.map Complex.ofRealHom) L →
    (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) →
      twoCubicInProof W = if 0 < W.Δ then 2 * |Ω| else |Ω|

def CorollariesCondition_285 : Prop := PeriodPairLatticeCondition → PeriodPairIccCondition → WeierstrassCurvePeriodPairCondition_23

open scoped Classical in
def WeierstrassCurvePeriodPairCondition_30 : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, 1 ≤ C ∧ ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ B : ℝ), IsGloballyMinimalCastRingHom W L f →
    DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G → NatAbsMinCondition f G θ →
    B = C * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) →
      (∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
          B * twoCubicInProof (W.map (Int.castRingHom ℝ)) * canonicalHeightsPoly (W.baseChange ℚ) P) ∧
      (G 1 ≠ 0 → ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧
        ∀ s : ℚ, G 1 = s * Ω → ∀ n : ℕ, n ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p s) → (n : ℝ) ≤ B)

def CorollariesCondition_393 : Prop :=
  WeierstrassCurveIsGloballyMinimal → WeierstrassCurveCondition → WeierstrassCurvePrimeCondition → WeierstrassCurveCuspFormCondition → WeierstrassCurvePeriodPairCondition_5 → WeierstrassCurveCuspFormCondition_2 →
    PrimeLogCondition → CuspFormIteratedDerivCondition_2 → WeierstrassCurveIsGloballyMinimal_8 → WeierstrassCurveIsGloballyMinimal_11 → IsOfFinAddOrderCardCondition_2 → WeierstrassCurveIsGloballyMinimal_9 →
      WeierstrassCurvePeriodPairCondition_30

def QualitativeNaturalAbcCondition_35 : Prop := QualitativeNaturalAbc → WeierstrassCurvePeriodPairCondition_30 ∧ WeierstrassCurveIsGloballyMinimal_20

end Corollaries
