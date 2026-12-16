module
public import P.SzpiroConjecture.NewformLevels.ComputableCondition
public import P.SzpiroConjecture.NewformLevels.ComputableFactorialCondition
public import P.SzpiroConjecture.CanonicalHeightBounds.ComputableMaxFactorialCondition
public import P.SzpiroConjecture.NewformLevels.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def corollariesInProof_269 : ℕ := 128

def corollariesInProof_130 (d s k : ℕ) : ℕ := 2 ^ (k * (k - 1) / 2) * (d * s) ^ k

def corollariesInProof_106 (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (t r k n : ℕ) : ℕ :=
  C r (2 * n + 1) * t ^ 2 * P (2 * n + 1) * R k

def corollariesInProof_84 (m l : ℕ) (C : ℕ → ℕ → ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ :=
  96 * m * l * (n + 1) ^ 2 * C 0 (4 * n + 3) * P (4 * n + 3)

def corollariesInProof_144 (S : ℕ → ℕ → ℕ → ℕ) (d k n : ℕ) : ℕ :=
  2 ^ (k * (k - 1) / 2) * S k 0 n * (2 * d) ^ (k - 1)

def corollariesInProof_120 (d k : ℕ) : ℕ := 2 ^ (k * (k - 1) / 2) * (2 * d) ^ (k - 1)

def corollariesInProof_169 (m l : ℕ) (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (t r k n : ℕ) : ℕ :=
  1 + corollariesInProof_106 C P R t r k n + corollariesInProof_84 m l C P n

def corollariesInProof_161 (D : ℕ → ℕ) (n : ℕ) : ℕ := D n * (2 ^ 12 * 3 ^ 3) ^ 3

def corollariesInProof_177 (S : ℕ → ℕ → ℕ → ℕ) (r k n : ℕ) : ℕ := S r k n * (2 ^ 12 * 3 ^ 3) ^ 2

def corollariesInProof_127 (K : ℕ → ℕ) : ℕ → ℕ := corollariesInProof_130 (maxRangeFactorial (K 49)) corollariesInProof_269

def maxMaxFactorial_2 (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  corollariesInProof_106 factorialMaxFactorial (maxInProof_19 K) (corollariesInProof_127 K) (maxFactorial_2 (K 49))

def maxInProof_92 (K : ℕ → ℕ) : ℕ → ℕ :=
  corollariesInProof_84 logInProof_42 corollariesInProof_131 factorialMaxFactorial (maxInProof_19 K)

def corollariesInProof_454 (K : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  corollariesInProof_144 (maxMaxFactorial_2 K) (maxRangeFactorial (K 49))

def corollariesInProof_533 (K : ℕ → ℕ) : ℕ → ℕ := corollariesInProof_120 (maxRangeFactorial (K 49))

def maxMaxFactorial_3 (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  corollariesInProof_169 logInProof_42 corollariesInProof_131 factorialMaxFactorial (maxInProof_19 K) (corollariesInProof_127 K)
    (maxFactorial_2 (K 49))

def corollariesCorollariesLog (K : ℕ → ℕ) : ℕ → ℕ := corollariesInProof_161 (corollariesLog K)

def corollariesInProof_445 (K : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := corollariesInProof_177 (maxMaxFactorial_2 K)

open scoped Classical in
def WeierstrassCurveIsGloballyMinimal_28 (C : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W → ∃ (A B : ℤ)
    (e : (W.baseChange ℚ).toAffine.Point ≃+ ShortWeierstrassPoint A B), negCubicDiscr A B ≠ 0 ∧ IsScalingMinimal A B ∧
      log (maxInProof_4 (W.map (Int.castRingHom ℂ))) ≤ C * logCurveHeight A B ∧
      ∀ P, limUnderAtTop_3 (W.baseChange ℚ) P = filterLimUnder (e P)

open scoped Classical in
def WeierstrassCurveIsGloballyMinimal_23 (C : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      log (maxInProof_4 (W.map (Int.castRingHom ℂ))) ^ k ≤ C k * canonicalHeightsPoly (W.baseChange ℚ) P

open scoped Classical in
def WeierstrassCurvePeriodPairCondition_24 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), IsGloballyMinimalCastRingHom W L f →
    DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G → NatAbsMinCondition f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C r k n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1)) *
          twoCubicInProof (W.map (Int.castRingHom ℝ)) * canonicalHeightsPoly (W.baseChange ℚ) P

def WeierstrassCurvePeriodPairCondition_29 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), IsGloballyMinimalCastRingHom W L f →
    DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G → NatAbsMinCondition f G θ →
    ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ m : ℤ, x = m * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ m → (padicValNat p m : ℤ) ≤ padicValRat p r) → m ≠ 0 →
        (m : ℝ) ≤ C n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))

open scoped Classical in
def WeierstrassCurvePeriodPairCondition_31 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), IsGloballyMinimalCastRingHom W L f →
    DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G → NatAbsMinCondition f G θ →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      twoCubicInProof (W.map (Int.castRingHom ℝ)) * canonicalHeightsPoly (W.baseChange ℚ) P ≤
        ‖iteratedDeriv k G 1‖ / k.factorial * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, limUnderAtTop_3 (W.baseChange ℚ) (Q i) ≤ C k n * (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))

open scoped Classical in
def WeierstrassCurveIsGloballyMinimal_30 (C : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧
          ∀ i, limUnderAtTop_3 (W.baseChange ℚ) (Q i) ≤ C k * canonicalHeightsPoly (W.baseChange ℚ) P

open scoped Classical in
def WeierstrassCurvePeriodPairCondition_27 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ B : ℝ), IsGloballyMinimalCastRingHom W L f →
    DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G → NatAbsMinCondition f G θ →
    B = C r k n * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + 1 / ((n : ℝ) + 1)) *
      (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1)) →
      (∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
          B * twoCubicInProof (W.map (Int.castRingHom ℝ)) * canonicalHeightsPoly (W.baseChange ℚ) P) ∧
      (G 1 ≠ 0 → ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ m : ℤ, x = m * Ω) ∧
        ∀ s : ℚ, G 1 = s * Ω → ∀ m : ℕ, m ≠ 0 →
          (∀ p : ℕ, p.Prime → p ∣ m → (padicValNat p m : ℤ) ≤ padicValRat p s) → (m : ℝ) ≤ B)

def WeierstrassCurveIsGloballyMinimal_33 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsGloballyMinimal W →
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), IsGloballyMinimalCastRingHom W L f ∧
      corollariesInProof_3 W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * corollariesInProof_3 W ∧ 1 ≤ c ∧
      PeriodicQParamLatticeCondition (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      mulActionOrbitRel (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ C n * (corollariesInProof_3 W : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))

open scoped Classical in
def WeierstrassCurveIsGloballyMinimal_31 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r k n : ℕ) (W : WeierstrassCurve ℤ) (G : ℂ → ℂ) (θ : ℝ), W.Δ ≠ 0 → IsGloballyMinimal W →
    DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G →
    (θ = 1 / 4 ∨ θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C r k n * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1)) *
          twoCubicInProof (W.map (Int.castRingHom ℝ)) * canonicalHeightsPoly (W.baseChange ℚ) P

def NaturalInequalityAtMaxCondition : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    WeierstrassCurvePeriodPairCondition_24 (maxMaxFactorial_2 K) ∧ WeierstrassCurvePeriodPairCondition_29 (maxInProof_92 K) ∧
      WeierstrassCurvePeriodPairCondition_31 (corollariesInProof_454 K) ∧ WeierstrassCurveIsGloballyMinimal_23 (corollariesInProof_127 K)

def NaturalInequalityAtCondition_16 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
    WeierstrassCurvePeriodPairCondition_27 (maxMaxFactorial_3 K) ∧ WeierstrassCurveIsGloballyMinimal_30 (corollariesInProof_533 K)

def NaturalInequalityAtCondition_20 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → WeierstrassCurveCuspFormCondition_4 →
    WeierstrassCurveIsGloballyMinimal_33 (corollariesCorollariesLog K) ∧ WeierstrassCurveIsGloballyMinimal_31 (corollariesInProof_445 K)

def CorollariesCondition_159 : Prop := WeierstrassCurveIsGloballyMinimal_2 → TendstoNaiveHeightCondition → WeierstrassCurveIsGloballyMinimal_28 corollariesInProof_269

def CorollariesCondition_122 : Prop :=
  ∀ d s : ℕ, WeierstrassCurveIsGloballyMinimal_28 s → CorollariesCondition_25 → PrimeConditionIsOfFinAddOrder_2 (1 / (d : ℝ)) → MatrixIsSymmCondition_4 →
    WeierstrassCurveIsGloballyMinimal_23 (corollariesInProof_130 d s)

def CorollariesCondition_185 : Prop :=
  ∀ (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (s t : ℕ), WeierstrassCurveIsGloballyMinimal → WeierstrassCurveCondition →
    WeierstrassCurveCuspFormCondition → CuspFormIteratedDerivCondition_3 C → WeierstrassCurveIsGloballyMinimal_7 P → WeierstrassCurveIsGloballyMinimal_28 s →
    IsOfFinAddOrderCardCondition t → WeierstrassCurveIsGloballyMinimal_23 R → WeierstrassCurvePeriodPairCondition_24 (corollariesInProof_106 C P R t)

def CorollariesCondition_183 : Prop :=
  ∀ (m l : ℕ) (C : ℕ → ℕ → ℕ) (P : ℕ → ℕ), WeierstrassCurveIsGloballyMinimal → WeierstrassCurveCondition → WeierstrassCurvePrimeCondition →
    WeierstrassCurveCuspFormCondition → WeierstrassCurvePeriodPairCondition_7 m → WeierstrassCurveCuspFormCondition_2 → PrimeLogCondition_4 l →
    CuspFormIteratedDerivCondition_3 C → WeierstrassCurveIsGloballyMinimal_7 P → WeierstrassCurvePeriodPairCondition_29 (corollariesInProof_84 m l C P)

def CorollariesCondition_207 : Prop :=
  ∀ (S : ℕ → ℕ → ℕ → ℕ) (d s : ℕ), WeierstrassCurvePeriodPairCondition_24 S → WeierstrassCurveMaxCondition → WeierstrassCurveIsGloballyMinimal_28 s →
    CorollariesCondition_25 → PrimeConditionIsOfFinAddOrder_2 (1 / (d : ℝ)) → MatrixIsSymmCondition_4 →
    WeierstrassCurvePeriodPairCondition_31 (corollariesInProof_144 S d)

def CorollariesCondition_213 : Prop :=
  ∀ d s : ℕ, WeierstrassCurveIsGloballyMinimal_28 s → CorollariesCondition_25 → PrimeConditionIsOfFinAddOrder_2 (1 / (d : ℝ)) → MatrixIsSymmCondition_4 →
    WeierstrassCurveIsGloballyMinimal_30 (corollariesInProof_120 d)

def CorollariesCondition_262 : Prop :=
  ∀ (m l : ℕ) (C : ℕ → ℕ → ℕ) (P R : ℕ → ℕ) (s t : ℕ), WeierstrassCurveIsGloballyMinimal → WeierstrassCurveCondition →
    WeierstrassCurvePrimeCondition → WeierstrassCurveCuspFormCondition → WeierstrassCurvePeriodPairCondition_7 m → WeierstrassCurveCuspFormCondition_2 → PrimeLogCondition_4 l →
    CuspFormIteratedDerivCondition_3 C → WeierstrassCurveIsGloballyMinimal_7 P → WeierstrassCurveIsGloballyMinimal_28 s → IsOfFinAddOrderCardCondition t →
    WeierstrassCurveIsGloballyMinimal_23 R → WeierstrassCurvePeriodPairCondition_27 (corollariesInProof_169 m l C P R t)

def CorollariesCondition_205 : Prop :=
  ∀ (D : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ), WeierstrassCurvePeriodPairCondition → WeierstrassCurveIsGloballyMinimal → CuspFormPrimeConditionCondition →
    WeierstrassCurveCuspFormCondition → WeierstrassCurvePrimeCondition_2 → WeierstrassCurvePeriodPairCondition_18 D → WeierstrassCurvePeriodPairCondition_24 S →
    WeierstrassCurveCuspFormCondition_4 → WeierstrassCurveIsGloballyMinimal_33 (corollariesInProof_161 D) ∧
      WeierstrassCurveIsGloballyMinimal_31 (corollariesInProof_177 S)

def ComputableMaxCondition_2 : Prop :=
  ∀ K : ℕ → ℕ, Computable K →
    Computable (fun p : ℕ × ℕ × ℕ => maxMaxFactorial_2 K p.1 p.2.1 p.2.2) ∧
    Computable (maxInProof_92 K) ∧ Computable₂ (corollariesInProof_454 K) ∧
    Computable (corollariesInProof_127 K) ∧ Computable (corollariesInProof_533 K) ∧
    Computable (fun p : ℕ × ℕ × ℕ => maxMaxFactorial_3 K p.1 p.2.1 p.2.2) ∧
    Computable (corollariesCorollariesLog K) ∧
    Computable (fun p : ℕ × ℕ × ℕ => corollariesInProof_445 K p.1 p.2.1 p.2.2)

end Corollaries
