module
public import P.SzpiroConjecture.NewformLevels.CorollariesCondition3
public import P.SzpiroConjecture.LSeriesBounds.QualitativeNaturalAbcCondition
public import P.EllipticGaloisImages.WeierstrassAffinePoints.WeierstrassCurveToAffine
public import P.SzpiroConjecture.MinimalDiscriminants.ArithmeticCondition

@[expose] public section

namespace Corollaries

open AbcStatement Arithmetic.NumberFieldProjectivizationCondition Real Module NumberField Height UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def sizeRoot (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))

def InjectiveCountableCondition_3 : Prop :=
  ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → MeromorphicOnMetricCondition w → (∀ τ : ℍ, w (matrixDetFinTwo M • τ) = w τ) →
    ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)), ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
      (m : ℝ) ≤ 200 * (M : ℝ) ^ 2 * log (2 * M)

def WeierstrassCurvePeriodPairCondition_11 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ),
    W.Δ ≠ 0 → CorollariesCondition_2 (W.map (Int.castRingHom ℂ)) L → 1 ≤ M → PrimeCardZModCondition W a →
    QExpansionCoeffCondition f a → ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ 200000 * log (2 * M) ∧ PeriodicQParamLatticeCondition (Gamma0 M) a c L

def CuspFormLogCondition : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → QExpansionCoeffCondition f a → DivisorsCardCondition a →
    modularGroupOut f ≤ 10 * M * (1 + log M) ^ 4

def WeierstrassCurvePeriodPairCondition_9 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    IsGloballyMinimalCastRingHom W L f → ∃ c D : ℕ, 1 ≤ c ∧ PeriodicQParamLatticeCondition (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      mulActionOrbitRel (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ 10 ^ 14 * M * (1 + log M) ^ 6 * maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def NaturalInequalityAtWeierstrass : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K → ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    IsGloballyMinimal W →
      maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) ≤ sizeRoot ε K (corollariesInProof_3 W)

def NaturalInequalityAtWeierstrass_6 : Prop :=
  WeierstrassCurveCuspFormCondition_5 → ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
      ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), IsGloballyMinimalCastRingHom W L f ∧
        M ∣ 1728 * corollariesInProof_3 W ∧ 1 ≤ c ∧ PeriodicQParamLatticeCondition (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        mulActionOrbitRel (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ 10 ^ 18 * corollariesInProof_3 W * (9 + log (corollariesInProof_3 W)) ^ 6 *
          sizeRoot ε K (corollariesInProof_3 W) ^ 2

def CuspFormIteratedDerivCondition : Prop :=
  ∀ (r M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → QExpansionCoeffCondition f a →
    DivisorsCardCondition a → DifferentiableLSeriesCondition a G → CorollariesCondition_16 f → ‖iteratedDeriv r G 1‖ ≤
      r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1)

def CuspFormExpCondition : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → QExpansionCoeffCondition f a →
    DivisorsCardCondition a → DifferentiableLSeriesCondition a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (100 * (1 + |s.im| + log M))

def factorialInProof_101 (r n : ℕ) : ℕ :=
  r.factorial * (1000 * (n + 1)) ^ r * 3 ^ ((10 ^ 20 * (n + 1) ^ 2) ^ (2000 * (n + 1)))

def DifferentiableExpCondition_6 : Prop :=
  ∀ (r n : ℕ) (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G → (∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (100 * (1 + |s.im| + m))) →
      ‖iteratedDeriv r G 1‖ ≤ factorialInProof_101 r n * exp (m / (n + 1))

def FactorialLogCondition {M : ℕ} (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (r : ℕ) (B : ℝ) : Prop :=
  (CorollariesCondition_16 f ∧ B = r.factorial * 10 ^ 4 * 4 ^ r * (M : ℝ) ^ (1 / 4 : ℝ) * (1 + log M) ^ (r + 1)) ∨
    ((∀ s : ℂ, 1 < s.re → G s ≠ 0) ∧ ∃ n : ℕ, B = factorialInProof_101 r n * (M : ℝ) ^ (1 / (n + 1) : ℝ))

def NaturalInequalityAtPrimeCondition : Prop :=
  ∀ (ε K c : ℝ) (t : ℕ), 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K → 0 < c →
    (∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B → ∀ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P →
      c * logCurveHeight A B ≤ filterLimUnder P) →
    (∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ s : Finset (ShortWeierstrassPoint A B), (∀ P ∈ s, IsOfFinAddOrder P) →
      s.card ≤ t) →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
      (r k : ℕ) (B : ℝ), IsGloballyMinimalCastRingHom W L f → DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G →
      FactorialLogCondition f G r B → ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
          3 * (t : ℝ) ^ 2 * (4 / 3) ^ (k * k) * (2 / c) ^ k * B * sizeRoot ε K (corollariesInProof_3 W) *
            twoCubicInProof (W.map (Int.castRingHom ℝ)) * canonicalHeightsPoly (W.baseChange ℚ) P ∧
        ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
          Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
            limUnderAtTop_3 (W.baseChange ℚ) (Q i) ≤
              (4 / 3) ^ (k * k) * (2 / c) ^ (k - 1) * canonicalHeightsPoly (W.baseChange ℚ) P

def NaturalInequalityAtWeierstrass_2 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K →
    ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (B : ℝ),
      IsGloballyMinimalCastRingHom W L f → DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G → FactorialLogCondition f G 0 B →
      ∀ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ s : ℚ, G 1 = s * Ω → G 1 ≠ 0 →
        |(s.num : ℝ)| ≤ 10 ^ 9 * (1 + log M) ^ 3 * B * sizeRoot ε K (corollariesInProof_3 W)

def NumberFieldWeierstrassCurveCondition_143 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    ¬ ZModMatrixCondition W p → heightOneSpectrumValuation_3 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + 40

def RelativeInequalityAtNumberField_3 : Prop :=
  (∀ (d : ℕ) (A : ℝ), RelativeInequalityAt d (1 / 500) A → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 13 ≤ p → ¬ ZModMatrixCondition W p →
      ht (jInv W) ≤ 100 * heightOneSpectrumCondExp W + 50 * |A| * (1 + log |(discr F : ℝ)|) + 3000) ∧
  ∀ K : ℕ, 1 ≤ K → NaturalInequalityAt (1 / 500) K → ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 →
    IsCoprime W.Δ W.c₄ → 3 ^ 350 * K ^ 7 ≤ corollariesInProof_3 W → p.Prime → 13 ≤ p →
      ZModMatrixCondition (W.baseChange ℚ) p

def MvPolynomialSupportCondition_8 (d : ℕ) (ε : ℝ) (e H : ℕ) (C : ℝ) : Prop :=
  ∃ (G : MvPolynomial (Fin 5 × Fin 2) ℤ) (e' : ℕ), e' ≤ e ∧ IsWeightedHomogeneousCondition G e' ∧
    ∑ m ∈ G.support, (G.coeff m).natAbs ≤ H ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin 5 → Fin 2 → F, FormCondition x →
      MvPolynomial.aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (finRotateInProof x) ≤ heightOneSpectrumValuation_5 x + ε * logHeightInProof_3 x + log |(discr F : ℝ)| + C

def MvPolynomialIsWeightedHomogeneous_12 : Prop :=
  ∀ (ε C : ℝ) (e H : ℕ), 0 < ε → ε ≤ 1 / 10 ^ 4 → (∀ d ≤ 24, MvPolynomialSupportCondition_8 d ε e H C) →
    ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ G.IsWeightedHomogeneous ![2, 3, 4] w ∧
      w ≤ 2400 * e ∧ ∑ m ∈ G.support, (G.coeff m).natAbs ≤ (H + 2) ^ 600 * (e + 2) ^ (10 ^ 5 * (e + 1)) ∧
      ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b →
        MvPolynomial.eval ![x, y, a] G ≠ 0 →
          (1 - 6000 * ε) * ((1 / 2) * log (max |(x : ℝ)| 1) +
            (1 / 6) * log (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2))) ≤
            log |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| + |C| + 200

end Corollaries
