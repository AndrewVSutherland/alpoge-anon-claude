module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition
public import P.SzpiroConjecture.LSeriesBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def CuspFormCondition (a : ℕ → ℤ) (M : ℕ) : Prop := ∃ f : CuspForm (Gamma0 M) 2, QExpansionCoeffCondition f a

def PrimeCondition_22 (a : ℕ → ℤ) (M : ℕ) : Prop :=
  1 ≤ M ∧ CuspFormCondition a M ∧ ∀ p : ℕ, p.Prime → p ∣ M → ¬ CuspFormCondition a (M / p)

def WeierstrassCurvePrimeCondition_2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M : ℕ), W.Δ ≠ 0 → PrimeCardZModCondition W a → PrimeCondition_22 a M →
    M ∣ 2 ^ 12 * 3 ^ 3 * corollariesInProof_3 W

def WeierstrassCurveCuspFormCondition_4 : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 → ∃ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M ∧
    QExpansionCoeffCondition f W.LFunction ∧ CorollariesCondition_16 f

def WeierstrassCurveIsGloballyMinimal_25 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    ∃ (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (c D : ℕ), IsGloballyMinimalCastRingHom W L f ∧
      corollariesInProof_3 W ∣ M ∧ M ∣ 2 ^ 12 * 3 ^ 3 * corollariesInProof_3 W ∧ 1 ≤ c ∧
      PeriodicQParamLatticeCondition (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
      mulActionOrbitRel (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
      (D : ℝ) ≤ C * (corollariesInProof_3 W : ℝ) ^ (2 + δ)

open scoped Classical in
def WeierstrassCurveIsGloballyMinimal_27 : Prop :=
  ∀ (r k : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (G : ℂ → ℂ) (θ : ℝ), W.Δ ≠ 0 →
    IsGloballyMinimal W → DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G →
    (θ = 1 / 4 ∨ θ = 0 ∧ ∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
      ‖iteratedDeriv r G 1‖ / r.factorial * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤
        C * (corollariesInProof_3 W : ℝ) ^ (1 / 2 + θ + δ) * twoCubicInProof (W.map (Int.castRingHom ℝ)) *
          canonicalHeightsPoly (W.baseChange ℚ) P

def QualitativeNaturalAbcCondition_34 : Prop := QualitativeNaturalAbc → WeierstrassCurveCuspFormCondition_4 → WeierstrassCurveIsGloballyMinimal_25 ∧ WeierstrassCurveIsGloballyMinimal_27

def CuspFormCondition_4 : Prop :=
  ∀ (M N : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → 1 ≤ N → QExpansionCoeffCondition f a →
    (∀ γ ∈ Gamma0 N, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f) → CuspFormCondition a N

def CuspFormPrimeConditionCondition : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → QExpansionCoeffCondition f a → a 1 ≠ 0 →
    CorollariesCondition_16 f → PrimeCondition_22 a M

def PrimeSubgroupCondition_5 : Prop :=
  ∀ N p : ℕ, p.Prime → Gamma0 (p * N) ⊔ Subgroup.zpowers (matrixDetFinTwo N) = Gamma0 N

def PrimePrimeConditionCondition_2 : Prop :=
  ∀ (a : ℕ → ℤ) (M p : ℕ) (e : ℤ), p.Prime → PrimeCondition_22 a M →
    (∀ n, a (p * n) = e * a n - if p ∣ n then p * a (n / p) else 0) → ¬ p ∣ M

def CorollariesCondition_292 : Prop := CuspFormCondition_4 → PrimeSubgroupCondition_5 → PrimeEquivCondition → PrimePrimeConditionCondition_2

def PrimePrimeConditionCondition : Prop :=
  ∀ (a : ℕ → ℤ) (M p : ℕ) (e : ℤ), p.Prime → PrimeCondition_22 a M → e ≠ 0 → (∀ n, a (p * n) = e * a n) →
    ¬ p ^ 2 ∣ M

def CorollariesCondition_284 : Prop := CuspFormCondition_4 → PrimeSubgroupCondition_5 → PrimePrimeConditionCondition

noncomputable def zModPeriodic (a : ℕ → ℤ) (h : ℕ) (x : ZMod h) (τ : ℍ) : ℂ :=
  ∑' n : ℕ, if (n : ZMod h) = x then (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n else 0

def ZModCuspFormCondition : Prop :=
  ∀ (a : ℕ → ℤ) (M h : ℕ) (x : ZMod h), 1 ≤ M → h ^ 2 ∣ M → CuspFormCondition a M →
    ∃ g : CuspForm (Gamma1 M) 2, (g : ℍ → ℂ) = zModPeriodic a h x

noncomputable def zModStdAddChar_8 (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (t : ZMod h) : ℍ → ℂ :=
  ∑ x : (ZMod h)ˣ, ∑ k : ZMod h, ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k))) •
    zModPeriodic a h x ∣[(2 : ℤ)] (matrixDetFinTwo (M / h) ^ k.val)

def NeZeroZModCondition_4 : Prop :=
  ∀ (a : ℕ → ℤ) (M h : ℕ) [NeZero h], 1 ≤ M → h ^ 3 ∣ M → CuspFormCondition a M →
    (∀ (x : ZMod h) (k n : ℕ), (n : ZMod h) ≠ x →
      (qExpansion 1 (zModPeriodic a h x ∣[(2 : ℤ)] (matrixDetFinTwo (M / h) ^ k))).coeff n = 0) ∧
    ∀ t : ZMod h, ∃ g : CuspForm (Gamma0 M) 2, (g : ℍ → ℂ) = zModStdAddChar_8 a M h t

def CorollariesCondition_416 : Prop := ZModCuspFormCondition → NeZeroZModCondition_4

def NeZeroZModCondition_3 : Prop :=
  ∀ (a : ℕ → ℤ) (M h l : ℕ) [NeZero h] (e : ℤ) (t : ZMod h), 1 ≤ M → h ^ 3 ∣ M → CuspFormCondition a M →
    l.Prime → ¬ l ∣ h → (∀ n, a (l * n) = e * a n - if l ∣ n ∧ ¬ l ∣ M then l * a (n / l) else 0) →
      ∀ n, (qExpansion 1 (zModStdAddChar_8 a M h t)).coeff (l * n) =
        e * (qExpansion 1 (zModStdAddChar_8 a M h t)).coeff n -
          if l ∣ n ∧ ¬ l ∣ M then l * (qExpansion 1 (zModStdAddChar_8 a M h t)).coeff (n / l) else 0

def CorollariesCondition_539 : Prop := NeZeroZModCondition_4 → NeZeroZModCondition_3

def WeierstrassCurveNeZeroCondition : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M p α : ℕ) [NeZero (p ^ α)], W.Δ ≠ 0 → PrimeCardZModCondition W a →
    PrimeCondition_22 a M → p.Prime → 1 ≤ α → (p ^ α) ^ 3 ∣ M → ∃ t : (ZMod (p ^ α))ˣ,
      zModPeriodic a (p ^ α) 1 ∣[(2 : ℤ)] matrixDetFinTwo (M / p ^ α) =
        ZMod.stdAddChar (t : ZMod (p ^ α)) • zModPeriodic a (p ^ α) 1

def CorollariesCondition_481 : Prop :=
  NeZeroZModCondition_4 → NeZeroZModCondition_3 → PrimePrimeConditionCondition_2 → PrimePrimeConditionCondition → CuspFormPrimeCondition → CuspFormCondition_4 →
    PrimeSubgroupCondition_5 → WeierstrassCurveNeZeroCondition

def ModularFormMvPolynomialCondition : Prop :=
  ∀ (M : ℕ) (g : ModularForm (Gamma1 M) 4), 5 ≤ M → ∃ (A B : MvPolynomial (Fin 3) ℂ) (k : ℕ),
    A.IsWeightedHomogeneous ![4, 6, 4] k ∧ B.IsWeightedHomogeneous ![4, 6, 4] (k + 4) ∧
    (∃ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, zMODEisensteinSeries M τ] A ≠ 0) ∧
    ∀ τ : ℍ, MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, zMODEisensteinSeries M τ] A * g τ =
      MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, zMODEisensteinSeries M τ] B

def CorollariesCondition_357 : Prop := CorollariesCondition_32 → ModularFormMvPolynomialCondition

def NeZeroZModCondition_2 : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (M h : ℕ) [NeZero h], h ∣ M → 2 < M / h → ∃ (b : ℕ → ℤ) (r : ℕ → ZMod h → ℚ),
    (∀ τ : ℍ, HasSum (fun n : ℕ => (b n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (κ * zMODEisensteinSeries M τ)) ∧
    ∀ i : ℕ, i.Coprime h → ∀ τ : ℍ, HasSum (fun n : ℕ => (∑ d : ZMod h, (r n (i * d) : ℂ) *
      ZMod.stdAddChar d) * Function.Periodic.qParam h τ ^ n)
        (κ * (zMODEisensteinSeries M ∣[(4 : ℤ)] (matrixDetFinTwo (M / h) ^ i)) τ)

def NeZeroCuspFormCondition : Prop :=
  ∀ (M h : ℕ) [NeZero h] (g : CuspForm (Gamma1 M) 2) (b : ℕ → ℤ) (t : ZMod h), h ∣ M → 4 < M / h →
    g ≠ 0 → (∀ n, (qExpansion 1 g).coeff n = b n) →
    (g : ℍ → ℂ) ∣[(2 : ℤ)] matrixDetFinTwo (M / h) = ZMod.stdAddChar t • (g : ℍ → ℂ) →
      ∀ u : (ZMod h)ˣ, 2 * t * ((u : ZMod h) ^ 2 - 1) = 0

def CorollariesCondition_301 : Prop := ModularFormMvPolynomialCondition → NeZeroZModCondition_2 → NeZeroCuspFormCondition

def CorollariesCondition_350 : Prop :=
  WeierstrassCurvePrimeCondition → PrimePrimeConditionCondition_2 → PrimePrimeConditionCondition → ZModCuspFormCondition → WeierstrassCurveNeZeroCondition → NeZeroCuspFormCondition →
    WeierstrassCurvePrimeCondition_2

def WeierstrassCurveNeZeroCondition_2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) (M p α : ℕ) [NeZero (p ^ α)] (f : CuspForm (Gamma0 M) 2),
    W.Δ ≠ 0 → PrimeCardZModCondition W a → PrimeCondition_22 a M → QExpansionCoeffCondition f a → p.Prime → 1 ≤ α →
    (p ^ α) ^ 3 ∣ M → ∃ t : (ZMod (p ^ α))ˣ, zModStdAddChar_8 a M (p ^ α) t = f ∧
      ∀ t' : ZMod (p ^ α), t' ≠ t → zModStdAddChar_8 a M (p ^ α) t' = 0

def CorollariesCondition_586 : Prop :=
  NeZeroZModCondition_4 → NeZeroZModCondition_3 → PrimePrimeConditionCondition_2 → PrimePrimeConditionCondition → CuspFormPrimeCondition → CuspFormCondition_4 →
    PrimeSubgroupCondition_5 → WeierstrassCurveNeZeroCondition_2

def NeZeroCuspFormCondition_3 : Prop :=
  ∀ (a : ℕ → ℤ) (M h c : ℕ) [NeZero h] (f : CuspForm (Gamma0 M) 2) (L : PeriodPair) (t : ZMod h),
    1 ≤ M → h ^ 3 ∣ M → 1 ≤ c → QExpansionCoeffCondition f a → a 1 ≠ 0 → PeriodicQParamLatticeCondition (Gamma0 M) a c L →
    zModStdAddChar_8 a M h t = f → ∀ u : (ZMod h)ˣ, zModStdAddChar_8 a M h ((u : ZMod h) ^ 2 * t) ≠ 0

def CorollariesCondition_604 : Prop := CuspFormAnalyticOnNhdCondition → NeZeroCuspFormCondition_3

def CorollariesCondition_574 : Prop :=
  WeierstrassCurvePrimeCondition → PrimePrimeConditionCondition_2 → PrimePrimeConditionCondition → WeierstrassCurvePeriodPairCondition → WeierstrassCurvePeriodPairCondition_5 → WeierstrassCurveNeZeroCondition_2 → NeZeroCuspFormCondition_3 →
    WeierstrassCurvePrimeCondition_2

def CorollariesCondition_435 : Prop :=
  WeierstrassCurvePeriodPairCondition → WeierstrassCurveIsGloballyMinimal → CuspFormPrimeConditionCondition → WeierstrassCurveCuspFormCondition → WeierstrassCurvePrimeCondition_2 →
    WeierstrassCurveMaxCondition → WeierstrassCurveIsGloballyMinimal_9 → WeierstrassCurvePeriodPairCondition_10 → WeierstrassCurvePeriodPairCondition_12 → WeierstrassCurveCuspFormCondition_4 →
      WeierstrassCurveIsGloballyMinimal_25 ∧ WeierstrassCurveIsGloballyMinimal_27

end Corollaries
