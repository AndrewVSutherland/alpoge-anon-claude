module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def cardZMod (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ :=
  p - Nat.card {z : ZMod p × ZMod p // (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2}

def corollariesInProof_16 (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ := if (p : ℤ) ∣ W.Δ then 0 else 1

def PrimeCardZModCondition (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ p n : ℕ, p.Prime →
    a (p * n) = cardZMod W p * a n - if p ∣ n then corollariesInProof_16 W p * p * a (n / p) else 0

def QExpansionCoeffCondition {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ)

noncomputable def corollariesInProof_64 (a : ℕ → ℤ) (q : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ) / n * q ^ n

noncomputable def periodicQParam (a : ℕ → ℤ) (τ : ℍ) : ℂ := corollariesInProof_64 a (Function.Periodic.qParam 1 τ)

def PeriodicQParamLatticeCondition (Γ : Subgroup SL(2, ℤ)) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) : Prop :=
  ∀ γ ∈ Γ, ∀ τ : ℍ, c * (periodicQParam a (γ • τ) - periodicQParam a τ) ∈ L.lattice

noncomputable def mulActionOrbitRel (Γ : Subgroup SL(2, ℤ)) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) : ℕ∞ :=
  ⨆ w : ℂ, {x : MulAction.orbitRel.Quotient Γ ℍ |
    ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * periodicQParam a τ - w ∈ L.lattice}.encard

noncomputable def modularGroupOut {M : ℕ} (f : CuspForm (Gamma0 M) 2) : ℝ :=
  ∑ᶠ σ : SL(2, ℤ) ⧸ Gamma0 M, ∫ z in ((↑) : ℍ → ℂ) '' ModularGroup.fd,
    ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ofComplex z)‖ ^ 2

def IsGloballyMinimalCastRingHom (W : WeierstrassCurve ℤ) (L : PeriodPair) {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    Prop :=
  W.Δ ≠ 0 ∧ IsGloballyMinimal W ∧ CorollariesCondition_2 (W.map (Int.castRingHom ℂ)) L ∧ 1 ≤ M ∧
    QExpansionCoeffCondition f (W.baseChange ℚ).LFunction

def WeierstrassCurvePeriodPairCondition_10 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2), IsGloballyMinimalCastRingHom W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ PeriodicQParamLatticeCondition (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        mulActionOrbitRel (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧ (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ)

def QualitativeNaturalAbcCondition_3 : Prop := QualitativeNaturalAbc → WeierstrassCurvePeriodPairCondition_10

def WeierstrassCurvePeriodPairCondition_5 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → CorollariesCondition_2 (W.map (Int.castRingHom ℂ)) L → 1 ≤ M →
    PrimeCardZModCondition W a → QExpansionCoeffCondition f a →
      ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ C * log (2 * M) ∧ PeriodicQParamLatticeCondition (Gamma0 M) a c L

def CuspFormPeriodPairCondition : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → QExpansionCoeffCondition f a → PeriodicQParamLatticeCondition (Gamma0 M) a c L →
      ∃ D : ℕ, mulActionOrbitRel (Gamma0 M) a c L = D ∧
        D * starRingEndInProof L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * modularGroupOut f

def CuspFormPeriodPairCondition_2 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c D : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → QExpansionCoeffCondition f a → PeriodicQParamLatticeCondition (Gamma0 M) a c L → mulActionOrbitRel (Gamma0 M) a c L = D →
      D * starRingEndInProof L = 4 * π ^ 2 * (c : ℝ) ^ 2 * modularGroupOut f

def DivisorsCardCondition (a : ℕ → ℤ) : Prop := ∀ n : ℕ, |(a n : ℝ)| ≤ n.divisors.card * √n

def CuspFormCondition_2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    QExpansionCoeffCondition f a → DivisorsCardCondition a → modularGroupOut f ≤ C * (M : ℝ) ^ (1 + δ)

def WeierstrassCurvePrimeCondition : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), p.Prime →
    (¬ (p : ℤ) ∣ W.Δ → cardZMod W p ^ 2 ≤ 4 * p) ∧
    ((p : ℤ) ∣ W.Δ → cardZMod W p ^ 2 = if (p : ℤ) ∣ W.c₄ then 0 else 1)

def WeierstrassCurveCondition : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ), PrimeCardZModCondition W a → DivisorsCardCondition a

def CorollariesCondition_259 : Prop := WeierstrassCurvePrimeCondition → WeierstrassCurveCondition

def WeierstrassCurveIsGloballyMinimal : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
    PrimeCardZModCondition W (W.baseChange ℚ).LFunction

def WeierstrassCurveCuspFormCondition : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), W.Δ ≠ 0 →
    PrimeCardZModCondition W a → QExpansionCoeffCondition f a → corollariesInProof_3 W ∣ M

def CorollariesCondition_270 : Prop :=
  WeierstrassCurveIsGloballyMinimal → WeierstrassCurveCondition → WeierstrassCurveCuspFormCondition → WeierstrassCurvePeriodPairCondition_5 → CuspFormPeriodPairCondition →
    CuspFormCondition_2 → WeierstrassCurvePeriodPairCondition_4 → WeierstrassCurveIsGloballyMinimal_3 → WeierstrassCurvePeriodPairCondition_10

def CuspFormAnalyticOnNhdCondition : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → QExpansionCoeffCondition f a →
    AnalyticOnNhd ℂ (corollariesInProof_64 a) (Metric.ball 0 1) ∧
    (∀ (σ : SL(2, ℤ)) (τ : ℍ), HasDerivAt (fun z : ℂ => periodicQParam a (σ • ofComplex z))
      (2 * π * Complex.I * ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ) τ) ∧
    (∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ,
      periodicQParam a (γ • τ) - periodicQParam a τ = periodicQParam a (γ • τ') - periodicQParam a τ') ∧
    ∀ σ : SL(2, ℤ), ∃ l : ℂ, Filter.Tendsto (fun τ : ℍ => periodicQParam a (σ • τ)) atImInfty (nhds l)

open scoped Classical in
noncomputable def latticeDerivWeierstrassP (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  if z ∈ L.lattice then 0
  else -2 / (L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃)

def WeierstrassCurvePeriodPairCondition_6 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (a : ℕ → ℤ), W.Δ ≠ 0 →
    CorollariesCondition_2 (W.map (Int.castRingHom ℂ)) L → PrimeCardZModCondition W a →
      ∃ b : ℕ → ℤ, ∀ᶠ q in nhds (0 : ℂ),
        HasSum (fun n : ℕ => (b n : ℂ) * q ^ n) (latticeDerivWeierstrassP (W.map (Int.castRingHom ℂ)) L (corollariesInProof_64 a q))

def WeierstrassCurveCuspFormCondition_3 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    PrimeCardZModCondition W a → QExpansionCoeffCondition f a → ∃ m : ℕ, 1 ≤ m ∧ m ≤ 60 ∧
      ∀ γ ∈ Gamma0 M, ∃ γ' ∈ Gamma1 M, ∀ τ : ℍ,
        m * (periodicQParam a (γ • τ) - periodicQParam a τ) = periodicQParam a (γ' • τ) - periodicQParam a τ

end Corollaries
