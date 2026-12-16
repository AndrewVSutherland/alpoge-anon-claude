module
public import P.SerreUniformityBounds.ThetaSeriesBounds.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def elimCexp_2 (L : PeriodPair) (p : ℕ) (a : Fin 2 → ZMod p) : ℂ :=
  (((a 0).val : ℂ) * L.ω₁ + ((a 1).val : ℂ) * L.ω₂) / p

def PeriodPairModularFormCondition : Prop :=
  ∀ (τ : ℍ) (μ : ℂ) (L : PeriodPair), μ ≠ 0 → L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ →
    L.g₂ = μ ^ 4 * ModularForm.E₄ τ / 12 ∧ L.g₃ = μ ^ 6 * ModularForm.E₆ τ / 216

def WeierstrassCurvePrimeCondition_4 : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (a : Fin 2 → ZMod p) (X : ℕ → ℂ), 3 ≤ p → ModularFormCondition W.c₄ W.c₆ τ μ → L.ω₁ = 2 * π / μ * τ →
    L.ω₂ = 2 * π / μ → a ≠ 0 →
    (∀ k ∈ Finset.Ico 1 p, X k = L.weierstrassP (elimCexp_2 L p (k • a)) - W.b₂ / 12) →
      (∏ k ∈ Finset.Ico 1 p, twoCubic W (X k)) ^ 2 / W.Δ ^ (p - 1) = matrixModularForm τ a

def CorollariesCondition_277 : Prop := PeriodPairLatticeCondition_5 → PeriodPairModularFormCondition → WeierstrassCurvePrimeCondition_4

def NumberFieldWeierstrassCurveCondition_122 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (L : PeriodPair), W.Δ ≠ 0 → 3 ≤ p →
    ModularFormCondition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → L.ω₁ = 2 * π / μ * τ →
    L.ω₂ = 2 * π / μ → ∃ e, InjectiveRangeCondition W p e ∧ ∀ a, a ≠ 0 →
      ι ((e a).xRep 0) = L.weierstrassP (elimCexp_2 L p a) - ι (algebraMap F _ W.b₂) / 12 ∧
        L.derivWeierstrassP (elimCexp_2 L p a) ≠ 0

def CorollariesCondition_544 : Prop := FInProof_2 → WeierstrassCurvePeriodPairCondition_2 → PeriodPairModularFormCondition → NumberFieldWeierstrassCurveCondition_122

def CorollariesCondition_649 : Prop :=
  ∀ (K : Type) [Field K] (ι : K →+* ℂ) (σ : K ≃+* K), ∃ σ' : ℂ ≃+* ℂ, ∀ x, σ' (ι x) = ι (σ x)

def IsAlgClosedCondition_6 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι : K →+* ℂ) (w : ℂ) (S : Finset ℂ),
    (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ w ∈ S) → ∃ y, ι y = w

def CorollariesCondition_567 : Prop := CorollariesCondition_649 → IsAlgClosedCondition_6

def PrimeZModCondition_15 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ →
      ∃ g : (Fin 3 → ZMod p) → ModularForm (Gamma p) k, (∀ x τ, g x τ = dualInProof κ s τ x) ∧
        ∀ x m, ∃ c : ℤ, (qExpansion p (g x)).coeff m = c

def ArithmeticVariantsCondition_10 : Prop := PrimeZModCondition_6 → PrimeZModCondition_15

def PrimePeriodPairCondition_13 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (g₃ : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3) (zMod_276 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5),
    3 ≤ p → μ ≠ 0 → L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ →
    (∀ a τ', (2 * π * Complex.I) ^ 3 * g₃ a τ' = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand 3 v τ' else 0) →
    (∀ a τ', (2 * π * Complex.I) ^ 5 * zMod_276 a τ' = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand 5 v τ' else 0) →
      (∀ a (γ : SL(2, ℤ)), (g₃ a : ℍ → ℂ) ∣[(3 : ℤ)] γ =
        g₃ (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      (∀ a (γ : SL(2, ℤ)), (zMod_276 a : ℍ → ℂ) ∣[(5 : ℤ)] γ =
        zMod_276 (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      ∀ a, a ≠ 0 →
        L.derivWeierstrassP (elimCexp_2 L p a) = 2 * Complex.I * p ^ 3 * μ ^ 3 * g₃ a τ ∧
          L.weierstrassP (elimCexp_2 L p a) * g₃ a τ = -(p ^ 2 * μ ^ 2 * zMod_276 a τ)

def NumberFieldWeierstrassCurveCondition_137 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → CorollariesCondition_3 p n s k →
    ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → ModularFormCondition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), InjectiveRangeCondition W p e ∧ (∀ x, ι (f x) = μ ^ k * dualInProof κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, pointsAlgebraicClosure W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = zMod_13 ρ g (fun y => ι (f y)) x) ∧
        ∀ L : PeriodPair, L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ → ∀ a, a ≠ 0 →
          ι ((e a).xRep 0) = L.weierstrassP (elimCexp_2 L p a) - ι (algebraMap F _ W.b₂) / 12

def CorollariesCondition_610 : Prop :=
  ModularFormGammaCondition → PrimeZModCondition_11 → PrimeZModCondition_6 → PrimeZModCondition_15 → NumberFieldWeierstrassCurveCondition_122 →
    CorollariesCondition_649 → IsAlgClosedCondition_6 → PrimePeriodPairCondition_13 → NumberFieldWeierstrassCurveCondition_137

def CorollariesCondition_457 : Prop :=
  ModularFormGammaCondition → PrimeZModCondition_11 → PrimeZModCondition_6 → WeierstrassCurvePeriodPairCondition_2 → FInProof_2 → NumberFieldWeierstrassCurveCondition_137

def CorollariesCondition_446 : Prop :=
  NumberFieldWeierstrassCurveCondition_137 → WeierstrassCurvePrimeCondition_4 → NumberFieldWeierstrassCurveCondition_81

def CorollariesCondition_332 : Prop := NumberFieldWeierstrassCurveCondition_137 → NumberFieldWeierstrassCurveCondition_3

def CorollariesCondition_279 : Prop :=
  CorollariesCondition_457 → CorollariesCondition_277 → PeriodPairModularFormCondition → CorollariesCondition_446 →
    CorollariesCondition_173

end Corollaries
