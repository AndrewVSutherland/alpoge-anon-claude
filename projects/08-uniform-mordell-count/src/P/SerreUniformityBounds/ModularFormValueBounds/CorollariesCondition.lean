module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.CorollariesCondition4
public import P.SerreUniformityBounds.ThetaSeriesBounds.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def NumberFieldWeierstrassCurveCondition_140 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W)
    (f : (Fin 3 → ZMod p) → AlgebraicClosure F) (ζ : AlgebraicClosure F)
    (H : Subgroup SL(2, ZMod p)) (x : Fin 3 → ZMod p),
    W.Δ ≠ 0 → corollariesInProof_4 ≤ p → CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ →
    ModularFormCondition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → InjectiveRangeCondition W p e →
    (∀ x, ι (f x) = μ ^ k * dualInProof κ s τ x) → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)), σ ζ = ζ ^ t.val ∧
      (∀ a, pointsAlgebraicClosure W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
      ∀ x, ι (σ (f x)) = zMod_13 ρ g (fun y => ι (f y)) x) →
    (∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p)),
      (∀ a, pointsAlgebraicClosure W σ (e a) = e (a ᵥ* g.1)) → g ∈ H) →
    zMod_80 ρ H (expInProof_4 κ τ) x ≠ 0 → NumberFieldIsCyclotomicExtension W p k

def ArithmeticConditionCondition_81 : Prop :=
  PrimeZModCondition_6 → ArithmeticCondition_13 → ModularFormGammaCondition → ModularGroupMaxCondition → NumberFieldWeierstrassCurveCondition_140

def CorollariesCondition_374 : Prop := NumberFieldWeierstrassCurveCondition_81 → NumberFieldWeierstrassCurveCondition_140 → NumberFieldWeierstrassCurveCondition_108

end Corollaries
