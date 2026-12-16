module
public import P.SerreUniformityBounds.ModularFormValueBounds.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def zMod_56 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ S, zMod_13 ρ g φ

def AlgebraMapZModCondition {F : Type} [Field F] (W : WeierstrassCurve F) (p s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    {L : Type} [Field L] [Algebra F L] (z : (Fin 3 → ZMod p) → L) : Prop :=
  ∃ (ι : L →+* ℂ) (τ : ℍ) (μ : ℂ), ModularFormCondition (ι (algebraMap F L W.c₄)) (ι (algebraMap F L W.c₆)) τ μ ∧
    ∀ x, ι (z x) = μ ^ k * zMod_56 ρ S (dualInProof κ s τ) x

def NumberFieldPrimeCondition_24 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (ι : AlgebraicClosure F →+* ℂ) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
    (ζ : AlgebraicClosure F), SubringZModCondition ρ → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ → ∃ g ∈ H, ∀ x,
      ι (σ (f x)) = zMod_13 ρ g (fun y => ι (f y)) x) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (complexInProof_27 : L →+* ℂ)
        (z : (Fin 3 → ZMod p) → L), IsCyclotomicExtension {p} F L ∧
        (∀ a : F, complexInProof_27 (algebraMap F L a) = ι (algebraMap F _ a)) ∧
        ∀ x, complexInProof_27 (z x) = zMod_56 ρ (Finset.univ.filter (· ∈ H)) (fun y => ι (f y)) x

def PrimeZModCondition_58 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (x : Fin 3 → ZMod p), 20 ≤ p → CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ →
    SubringZModCondition ρ → ∃ g : ModularForm (Gamma p) ((12 * 3 : ℕ) : ℤ),
      (∀ τ, g τ = (p : ℂ) ^ 144 * zMod_56 ρ S (expInProof_4 κ τ) x ^ 24) ∧
      ∀ (γ : SL(2, ℤ)) (i : ℕ), (qExpansion p ((g : ℍ → ℂ) ∣[((12 * 3 : ℕ) : ℤ)] γ)).coeff i ∈ subringInProof_6 p

def ArithmeticVariantsCondition_96 : Prop := PrimeZModCondition_6 → PrimeZModCondition_15 → PrimeZModCondition_58

def NumberFieldWeierstrassCurveCondition_144 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 → 20 ≤ p →
    CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → IsCyclotomicExtension {p} F L →
    AlgebraMapZModCondition W p s k κ ρ S z → ∀ (w : HeightOneSpectrum (𝓞 L)) (x : Fin 3 → ZMod p),
      3 * min 0 (vAdd w (algebraMap F L (jInv W))) - 144 * vAdd w (p : L) ≤
        vAdd w (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))

def ArithmeticConditionCondition_73 : Prop := ArithmeticCondition_13 → PrimeZModCondition_58 → NumberFieldWeierstrassCurveCondition_144

def NumberFieldWeierstrassCurveCondition_139 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (L : Type) [Field L] [NumberField L] [Algebra F L] (z : (Fin 3 → ZMod p) → L), W.Δ ≠ 0 →
    corollariesInProof_4 ≤ p → CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → AlgebraMapZModCondition W p s k κ ρ S z →
      ∀ (σ : L →+* ℂ) (x : Fin 3 → ZMod p), ‖σ (z x ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
        (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (jInv W))‖ ^ 3

def ArithmeticVariantsCondition_90 : Prop :=
  PrimeZModCondition_6 → ModularFormGammaCondition → ModularGroupMaxCondition → PrimeZModCondition_15 → IsAlgebraicCondition_3 → PrimeZModCondition_17 →
    PrimeModularGroupCondition_2 → ModularGroupMaxCondition_2 → NumberFieldWeierstrassCurveCondition_139

def NumberFieldWeierstrassCurveCondition_102 : Prop :=
  PrimeZModCondition_6 → ArithmeticCondition_13 → ModularFormGammaCondition → ModularGroupMaxCondition →
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (H : Subgroup SL(2, ZMod p))
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
    (ζ : AlgebraicClosure F), W.Δ ≠ 0 → corollariesInProof_4 ≤ p → CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ →
    ModularFormCondition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
    (∀ x, ι (f x) = μ ^ k * dualInProof κ s τ x) → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, σ ζ = ζ → ∃ g ∈ H, ∀ x,
      ι (σ (f x)) = zMod_13 ρ g (fun y => ι (f y)) x) →
    zMod_56 ρ (Finset.univ.filter (· ∈ H)) (expInProof_4 κ τ) ≠ 0 → NumberFieldIsCyclotomicExtension W p k

def ArithmeticVariantsCondition_87 : Prop :=
  NumberFieldPrimeCondition_24 → ArithmeticVariantsCondition_96 → ArithmeticConditionCondition_73 → ArithmeticVariantsCondition_90 → ArithmeticVariantsCondition_10 →
    IsAlgebraicCondition_3 → PrimeZModCondition_17 → PrimeModularGroupCondition_2 → ModularGroupMaxCondition_2 → NumberFieldWeierstrassCurveCondition_102

end Arithmetic.Variants.ModularFormHeights
