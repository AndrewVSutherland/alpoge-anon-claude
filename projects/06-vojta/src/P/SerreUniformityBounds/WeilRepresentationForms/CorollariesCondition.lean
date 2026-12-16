module
public import P.EllipticGaloisImages.LargeImageFrames.ModularFormCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def CorollariesCondition_12 : Prop := ∀ n : ℕ, n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → ∃ κ, ZMODIsCoprimeCondition n κ

def NumberFieldIdealSheafDataCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∃ ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ, SubringZModCondition ρ

def PrimeZModCondition_6 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ →
      (∀ (γ : SL(2, ℤ)) (τ : ℍ) (x : Fin 3 → ZMod p), ((fun τ => dualInProof κ s τ x) ∣[(k : ℤ)] γ) τ =
        zMod_13 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (dualInProof κ s τ) x) ∧
      ∀ x : Fin 3 → ZMod p, ∃ (a b : ℕ → ℤ), (∀ τ : ℍ,
        HasSum (fun m => (a m : ℂ) * Function.Periodic.qParam p τ ^ m) (dualInProof κ s τ x) ∧
        HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam p τ ^ m)
          (expInProof_4 κ τ x / Function.Periodic.qParam (24 * p) τ ^ n)) ∧
        b 0 = ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def SubringModularFormCondition : Prop :=
  ∀ (A : Subring ℂ) (m a : ℕ) (g : ModularForm 𝒮ℒ (12 * m : ℕ)), (∀ i, (qExpansion 1 g).coeff i ∈ A) →
    (∀ i < a, (qExpansion 1 g).coeff i = 0) → ∃ c : ℕ → ℂ, (∀ i, c i ∈ A) ∧ (∀ i < a, c i = 0) ∧
      c a = (qExpansion 1 g).coeff a ∧ (∀ i, m < i → c i = 0) ∧ ∀ τ, g τ =
        ∑ i ∈ Finset.range (m + 1), c i * ModularForm.discriminant τ ^ i * ModularForm.E₄ τ ^ (3 * (m - i))

def ArithmeticCondition_13 : Prop :=
  ∀ (N m : ℕ) (g : ModularForm (Gamma N) (12 * m : ℕ)) (L : Subfield ℂ) (v : AbsoluteValue L ℝ) (τ : ℍ)
    (μ : ℂ) (c D : L), 1 ≤ N → IsNonarchimedean v → μ ≠ 0 → (c : ℂ) = μ ^ 12 * ModularForm.E₄ τ ^ 3 →
    (D : ℂ) = μ ^ 12 * ModularForm.discriminant τ →
    (∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ a : L,
      (qExpansion N ((g : ℍ → ℂ) ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = a ∧ v a ≤ 1) →
      (∀ y : L, (y : ℂ) = μ ^ (12 * m) * g τ → v y ≤ max (v c) (v D) ^ m) ∧
      (v D < v c → (∀ γ : SL(2, ℤ), ∃ (r : ℕ) (a : L), v a = 1 ∧
        (qExpansion N ((g : ℍ → ℂ) ∣[((12 * m : ℕ) : ℤ)] γ)).coeff r = a ∧
        ∀ i < r, (qExpansion N ((g : ℍ → ℂ) ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = 0) → g τ ≠ 0)

def ArithmeticConditionCondition_17 : Prop := SubringModularFormCondition → ArithmeticCondition_13

def ModularFormGammaCondition : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i (γ : SL(2, ℤ)), (g i : ℍ → ℂ) ∣[(k i : ℤ)] γ ∈
      Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∀ (c₄ c₆ : ℂ) (τ τ' : ℍ) (μ μ' : ℂ), ModularFormCondition c₄ c₆ τ μ → ModularFormCondition (σ c₄) (σ c₆) τ' μ' →
      ∃ γ : SL(2, ℤ), ∀ i, σ (μ ^ k i * g i τ) = μ' ^ k i * ((g (u i) : ℍ → ℂ) ∣[(k i : ℤ)] γ) τ'

def PrimeZModCondition_11 : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime], 3 ≤ k → ∃ g : (Fin 2 → ZMod p) → ModularForm (Gamma p) k,
    (∀ a τ, (2 * π * Complex.I) ^ k * g a τ = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) ∧
    ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t → ∀ a m,
      σ ((qExpansion p (g a)).coeff m) = (qExpansion p (g ![a 0, t * a 1])).coeff m

def ModularGroupMaxCondition : Prop :=
  ∀ c₄ c₆ : ℂ, c₄ ^ 3 ≠ c₆ ^ 2 → ∃ τ μ, τ ∈ ModularGroup.fd ∧ ModularFormCondition c₄ c₆ τ μ ∧
    ‖μ‖ ^ 12 ≤ 10 ^ 10 * max (‖c₄‖ ^ 3) (‖c₆‖ ^ 2) ∧
    log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) ≤ 7 * τ.im + 100

def NumberFieldWeierstrassCurveCondition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → CorollariesCondition_3 p n s k →
    ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → ModularFormCondition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), InjectiveRangeCondition W p e ∧ (∀ x, ι (f x) = μ ^ k * dualInProof κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, pointsAlgebraicClosure W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = zMod_13 ρ g (fun y => ι (f y)) x

def CorollariesCondition_18 : Prop :=
  ModularFormGammaCondition → PrimeZModCondition_11 → PrimeZModCondition_6 → WeierstrassCurvePeriodPairCondition_2 → FInProof_2 → NumberFieldWeierstrassCurveCondition_3

def PrimeAddCharCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K) (s : Finset (ZMod p × ZMod p))
    (c : ZMod p × ZMod p → K), ψ ≠ 1 → (s.card + 1) ^ 2 ^ s.card < p →
    (∀ t : ZMod p, ∑ z ∈ s, c z * ψ (z.1 * t ^ 2 + z.2 * t) = 0) → ∀ z ∈ s, c z = 0

def PrimeAddCharCondition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → corollariesInProof_4 ≤ p →
    TraceZModCondition J → s ⊆ zMod_21 J → s.Nonempty → (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) →
    V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) → Z.card ≤ 200 →
    (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def CorollariesCondition_41 : Prop := PrimeAddCharCondition → PrimeAddCharCondition_3

def PrimeZModCondition_16 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F)
    (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)), corollariesInProof_4 ≤ p → CorollariesCondition_3 p n s k →
    ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → TraceZModCondition J →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → zMod_28 ρ J (expInProof_4 κ τ) ≠ 0

def ArithmeticConditionCondition_24 : Prop := PrimeAddCharCondition_3 → PrimeZModCondition_6 → ArithmeticCondition_13 → PrimeZModCondition_16

def NumberFieldWeierstrassCurveCondition_57 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → 2 * finrank ℚ F + 1 < p →
    CorollariesCondition_9 W p → w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * vAdd w (jInv W) ≤ 12 * vAdd w (p : F)

def CorollariesCondition_90 : Prop :=
  AbsoluteValueWeierstrassCurve → WeierstrassCurveVariableChange → FInProof_2 → NumberFieldWeierstrassCurveCondition_3 → CorollariesCondition_12 → NumberFieldIdealSheafDataCondition →
    ModularGroupMaxCondition → NumberFieldWeierstrassCurveCondition_57

def PrimeQuadraticFormCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p)) (A B : ℕ) (s : ℤˣ),
    Q.Anisotropic → 1 ≤ A → A ≤ B → 4 * B < p →
      (((((Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B) ×ˢ (Finset.Icc (-A : ℤ) A ×ˢ
        Finset.Icc (-B : ℤ) B)).filter fun z => Q ![z.1.1, z.1.2] = (s : ℤ) * Q ![z.2.1, z.2.2]).card : ℕ) : ℝ)
        ≤ 10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2

noncomputable def zModExp_2 {p : ℕ} (c : ZMod 48) (τ : ℍ) (x : ZMod p) : ℂ :=
  ∑' m : ℤ, if (m : ZMod 48) = c ∧ (m : ZMod p) = x then
    Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0

noncomputable def starRingEndInProof_2 {p : ℕ} [Fact p.Prime] (φ : ZMod p → ℂ) (a b : ZMod p) : ℂ :=
  ∑ x, φ (x + a) * (starRingEnd ℂ) (φ x) * zModStdAddChar_4 (-(2 * x + a) * b)

def PrimeZModCondition_10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), 5 ≤ p → SubringZModCondition ρ →
    ∀ (g : SL(2, ZMod p)) (φ φ' : ZMod p → ℂ), p * ‖star φ' ⬝ᵥ (ρ g *ᵥ φ)‖ ^ 2 ≤ ∑ v : Fin 2 → ZMod p,
      ‖starRingEndInProof_2 φ (v 1) (v 0)‖ * ‖starRingEndInProof_2 φ' ((g.1 *ᵥ v) 1) ((g.1 *ᵥ v) 0)‖

def PrimeZModCondition_8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ), corollariesInProof_4 ≤ p → τ ∈ ModularGroup.fd →
    (∑ x : ZMod p, ‖zModExp_2 c τ x‖) ^ 2 ≤
      100 * (1 + √(p / τ.im)) * ∑ x : ZMod p, ‖zModExp_2 c τ x‖ ^ 2 ∧
    (τ.im ≤ (p : ℝ) ^ (9 / 10 : ℝ) → ∀ a b : ZMod p,
      ‖starRingEndInProof_2 (zModExp_2 c τ) a b‖ ≤ (∑ x : ZMod p, ‖zModExp_2 c τ x‖ ^ 2) / (p : ℝ) ^ 9 ∨
        ∃ a' b' : ℤ, a = 48 * a' ∧ 2 * b = b' ∧ |(a' : ℝ)| ≤ log p * √(p / τ.im) ∧
          |(b' : ℝ)| ≤ 100 * log p * √(p * τ.im))

def PrimeZModCondition_35 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ), corollariesInProof_4 ≤ p →
    n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → ρ (-1) * ρ (-1) = 1 →
    zMod_13 ρ (-1) (expInProof_4 κ τ) = expInProof_4 κ τ → TraceZModCondition J → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → zMod_28 ρ J (expInProof_4 κ τ) ≠ 0

def CorollariesCondition_23 : Prop := PrimeQuadraticFormCondition → PrimeZModCondition_10 → PrimeZModCondition_8 → PrimeZModCondition_35

def NumberFieldIsCyclotomicExtension {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p k : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (y : L),
    IsCyclotomicExtension {p} F L ∧ y ≠ 0 ∧
    (∀ w : HeightOneSpectrum (𝓞 L), 3 * min 0 (vAdd w (algebraMap F L (jInv W))) -
      144 * vAdd w (p : L) ≤ vAdd w (y ^ 24 / algebraMap F L W.Δ ^ (2 * k))) ∧
    ∀ σ : L →+* ℂ, ‖σ (y ^ 24 / algebraMap F L W.Δ ^ (2 * k))‖ ≤
      (p : ℝ) ^ 300 * max 1 ‖σ (algebraMap F L (jInv W))‖ ^ 3

def NumberFieldWeierstrassCurveCondition_142 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    corollariesInProof_4 ≤ p → 2 * finrank ℚ F + 1 < p → CorollariesCondition_9 W p →
      ht (jInv W) ≤ log p ^ 21 ∨ NumberFieldIsCyclotomicExtension W p (if p % 3 = 2 then 2 else 10)

def ArithmeticConditionCondition_18 : Prop :=
  CorollariesCondition_12 → NumberFieldIdealSheafDataCondition → PrimeZModCondition_6 → ArithmeticCondition_13 → ModularFormGammaCondition → ModularGroupMaxCondition →
    NumberFieldWeierstrassCurveCondition_3 → PrimeZModCondition_16 → NumberFieldWeierstrassCurveCondition_57 → PrimeZModCondition_35 → NumberFieldWeierstrassCurveCondition_142

def NumberFieldWeierstrassCurveCondition_97 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    CorollariesCondition_9 W p → heightOneSpectrumValuation_3 (jInv W) ≤ 1 / p * ht (jInv W) + log p ∧
      (p % 3 = 1 → ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (6 * p : F) = 1 →
        0 ≤ vAdd w (jInv W) → 3 ∣ vAdd w W.Δ)

def CorollariesCondition_67 : Prop :=
  NumberFieldWeierstrassCurveCondition_6 → FInProof_2 → WeierstrassCurveVariableChange → NumberFieldWeierstrassCurveCondition_3 → CorollariesCondition_12 → NumberFieldIdealSheafDataCondition →
    ModularGroupMaxCondition → NumberFieldWeierstrassCurveCondition_97

def CorollariesCondition_44 : Prop := NumberFieldWeierstrassCurveCondition_142 → NumberFieldWeierstrassCurveCondition_97 → NumberFieldWeierstrassCurveCondition_7

def CorollariesCondition_36 : Prop := NumberFieldWeierstrassCurveCondition_7 → RelativeInequalityAtNumberField_2 ∧ RelativeInequalityAtNumberField

end Corollaries
