module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.NumberFieldWeierstrassCurveCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def TraceDetCondition {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  J.trace = 0 ∧ J.det ≠ 0 ∧ ∃ a : ZMod p, a ^ 2 + J.det = 0

noncomputable def castPosOut_3 (p : ℕ) [Fact p.Prime] : {x : ℝ // 0 < x} :=
  ⟨p, Nat.cast_pos.mpr (Fact.out : p.Prime).pos⟩

noncomputable def invPosCastPos (p : ℕ) [Fact p.Prime] : {x : ℝ // 0 < x} :=
  ⟨(p : ℝ)⁻¹, inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)⟩

noncomputable def matrixModularForm {p : ℕ} [Fact p.Prime] (τ : ℍ) (a : Fin 2 → ZMod p) : ℂ :=
  if a 0 = 0 then
    ModularForm.discriminant τ / ((p : ℂ) ^ 12 * ModularForm.discriminant (castPosOut_3 p • τ))
  else
    ModularForm.discriminant τ /
      ModularForm.discriminant (invPosCastPos p • ((((a 1 / a 0).val : ℕ) : ℝ) +ᵥ τ))

def AddOrderOfAddSubgroupCondition {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → AlgebraMapCarrier W) : Prop :=
  (∀ i, addOrderOf (T i) = p) ∧ T 1 ∉ AddSubgroup.zmultiples (T 0) ∧
    ∀ σ i, ∃ j, pointsAlgebraicClosure W σ (T i) ∈ AddSubgroup.zmultiples (T j)

def AlgebraMapAlgebraicClosureCondition_2 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → AlgebraMapCarrier W) (x y : F) : Prop :=
  algebraMap F (AlgebraicClosure F) x = icoTwoCubic _ p (T 0) + icoTwoCubic _ p (T 1) ∧
    algebraMap F (AlgebraicClosure F) y = icoTwoCubic _ p (T 0) * icoTwoCubic _ p (T 1)

def NumberFieldWeierstrassCurveCondition_92 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : Fin 2 → AlgebraMapCarrier W), W.Δ ≠ 0 → p.Prime → 5 ≤ p → AddOrderOfAddSubgroupCondition W p T →
      ∃ x y : F, AlgebraMapAlgebraicClosureCondition_2 W p T x y

def NumberFieldWeierstrassCurveCondition_81 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → CorollariesCondition_3 p n s k →
    ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → ModularFormCondition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), InjectiveRangeCondition W p e ∧ (∀ x, ι (f x) = μ ^ k * dualInProof κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, pointsAlgebraicClosure W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = zMod_13 ρ g (fun y => ι (f y)) x) ∧
        ∀ a, a ≠ 0 → ι (icoTwoCubic _ p (e a)) = matrixModularForm τ a

def CorollariesCondition_173 : Prop :=
  ModularFormGammaCondition → PrimeZModCondition_11 → PrimeZModCondition_6 → WeierstrassCurvePeriodPairCondition_2 → FInProof_2 → PeriodPairLatticeCondition_5 →
    NumberFieldWeierstrassCurveCondition_81

def NumberFieldWeierstrassCurveCondition_108 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (T : Fin 2 → AlgebraMapCarrier W), W.Δ ≠ 0 → corollariesInProof_4 ≤ p → CorollariesCondition_3 p n s k →
    ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → AddOrderOfAddSubgroupCondition W p T →
      NumberFieldIsCyclotomicExtension W p k ∨ ∀ (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ),
        ModularFormCondition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
        ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p),
          c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ᵥ* J = c • a ∧ b ᵥ* J = -c • b ∧
          ι (icoTwoCubic _ p (T 0)) = matrixModularForm τ a ∧ ι (icoTwoCubic _ p (T 1)) = matrixModularForm τ b ∧
          zMod_28 ρ J (expInProof_4 κ τ) = 0

def ArithmeticConditionCondition_126 : Prop :=
  PrimeZModCondition_6 → ArithmeticCondition_13 → ModularFormGammaCondition → ModularGroupMaxCondition → NumberFieldWeierstrassCurveCondition_81 → NumberFieldWeierstrassCurveCondition_108

def PrimeAddCharCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p))
    (ν : ZMod p) (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → corollariesInProof_4 ≤ p →
    TraceDetCondition J → J 1 0 ≠ 0 → s ⊆ zMod_21 J → s.Nonempty →
    (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) → V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) →
    Z.card ≤ 200 → (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def CorollariesCondition_366 : Prop := PrimeAddCharCondition → PrimeAddCharCondition_4

def PrimeZModCondition_41 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p) (F : Type) [Field F]
    [NumberField F] (W : WeierstrassCurve F) (φ : F →+* ℂ) (τ : ℍ) (μ : ℂ) (x y : F)
    (w : HeightOneSpectrum (𝓞 F)), corollariesInProof_4 ≤ p → CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ →
    SubringZModCondition ρ → W.Δ ≠ 0 → c ≠ 0 → a ≠ 0 → b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b →
    ModularFormCondition (φ W.c₄) (φ W.c₆) τ μ → φ x = matrixModularForm τ a + matrixModularForm τ b →
    φ y = matrixModularForm τ a * matrixModularForm τ b → 1 < w.valuation F (jInv W) → w.valuation F (p : F) = 1 →
    w.valuation F x < 1 → w.valuation F y < 1 → zMod_28 ρ J (expInProof_4 κ τ) ≠ 0

def ArithmeticConditionCondition_129 : Prop :=
  PrimeAddCharCondition_4 → PrimeZModCondition_6 → ArithmeticCondition_13 → WeierstrassCurvePeriodPairCondition_2 → PeriodPairLatticeCondition_5 → AbsoluteValueWeierstrassCurve_3 →
    PrimeZModCondition_41

def NumberFieldWeierstrassCurveCondition_95 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → AlgebraMapCarrier W)
    (x y : F) (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → 2 * finrank ℚ F + 1 < p →
    AddOrderOfAddSubgroupCondition W p T → AlgebraMapAlgebraicClosureCondition_2 W p T x y → 1 < w.valuation F (jInv W) →
    w.valuation F (p : F) < 1 → -((p : ℤ) ^ 2 - 1) * vAdd w (jInv W) ≤ 12 * vAdd w (p : F) ∨
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)

def PrimeQuadraticFormCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p)) (A B : ℕ) (s : ℤˣ),
    (∀ v, (∀ u, QuadraticMap.polar Q v u = 0) → v = 0) → Q ![0, 1] ≠ 0 → 1 ≤ A → A ≤ B →
    4 * B < p →
      (((((Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B) ×ˢ (Finset.Icc (-A : ℤ) A ×ˢ
        Finset.Icc (-B : ℤ) B)).filter fun z => Q ![z.1.1, z.1.2] = (s : ℤ) * Q ![z.2.1, z.2.2]).card : ℕ) : ℝ)
        ≤ 10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2

def PrimeZModCondition_54 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) (c : ZMod p) (τ : ℍ),
    corollariesInProof_4 ≤ p → n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ →
    ρ (-1) * ρ (-1) = 1 → zMod_13 ρ (-1) (expInProof_4 κ τ) = expInProof_4 κ τ → c ≠ 0 → a ≠ 0 →
    b ≠ 0 → a ᵥ* J = c • a → b ᵥ* J = -c • b → a 0 ≠ 0 → b 0 ≠ 0 → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → zMod_28 ρ J (expInProof_4 κ τ) ≠ 0

def CorollariesCondition_326 : Prop :=
  PrimeQuadraticFormCondition_2 → PrimeZModCondition_10 → PrimeZModCondition_8 → PrimeZModCondition_54

def PrimeModularGroupCondition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (c₄ c₆ μ : ℂ), 5 ≤ p → τ ∈ ModularGroup.fd → ModularFormCondition c₄ c₆ τ μ →
    c₄ ^ 3 ≠ c₆ ^ 2 → ((p : ℝ) - 1) * (log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) - 10) ≤
      log ‖matrixModularForm τ (![0, 1] : Fin 2 → ZMod p)‖ + 20 * log p

def PrimeZModCondition_47 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (c₄ c₆ μ : ℂ) (a : Fin 2 → ZMod p), 5 ≤ p →
    τ ∈ ModularGroup.fd → ModularFormCondition c₄ c₆ τ μ → c₄ ^ 3 ≠ c₆ ^ 2 → a ≠ 0 →
      -log (max 1 ‖1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2)‖) - 24 * log p - 1000 ≤ log ‖matrixModularForm τ a‖

def NumberFieldFinrankCondition_144 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → AlgebraMapCarrier W)
    (x y : F), W.Δ ≠ 0 → p.Prime → corollariesInProof_4 ≤ p → AddOrderOfAddSubgroupCondition W p T →
    AlgebraMapAlgebraicClosureCondition_2 W p T x y →
    (∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv W) → w.valuation F (p : F) = 1 →
      ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)) →
    (∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv W) → w.valuation F (p : F) < 1 →
      -((p : ℤ) ^ 2 - 1) * vAdd w (jInv W) ≤ 12 * vAdd w (p : F) ∨
        ¬ (w.valuation F x < 1 ∧ w.valuation F y < 1)) →
    (∀ (φ : F →+* ℂ) (r : ℂ), r ^ 2 - φ x * r + φ y = 0 →
      -log (max 1 ‖φ (jInv W)‖) - 24 * log p - 1000 ≤ log ‖r‖) →
    (∀ φ : F →+* ℂ, log (max 1 ‖φ (jInv W)‖) ≤ 8 * log p ^ 20 ∨ ∃ r : ℂ, r ^ 2 - φ x * r + φ y = 0 ∧
      ((p : ℝ) - 1) * (log (max 1 ‖φ (jInv W)‖) - 10) ≤ log ‖r‖ + 20 * log p) →
      ht (jInv W) ≤ log p ^ 21

def ArithmeticCurvesCondition : Prop := NumberFieldWeierstrassCurveCondition_6 → NumberFieldFinrankCondition_144

def CorollariesCondition_310 : Prop :=
  CorollariesCondition_12 → NumberFieldIdealSheafDataCondition → PrimeZModCondition_6 → ModularGroupMaxCondition → NumberFieldWeierstrassCurveCondition_92 → NumberFieldWeierstrassCurveCondition_108 →
    PrimeZModCondition_41 → NumberFieldWeierstrassCurveCondition_95 → PrimeZModCondition_54 → PrimeModularGroupCondition_3 →
    PrimeZModCondition_47 → NumberFieldFinrankCondition_144 → NumberFieldWeierstrassCurveCondition_27

end Corollaries
