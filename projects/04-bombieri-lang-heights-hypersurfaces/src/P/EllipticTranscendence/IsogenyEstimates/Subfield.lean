import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion
import P.EllipticTranscendence.IsogenyEstimates.HeightDistinct

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.G

open NumberField IsDedekindDomain

noncomputable section

def NumberFieldHeightCondition_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight₁ x = (Module.finrank ℚ F : ℝ) * affineHeightImpl x

def CharZeroAffineHeightCondition_3 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [CharZero E] [CharZero F] (φ : E →+* F) (x : E),
    affineHeightImpl (φ x) = affineHeightImpl x

def NumberFieldHeightCondition_15 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (ι : Type) [Fintype ι] (v : ι → E), v ≠ 0 →
    Height.logHeight (fun i => φ (v i)) / (Module.finrank ℚ F : ℝ) =
      Height.logHeight v / (Module.finrank ℚ E : ℝ)

theorem coreInProof_45 : NumberFieldHeightCondition_16 := heightEqFinrank_2

theorem coreInProof_30 : CharZeroAffineHeightCondition_3 := affineHeightIdentity_2

theorem heightDistinct_2 : NumberFieldHeightCondition_15 := heightDistinct

def coreInProof_40 {F : Type} [Field F] (y : Fin 5 → F) : Fin 6 → F := ![1, y 0, y 1, y 2, y 3, y 4]

def NumberFieldHeightCondition_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F),
    Height.logHeight (Core.coreInProof_22 y q) ≤ Height.logHeight (coreInProof_40 y) + Height.logHeight (coreInProof_40 q)

def CharZeroAffineHeightCondition : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : F),
    affineHeightImpl (1 - x) ≤ affineHeightImpl x + Real.log 2 ∧ affineHeightImpl x⁻¹ = affineHeightImpl x

def NumberFieldHeightOneSpectrum_35 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    (∀ x : F, Core.numberFieldHeightOneSpectrum w x = 1 ↔ w.valuation F x = 1) ∧
    (∀ x : F, Core.numberFieldHeightOneSpectrum w x ≤ 1 ↔ w.valuation F x ≤ 1) ∧
    (∀ x : F, Core.numberFieldHeightOneSpectrum w x < 1 → Core.numberFieldHeightOneSpectrum w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹) ∧
    (∀ m : ℤ, Core.numberFieldHeightOneSpectrum w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.numberFieldHeightOneSpectrum w (m : F) < 1)) ∧
    (∀ p : ℕ, p.Prime → (p : 𝓞 F) ∈ w.asIdeal →
      (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) ∧ ∀ m : ℤ, ((m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m)) ∧
    ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.numberFieldHeightOneSpectrum w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.numberFieldHeightOneSpectrum w x = 1)

def NumberFieldHeightOneSpectrum_38 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ fpImpl : HeightOneSpectrum (𝓞 F) → FinitePlace F, Function.Injective fpImpl ∧
      ∀ (w : HeightOneSpectrum (𝓞 F)) (x : F), fpImpl w x = Core.numberFieldHeightOneSpectrum w x

def ValuationNumberFieldCondition : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)), ∃ (finsuppStrictBound : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.numberFieldHeightOneSpectrum w (φ x) = Core.numberFieldHeightOneSpectrum finsuppStrictBound x ^ c

def SubalgebraValuationCondition_2 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)), ∃ (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.numberFieldHeightOneSpectrum w (φ x) = Core.numberFieldHeightOneSpectrum v x ^ c

def NumberFieldHeightOneSpectrum_97 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c →
    (∀ x : E, Core.numberFieldHeightOneSpectrum w (φ x) = Core.numberFieldHeightOneSpectrum v x ^ c) →
    ∃ (va : AddValuation E (WithTop ℤ)) (expInProof_15 : AddValuation F (WithTop ℤ)) (e : ℕ), 0 < e ∧
      (∀ x : E, expInProof_15 (φ x) = e • va x) ∧
      (∀ (x : E) (k : ℤ), va x = (k : WithTop ℤ) →
        Core.numberFieldHeightOneSpectrum v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k)) ∧
      (∀ (x : F) (k : ℤ), expInProof_15 x = (k : WithTop ℤ) →
        Core.numberFieldHeightOneSpectrum w x = (Ideal.absNorm w.asIdeal : ℝ) ^ (-k))

def NumberFieldHeightOneSpectrum_41 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), 0 < m →
    ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, (m : 𝓞 F) ∈ w.asIdeal) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * Real.log m

def NumberFieldLogFinrankCondition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    0 ≤ logFinrank_8 F t ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w, w ∈ S ↔ (w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1)) ∧
      logFinrank_8 F t = (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ)) / (Module.finrank ℚ F : ℝ)

def NumberFieldFinrankCondition_97 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F) (t : E),
    t ≠ 0 → t ≠ 1 →
    (Module.finrank ℚ E : ℝ) * logFinrank_8 E t ≤ (Module.finrank ℚ F : ℝ) * logFinrank_8 F (φ t)

def NumberFieldHeightOneSpectrum_91 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (finsuppStrictBound : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c →
    (∀ x : E, Core.numberFieldHeightOneSpectrum w (φ x) = Core.numberFieldHeightOneSpectrum finsuppStrictBound x ^ c) →
    ∀ (y q : Fin 5 → E) (T : ℕ), Core.TaylorExpansionImpl w (fun i => φ (y i)) (fun i => φ (q i)) T →
      Core.TaylorExpansionImpl finsuppStrictBound y q T

def NumberFieldValuationCondition_4 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (y : Fin 5 → E) (M : ℕ),
    (ValuationCondition (fun i => φ (y i)) ↔ ValuationCondition y) ∧ (Core.IntermediateFieldSubmoduleMatrixData (fun i => φ (y i)) M ↔ Core.IntermediateFieldSubmoduleMatrixData y M)

def subfieldInProof_13 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (t : F), t ≠ 0 → t ≠ 1 →
    affineHeightImpl (256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2)) ≤ 6 * affineHeightImpl t + Real.log 6912

end

end IsogenyEstimates.G
