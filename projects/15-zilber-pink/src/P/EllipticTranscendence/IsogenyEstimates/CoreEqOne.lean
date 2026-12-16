import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.NumberFieldAlgebraicNumbersCondition
import P.EllipticTranscendence.IsogenyEstimates.LogLeFinrank2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F.MapZmultiplesCardZmultiplesTheory

open NumberField IsDedekindDomain

noncomputable section

theorem finrankIdentity_55 {E L : Type} [Field E] [Field L] [CharZero E] [CharZero L]
    (f : E →+* L) : Module.finrank ℚ f.toRatAlgHom.fieldRange = Module.finrank ℚ E :=
  ((AlgEquiv.ofInjectiveField f.toRatAlgHom).toLinearEquiv.finrank_eq).symm

theorem finrankBound_69 {E L : Type} [Field E] [Field L] [NumberField E] [CharZero L]
    (ι τ : E →+* L) : Module.finrank ℚ (LtImpl ι τ) ≤ Module.finrank ℚ E ^ 2 := by
  have h := IntermediateField.finrank_sup_le ι.toRatAlgHom.fieldRange τ.toRatAlgHom.fieldRange
  rw [finrankIdentity_55, finrankIdentity_55] at h
  unfold LtImpl
  rw [sq]
  exact h

theorem finCasesGt {E F : Type} [Field E] [Field F] (φ : E →+* F) (y : Fin 5 → E) :
    (fun i => φ (G.coreInProof_40 y i)) = G.coreInProof_40 (fun i => φ (y i)) := by
  funext i
  fin_cases i <;> simp [G.coreInProof_40]

theorem valueNeZero_248 {E : Type} [Field E] (y : Fin 5 → E) : G.coreInProof_40 y ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [G.coreInProof_40] at this

theorem logLeFinrank_14 (coreInProof_100 : Core.Core) (coreInProof_104 : G.NumberFieldHeightCondition_10) (coreInProof_94 : G.NumberFieldValuationCondition_4)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] (ι τ : E →+* L)
    (y0Impl : Fin 5 → E) (hgood : ValuationCondition y0Impl) (ht : τ (y0Impl 0) ≠ ι (y0Impl 0)) (subalgebraInProof_15 : ℕ) (hKBound_3 : 1024 ≤ subalgebraInProof_15)
    (hh : ¬ affineHeightImpl (y0Impl 0) ≤ (Core.coreInProof_2 subalgebraInProof_15 : ℝ)) (coreInProof_95 : ¬ Core.IntermediateFieldSubmoduleMatrixData y0Impl (Core.coreInProof_2 subalgebraInProof_15)) (mvPolynomialInProof_1023 : ℝ)
    (hB : Height.logHeight (G.coreInProof_40 y0Impl) / (Module.finrank ℚ E : ℝ) ≤ mvPolynomialInProof_1023)
    (P : Finset ℕ) (finsuppStrictBound : ℕ → HeightOneSpectrum (𝓞 (LtImpl ι τ))) (hinj : Set.InjOn finsuppStrictBound P)
    (differentiableOnEqExp : ∀ p ∈ P, Real.log p ≤
      Real.log (Core.numberFieldHeightOneSpectrum (finsuppStrictBound p) (LtImpl.right ι τ (y0Impl 0) - LtImpl.left ι τ (y0Impl 0)))⁻¹)
    (hT : ∀ p ∈ P, ∀ k ≤ Core.coreInProof_2 subalgebraInProof_15,
      Core.TaylorExpansionImpl (finsuppStrictBound p) (fun i => LtImpl.left ι τ (y0Impl i)) (fun i => LtImpl.right ι τ (y0Impl i)) k) :
    ∑ p ∈ P, Real.log p ≤
      (Module.finrank ℚ (LtImpl ι τ) : ℝ) * (2 * mvPolynomialInProof_1023 / subalgebraInProof_15 + (Core.coreInProof_2 subalgebraInProof_15 : ℝ)) := by
  classical
  set fractionRingSubring : Fin 5 → LtImpl ι τ := fun i => LtImpl.left ι τ (y0Impl i) with nonnegativeGt
  set hQMemF : Fin 5 → LtImpl ι τ := fun i => LtImpl.right ι τ (y0Impl i) with hCardIdentity_5
  have gy : ValuationCondition fractionRingSubring := (coreInProof_94 E (LtImpl ι τ) (LtImpl.left ι τ) y0Impl 0).1.mpr hgood
  have algebraMapIffMul : ValuationCondition hQMemF := (coreInProof_94 E (LtImpl ι τ) (LtImpl.right ι τ) y0Impl 0).1.mpr hgood
  have ht' : hQMemF 0 - fractionRingSubring 0 ≠ 0 := by
    intro h0
    apply ht
    have := congrArg Subtype.val (sub_eq_zero.mp h0)
    exact this
  have hHcoordEachIdentity : (0 : ℝ) < Module.finrank ℚ (LtImpl ι τ) := by exact_mod_cast Module.finrank_pos
  have hSubmoduleIdentity_3 : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hK : (0 : ℝ) < subalgebraInProof_15 := by exact_mod_cast (show (0 : ℕ) < subalgebraInProof_15 by omega)
  rcases coreInProof_100 (LtImpl ι τ) fractionRingSubring hQMemF gy algebraMapIffMul ht' subalgebraInProof_15 hKBound_3 with h1 | h1 | h1
  · exfalso; apply hh
    rwa [show fractionRingSubring 0 = LtImpl.left ι τ (y0Impl 0) from rfl, IsogenyEstimates.G.coreInProof_30] at h1
  · exfalso; exact coreInProof_95 ((coreInProof_94 E (LtImpl ι τ) (LtImpl.left ι τ) y0Impl _).2.mp h1)
  · have hS := h1 (P.image finsuppStrictBound) (by
      intro w hw k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
      exact hT p hp k hk)
    have hy3Impl := IsogenyEstimates.G.heightDistinct_2 E (LtImpl ι τ) (LtImpl.left ι τ) (Fin 6) (G.coreInProof_40 y0Impl) (valueNeZero_248 y0Impl)
    have hq3 := IsogenyEstimates.G.heightDistinct_2 E (LtImpl ι τ) (LtImpl.right ι τ) (Fin 6) (G.coreInProof_40 y0Impl) (valueNeZero_248 y0Impl)
    rw [finCasesGt] at hy3Impl hq3
    have h4 := coreInProof_104 (LtImpl ι τ) fractionRingSubring hQMemF
    have hvImpl : Height.logHeight (Core.coreInProof_22 fractionRingSubring hQMemF) / (Module.finrank ℚ (LtImpl ι τ) : ℝ) ≤ 2 * mvPolynomialInProof_1023 := by
      rw [div_le_iff₀ hHcoordEachIdentity]
      have e1 : Height.logHeight (G.coreInProof_40 fractionRingSubring) =
          Height.logHeight (G.coreInProof_40 y0Impl) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (LtImpl ι τ) := by
        rw [← hy3Impl, div_mul_cancel₀ _ hHcoordEachIdentity.ne']
      have e2 : Height.logHeight (G.coreInProof_40 hQMemF) =
          Height.logHeight (G.coreInProof_40 y0Impl) / (Module.finrank ℚ E : ℝ) * Module.finrank ℚ (LtImpl ι τ) := by
        rw [← hq3, div_mul_cancel₀ _ hHcoordEachIdentity.ne']
      nlinarith
    have hsum : ∑ p ∈ P, Real.log p ≤ ∑ w ∈ P.image finsuppStrictBound, Real.log (Core.numberFieldHeightOneSpectrum w (hQMemF 0 - fractionRingSubring 0))⁻¹ := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_le_sum differentiableOnEqExp
    rw [← Finset.sum_div] at hS
    rw [div_le_iff₀ hHcoordEachIdentity] at hS
    have : Height.logHeight (Core.coreInProof_22 fractionRingSubring hQMemF) / (Module.finrank ℚ (LtImpl ι τ) : ℝ) / (subalgebraInProof_15 : ℝ) ≤
        2 * mvPolynomialInProof_1023 / subalgebraInProof_15 := div_le_div_of_nonneg_right hvImpl hK.le
    nlinarith

theorem univLeE {Z : Type} [DecidableEq Z] (Ps : Finset ℕ) (g : ℕ → Z) (D : ℕ)
    (hD : (Ps.image g).card ≤ D) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ Ps.image g, ∑ p ∈ Ps with g p = z, Real.log p ≤ B) :
    ∑ p ∈ Ps, Real.log p ≤ D * B := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Ps.image g) (g := g)
    (fun p hp => Finset.mem_image_of_mem g hp)]
  calc _ ≤ ∑ _z ∈ Ps.image g, B := Finset.sum_le_sum hB
    _ = (Ps.image g).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * B := by
      apply mul_le_mul_of_nonneg_right _ hB0
      exact_mod_cast hD

section coreInProof_105

variable {F : Type} [Field F] [NumberField F]

theorem coreLeMax (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.numberFieldHeightOneSpectrum w (a + b) ≤ max (Core.numberFieldHeightOneSpectrum w a) (Core.numberFieldHeightOneSpectrum w b) := by
  rw [CardDvdOfLeAbsNormNeZeroOfNonZeroTheory.coreEqFinitePlace, CardDvdOfLeAbsNormNeZeroOfNonZeroTheory.coreEqFinitePlace, CardDvdOfLeAbsNormNeZeroOfNonZeroTheory.coreEqFinitePlace]
  exact FinitePlace.add_le _ _ _

theorem coreIdentity_11 (w : HeightOneSpectrum (𝓞 F)) (a : F) : Core.numberFieldHeightOneSpectrum w (-a) = Core.numberFieldHeightOneSpectrum w a :=
  AbsoluteValue.map_neg _ a

theorem coreEqOne (w : HeightOneSpectrum (𝓞 F)) {a b : F} (hb : Core.numberFieldHeightOneSpectrum w b = 1)
    (hab : Core.numberFieldHeightOneSpectrum w (a - b) < 1) : Core.numberFieldHeightOneSpectrum w a = 1 := by
  have h1 : Core.numberFieldHeightOneSpectrum w a ≤ 1 := by
    have := coreLeMax w (a - b) b
    rw [sub_add_cancel, hb] at this
    exact this.trans (max_le hab.le le_rfl)
  have h2 : 1 ≤ Core.numberFieldHeightOneSpectrum w a := by
    have := coreLeMax w (-(a - b)) a
    rw [neg_sub, sub_add_cancel, hb] at this
    have hba : Core.numberFieldHeightOneSpectrum w (b - a) < 1 := by rw [← neg_sub, coreIdentity_11]; exact hab
    rcases le_max_iff.mp this with h | h
    · exact absurd h (not_le.mpr hba)
    · exact h
  exact le_antisymm h1 h2

end coreInProof_105

end

end IsogenyEstimates.F.MapZmultiplesCardZmultiplesTheory
