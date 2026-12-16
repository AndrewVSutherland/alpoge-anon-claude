import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.LamHd
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop3
import P.EllipticTranscendence.IsogenyEstimates.IdealBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F.CountFilterOfPosExistsIsMaximalDvdTheory

open NumberField IsDedekindDomain

theorem powIff_46 {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c = 1 ↔ t = 1 :=
  pow_eq_one_iff_of_nonneg ht hc.ne'

theorem powIff_63 {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c < 1 ↔ t < 1 :=
  pow_lt_one_iff_of_nonneg ht hc.ne'

theorem powIff_57 {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c ≤ 1 ↔ t ≤ 1 :=
  pow_le_one_iff_of_nonneg ht hc.ne'

theorem asIdealMembership_11 {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L]
    (φ : E →+* L) (w : HeightOneSpectrum (𝓞 L)) (finsuppStrictBound : HeightOneSpectrum (𝓞 E)) (c : ℕ)
    (hc : 0 < c) (hwc : ∀ x : E, Core.numberFieldHeightOneSpectrum w (φ x) = Core.numberFieldHeightOneSpectrum finsuppStrictBound x ^ c) (p : ℕ)
    (hAevalEqPow : (p : 𝓞 L) ∈ w.asIdeal) : (p : 𝓞 E) ∈ finsuppStrictBound.asIdeal := by
  obtain ⟨_, _, _, frameInProof_5, _, _⟩ := IsogenyEstimates.G.idealBound_9 L w
  obtain ⟨_, _, _, hMap_7, _, _⟩ := IsogenyEstimates.G.idealBound_9 E finsuppStrictBound
  have h1 : Core.numberFieldHeightOneSpectrum w ((p : ℤ) : L) < 1 := ((frameInProof_5 (p : ℤ)).2).mp (by simpa using hAevalEqPow)
  have h2 : Core.numberFieldHeightOneSpectrum finsuppStrictBound ((p : ℤ) : E) < 1 := by
    have h3 := hwc ((p : ℤ) : E)
    rw [map_intCast] at h3
    rw [h3] at h1
    exact (powIff_63 (AbsoluteValue.nonneg _ _) hc).1 h1
  simpa using ((hMap_7 (p : ℤ)).2).mpr h2

theorem discrDivisibility : ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L]
    [NumberField L] [IsGalois ℚ L] (ι : F →+* L),
    ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (intermediateFieldInProof_16 lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (LtImpl ι τ)),
          (p : 𝓞 (LtImpl ι τ)) ∈ w.asIdeal ∧ CoreCondition w (LtImpl.left ι τ lam) (LtImpl.right ι τ lam) ∧
          ∀ a : F, Core.numberFieldHeightOneSpectrum w (LtImpl.left ι τ a) ≤ 1 →
            Core.numberFieldHeightOneSpectrum w (LtImpl.right ι τ a - LtImpl.left ι τ a) < 1) := by
  intro F _ _ lam L _ _ _ ι p hp hp2 hdvd
  rcases IsogenyEstimates.F.lamHd F lam L ι p hp hp2 hdvd with ⟨v, hpvImpl, hvImpl⟩ | ⟨s, hs, w, hAevalEqPow, hcong, hinImpl⟩
  · left
    obtain ⟨finsuppStrictBound, c, hc, hwc⟩ := IsogenyEstimates.G.letIToAlgebra_6 F L ι v
    obtain ⟨hF1Impl, _, _, _, hmapPow, _⟩ := IsogenyEstimates.G.idealBound_9 F finsuppStrictBound
    have hp0 := asIdealMembership_11 ι v finsuppStrictBound c hc hwc p hpvImpl
    refine ⟨finsuppStrictBound, hp0, ?_, ?_⟩
    · by_contra hno
      simp only [not_or, not_not] at hno
      have e1 : Core.numberFieldHeightOneSpectrum finsuppStrictBound lam = 1 := (hF1Impl lam).2 hno.1
      have e2 : Core.numberFieldHeightOneSpectrum finsuppStrictBound (1 - lam) = 1 := (hF1Impl _).2 hno.2
      rcases hvImpl with h | h
      · exact h (by rw [hwc, e1, one_pow])
      · exact h (by rw [← map_one ι, ← map_sub, hwc, e2, one_pow])
    · exact Real.log_le_log (by exact_mod_cast hp.pos) (hmapPow p hp hp0).1
  · right
    set τ : F →+* L := (s : L →+* L).comp ι with hτ
    refine ⟨τ, hs, ?_⟩
    obtain ⟨finsuppStrictBound, c, hc, hwc⟩ := IsogenyEstimates.G.letIToAlgebra_6 (LtImpl ι τ) L (algebraMap (LtImpl ι τ) L) w
    have hl : ∀ a : F, algebraMap (LtImpl ι τ) L (LtImpl.left ι τ a) = ι a := fun _ => rfl
    have hr : ∀ a : F, algebraMap (LtImpl ι τ) L (LtImpl.right ι τ a) = s (ι a) := fun _ => rfl
    have hnn : ∀ y : LtImpl ι τ, 0 ≤ Core.numberFieldHeightOneSpectrum finsuppStrictBound y := fun _ => AbsoluteValue.nonneg _ _
    have hdiff : ∀ a : F, algebraMap (LtImpl ι τ) L (LtImpl.right ι τ a - LtImpl.left ι τ a) = s (ι a) - ι a :=
      fun a => by rw [map_sub, hl, hr]
    refine ⟨finsuppStrictBound, asIdealMembership_11 _ w finsuppStrictBound c hc hwc p hAevalEqPow, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have h := hcong.1
      rw [show (2 : L) = algebraMap (LtImpl ι τ) L 2 from (map_ofNat _ 2).symm, hwc] at h
      exact (powIff_46 (hnn _) hc).1 h
    · have h := hcong.2.1
      rw [← hl, hwc] at h
      exact (powIff_46 (hnn _) hc).1 h
    · have h := hcong.2.2.1
      rw [← hl, ← map_one (algebraMap (LtImpl ι τ) L), ← map_sub, hwc] at h
      exact (powIff_46 (hnn _) hc).1 h
    · have h := hcong.2.2.2
      rw [← hdiff, hwc] at h
      exact (powIff_63 (hnn _) hc).1 h
    · intro a ha
      have h1 : Core.numberFieldHeightOneSpectrum w (ι a) ≤ 1 := by
        rw [← hl, hwc]
        exact (powIff_57 (hnn _) hc).2 ha
      have h2 := hinImpl (ι a) h1
      rw [← hdiff, hwc] at h2
      exact (powIff_63 (hnn _) hc).1 h2

end IsogenyEstimates.F.CountFilterOfPosExistsIsMaximalDvdTheory
