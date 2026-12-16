import P.PointedCurveHeights.CurvesDiscsAndForms.SubalgebraConditionCondition

noncomputable section

open NumberField IsDedekindDomain

namespace Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData

variable {L : Type} [Field L] [NumberField L]

private lemma finitePlaceIffValuation_3 (P : HeightOneSpectrum (𝓞 L)) (y : 𝓞 L) :
    FinitePlace.mk P (y : L) = 1 ↔ y ∉ P.asIdeal :=
  FinitePlace.norm_eq_one_iff_notMem L P y

private lemma finitePlaceIffAsIdeal_3 (P : HeightOneSpectrum (𝓞 L)) (y : 𝓞 L) :
    FinitePlace.mk P (y : L) < 1 ↔ y ∈ P.asIdeal :=
  FinitePlace.norm_lt_one_iff_mem L P y

private lemma asIdealEqA (P : HeightOneSpectrum (𝓞 L)) {x : L}
    (hx : FinitePlace.mk P x ≤ 1) : ∃ a s : 𝓞 L, s ∉ P.asIdeal ∧ x * (s : L) = a := by
  obtain ⟨n, d, h | h⟩ := P.exists_primeCompl_mul_eq_or_mul_eq (K := L) x
  · exact ⟨n, d, d.2, h⟩
  · have hd : FinitePlace.mk P ((d : 𝓞 L) : L) = 1 := (finitePlaceIffValuation_3 P _).2 d.2
    have hn : FinitePlace.mk P (n : L) ≤ 1 := FinitePlace.norm_le_one L P n
    have hmul : FinitePlace.mk P x * FinitePlace.mk P (n : L) = 1 := by
      rw [← map_mul]; exact (congrArg _ h).trans hd
    have hn1 : FinitePlace.mk P (n : L) = 1 := by
      by_contra hNeInProof
      have hlt : FinitePlace.mk P (n : L) < 1 := lt_of_le_of_ne hn hNeInProof
      have h0 : 0 ≤ FinitePlace.mk P x := apply_nonneg _ _
      nlinarith [mul_le_mul_of_nonneg_right hx (apply_nonneg (FinitePlace.mk P) (n : L))]
    exact ⟨d, n, (finitePlaceIffValuation_3 P n).1 hn1, h⟩

private lemma finitePlaceLtOne {F : Type} [Field F] [Algebra F L] (P : HeightOneSpectrum (𝓞 L)) {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ P.asIdeal.inertia (L ≃ₐ[F] L)) {x : L} (hx : FinitePlace.mk P x ≤ 1) :
    FinitePlace.mk P (σ x - x) < 1 := by
  obtain ⟨a, s, hs, hxs⟩ := asIdealEqA P hx
  have hcoe : ∀ y : 𝓞 L, ((σ • y : 𝓞 L) : L) = σ (y : L) := fun y => rfl
  have sizedInProof_31 : σ • s ∉ P.asIdeal := fun h => hs (by
    have := P.asIdeal.sub_mem h (hσ s); simpa using this)
  have hu : (σ • a) * s - a * (σ • s) ∈ P.asIdeal := by
    have := P.asIdeal.sub_mem (P.asIdeal.mul_mem_right s (hσ a)) (P.asIdeal.mul_mem_left a (hσ s))
    convert this using 1; ring
  have hkeyImpl : (σ x - x) * ((s : L) * ((σ • s : 𝓞 L) : L)) = (((σ • a) * s - a * (σ • s) : 𝓞 L) : L) := by
    have h2 : σ x * σ (s : L) = σ (a : L) := by rw [← map_mul, hxs]
    push_cast [hcoe]
    rw [← h2]; linear_combination (-σ (s : L)) * hxs
  have h1 := congrArg (FinitePlace.mk P) hkeyImpl
  rw [map_mul, map_mul, (finitePlaceIffValuation_3 P s).2 hs, (finitePlaceIffValuation_3 P _).2 sizedInProof_31, mul_one, mul_one] at h1
  rw [h1]
  exact (finitePlaceIffAsIdeal_3 P _).2 hu

theorem isGaloisGroupOfIsFractionRing : NumberFieldIsGaloisCondition_50 := by
  intro F L R _ _ _ _ _ _ _ _ n χ B w hMem_20 hDistEqBy_12
  have : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ F L
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P _ hP
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx w.maximalIdeal.asIdeal P (L ≃ₐ[F] L),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L) w.maximalIdeal.asIdeal P,
    Subgroup.card_eq_one, eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  have hPNeBot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot P
  let Q : HeightOneSpectrum (𝓞 L) := ⟨P, inferInstance, hPNeBot⟩
  have hvImpl : FinitePlace.mk Q ∈ CoversAndRothBounds.aevalEqZero_3 L {w} :=
    ⟨w, rfl, by rw [FinitePlace.maximalIdeal_mk]; exact hP.over.symm⟩
  refine (hMem_20 σ).2 fun i f => ?_
  obtain ⟨i', hi'⟩ := (hMem_20 σ).1 i
  by_cases h : i' = i
  · subst h; exact hi' f
  · exfalso
    obtain ⟨g, hgB, hg⟩ := ((hDistEqBy_12 _ hvImpl) i).2 i' h
    have hlt := finitePlaceLtOne Q hσ (((hDistEqBy_12 _ hvImpl) i).1 g hgB)
    rw [hi', ← map_neg_eq_map, neg_sub] at hlt
    exact absurd hg hlt.ne

end Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData
