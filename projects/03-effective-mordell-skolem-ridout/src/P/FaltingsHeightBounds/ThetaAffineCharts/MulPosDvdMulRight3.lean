module
public import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition5

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain

private lemma finitePlaceEqOne {L : Type} [Field L] [NumberField L] {x : L}
    (hx : x ≠ 0) : ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite, FinitePlace.mk w x = 1 := by
  rw [Filter.eventually_cofinite]
  exact (FinitePlace.hasFiniteMulSupport hx).preimage
    (fun _ _ _ _ h => FinitePlace.mk_eq_iff.mp h)

private lemma finitePlaceEqOne_4 {L ι : Type} [Field L] [NumberField L]
    [Finite ι] (y : ι → L) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ∀ c, y c ≠ 0 → FinitePlace.mk w (y c) = 1 := by
  refine Filter.eventually_all.2 fun c => ?_
  by_cases h : y c = 0
  · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
  · exact (finitePlaceEqOne h).mono fun _ hw _ => hw

private lemma logEqZero_13 {ι : Type} [Finite ι] (f : ι → ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) : Real.log (⨆ i, f i) = 0 := by
  by_cases h : ∃ i, f i = 1
  · obtain ⟨i, hi⟩ := h
    have : Nonempty ι := ⟨i⟩
    have hsup : ⨆ j, f j = 1 := le_antisymm
      (ciSup_le fun j => by rcases hf j with h | h <;> simp [h])
      (hi ▸ le_ciSup (Set.finite_range f).bddAbove i)
    simp [hsup]
  · push Not at h
    have hzeroImpl : f = fun _ => 0 := funext fun i => (hf i).resolve_right (h i)
    simp [hzeroImpl]

private lemma regularInProof_2 {g : ℕ} {K L E E' : Type} [Field K] [Field L]
    [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : TopFormModel K E g)
    (m' : TopFormModel L E' g) (hm : m.Regular)
    (hExpBound_8 : ∀ s : L →+* ℂ, m'.eNNReal s = m.eNNReal (s.comp (algebraMap K L))) :
    m'.Regular := fun s => by
  rw [hExpBound_8]
  exact hm _

private lemma asIdealIdentity_9 {K L : Type} [Field K] [Field L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 L), w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  obtain ⟨Q, -, hQ, hAevalEqZero_2⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  refine ⟨⟨Q, hQ, fun hbot => w.ne_bot ?_⟩, hAevalEqZero_2⟩
  rw [← hAevalEqZero_2, hbot]
  simp [← RingHom.ker_eq_comap_bot]

private lemma asIdealPos {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w' : HeightOneSpectrum (𝓞 L)) :
    (0 : ℝ) < ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
  have := w'.isPrime
  exact_mod_cast Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

private lemma eRealNeg {r : ℝ} (hr : 0 < r) {x : EReal} (hx : x < 0) :
    (r : EReal) * x < 0 :=
  EReal.mul_neg_iff.2 (Or.inl ⟨EReal.coe_pos.2 hr, hx⟩)

theorem mulPosDvdMulRight_4 : ArithmeticAbelianHeightsCondition_40 := by
  intro finrankLog_3 hclosedInProof_3 hBC isIntegralInProof_181 hAlg g
  obtain ⟨M₁, hM₁, h₁⟩ := finrankLog_3 g
  obtain ⟨M₂, hM₂, h₂⟩ := hAlg g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy hζ hdefImpl F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨N, N₁, hN, hSpaceHchart_2, hloc⟩ := h₁ M hM ((dvd_mul_right _ _).trans hdvd)
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, hallImpl⟩ := hSpaceHchart_2 τ hτ L i y hy hζ hdefImpl
  have hclosed : ∀ k : intermediateFieldInProof_4 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (intermediateFieldInProof_4 hM ρ)) :=
    h₂ M hM ((dvd_mul_left _ _).trans hdvd) τ hτ L i y hy hdefImpl hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, hSizeLePow, hByIdentity_21, hcomp⟩ :=
    hclosedInProof_3 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ hdefImpl hclosed
  obtain ⟨m', hcoord, hcoeff, hExpBound_8⟩ := hBC g L L₁ _ _ φ hcomp m
  have hm' : m'.Regular := regularInProof_2 m m' hm hExpBound_8
  have hy₁ : ArithmeticAbelianHeightsCondition i₁ (expInProof M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨a, ha, hbound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ hByIdentity_21 F₁ ρ₁ hSizeLePow (hallImpl F₁ ρ₁ hSizeLePow) m' hm'
  have inlInr : (N : L₁) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hValuedStrictBound : ∀ᶠ w' in Filter.cofinite, 0 ≤ m'.eReal_2 w' := by
    filter_upwards [finitePlaceEqOne ha, finitePlaceEqOne inlInr,
      finitePlaceEqOne_4 (algebraMap L L₁ ∘ y)] with w' hwa hNBound_6 hwy
    have hsup : Real.log (⨆ c, FinitePlace.mk w' ((algebraMap L L₁ ∘ y) c)) = 0 := by
      refine logEqZero_13 _ fun c => ?_
      by_cases hc : (algebraMap L L₁ ∘ y) c = 0
      · left
        rw [hc, map_zero]
      · exact Or.inr (hwy c hc)
    have := hbound w'
    rw [hwa, hNBound_6, hsup] at this
    simpa using this
  have hfac := isIntegralInProof_181 g L L₁ _ _ φ hcomp (fun x hx => hclosed x hx.isAlgebraic) m m' hm hm'
    hcoord hcoeff
  choose p hp using fun w : HeightOneSpectrum (𝓞 L) => asIdealIdentity_9 (L := L₁) w
  have hinj : Function.Injective p := fun w v h =>
    HeightOneSpectrum.ext (by rw [← hp w, ← hp v, h])
  rw [Filter.eventually_cofinite] at hValuedStrictBound ⊢
  refine (hValuedStrictBound.preimage hinj.injOn).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, not_le] at hw ⊢
  rw [hfac w (p w) (hp w)]
  exact eRealNeg (asIdealPos (p w)) hw

end Arithmetic.AbelianHeights
