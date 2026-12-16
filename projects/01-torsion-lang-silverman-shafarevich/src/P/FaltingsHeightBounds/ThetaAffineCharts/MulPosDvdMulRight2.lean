module
public import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition5

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField IsDedekindDomain

variable {g : ℕ}

private lemma regularInProof_5 {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : TopFormModel K E g)
    (m' : TopFormModel L E' g) (hm : m.Regular)
    (hExpBound_8 : ∀ s : L →+* ℂ, m'.eNNReal s = m.eNNReal (s.comp (algebraMap K L))) :
    m'.Regular := fun s => by
  rw [hExpBound_8]
  exact hm _

private lemma asIdealIdentity_4 {K L : Type} [Field K] [Field L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 L), w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  obtain ⟨Q, -, hQ, hAevalEqZero_2⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  refine ⟨⟨Q, hQ, fun h => w.ne_bot ?_⟩, hAevalEqZero_2⟩
  rw [← hAevalEqZero_2, h]
  simp [← RingHom.ker_eq_comap_bot]

private lemma asIdealPos {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w' : HeightOneSpectrum (𝓞 L)) :
    0 < w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) :=
  Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

theorem mulPosDvdMulRight_5 : ArithmeticAbelianHeightsCondition_50 := by
  intro finrankLog_3 hclosedInProof_3 hclosedInProof_6 isIntegralInProof_181 hAlg g
  obtain ⟨M₁, hM₁, h₁⟩ := finrankLog_3 g
  obtain ⟨M₂, hM₂, h₂⟩ := hAlg g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy hζ hdefImpl F _ _ ρ hρ m hm w => ?_⟩
  have d₁ : M₁ ∣ M := (dvd_mul_right _ _).trans hdvd
  have d₂ : M₂ ∣ M := (dvd_mul_left _ _).trans hdvd
  obtain ⟨N, N₁, -, hSpaceHchart_2, hloc⟩ := h₁ M hM d₁
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, hallImpl⟩ := hSpaceHchart_2 τ hτ L i y hy hζ hdefImpl
  have hclosed := h₂ M hM d₂ τ hτ L i y hy hdefImpl hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, hSizeLePow, hByIdentity_21, hcomp⟩ :=
    hclosedInProof_3 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ hdefImpl hclosed
  obtain ⟨m', hcoord, hcoeff, hExpBound_8⟩ := hclosedInProof_6 g L L₁ _ _ φ hcomp m
  have hm' := regularInProof_5 m m' hm hExpBound_8
  have hy₁ : ArithmeticAbelianHeightsCondition i₁ (expInProof M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨a, -, hbound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ hByIdentity_21 F₁ ρ₁ hSizeLePow (hallImpl F₁ ρ₁ hSizeLePow) m' hm'
  obtain ⟨w', hw'⟩ := asIdealIdentity_4 (L := L₁) w
  have heq := isIntegralInProof_181 g L L₁ _ _ φ hcomp (fun x hx => hclosed x hx.isAlgebraic) m m' hm hm'
    hcoord hcoeff w w' hw'
  have hpos : (0 : ℝ) <
      ((w'.asIdeal.ramificationIdx (𝓞 L) * w'.asIdeal.inertiaDeg (𝓞 L) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (asIdealPos w')
  intro hbot
  rw [hbot, EReal.coe_mul_bot_of_pos hpos] at heq
  have hle := hbound w'
  rw [heq, le_bot_iff] at hle
  exact EReal.coe_ne_bot _ hle

end Arithmetic.AbelianHeights
