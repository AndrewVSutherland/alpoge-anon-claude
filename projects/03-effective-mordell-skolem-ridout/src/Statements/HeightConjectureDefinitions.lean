import Statements.HeightConjecture
import P.FaltingsHeightBounds.SemiabelianReduction.GroupScheme

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

noncomputable section
namespace AllVarietiesOccurInFamiliesDegreeTheory
open CategoryTheory AlgebraicGeometry

abbrev toA {F : Type} [Field F] (A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F) : _root_.Arithmetic.AbelianHeights.AbelianVariety F :=
  ⟨A.toOver, A.grp, A.proper, A.integral⟩

abbrev langSilvermanConjectureArithmetic {F : Type} [Field F] (A : _root_.Arithmetic.AbelianHeights.AbelianVariety F) : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F :=
  ⟨A.toOver, A.grp, A.proper, A.integral⟩

abbrev toM {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : HeightConjecture.Arithmetic.AbelianHeights.TopFormModel L K g) :
    _root_.Arithmetic.AbelianHeights.TopFormModel L K g :=
  ⟨m.ring, m.ring_fg, m.isFractionRing, m.coord, m.isTranscendenceBasis, m.coeff, m.coeff_ne_zero⟩

abbrev ofM {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : _root_.Arithmetic.AbelianHeights.TopFormModel L K g) :
    HeightConjecture.Arithmetic.AbelianHeights.TopFormModel L K g :=
  ⟨m.ring, m.ring_fg, m.isFractionRing, m.coord, m.isTranscendenceBasis, m.coeff, m.coeff_ne_zero⟩

abbrev toN {L : Type} [Field L] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety L} {R : Type} [CommRing R] [Algebra R L]
    (N : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A R) : _root_.Arithmetic.AbelianHeights.Neron.SmoothModel (toA A) R :=
  ⟨N.left, N.hom, N.smooth, N.separated, N.quasiCompact, N.generic, N.isPullback⟩

abbrev langSilvermanConjectureArithmetic_2 {L : Type} [Field L] {A : _root_.Arithmetic.AbelianHeights.AbelianVariety L} {R : Type} [CommRing R] [Algebra R L]
    (N : _root_.Arithmetic.AbelianHeights.Neron.SmoothModel A R) : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel (langSilvermanConjectureArithmetic A) R :=
  ⟨N.left, N.hom, N.smooth, N.separated, N.quasiCompact, N.generic, N.isPullback⟩

abbrev toF {K : Type} [Field K] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety K}
    (m : HeightConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    _root_.Arithmetic.AbelianHeights.TopFormModel K (toA A).functionField (toA A).dim := (toM m :)

abbrev heightConjectureArithmetic {K : Type} [Field K] {A : _root_.Arithmetic.AbelianHeights.AbelianVariety K}
    (m : _root_.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    HeightConjecture.Arithmetic.AbelianHeights.TopFormModel K (langSilvermanConjectureArithmetic A).functionField (langSilvermanConjectureArithmetic A).dim := (ofM m :)

theorem inverse {F : Type} [Field F] : (∀ A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F, langSilvermanConjectureArithmetic (toA A) = A) ∧
    ∀ A : _root_.Arithmetic.AbelianHeights.AbelianVariety F, toA (langSilvermanConjectureArithmetic A) = A := ⟨fun _ => rfl, fun _ => rfl⟩

theorem definitions_agree :
    @HeightConjecture.Arithmetic.AbelianHeights.IsCompositum = @_root_.Arithmetic.AbelianHeights.IsCompositum ∧
    @HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt = @_root_.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.RegularOn = @_root_.Arithmetic.AbelianHeights.Neron.RegularOn ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.IsSmoothPlace = @_root_.Arithmetic.AbelianHeights.Neron.IsSmoothPlace ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers = @_root_.Arithmetic.AbelianHeights.Neron.smoothMultipliers ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.Eventually = @_root_.Arithmetic.AbelianHeights.Neron.Eventually ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.splitTorus = @_root_.Arithmetic.AbelianHeights.Semiabelian.splitTorus ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.IsTorus = @_root_.Arithmetic.AbelianHeights.Semiabelian.IsTorus :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem heightConjectureIffRoot {k : Type} [Field k] (G : _root_.Arithmetic.AbelianHeights.Semiabelian.GroupScheme k) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.IsSemiabelian G ↔ _root_.Arithmetic.AbelianHeights.Semiabelian.IsSemiabelian G := by
  constructor
  · rintro ⟨T, B, i, p, h⟩
    exact ⟨T, toA B, i, p, h⟩
  · rintro ⟨T, B, i, p, h⟩
    exact ⟨T, langSilvermanConjectureArithmetic B, i, p, h⟩

theorem comp {k : Type} [Field k] (G : _root_.Arithmetic.AbelianHeights.Semiabelian.GroupScheme k) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianComponent G ↔ _root_.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianComponent G := by
  constructor
  · rintro ⟨G₀, j, h₁, h₂⟩
    exact ⟨G₀, j, h₁, (heightConjectureIffRoot G₀).1 h₂⟩
  · rintro ⟨G₀, j, h₁, h₂⟩
    exact ⟨G₀, j, h₁, (heightConjectureIffRoot G₀).2 h₂⟩

theorem rootArithmetic_12 {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety k}
    (N : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A R) (h : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction N) :
    _root_.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction (toN N) := by
  obtain ⟨law, h₁, h₂⟩ := h
  exact ⟨law, h₁, fun κ _ e he => (comp _).1 (h₂ κ e he)⟩

theorem heightConjectureArithmetic_2 {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : _root_.Arithmetic.AbelianHeights.AbelianVariety k}
    (N : _root_.Arithmetic.AbelianHeights.Neron.SmoothModel A R) (h : _root_.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction N) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction (langSilvermanConjectureArithmetic_2 N) := by
  obtain ⟨law, h₁, h₂⟩ := h
  exact ⟨law, h₁, fun κ _ e he => (comp _).2 (h₂ κ e he)⟩

theorem height (C : ℕ → ℕ → ℕ → ℕ) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.StableHeightWith C ↔ _root_.Arithmetic.AbelianHeights.Semiabelian.StableHeightWith C := by
  constructor
  · intro h n K _ A S hS m hm
    exact h n K (langSilvermanConjectureArithmetic A) S hS (heightConjectureArithmetic m) hm
  · intro h n K _ A S hS m hm
    exact h n K (toA A) S hS (toF m) hm

theorem heightConjectureIffRoot_3 (C : ℕ → ℕ → ℕ → ℕ) :
    HeightConjecture.Arithmetic.AbelianHeights.Dual.StableNeronHeightWith C ↔ _root_.Arithmetic.AbelianHeights.Dual.StableNeronHeightWith C := by
  constructor
  · intro h n K _ A S hS m hm
    obtain ⟨L₁, f₁, f₂, a, H⟩ := h n K (langSilvermanConjectureArithmetic A) S hS (heightConjectureArithmetic m) hm
    refine ⟨L₁, f₁, f₂, a, ?_⟩
    intro L' g₁ g₂ b A' alg hc N hN
    exact @H L' g₁ g₂ b (langSilvermanConjectureArithmetic A') alg hc (langSilvermanConjectureArithmetic_2 N) hN
  · intro h n K _ A S hS m hm
    obtain ⟨L₁, f₁, f₂, a, H⟩ := h n K (toA A) S hS (toF m) hm
    refine ⟨L₁, f₁, f₂, a, ?_⟩
    intro L' g₁ g₂ b A' alg hc N hN
    exact @H L' g₁ g₂ b (toA A') alg hc (toN N) hN

theorem degree : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable ↔ _root_.Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable := by
  constructor
  · intro h K L f₁ f₂ A m b A' alg hm hc G N hG hN H
    exact @h K L f₁ f₂ (langSilvermanConjectureArithmetic A) (heightConjectureArithmetic m) b (langSilvermanConjectureArithmetic A') alg hm hc (langSilvermanConjectureArithmetic_2 G) (langSilvermanConjectureArithmetic_2 N) (heightConjectureArithmetic_2 G hG)
      (hN.elim (fun x => Or.inl x) fun x => Or.inr (congrArg langSilvermanConjectureArithmetic_2 x)) H
  · intro h K L f₁ f₂ A m b A' alg hm hc G N hG hN H
    exact @h K L f₁ f₂ (toA A) (toF m) b (toA A') alg hm hc (toN G) (toN N) (rootArithmetic_12 G hG)
      (hN.elim (fun x => Or.inl x) fun x => Or.inr (congrArg toN x)) H

theorem slope : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.SlopeSharp ↔ _root_.Arithmetic.AbelianHeights.Semiabelian.SlopeSharp := by
  constructor
  · intro h K _ g a C hg ha
    obtain ⟨A, S, m, H⟩ := h K g a C hg ha
    exact ⟨toA A, S, toF m, H⟩
  · intro h K _ g a C hg ha
    obtain ⟨A, S, m, H⟩ := h K g a C hg ha
    exact ⟨langSilvermanConjectureArithmetic A, S, heightConjectureArithmetic m, H⟩

theorem heightConjectureIffRoot_2 : HeightConjecture.Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies ↔ _root_.Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies := by
  constructor
  · intro h K _ A
    obtain ⟨hS, m, hm, H⟩ := h K (langSilvermanConjectureArithmetic A)
    exact ⟨hS, toF m, hm, fun m' => H (heightConjectureArithmetic m')⟩
  · intro h K _ A
    obtain ⟨hS, m, hm, H⟩ := h K (toA A)
    exact ⟨hS, heightConjectureArithmetic m, hm, fun m' => H (toF m')⟩

theorem iff : HeightConjecture.Statement ↔
    (_root_.Arithmetic.AbelianHeights.Semiabelian.StableHeightWith (fun g n d => ack 28 (g + n + d + 5)) ∧
    _root_.Arithmetic.AbelianHeights.Dual.StableNeronHeightWith (fun g n d => ack 28 (g + n + d + 5)) ∧
    _root_.Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable ∧ _root_.Arithmetic.AbelianHeights.Semiabelian.SlopeSharp ∧
    _root_.Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies) :=
  and_congr (height _) (and_congr (heightConjectureIffRoot_3 _) (and_congr degree (and_congr slope heightConjectureIffRoot_2)))

end AllVarietiesOccurInFamiliesDegreeTheory
end
