import P.PointedCurveHeights.FamilyHeightBounds.PairDiscLe
import P.PointedCurveHeights.FamilyHeightBounds.WeilFamily

noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField

def discHeight : PairFunction := fun _ _ _ P => sInf {h | P.DiscLe h}

def DiscIsPsi : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → IsHeightOfPsi γ n discHeight

def SharpMordellDisc (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F),
  finrank ℚ F ≤ s → 2 < 2 * P.C.genus + P.degree → P.C.genus + P.degree ≤ s →
    discHeight F P ≤ (1 + 1 / (s + 1)) * P.conductor + G s

theorem sInfCondition_2 (rangeIdentity_21 : WeilOfDiscs) (metricStrictBound : DiscsOfWeil) : DiscIsPsi := by
  intro γ n hn hyp Φ
  obtain ⟨c, hc⟩ := rangeIdentity_21 γ (n - 1) (by omega) Φ.toPointedFamily _ _ _ _ _ Φ.ample Φ.pos Φ.presentation
  obtain ⟨c', hc'⟩ := metricStrictBound γ (n - 1) (by omega) Φ.toPointedFamily _ _ _ _ _ Φ.ample Φ.pos Φ.presentation
  refine ⟨max c c', fun F _ _ P w gen hw => ?_⟩
  have low : w - c ∈ lowerBounds {h | P.DiscLe h} := fun h hh => sub_le_iff_le_add.2 (hc F P w gen hw h hh)
  have h₁ : discHeight F P ≤ w + c' := csInf_le ⟨_, low⟩ (hc' F P w gen hw)
  have h₂ : w - c ≤ discHeight F P := le_csInf ⟨_, hc' F P w gen hw⟩ low
  exact abs_le.2 ⟨by linarith [le_max_left c c'], by linarith [le_max_right c c']⟩

theorem degAll {G : ℕ → ℕ} (all : Complete) (rangeIdentity_21 : WeilOfDiscs) (metricStrictBound : DiscMordell G) :
    SharpMordellDisc G := by
  intro s F _ _ P deg hyp le
  obtain ⟨N, Φ, hΦ⟩ := all _ _ hyp
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := rangeIdentity_21 _ _ hyp (Φ i).toPointedFamily _ _ _ _ _ (Φ i).ample (Φ i).pos (Φ i).presentation
  exact csInf_le ⟨w - c, fun h hh => sub_le_iff_le_add.2 (hc F P w rfl hw h hh)⟩ (metricStrictBound s F P deg le)

end Arithmetic.SmoothCurve
