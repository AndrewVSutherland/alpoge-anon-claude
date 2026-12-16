import P.PointedCurveHeights.FamilyHeightBounds.PairDiscLe
import P.PointedCurveHeights.FamilyHeightBounds.WeilFamily

noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField

theorem polynomialNeNum {N : ℕ} (c : Fin N → ℝ) : ∃ b, ∀ i, c i ≤ b :=
  (Set.finite_range c).bddAbove.imp fun _ h i => h ⟨i, rfl⟩

theorem allDeg_2 (all : Complete) (cmp : Comparable) (split : SplittingProperties) : PsiExists := by
  classical
  intro γ n hn hyp
  obtain ⟨N, Φ, hΦ⟩ := all γ (n - 1) (by omega)
  choose! i w hw using hΦ
  have deg : ∀ (Ψ : WeilFamily) (F : Type) [Field F] [NumberField F] (P : Pair F) v,
      Ψ.HasHeight Ψ.s Ψ.r Ψ.k (n - 1) P v → P.degree = n - 1 := by
    rintro Ψ F _ _ P v ⟨E, _, _, _, σ, -⟩
    exact ((split F P E).1 _ σ).symm
  have main : IsHeightOfPsi γ n (fun F _ _ P => w F P) := fun Ψ => by
    choose c hc using fun j => cmp (Φ j) Ψ γ (n - 1) (by omega)
    choose c' hc' using fun j => cmp Ψ (Φ j) γ (n - 1) (by omega)
    obtain ⟨b, hb⟩ := polynomialNeNum c
    obtain ⟨b', hb'⟩ := polynomialNeNum c'
    refine ⟨max b b', fun F _ _ P v gen hvImpl => ?_⟩
    have e := deg Ψ F P v hvImpl
    have h₁ := hc _ F P _ v gen (hw F P gen e) hvImpl
    have h₂ := hc' _ F P v _ gen hvImpl (hw F P gen e)
    exact abs_le.2 ⟨by linarith [hb' (i F P gen e), le_max_right b b'],
      by linarith [hb (i F P gen e), le_max_left b b']⟩
  refine ⟨_, main, fun h' => ⟨fun H => ?_, fun ⟨c, hc⟩ Ψ => ?_⟩⟩
  · choose c hc using fun j => H (Φ j)
    obtain ⟨b, hb⟩ := polynomialNeNum c
    exact ⟨b, fun F _ _ P gen e => (hc _ F P _ gen (hw F P gen e)).trans (hb _)⟩
  · obtain ⟨c', hc'⟩ := main Ψ
    exact ⟨c + c', fun F _ _ P v gen hvImpl => (abs_sub_le _ _ _).trans
      (add_le_add (hc F P gen (deg Ψ F P v hvImpl)) (hc' F P v gen hvImpl))⟩

theorem allHc {G : ℕ → ℕ} (all : Complete) (rangeIdentity_21 : WeilOfDiscs) (metricStrictBound : DiscMordell G) :
    SharpMordellAllWith G := by
  intro γ n hn hyp h H
  obtain ⟨N, Φ, hΦ⟩ := all γ (n - 1) (by omega)
  choose c hc using fun j => H (Φ j)
  choose c' hc' using fun j => rangeIdentity_21 γ (n - 1) (by omega) (Φ j).toPointedFamily _ _ _ _ _ (Φ j).ample (Φ j).pos
    (Φ j).presentation
  obtain ⟨b, hb⟩ := polynomialNeNum c
  obtain ⟨b', hb'⟩ := polynomialNeNum c'
  refine ⟨b + b', fun s F _ _ deg le P gen e => ?_⟩
  obtain ⟨j, w, hw⟩ := hΦ F P gen e
  have h₁ := (abs_le.1 (hc j F P w gen hw)).2
  have h₂ := hc' j F P w gen hw _ (metricStrictBound s F P deg (by omega))
  linarith [hb j, hb' j]

theorem Pair.conductorNonneg {F : Type} [Field F] [NumberField F] (P : Pair F) : 0 ≤ P.conductor := by
  refine div_nonneg (add_nonneg (finsum_nonneg fun l => finsum_nonneg fun _ => Real.log_natCast_nonneg _) ?_)
    (Nat.cast_nonneg _)
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem existsNatOneDivLtDeg {G : ℕ → ℕ} (H : SharpMordellAllWith G) : SharpMordellAll := by
  intro γ n r hn _ hyp ε hε h hh
  obtain ⟨c, hc⟩ := H γ n hn hyp h hh
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨G (t + r + γ + n) + c, fun F _ _ deg P gen e => ?_⟩
  have h₁ := hc (t + r + γ + n) F (by omega) (by omega) P gen e
  have h₂ : 1 / (((t + r + γ + n : ℕ) : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) := by
    gcongr
    omega
  nlinarith [P.conductorNonneg]

theorem reducePos_2 (cmp : Comparable) (split : SplittingProperties) : PsiOfOne := by
  rintro γ n hn hyp h ⟨Φ, ν, ν', s, r, k, c, reduceInProof, -, pos, presImpl, all⟩ Ψ
  obtain ⟨c₁, h₁⟩ := cmp ⟨Φ, ν, ν', s, r, k, reduceInProof, pos, presImpl⟩ Ψ γ (n - 1) (by omega)
  obtain ⟨c₂, h₂⟩ := cmp Ψ ⟨Φ, ν, ν', s, r, k, reduceInProof, pos, presImpl⟩ γ (n - 1) (by omega)
  refine ⟨c + max c₁ c₂, fun F _ _ P v gen hvImpl => ?_⟩
  have e : P.degree = n - 1 := by
    obtain ⟨E, _, _, _, σ, -⟩ := hvImpl
    exact ((split F P E).1 _ σ).symm
  obtain ⟨w, hw, isOpenMemTarget⟩ := all F P gen e
  have := abs_le.1 isOpenMemTarget
  exact abs_le.2 ⟨by linarith [h₂ F P v w gen hvImpl hw, le_max_right c₁ c₂],
    by linarith [h₁ F P w v gen hw hvImpl, le_max_left c₁ c₂]⟩

end Arithmetic.SmoothCurve
