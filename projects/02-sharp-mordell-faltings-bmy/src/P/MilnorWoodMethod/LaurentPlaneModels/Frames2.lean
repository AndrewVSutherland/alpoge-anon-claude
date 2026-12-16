import P.MilnorWoodMethod.LaurentPlaneModels.SeparableEqEval
import P.MilnorWoodMethod.LaurentPlaneModels.MatrixIdentity

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem framesInProof_4 : TowerConditionTowerCondition := by
  intro cl existsCastSubmatrix fl dl ratFuncEqTop fa g k d C a u β φ f hk hg ⟨r, hr, hd, hvImpl⟩ hφ hf
  have h₀ : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hp := (hvImpl 0 h₀).2.2 φ f hφ hf
  have hA := existsCastSubmatrix.1 g _ (hvImpl 0 h₀).2.1
  obtain ⟨⟨h, hh⟩, -, -, hSLeUniv⟩ := fl _ g k φ f hA hk hp.1 hp.2.1
  obtain ⟨χ, E, P, H, han, memSpanPair, hH⟩ :=
    separableEqEval cl ratFuncEqTop fa d h₀ hd (fun s hs => ⟨(hvImpl s hs).1, (hvImpl s hs).2.1⟩) hk hg a h
  have hEtaleCoordinatesBound := (hH 0 h₀).2 φ f h (u 0) hφ hf (fun i => (memSpanPair i).symm) hp
  refine ⟨fun z i => (∑ j, P i j (z.1, z.2.1) * z.2.2 ^ (j : ℕ)) / E (z.1, z.2.1), h,
    ⟨χ, (han (0, β) h₀).1.continuousAt, ?_, ?_⟩, fun w hw i => ?_⟩
  · obtain ⟨c, hc, hComputableGt⟩ := (dl _ g k φ f hA hk hp.1 hp.2.1).2.2.1 _ h hp.2.2.2 hh
    refine valueNeZero_206 (χ := fun T => χ (0, T)) (monicInProof_2 (u 0).2).ne_zero hc
      ((han (0, β) h₀).1.continuousAt.comp (Continuous.prodMk_right (0 : ℂ)).continuousAt) ?_
    filter_upwards [(hSLeUniv d (u 0) hp.2.2.1).1] with T hT
    obtain ⟨-, hdegImpl, hb⟩ := (hSLeUniv d (u 0) hp.2.2.1).2 T
    rw [← hComputableGt T (ptsEqK_2 hT hdegImpl (hb hT)), (hEtaleCoordinatesBound T hT).1]
  · filter_upwards [isOpen_ball.mem_nhds h₀] with s hs
    obtain ⟨-, hC, hplImpl⟩ := hvImpl s hs
    let φ' : (C s).ring := ⟨_, (((cl g ℂ _ hC).2.2.2.1 k hg _).2 ⟨a, rfl⟩).1⟩
    let f' : (C s).ring := ⟨(C s).f (k + 1), Algebra.subset_adjoin ⟨k + 1, rfl⟩⟩
    let h' : Fin k → (C s).ring := fun i => ⟨H s i, (hH s hs).1 i⟩
    have hp' := hplImpl φ' f' rfl rfl
    have key := (hH s hs).2 φ' f' h' (u s) rfl rfl (fun _ => rfl) hp'
    obtain ⟨⟨b', hb'⟩, -, -, hCountSizeIdentity⟩ := fl _ g k φ' f' (existsCastSubmatrix.1 g _ hC) hk hp'.1 hp'.2.1
    have hbij := (hCountSizeIdentity d (u s) hp'.2.2.1).2
    have hx : ∀ T, ((u s).F T).Separable → ∀ x ∈ pts φ' T, ∀ i,
        (∑ j, P i j (s, T) * x f' ^ (j : ℕ)) / E (s, T) = x (h' i) := fun T hT x hx i => by
      rw [← (key T hT).2.2 x hx i, mul_div_cancel_left₀ _ (key T hT).2.1]
    refine ⟨fun z hz => analyticAtGtSum_4 z.2 (han (s, z.1) hs).2.1 (han (s, z.1) hs).2.2 (key z.1 hz.2.1).2.1, ?_,
      fun T hT => ?_⟩
    · choose M hM using fun i => hb'.ptsLeEval (h' i) β 1
      refine ⟨∑ i, |M i|, fun z hz => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
      obtain ⟨x, hxTImpl, hxz⟩ := ((hbij z.1).2.2 hz.2.1).surjOn
        (mem_rootSet.2 ⟨(hbij z.1).1.ne_zero, by simpa using hz.2.2⟩)
      have hxi := hx z.1 hz.2.1 x hxTImpl i
      simp only at hxz ⊢
      rw [← hxz, hxi]
      exact ((hM i x (hxTImpl.symm ▸ hz.1)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i))
    · rw [← (key T hT).1]
      exact matrixIdentity_717 hT ((hbij T).2.2 hT) h'
        (fun Y i => (∑ j, P i j (s, T) * Y ^ (j : ℕ)) / E (s, T)) (hx T hT)
  · simp only
    rw [← (hEtaleCoordinatesBound _ hw).2.2 w rfl i, mul_div_cancel_left₀ _ (hEtaleCoordinatesBound _ hw).2.1]

end Arithmetic.MilnorWood.PointedCurveAlgebra
