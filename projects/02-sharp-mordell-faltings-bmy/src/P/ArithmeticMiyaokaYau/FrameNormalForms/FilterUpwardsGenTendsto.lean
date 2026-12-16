import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights

open Filter Module DynamicalSetting
open scoped Classical

theorem filterUpwardsGenTendsto : HeightTransferAvoidsCentersCondition := by
  intro P I U K _ _ _ φ κ _ a hφ _ S T hS hT f hf
  obtain ⟨s, hsS, hs0⟩ := hS
  obtain ⟨t, htT, ht0Impl⟩ := hT
  filter_upwards [genTendsto hφ hf, hφ.lamNeZero hs0, hφ.lamNeZero ht0Impl] with i hi hsi hti
  intro E _ _ _ T' hinImpl
  have hS := (P.sum E T' S (fun x : S => φ i x) fun x => hinImpl x (Finset.mem_union_left _ x.2)).1
    fun h => hsi (congrFun h ⟨s, hsS⟩)
  have hT := (P.sum E T' T (fun x : T => φ i x) fun x => hinImpl x (Finset.mem_union_right _ x.2)).1
    fun h => hti (congrFun h ⟨t, htT⟩)
  have hfe : (fun v => f ⟨AlgebraicClosureCarrier, φ i, v⟩) =
      fun v => Real.log (⨆ x : S, v (φ i x)) - Real.log (⨆ x : T, v (φ i x)) := funext hi
  refine ⟨?_, ?_⟩
  · refine (hS.1.union hT.1).subset fun v hvImpl => ?_
    rw [Function.mem_support, hi] at hvImpl
    exact Function.support_sub (fun v => Real.log (⨆ x : S, T'.fin v (φ i x)))
      (fun v => Real.log (⨆ x : T, T'.fin v (φ i x))) hvImpl
  · rw [hfe]
    have hsum : ∀ g h : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ, (Function.support fun v => g (T'.fin v)).Finite →
        (Function.support fun v => h (T'.fin v)).Finite →
        T'.disjointUnionImpl (fun v => g v - h v) = T'.disjointUnionImpl g - T'.disjointUnionImpl h := by
      intro g h hg hh
      simp only [Ext.disjointUnionImpl, mul_sub, Finset.sum_sub_distrib, finsum_sub_distrib hg hh]
      ring
    rw [hsum _ _ hS.1 hT.1, hS.2, hT.2]
    simp only [mvPowerSeriesDvdDiagonal]
    ring

end Arithmetic.Parshin.SpecialisationHeights
