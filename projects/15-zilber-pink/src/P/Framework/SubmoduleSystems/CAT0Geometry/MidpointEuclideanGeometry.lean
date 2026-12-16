module

public import P.Framework.SubmoduleSystems.CAT0Geometry.DistBound2

@[expose] public section

open Filter Topology Set
namespace ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory
variable {X : Type*} [MetricSpace X]

section
variable [IsCompleteCAT0 X]

theorem closureInProof_2 {K : Set X} (h : IsGeodesicallyConvex K) : IsGeodesicallyConvex (closure K) := by
  intro x hx y hy t ht
  obtain ⟨u, hu, tendstoAtTop_26⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨v, hvImpl, hvy⟩ := mem_closure_iff_seq_limit.1 hy
  exact mem_closure_of_tendsto (tendstoGt_7 tendstoAtTop_26 hvy tendsto_const_nhds (fun _ => ht) ht)
    (Eventually.of_forall fun n => h _ (hu n) _ (hvImpl n) t ht)

theorem rangeInProof_23 {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] [Nonempty X] {f : X → Y}
    (hf : Isometry f) : IsClosedConvexNonempty (range f) where
  closed := hf.isClosedEmbedding.isClosed_range
  convex := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t ht
    exact ⟨geodesicPoint a b t, iccDistEq hf.lipschitzWith (hf.dist_eq a b) ht⟩
  ne := range_nonempty f

theorem toCompleteSpaceClosed {K : Set X} (h : IsClosedConvexNonempty K) : IsCompleteCAT0 K :=
  haveI := h.closed.completeSpace_coe
  { exists_mid_dist_sq_le := fun x y => ⟨⟨mid x.1 y.1, h.convex _ x.2 _ y.2 _ latticeIffDen⟩,
      fun z => distBound_20 x.1 y.1 z.1⟩ }

end

theorem cauchySeqInProof_3 {x y m : ℕ → X} {a b : X} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (hm : ∀ n, DistCondition_3 (x n) (y n) (1 / 2) (m n)) : CauchySeq m := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have key : ∀ n k, dist (m n) (m k) ^ 2 ≤ ((dist (x n) (y n) / 2 + dist (x n) (x k)) ^ 2
      + (dist (x n) (y n) / 2 + dist (y n) (y k)) ^ 2) / 2 - dist (x k) (y k) ^ 2 / 4 := by
    intro n k
    have matrixAddBoundGt := dist_triangle (m n) (x n) (x k)
    have ty := dist_triangle (m n) (y n) (y k)
    rw [dist_comm (m n) (x n), (hm n).left latticeIffDen] at matrixAddBoundGt
    rw [(hm n).right latticeIffDen] at ty
    linarith [hm k (m n), pow_le_pow_left₀ dist_nonneg matrixAddBoundGt 2, pow_le_pow_left₀ dist_nonneg ty 2]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun p => (le_abs_self _).trans (Real.abs_le_sqrt (key p.1 p.2))) ?_
  have x1 := hx.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have y1Impl := hy.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have x2Impl := hx.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  have y2 := hy.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  convert (((((x1.dist y1Impl).div_const 2).add (x1.dist x2Impl)).pow 2).add
    ((((x1.dist y1Impl).div_const 2).add (y1Impl.dist y2)).pow 2) |>.div_const 2
    |>.sub (((x2Impl.dist y2).pow 2).div_const 4)).sqrt using 2
  · rfl
  · rw [dist_self, dist_self]; ring_nf; simp

theorem priorityNormedAddCommGroup [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m,
    ∀ z ∈ D, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) :
    IsCompleteCAT0 X := by
  refine { exists_mid_dist_sq_le := fun x y => ?_ }
  obtain ⟨u, hu, tendstoAtTop_26⟩ := mem_closure_iff_seq_limit.1 (hD x)
  obtain ⟨v, hvImpl, hvy⟩ := mem_closure_iff_seq_limit.1 (hD y)
  choose m hm using fun n => h _ (hu n) _ (hvImpl n)
  have hallImpl : ∀ n z, dist z (m n) ^ 2 ≤
      (dist z (u n) ^ 2 + dist z (v n) ^ 2) / 2 - dist (u n) (v n) ^ 2 / 4 := fun n =>
    hD.induction (hm n) (isClosed_le (by fun_prop) (by fun_prop))
  have hptImpl : ∀ n, DistCondition_3 (u n) (v n) (1 / 2) (m n) := fun n z => by linarith [hallImpl n z]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeqInProof_3 tendstoAtTop_26 hvy hptImpl)
  exact ⟨c, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hc).pow 2)
    ((((tendsto_const_nhds.dist tendstoAtTop_26).pow 2).add ((tendsto_const_nhds.dist hvy).pow 2)).div_const 2
      |>.sub (((tendstoAtTop_26.dist hvy).pow 2).div_const 4)) (hallImpl · z)⟩

theorem midpointEuclideanGeometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : IsCompleteCAT0 E where
  exists_mid_dist_sq_le x y := ⟨(1 / 2 : ℝ) • (x + y), fun z => by
    have := parallelogram_law_with_norm ℝ (z - x) (z - y)
    rw [dist_comm x y]; simp only [dist_eq_norm]
    rw [← sub_sub_sub_cancel_left x y z,
      show z - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • ((z - x) + (z - y)) by module, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    linarith⟩

end ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory
