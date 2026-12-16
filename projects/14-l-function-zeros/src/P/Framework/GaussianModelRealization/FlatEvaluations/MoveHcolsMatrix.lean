module

public import P.Framework.GaussianModelRealization.FlatEvaluations.HyperfilterLeAtTopFinSumFinEquiv
public import P.Framework.GaussianModelRealization.FlatEvaluations.TagMove
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.HFExistsFlat
public import P.Framework.GaussianModelRealization.GaussianModels.InfiniteExistsNotMemFinset
public import P.Framework.GaussianModelRealization.GaussianModels.TendstoGtCard
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem moveHcolsMatrix (F : Flat) (hF : F.IsPositivelyHomogeneous) : Nonempty (FlatMassMoveMoveData F) := by
  obtain ⟨r, hr, hsh⟩ := existsUltrafilterOfLe F
  have h0 : MatrixMoveTagData r := ⟨hsh, hr.move, hr.differentialEqAevalAeval, hr.add⟩
  obtain ⟨ρ⟩ := r.hcolsMatrix
  obtain ⟨m⟩ := h0.leSupRightAevalIff ρ
  refine ⟨⟨m.W.N, h0.eNNRealLeMetric m, m.F, h0.moveEqStep m, h0.subEqSubmoduleSystem m, h0.add' m,
    infiniteExistsNotMemFinset h0 m fun _ _ hd => hFExistsFlat hF hr h0 hd, ?_⟩⟩
  intro σ κ _ _ _ s I E hs U hU
  obtain ⟨w⟩ := hFExistsFlat hF hr h0 (disjoint_empty_right I)
  obtain ⟨V, hVU, hV, hmem⟩ := mem_nhds_iff.1 hU
  refine mem_of_superset (eventually_curry_iff.2 ?_) (Set.preimage_mono hVU)
  filter_upwards [tendstoGtCard h0 m w.A s ⟨fun i => ⟨(hs.1 i).1, (hs.1 i).2.1⟩, hs.2⟩
    (hV.mem_nhds hmem), eventually_gt_atTop 0] with L hL hL0Impl
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul] at hL
    exact .of_forall fun j => by simpa [cardSSup] using hL
  have t := ((hr.tendstoGtElimDistinct hF s I E hs (Nat.cast_pos.2 hL0Impl)).sub_const
    ((L : ℝ) * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
  rw [← mul_sub] at t
  exact (t.congr fun j => by simp only [cardSSup]; ring) (hV.mem_nhds hL)

end ArithmeticProofFramework.FlatRealization
