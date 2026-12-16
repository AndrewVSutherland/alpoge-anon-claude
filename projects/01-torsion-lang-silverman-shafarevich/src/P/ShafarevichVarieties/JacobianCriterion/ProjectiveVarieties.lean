import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3
import P.ShafarevichVarieties.JacobianCriterion.TransitionMap2
set_option autoImplicit false

theorem ProjectiveVarieties.projectiveVarieties_35 : ProjectiveVarieties.IdealAlgebraMapCondition := by
  intro N K L _ _ _ I
  refine ⟨le_antisymm (fun _ h => ProjectiveVarieties.BallEncardCondition.transitionMapImpl h) Ideal.le_comap_map, le_antisymm (fun g h => ProjectiveVarieties.BallEncardCondition.pNeNatDegree_2 fun p l => ?_) (Ideal.map_le_iff_le_comap.2 fun f h l => ?_),
    fun ι κ _ M g p h => ⟨fun i => ProjectiveVarieties.BallEncardCondition.inlGtInr p (g i), fun i => ProjectiveVarieties.BallEncardCondition.co p (g i), fun j => ?_⟩⟩
  · obtain ⟨e, m⟩ := h l
    refine ⟨e, ?_⟩
    rw [← ProjectiveVarieties.BallEncardCondition.evalGtIdentity, ProjectiveVarieties.BallEncardCondition.finrankEqSubmodule]
    exact ProjectiveVarieties.BallEncardCondition.zModIff p m
  · obtain ⟨e, m⟩ := h l
    refine ⟨e, ?_⟩
    rw [← ProjectiveVarieties.BallEncardCondition.finrankEqSubmodule (K := K), ← map_mul]
    exact Ideal.mem_map_of_mem _ m
  · simpa only [ProjectiveVarieties.BallEncardCondition.injectiveIdentity, ProjectiveVarieties.BallEncardCondition.evalGtIdentity] using ProjectiveVarieties.BallEncardCondition.zModIff p (h j)
