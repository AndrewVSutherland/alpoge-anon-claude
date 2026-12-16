import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckBound2
import P.EffectiveAbelianVarieties.UniformTorsionBounds.Conj
import P.EffectiveAbelianVarieties.UniformTorsionBounds.MkValGt
set_option autoImplicit false

open CanonicalHeights.P.TransposeMulTraceMulCycleTheory Matrix Module in
theorem CanonicalHeights.P.gMemAdjoin (canonicalHeights_16 : CanonicalHeights.SubringSubmoduleCondition_4) (leRflSubMembership : TorsionPoints.MatrixSubgroupCondition) (spanIdentity_17 : TorsionPoints.ContainsSpecialLinearMinpoly) (continuousLinearMapProj : TorsionPoints.MatrixContainsSpecialLinearCondition) (adjInlInr : TorsionPoints.MatrixAddSubgroupCondition_2) (adj : TorsionPoints.OneTraceCondition)
    (nm : TorsionPoints.PrimrecPrimrecRelCondition_2) : CanonicalHeights.FiniteDimensionalSubringCondition := by
  intro h e W c ε θ minpolyIdentity k fd lv y hy hl
  obtain ⟨a, rfl⟩ := valGtEqY y hl
  rcases h with _ | n
  · rw [Subsingleton.elim (valGt a) 0]
    exact zero_mem _
  obtain ⟨R, sc, hb⟩ := nm.2.2 n
  have q := (k.equivMap e.toRatAlgHom).toLinearEquiv
  have s : W ∈ SiegelModularVarieties.pNeEval (n + 1) := minpolyIdentity.sg
  have le : n + 1 ≤ 32 * (n + 1) ^ 2 := (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos 31))
  have g := gen leRflSubMembership spanIdentity_17 continuousLinearMapProj adjInlInr adj nm (R := R) ⟨sc.1, fun h' l => sc.2 h' (l.trans le)⟩ q.finiteDimensional
    (elimBound_3 minpolyIdentity k fun s N n0 => (lv s N n0).imp fun U u =>
      ⟨u.1, fun a ha => (canonicalHeights_16 _ e W c ε θ minpolyIdentity k lv).2 s N U a n0 u.1 u.2.1 ha⟩) a (specIdentity_2 s hy)
  rw [← q.finrank_eq] at g
  have d0 : 0 < finrank ℚ k := finrank_pos
  have hC : TorsionPoints.finrankEqSubmodule 99 R (finrank ℚ k) ≤ (2 * finrank ℚ k) ^ ack 7 (n + 1) :=
    (hb _ d0).trans (ackBound 5 n _ (Nat.le_add_right 3 2) d0)
  generalize TorsionPoints.finrankEqSubmodule 99 R (finrank ℚ k) = X at g hC
  generalize (2 * finrank ℚ k) ^ ack 7 (n + 1) = C at hC ⊢
  refine (AddSubgroup.closure_le (AddSubgroup.comap mkValGt (AddSubgroup.closure
    {y' | CanonicalHeights.MatrixSymCondition W W C y' ∧ ∀ l ∈ ChartsAndUniformization.submoduleInProof_19 _, y' l ∈ ChartsAndUniformization.submoduleInProof_19 _}))).2
    (fun b hb => AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨?_, valGtMemSubmodule b⟩)) g
  obtain ⟨N, hN⟩ := morGtBound (TorsionPoints.P.TransposeMulSingleOneDotProductTheory.matrixIdentity_225 s) (injectiveInProof_74 s) fromRowsEqOne_2 hb.1
  have pd := ((SiegelModularVarieties.coefficientNormInProof_2 _).1 W s).2.2.1
  refine ⟨N, cardDistinct s hb.1 hN fun x => (distBound_4 pd (matrixIdentity_466 s hb.1) x).trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · have t := hb.2.trans (Nat.cast_le.2 hC)
    generalize J (Fin (n + 1)) ℤ * (bᵀ * -J (Fin (n + 1)) ℤ * b) = M at t
    have : (TorsionPoints.adjoinEqA ℝ M).trace = (M.trace : ℤ) := by simp only [trace, diag, map_apply, Int.cast_sum]
    rw [this]
    exact_mod_cast t
  · simpa using pd.posSemidef.dotProduct_mulVec_nonneg x
