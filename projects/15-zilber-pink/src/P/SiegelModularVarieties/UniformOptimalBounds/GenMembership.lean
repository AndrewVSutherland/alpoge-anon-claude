import P.SiegelModularVarieties.UniformOptimalBounds.HImageDisjoint
import P.SiegelModularVarieties.NoetherianClosedSets.SomeMemForallUpdateIff

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.U.SubfieldSubringCondition
open SiegelModularVarieties

theorem genMembership_3 (f : subgroupRingAut) : SubringContainsSpecialLinear_7 := fun detEqFromCols g j M W K l1 l2Impl _ _ hW => by
  have m1 := f.coeffX_7 g M _ l1.1
  have prodEqMul := f.coeffX_7 _ M _ l2Impl.1
  have n1 := (f.submoduleMatrix_13 _ _ _ (f.coeffX_2 _ _ _ _ _ m1).1).2.2.2.2
  have n2Impl := (f.submoduleMatrix_13 _ _ _ (f.coeffX_2 _ _ _ _ _ prodEqMul).1).2.2.2
  have H : filterInProof_5 (pNeEval g) (spanBound M) (pNeEval (j * g)) (spanBound M) (F.Subvariety (pNeEval g) (F.isHomogeneousIdentity (spanBound M)))
      (F.dim (pNeEval g) (F.isHomogeneousIdentity (spanBound M))) (F.Subvariety (pNeEval (j * g)) (F.isHomogeneousIdentity (spanBound M)))
      (F.dim (pNeEval (j * g)) (F.isHomogeneousIdentity (spanBound M))) fromBlocksIdentity fun c i => c ∘ Sum.map (idealInProof i) (idealInProof i) := by
    refine ⟨fun W K a b => ((f.binaryPolynomial _ _ _ _ _ m1).1 W K a b).imp fun p c => ⟨c.1, fun τ h => (c.2 h).2⟩,
      fun W a => ⟨a.2.1, a.1⟩, fun W d a b => ?_, m1.ne, (f.coeffX_3 _ _ _ _ _ prodEqMul).1, fun W W' a => (n2Impl.2 W a).2 W',
      fun τ h => ⟨((detEqFromCols g j).1 τ h).1, ((detEqFromCols g j).1 τ h).2 M⟩, fun u => ⟨Sum.elim
        (fun a => u (finProdFinEquiv.symm a).1 (.inl (finProdFinEquiv.symm a).2))
        fun a => u (finProdFinEquiv.symm a).1 (.inr (finProdFinEquiv.symm a).2), ?_⟩⟩
    · have h := (n1 W a).1.1
      rw [b] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    · funext i o
      cases o <;> simp only [Function.comp, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, idealInProof,
        Equiv.symm_apply_apply]
  obtain ⟨p, h1, h2, Y, h3, h4⟩ := H.rangeEqIdeal hW K
  exact ⟨p, h1, h2, h4.trans (n2Impl.1 _ _ h3)⟩

end SiegelOptimalBounds.U.SubfieldSubringCondition
