import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3
import P.ShafarevichVarieties.JacobianCriterion.AevalIdentity

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial SmoothHypersurfaces

theorem smoothHypersurfaces_39 : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3 → IdealInrBoundCondition → SubringGenCondition → IdealAlgebraMapCondition → IdealMoveCondition → IdealMoveCondition_2 → GenMoveCondition → SubmoduleSpanCondition_33 := by
  intro constantCoeffEqAdd mulBoundInProof gb fb mv matrixInProof_8 smImpl N n d a b K J _ _ G ⟨evalEqZero_3, aevalEqSpan, lin, top⟩
  refine ⟨fun L _ φ => ?_, fun G' g e => ?_⟩
  · let _ := φ.toAlgebra
    obtain ⟨e1, -, -, e4⟩ := (gb N K J G).2.2.2 L φ
    have e2 : inrBound (gen (toAffinePoint φ G)) = (inrBound (gen G)).map (map (algebraMap K L)) := (congrArg inrBound e1).trans (fb N K L (gen G)).2.1
    have f3Impl := (fb N K L (inrBound (gen G))).2.2
    refine ⟨e4 n d a b evalEqZero_3, ?_, ?_, ?_⟩
    · rw [e1]
      exact ((mulBoundInProof N K (gen G)).2.2.2.2.2.2 L φ).2.2.2.1 aevalEqSpan
    · rw [e2]
      exact CoordApplyLinearCombinationReprTheory.isHomogeneousMemAlgebraMap f3Impl lin
    · rw [e2]
      exact CoordApplyLinearCombinationReprTheory.aevalIdentity_2 f3Impl top
  · obtain ⟨-, -, -, modelInProof, sizeInProof, -, -, modelInProof_4, -⟩ := mv N K (gen G) g
    obtain ⟨-, prodEqMul, -, -, -, -, -, -, modelInProof_5⟩ := mv N K (inrBound (gen G)) g
    have e1 : gen G' = move g (gen G) := by
      rw [← sizeInProof J G]
      exact (Submodule.span_span_of_tower K (AddSubmonoidSubmoduleCarrier N K) _).symm.trans
        ((congrArg (fun S : Submodule K (AddSubmonoidSubmoduleCarrier N K) => Submodule.span (AddSubmonoidSubmoduleCarrier N K) (S : Set (AddSubmonoidSubmoduleCarrier N K))) e).trans (Submodule.span_span_of_tower K (AddSubmonoidSubmoduleCarrier N K) _))
    have h : ∀ j, (G' j).IsHomogeneous d := fun j => by
      have l : Submodule.span K (Set.range fun j => subst g.val (G j)) ≤ homogeneousSubmodule (Fin N) K d :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (constantCoeffEqAdd N K (G j)).2.2.1 g.val d (evalEqZero_3.1 j))
      exact l (e.le (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨e₀, γ, c⟩ := evalEqZero_3.2.2
    obtain ⟨e', γ', c', -⟩ := (matrixInProof_8 N n a b K (gen G) g).1 e₀ γ c
    refine ⟨⟨h, (smImpl N _ K J J G G' g e1).2 evalEqZero_3.2.1, e', γ', ?_⟩, ?_, ?_, ?_⟩
    · rw [e1]
      exact c'
    · rw [e1]
      exact modelInProof_4 aevalEqSpan
    · rw [e1, modelInProof]
      exact modelInProof_5 (mulBoundInProof N K (gen G)).2.1 lin
    · rw [e1, modelInProof, e]
      intro f m q
      have e2 : subst g.val (subst (g⁻¹).val f) = f := by rw [(constantCoeffEqAdd N K f).2.1, Units.inv_mul, (constantCoeffEqAdd N K f).1]
      have r := top _ ((prodEqMul _).1 (e2.symm ▸ m)) ((constantCoeffEqAdd N K f).2.2.1 (g⁻¹).val d q)
      have s := Submodule.mem_map_of_mem (f := (aeval (fun i => ∑ j, C (g.val i j) * X j) : AddSubmonoidSubmoduleCarrier N K →ₐ[K] AddSubmonoidSubmoduleCarrier N K).toLinearMap) r
      rw [Submodule.map_span, ← Set.range_comp] at s
      rw [← e2]
      exact s

end ProjectiveVarieties
