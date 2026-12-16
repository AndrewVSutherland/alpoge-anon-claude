import P.PointedCurveHeights.FamilyHeightBounds.RestrictAtlas

namespace Arithmetic.SmoothCurve.FamilyHeightBounds
open CategoryTheory AlgebraicGeometry Module Height NodalFamilyLemmas

theorem chartCover : ArithmeticConditionCondition_70 := by
  intro Γ chartImpl Φ n N f isHomogeneousIdentity
  obtain ⟨ν, P, cover⟩ := Γ.restrictInProof_71 Φ.toNodalFamily
  choose c hc using fun j l => chartImpl Φ (P j).toEtaleCoordinates ((P j).u l) n N f isHomogeneousIdentity
  refine ⟨∑ j, ∑ l, c j l, fun E L _ _ _ _ q W p z G a α swapElim pl _ val => ?_⟩
  obtain ⟨j, m⟩ := TopologicalSpace.Opens.mem_iSup.1 (cover.ge (Set.mem_univ (comapAlgebraMap q)))
  have e : Φ.π (comapAlgebraMap q) = comapAlgebraMap (p 0 ≫ Φ.π) :=
    (congrArg comapAlgebraMap swapElim.specIdentity.1).trans (congrArg (p 0 ≫ Φ.π) (Subsingleton.elim (α := Spec (.of E)) _ _))
  obtain ⟨g, lamBinEntropy, b⟩ := ((P j).smooth _ ((P j).le m)).1 (e.symm ▸ swapElim.specIdentity.2.2.2)
  obtain ⟨φ, hφ⟩ := ((Γ.restrictInProof_3 _ (P j).U L).1 q).1 m
  let ψ : (P j).B →+* L := φ
  have k : ψ (algebraMap (P j).A (P j).B g) ≠ 0 :=
    (hφ _).2.2 ((Scheme.basicOpen_appLE Φ.π _ _ (P j).le g).ge ⟨m, b⟩)
  rw [(P j).eq' g lamBinEntropy, map_sum] at k
  obtain ⟨l, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
  rw [map_mul] at k
  exact (hc j l E L q W p z G a α swapElim pl ((hφ _).2.1 (right_ne_zero_of_mul k)) val).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Finset.single_le_sum
      (f := fun j => ∑ l, c j l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) (add_nonneg (add_nonneg (Finset.sum_nonneg
        fun _ _ => zero_le_logHeight₁ _) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)) (Nat.cast_nonneg _)))

end Arithmetic.SmoothCurve.FamilyHeightBounds
