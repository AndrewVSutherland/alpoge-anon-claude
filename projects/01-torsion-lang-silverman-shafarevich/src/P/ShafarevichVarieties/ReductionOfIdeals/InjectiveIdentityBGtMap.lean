import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.ReductionOfIdeals.Large
import P.ShafarevichVarieties.ReductionOfIdeals.SubtypeIdentity

open MvPolynomial Set IsLocalRing

namespace ProjectiveVarieties.D

theorem injectiveIdentityBGtMap : SmoothHypersurfacesBGtSummandData → ValuationSubringIdealCondition_3 → IsHomogeneousInrBoundCondition_2 := by
  intro o injectiveIdentity N n d a b K _ _ O I finsuppAntidiagIffDegree _ q D G hG e
  have hI := ((o.bGt N n K I).1 d a b finsuppAntidiagIffDegree).2.1
  have le : gen G ≤ I.comap (map O.subtype) := Ideal.span_le.2 (range_subset_iff.2 fun j => (hG j).1)
  have frameInProof_97 : inrBound I = I := by
    have e : I = inrBound (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext finsuppAntidiagIffDegree.cut
    exact (congrArg inrBound e).trans ((o.sat N K _).2.1.trans e.symm)
  obtain ⟨t, ht⟩ := submoduleMatrix_10.largeImpl ((o.gen N _ _ (toAffinePoint (residue O) G)).2.1 (fun _ => D) fun j => (hG j).2.map _).1
  refine le_antisymm (fun f hf => Ideal.mem_comap.2 (frameInProof_97.le fun l => ?_)) fun f hf l => ⟨t, ?_⟩
  · obtain ⟨r, hr⟩ := hf l
    exact ⟨r, by simpa using Ideal.mem_comap.1 (le hr)⟩
  rw [← sum_homogeneousComponent f, Finset.mul_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨⟨W, hW⟩, -⟩ := injectiveIdentity N (t + i) K O I
  refine CardBallCondition.subtypeIdentity_2 (Submodule.fg_span (finite_range W)) hW (fun g m => ⟨le m, ((o.gen N _ _ G).2.1 (fun _ => D) fun j => (hG j).2).1 g m _⟩) (fun g m => hI g m _)
    (fun g m => ((o.gen N _ _ G).2.2.2 _ (residue O)).1.le (ht _ (Nat.le_add_right t i) _ (e.ge ((o.sat N _ _).1 (Ideal.mem_map_of_mem _ ((hW g).1 m).1))) (((hW g).1 m).2.map _))) _
    ((hW _).2 ⟨?_, (isHomogeneous_X_pow l t).mul (homogeneousComponent_isHomogeneous i f)⟩)
  rw [map_mul, CardBallCondition.homogeneousComponentEqBind]
  exact I.mul_mem_left _ (hI _ hf i)

end ProjectiveVarieties.D
