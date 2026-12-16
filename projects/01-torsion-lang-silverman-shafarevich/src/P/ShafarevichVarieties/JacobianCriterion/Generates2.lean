import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3
import P.ShafarevichVarieties.JacobianCriterion.TransitionMap

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties

theorem generatesInProof_5 : IdealInrBoundCondition → SubringGenCondition → IdealAlgebraMapCondition → MatrixMvPolynomialCondition_2 → ExpSymSubmoduleValuationSubringData → GeneratesInProof := by
  intro constantCoeffEqAdd gb fb cr jt N c k J _ _ _ G rk aevalEqZero L _ φ x on
  classical
  obtain ⟨ι, κ, hΔ⟩ := rk L φ x on
  haveI : CharZero L := charZero_of_injective_ringHom φ.injective
  obtain ⟨b1Impl, b2Impl, -⟩ := (gb N k J G).2.2.2 L φ
  have b3Impl := ((gb N k (Fin c) (G ∘ ι)).2.2.2 L φ).1
  obtain ⟨s1, s2, -, s4Impl, -⟩ := constantCoeffEqAdd N L (gen (toAffinePoint φ G))
  obtain ⟨-, -, -, -, -, -, valuationSubringMembership⟩ := constantCoeffEqAdd N k (gen G)
  have d : eval x (adjugateEqPerm (toAffinePoint φ (G ∘ ι)) id κ) ≠ 0 := by
    rw [show adjugateEqPerm (toAffinePoint φ (G ∘ ι)) id κ = adjugateEqPerm (toAffinePoint φ G) ι κ from rfl, b2Impl, eval_map]
    exact hΔ
  have oneMemPow : subringInProof_3 (gen (toAffinePoint φ G)) (RingHom.id L) x := by
    rw [b1Impl]
    exact ((valuationSubringMembership L φ).2.1 L (RingHom.id L) x).1.2 (by rwa [RingHom.id_comp])
  have hcovInProof : ∀ f ∈ inrBound (gen (toAffinePoint φ G)), eval x f = 0 := fun f hf =>
    (eval₂_id f).symm.trans (((s4Impl L (RingHom.id L) x).1.2 oneMemPow).2 f hf)
  have mem : ∀ l, toAffinePoint φ G l ∈ inrBound (gen (toAffinePoint φ G)) := fun l => s1 (Ideal.subset_span ⟨l, rfl⟩)
  have hW : ∀ j, ∀ f ∈ inrBound (gen (toAffinePoint φ G)), ∑ i, pderiv i f * detEqUpdate (toAffinePoint φ (G ∘ ι)) κ j (X i) ∈ inrBound (gen (toAffinePoint φ G)) := fun j => by
    have a : ∀ f ∈ gen (toAffinePoint φ G), ∑ i, pderiv i f * detEqUpdate (toAffinePoint φ (G ∘ ι)) κ j (X i) ∈ inrBound (gen (toAffinePoint φ G)) := fun f hf => by
      refine Submodule.span_induction
        (p := fun f _ => ∑ i, pderiv i f * detEqUpdate (toAffinePoint φ (G ∘ ι)) κ j (X i) ∈ inrBound (gen (toAffinePoint φ G))) ?_ (by simp)
        (fun a b _ _ ha hb => ?_) (fun a b hb h => ?_) hf
      · rintro _ ⟨l, rfl⟩
        have e : detEqUpdate (toAffinePoint φ (G ∘ ι)) κ j (toAffinePoint φ G l) =
            adjugateEqPerm (toAffinePoint φ G) (Fin.cons l ι : Fin (c + 1) → J) (Fin.cons j κ : Fin (c + 1) → Fin N) :=
          congrArg Matrix.det (Matrix.ext fun a b => Fin.cases rfl (fun _ => rfl) a)
        rw [← (cr N c L _ κ j).1, e, b2Impl, b1Impl]
        exact (valuationSubringMembership L φ).1 (Ideal.mem_map_of_mem _ (aevalEqZero _ _))
      · simp only [map_add, add_mul, Finset.sum_add_distrib]
        exact Ideal.add_mem _ ha hb
      · rw [smul_eq_mul, AddEqZeroIffOneSubDvdOneSubPowTheory.coeffIdentity_21]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ (s1 hb))
    intro f hf
    refine s2.le (show IsSaturated (inrBound (gen (toAffinePoint φ G))) _ from fun l => ?_)
    obtain ⟨e, he⟩ := (show IsSaturated _ f from hf) l
    have := a _ he
    rw [AddEqZeroIffOneSubDvdOneSubPowTheory.coeffIdentity_21] at this
    exact ⟨e, (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hf)).1 this⟩
  obtain ⟨j1Impl, j2Impl⟩ := jt N c L (toAffinePoint φ (G ∘ ι)) κ x (fun i => hcovInProof _ (mem (ι i))) d
  have le : gen (toAffinePoint φ (G ∘ ι)) ≤ inrBound (gen (toAffinePoint φ G)) := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact mem (ι i))
  have kroneckerMapEqTrace : ∀ l, ∃ h, eval x h ≠ 0 ∧ h * toAffinePoint φ G l ∈ gen (toAffinePoint φ (G ∘ ι)) := fun l => j2Impl _ _ fun r => by
    obtain ⟨q, q1Impl, q2Impl⟩ := j1Impl (toAffinePoint φ G l) r
    have := AddEqZeroIffOneSubDvdOneSubPowTheory.sMemEval κ x _ d (fun j i => detEqUpdate (toAffinePoint φ (G ∘ ι)) κ j (X i)) (fun j => (cr N c L _ κ j).2.2.1) _ hcovInProof hW r q q1Impl
      ((Submodule.sub_mem_iff_right _ (Ideal.mem_sup_left (mem l))).1 (sup_le_sup_right le _ q2Impl))
    rwa [this, map_zero, sub_zero] at q2Impl
  choose h h1 h2 using kroneckerMapEqTrace
  letI := φ.toAlgebra
  have totalDegreeIffEval := fun π => (fb N k L (gen (G ∘ ι))).2.2 Unit J (fun j _ => G j) (fun _ => ∏ l, h l) π fun j => by
    rw [Fintype.sum_unique]
    show toAffinePoint φ G j * ∏ l, h l ∈ (gen (G ∘ ι)).map (map φ)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_comm, mul_assoc]
    exact b3Impl.le (Ideal.mul_mem_left _ _ (h2 j))
  choose g g1 g2 using totalDegreeIffEval
  obtain ⟨π, hπ⟩ := AddEqZeroIffOneSubDvdOneSubPowTheory.transitionMapImpl x (∏ l, h l) (by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => h1 l) (fun π => g π ()) fun π => g1 π ()
  refine ⟨ι, κ, g π (), fun j => ?_, ?_⟩
  · have := g2 π j
    rwa [Fintype.sum_unique, mul_comm] at this
  · rw [eval₂_mul]
    exact mul_ne_zero hπ hΔ

end ProjectiveVarieties
