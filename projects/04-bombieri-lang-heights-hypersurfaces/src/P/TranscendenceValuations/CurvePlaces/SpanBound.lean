import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.AlgebraicIndependenceCount.LTensorLapply
set_option autoImplicit false

noncomputable section
namespace UniformPoints.ValuationLeOneIffPowLePowLeftTheory.Y
open Set TensorProduct MvPolynomial IntermediateField UniformPoints.S UniformPoints.RelCardinalTheory.S
theorem spanBound_4 (uniformPoints_49 : UniformPoints.S.IsAlgClosedAdjoinCondition) (distIdentity_6 : UniformBounds.IsAlgClosedCharZeroCondition_4) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) : UniformPoints.Y.SubmoduleCondition_13 := by
  intro k _ ac _ L π ρ σ _ _ _ _ _ β i R Z w G fg ir hR p ⟨mp, bp, residueEqZero, ap, dp⟩ q' ⟨mvPolynomialInProof_5, mulSumProdUnivTwo, aevalIff_2, aMembership, dq⟩ gp
  obtain ⟨F, _, _, η, equivFinInProof, hη⟩ := gen Z ir.2.1 ir.2.2
  obtain ⟨L', _, _, _, _, j, fr⟩ := evalEqSum.2 k L fg F
  have ld := (evalEqSum.1 k F L' L j fg (fun a h => mem_bot.2 (minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)))) fr).2.1
  have hZImpl (r : MvPolynomial π k) : aeval η r = 0 ↔ ∀ s ∈ (fun x => (aeval x : MvPolynomial π k →ₐ[k] k)) '' Z, s r = 0 := (hη r).trans ⟨fun h _ ⟨x, m, q⟩ => q ▸ h x m, fun h x m => h _ ⟨x, m, rfl⟩⟩
  let a (o : Option (Option σ)) : MvPolynomial π k ⊗[k] L := ∑ l, X (i o l) ⊗ₜ β l
  have e1 (q : π → k) (o) : polynomialMvPolynomial (aeval q) (.id k L) (a o) = ∑ l, q (i o l) • β l := by simp [a, smulDefProdGtEq]
  have e2 (o) : polynomialMvPolynomial (aeval η) j (a o) = ∑ l, η (i o l) • (j ∘ β) l := by simp [a, smulDefProdGtEq]
  have vAddRingChar (q : π → k) : w q = fun o => polynomialMvPolynomial (aeval q) (.id k L) (a (some o)) / polynomialMvPolynomial (aeval q) (.id k L) (a none) := funext fun o => by rw [e1, e1]; rfl
  obtain ⟨w', hw, hAeval_2⟩ : ∃ w' : Option σ → L', (w' = rtImpl (j ∘ β) fun o l => η (i o l)) ∧ w' = fun o => polynomialMvPolynomial (aeval η) j (a (some o)) / polynomialMvPolynomial (aeval η) j (a none) :=
    ⟨_, rfl, funext fun o => by rw [e2, e2]; rfl⟩
  have r (q) (m : q ∈ Z) (n : ∑ l, q (i none l) • β l ≠ 0) {ν : Type} [Fintype ν] {c : ν → L} (h : subalgebraInProof_9 k (w q ∘ some) c) : subalgebraInProof_9 F (w' ∘ some) (j ∘ c) := by
    rw [vAddRingChar] at h
    rw [hAeval_2]
    exact pderivGt ld hZImpl ⟨q, m, rfl⟩ ((e1 q none).symm ▸ n) (a := fun s => a (some (some s))) h
  have a' : AlgebraicIndependent F (w' ∘ some) := subalgebraIffAlgebraicIndependent.1 (by simpa [Function.comp_def] using r p mp bp (subalgebraIffAlgebraicIndependent.2 ap))
  have intermediateFieldFrame : map (aeval η : MvPolynomial π k →ₐ[k] F).toRingHom R ≠ 0 := fun z => residueEqZero (MvPolynomial.ext _ _ fun d => by
    rw [coeff_map]
    exact (hη _).1 ((coeff_map _ R d).symm.trans (congrArg (·.coeff d) z)) p mp)
  have z : aeval w' (map (aeval η : MvPolynomial π k →ₐ[k] F).toRingHom R) = 0 := by
    rw [hAeval_2]
    refine rel ld hZImpl ⟨p, mp, rfl⟩ ((e1 p none).symm ▸ bp) R (forall_mem_image.2 fun q m n => ?_)
    rw [← vAddRingChar]
    exact hR q m (e1 q none ▸ n)
  obtain ⟨it, d⟩ := ringHomEqSupport a' intermediateFieldFrame z
  replace d : totalDegreeGt_2 F w' ≤ R.degreeOf none := d.trans (degreeOf_le_iff.2 fun m h => monomial_le_degreeOf _ (support_map_subset _ _ h))
  obtain ⟨C, hC⟩ := distIdentity_6 k F L' L j ac fg fr (adjoin F (range w')) (by
    subst hw
    exact uniformPoints_49 k F L' L j ac fg fr π ρ σ β i p η (eq_top_iff.2 fun c _ => (mem_adjoin_range_iff k η c).2 (equivFinInProof c)) (fun f h => (hη f).1 h p mp) bp ap
      (fun h => intermediateFieldFrame (algebraicIndependent_iff.1 h _ z)) (d.trans dp) gp)
  have key (q) (m : q ∈ Z) (n : ∑ l, q (i none l) • β l ≠ 0) (aevalIff_2 : map (eval q) R ≠ 0) (aMembership : AlgebraicIndependent k (w q ∘ some)) (dq : R.degreeOf none ≤ totalDegreeGt_2 k (w q)) : adjoin k (range (w q)) = C :=
    eq (ringHomEqSupport aMembership aevalIff_2 (hR q m n)).1 (fun o => by
      have := hC.le (subset_adjoin F _ (mem_range_self o))
      rw [hAeval_2] at this
      rw [vAddRingChar]
      exact zModIff ld hZImpl ⟨q, m, rfl⟩ ((e1 q none).symm ▸ n) equivFinInProof this) fun ν _ c matrixInProof_8 h =>
        (up it (fun n => hC.ge (subset_adjoin F _ (mem_image_of_mem j (matrixInProof_8 n)))) (linearIndependentAdjoin_2 (r q m n (subalgebraInProof_32 aMembership h)))).trans (d.trans dq)
  exact (key p mp bp residueEqZero ap dp).trans (key q' mvPolynomialInProof_5 mulSumProdUnivTwo aevalIff_2 aMembership dq).symm
end UniformPoints.ValuationLeOneIffPowLePowLeftTheory.Y
