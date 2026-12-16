import P.MilnorWoodMethod.GenericSimpleBranching.PolynomialIdentity

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {g k : ℕ} {C : MvPolynomialPolynomialConstBallData ℂ g}

private def subsetAdjoin_3 (C : MvPolynomialPolynomialConstBallData ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem subsetAdjoinEqZero (hC : C.IsAdmissibleImpl) {j : ℕ} (hj : j ∈ C.cardLeDistBound) : subsetAdjoin_3 C j = 0 :=
  Subtype.ext (hC.zero j hj)

theorem submoduleEqLinearMap (cl : CardInjectiveSupportMonomialPrimes) (hC : C.IsAdmissibleImpl) :
    ∃ e : Module.Basis {j : ℕ // j ∉ C.cardLeDistBound} ℂ C.ring, ∀ j, (e j).1 = C.f j := by
  have hli : LinearIndependent ℂ fun j : {j : ℕ // j ∉ C.cardLeDistBound} => subsetAdjoin_3 C j := by
    refine linearIndependent_iff'.2 fun s c h i hi => ?_
    have h' := congrArg (fun y : C.ring => y.1.coeff (-(i.1 : ℤ))) h
    simp only [AddSubmonoidClass.coe_finsetSum, smulDefSubalgebraEq, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      subsetAdjoin_3, ZeroMemClass.coe_zero, HahnSeries.coeff_zero] at h'
    rw [Finset.sum_eq_single_of_mem i hi] at h'
    · simpa [hC.mvPolynomialEqCoeff _ i.2 _ i.2] using h'
    · intro j _ hj
      rw [hC.mvPolynomialEqCoeff _ j.2 _ i.2, ite_eq_right fun e => hj (Subtype.ext e).symm, smul_zero]
  refine ⟨Module.Basis.mk hli fun y _ => ?_, fun j => by rw [Module.Basis.mk_apply]; rfl⟩
  obtain ⟨m, hm⟩ := existsOrderToNat y.1
  have hy : y = ∑ j ∈ Finset.range (m + 1), y.1.coeff (-(j : ℤ)) • subsetAdjoin_3 C j := Subtype.ext (by
    simpa only [AddSubmonoidClass.coe_finsetSum, smulDefSubalgebraEq, subsetAdjoin_3] using (cl g ℂ C hC).2.1 y.1 y.2 m hm)
  rw [hy]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  by_cases hj : j ∈ C.cardLeDistBound
  · rw [subsetAdjoinEqZero hC hj]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

theorem subalgebraEqTop_2 (cl : CardInjectiveSupportMonomialPrimes) (existsCastSubmatrix : IsAdmissibleSubalgebraCondition) (hC : C.IsAdmissibleImpl)
    (e : Module.Basis {j : ℕ // j ∉ C.cardLeDistBound} ℂ C.ring) (he : ∀ j, (e j).1 = C.f j) (A' : Subalgebra ℂ C.ring) {δ : ℕ}
    (hδ : Module.rank ℂ (C.ring ⧸ Subalgebra.toSubmodule A') = δ) (hk : 0 < k) (hcomapInProof_2 : 2 * (g + δ) ≤ k) :
    Subalgebra.toSubmodule A' ⊔ Submodule.span ℂ (e '' ((Finset.range k).subtype (· ∉ C.cardLeDistBound))) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨y', hy', a, h⟩ := polynomialIdentity_28 cl existsCastSubmatrix hC A' hδ hk hcomapInProof_2 y
  have hy : y = y' + ∑ j, a j • subsetAdjoin_3 C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, smulDefSubalgebraEq, subsetAdjoin_3] using h)
  rw [hy]
  refine Submodule.add_mem_sup hy' (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
  by_cases hj : j.1 ∈ C.cardLeDistBound
  · rw [subsetAdjoinEqZero hC hj]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨j, hj⟩, by simp, Subtype.ext (he _)⟩

theorem coeffConditionNotMem (cl : CardInjectiveSupportMonomialPrimes) (hC : C.IsAdmissibleImpl) (e : Module.Basis {j : ℕ // j ∉ C.cardLeDistBound} ℂ C.ring)
    (he : ∀ j, (e j).1 = C.f j) (hk : 2 * g ≤ k) (hk' : k ∉ C.cardLeDistBound)
    (a : ((Finset.range k).subtype (· ∉ C.cardLeDistBound)) → ℂ) :
    CoeffCondition_2 k (e ⟨k, hk'⟩ + ∑ i : ((Finset.range k).subtype (· ∉ C.cardLeDistBound)), a i • e i : C.ring).1 := by
  have hf : CoeffCondition_2 k (C.f k) := (((cl g ℂ C hC).2.2.2.1 k hk _).2 ⟨0, by simp [shift]⟩).2
  simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, smulDefSubalgebraEq, he]
  refine hf.coeffCondition_15 (AbsoluteValueMvPolynomialCondition.mprInProof fun i _ => AbsoluteValueMvPolynomialCondition.smul _ fun n hn => ?_)
  have hi : i.1.1 < k := Finset.mem_range.1 (Finset.mem_subtype.1 i.2)
  exact (cl g ℂ C hC).2.2.1 _ n (by omega) (by omega)

end Arithmetic.MilnorWood.PointedCurveAlgebra
