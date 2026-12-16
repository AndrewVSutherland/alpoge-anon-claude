import P.PointedCurveHeights.PointedCurveNormalForms.Preimage
import P.PointedCurveHeights.PointedCurveCells.AdjoinIdentity

noncomputable section

open scoped LaurentSeries TensorProduct

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms.MetricBallTheory.IsAlgClosedIsAdmissibleCondition.SingleZeroMulEqSmulLiftTmulTheory

open Arithmetic.MilnorWood.GenusImpl

variable {R : Type} [CommRing R] {g : ℕ}

def subsetAdjoin_2 (C : MvPolynomialPolynomialConstBallData R g) (l : {l : ℕ // l ∉ C.cardLeDistBound}) : C.ring :=
  ⟨C.f l, Algebra.subset_adjoin ⟨l, rfl⟩⟩

private theorem subalgebraCoeSmulEq {A : Subalgebra R R⸨X⸩} (c : R) (y : A) : (c • y).1 = c • y.1 := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, algebraMapEqHahnSeries, HahnSeries.single_zero_mul_eq_smul]

theorem linearIndependentSubsetAdjoin {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) : LinearIndependent R (subsetAdjoin_2 C) := by
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h := congrArg (fun y : C.ring => y.1.coeff (-(i.1 : ℤ))) hs
  simp only [AddSubmonoidClass.coe_finsetSum, subalgebraCoeSmulEq, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    smul_eq_mul, ZeroMemClass.coe_zero, HahnSeries.coeff_zero, subsetAdjoin_2] at h
  rw [Finset.sum_eq_single i ?_ (fun h => absurd hi h), hC.mvPolynomialEqCoeff i.1 i.2 i.1 i.2] at h
  · simpa using h
  · intro j _ hji
    have hNeInProof : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    rw [hC.mvPolynomialEqCoeff j.1 j.2 i.1 i.2]
    simp [hNeInProof]

theorem submoduleBound_98 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) :
    (⊤ : Submodule R C.ring) ≤ Submodule.span R (Set.range (subsetAdjoin_2 C)) := by
  classical
  intro y _
  let S := (NormalForms.MetricBallTheory.IsAdmissibleCoeffCondition.IsDomainEvalCondition.coeffDistinct_3 y.1).toFinset
  let w : ℕ → C.ring := fun l => if h : l ∈ C.cardLeDistBound then 0 else y.1.coeff (-(l : ℤ)) • subsetAdjoin_2 C ⟨l, h⟩
  have hw : ∀ l, w l ∈ Submodule.span R (Set.range (subsetAdjoin_2 C)) := fun l => by
    by_cases h : l ∈ C.cardLeDistBound
    · simp only [w, h, ↓reduceDIte]; exact zero_mem _
    · simp only [w, h, ↓reduceDIte]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hw' : ∀ l, (w l).1 = y.1.coeff (-(l : ℤ)) • C.f l := fun l => by
    by_cases h : l ∈ C.cardLeDistBound
    · simp only [w, h, ↓reduceDIte, ZeroMemClass.coe_zero, hC.zero l h, smul_zero]
    · simp only [w, h, ↓reduceDIte, subalgebraCoeSmulEq, subsetAdjoin_2]
  have hy : y.1 = ∑ l ∈ S, y.1.coeff (-(l : ℤ)) • C.f l := by
    conv_lhs => rw [(NormalForms.MetricBallTheory.IsAdmissibleCoeffCondition.IsDomainEvalCondition.valuationSubringAtPrimeIff C hC y.1).1 y.2]
    refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq, S]
    intro h0
    exact hl (by simp [h0])
  have hz : (∑ l ∈ S, w l) = y := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, hy]
    exact Finset.sum_congr rfl fun l _ => hw' l)
  rw [← hz]
  exact Submodule.sum_mem _ fun l _ => hw l

def valuationEqOne_4 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) : Module.Basis {l : ℕ // l ∉ C.cardLeDistBound} R C.ring :=
  Module.Basis.mk (linearIndependentSubsetAdjoin hC) (submoduleBound_98 hC)

theorem powIdentity_66 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (l : {l : ℕ // l ∉ C.cardLeDistBound}) :
    valuationEqOne_4 hC l = subsetAdjoin_2 C l := by
  simp [valuationEqOne_4]

def toFunAdditive (C : MvPolynomialPolynomialConstBallData R g) {L : Type} [CommRing L] (ρ : R →+* L) : C.ring →+* (C.map ρ).ring :=
  ((Arithmetic.MilnorWood.GenusImpl.BaseChange.toFunAlgebraMap ρ).comp (C.ring.val : C.ring →+* R⸨X⸩)).codRestrict
    (C.map ρ).ring fun y => Arithmetic.MilnorWood.GenusImpl.BaseChange.adjoinInductionMemMem ρ y.2

theorem formallySmoothInProof_6 {R : Type} [CommRing R] {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g)
    (hC : C.IsAdmissibleImpl) [Algebra.FormallySmooth R C.ring] {L : Type} [Field L] (ρ : R →+* L) :
    Algebra.FormallySmooth L (C.map ρ).ring := by
  let _ : Algebra R L := ρ.toAlgebra
  let _ : Algebra R (C.map ρ).ring := ((algebraMap L (C.map ρ).ring).comp ρ).toAlgebra
  have : IsScalarTower R L (C.map ρ).ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : C.ring →ₐ[R] (C.map ρ).ring :=
    { toFunAdditive C ρ with
      commutes' := fun r => by
        apply Subtype.ext
        show (algebraMap R R⸨X⸩ r).map ρ = algebraMap L L⸨X⸩ (ρ r)
        rw [algebraMapEqHahnSeries, Arithmetic.MilnorWood.GenusImpl.BaseChange.singleIdentity_28, algebraMapEqHahnSeries] }
  let e₀ : L ⊗[R] C.ring →ₐ[L] (C.map ρ).ring :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) φ fun _ _ => Commute.all _ _
  let traceEnd := Algebra.TensorProduct.basis L (valuationEqOne_4 hC)
  have hvImpl : ∀ i, e₀ (traceEnd i) = ⟨(C.map ρ).f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := fun i => by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, powIdentity_66]
    rfl
  have hli : LinearIndependent L fun i => e₀ (traceEnd i) := by
    have h := linearIndependentSubsetAdjoin (Arithmetic.MilnorWood.GenusImpl.BaseChange.isAdmissibleInProof_2 ρ hC)
    have heq : (fun i : {l : ℕ // l ∉ C.cardLeDistBound} => e₀ (traceEnd i)) = subsetAdjoin_2 (C.map ρ) :=
      funext fun i => by rw [hvImpl]; rfl
    rw [heq]
    exact h
  have hinj : Function.Injective e₀ := by
    have heq : e₀.toLinearMap = (Finsupp.linearCombination L fun i => e₀ (traceEnd i)) ∘ₗ traceEnd.repr.toLinearMap :=
      traceEnd.ext fun i => by simp
    have h2 : Function.Injective ((Finsupp.linearCombination L fun i => e₀ (traceEnd i)) ∘ₗ traceEnd.repr.toLinearMap) :=
      (show Function.Injective (Finsupp.linearCombination L fun i => e₀ (traceEnd i)) from hli).comp
        traceEnd.repr.injective
    rw [← heq] at h2
    exact h2
  have hsurj : Function.Surjective e₀ := by
    intro w
    have hle : (C.map ρ).ring ≤ e₀.range.map (C.map ρ).ring.val := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact ⟨φ ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩,
        ⟨1 ⊗ₜ ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, by simp [e₀]⟩, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hle w.2
    exact ⟨t, Subtype.ext ht⟩
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective e₀ ⟨hinj, hsurj⟩)

end Arithmetic.MilnorWood.GenusImpl.NormalForms.MetricBallTheory.IsAlgClosedIsAdmissibleCondition.SingleZeroMulEqSmulLiftTmulTheory
