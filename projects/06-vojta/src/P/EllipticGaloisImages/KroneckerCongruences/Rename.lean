module
public import P.EllipticGaloisImages.KroneckerCongruences.CorollariesCondition10Const

@[expose] public section
namespace Corollaries

open UpperHalfPlane

variable {σ : Type*} {N : ℕ} {S : Subring ℂ} {I : AddSubgroup ℂ} {P Q : ℍ → MvPolynomial σ ℂ}

theorem mulMembership_12 {l : ℕ} {x y : ℂ} (hx : x ∈ S) (hy : y ∈ addSubgroupInProof_11 S l) :
    x * y ∈ addSubgroupInProof_11 S l := by
  obtain ⟨c, hc, rfl⟩ := hy
  exact ⟨x * c, S.mul_mem hx hc, by ring⟩

theorem CoeffCondition_8.add (hP : CoeffCondition_8 N I P) (hQ : CoeffCondition_8 N I Q) :
    CoeffCondition_8 N I fun τ => P τ + Q τ := by
  intro m
  have key : ∀ τ, (P τ + Q τ).coeff m = (P τ).coeff m + (Q τ).coeff m := fun τ => by simp
  simpa only [key] using (hP m).add (hQ m)

theorem CoeffCondition_8.intermediateFieldGt (hP : CoeffCondition_8 N I P) (hQ : CoeffCondition_8 N I Q) :
    CoeffCondition_8 N I fun τ => P τ - Q τ := by
  intro m
  simpa only [MvPolynomial.coeff_sub] using (hP m).intermediateFieldGt (hQ m)

theorem CoeffCondition_8.mprInProof {ι : Type*} (s : Finset ι) {P : ι → ℍ → MvPolynomial σ ℂ}
    (h : ∀ i ∈ s, CoeffCondition_8 N I (P i)) : CoeffCondition_8 N I fun τ => ∑ i ∈ s, P i τ := by
  intro m
  simpa only [MvPolynomial.coeff_sum] using CorollariesCondition_10.mprInProof s fun i hi => h i hi m

theorem toAddSubgroupGtMvPolynomial (i : σ) : CoeffCondition_8 N S.toAddSubgroup fun _ => MvPolynomial.X i := by
  intro m
  classical
  simp only [MvPolynomial.coeff_X]
  split_ifs
  · exact CorollariesCondition_10.const S.one_mem
  · exact CorollariesCondition_10.const S.zero_mem

theorem mvPolynomialGt_6 {f : ℍ → ℂ} (hf : CorollariesCondition_10 N I f) :
    CoeffCondition_8 N I fun τ => (MvPolynomial.C (f τ) : MvPolynomial σ ℂ) := by
  intro m
  classical
  simp only [MvPolynomial.coeff_C]
  split_ifs
  · exact hf
  · exact CorollariesCondition_10.const I.zero_mem

theorem CoeffCondition_8.mvPolynomialGt_13 (l : ℕ) (hP : CoeffCondition_8 N S.toAddSubgroup P) :
    CoeffCondition_8 N (addSubgroupInProof_11 S l) fun τ => (l : MvPolynomial σ ℂ) * P τ := by
  intro m
  obtain ⟨A, β, hβ, hmdImpl, hsum⟩ := hP m
  have key : ∀ τ, ((l : MvPolynomial σ ℂ) * P τ).coeff m = l * (P τ).coeff m := fun τ => by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℂ)) l, MvPolynomial.coeff_C_mul]
  refine ⟨A, fun n => l * β n, fun n => ⟨β n, hβ n, rfl⟩, ?_, fun τ => ?_⟩
  · simp only [key]
    exact mdifferentiable_const.mul hmdImpl
  · simp only [key]
    convert (hsum τ).mul_left (l : ℂ) using 1
    · ext n; ring
    · ring

theorem CoeffCondition_8.rename {σ' : Type*} {e : σ → σ'} (he : Function.Injective e)
    (hP : CoeffCondition_8 N I P) :
    CoeffCondition_8 N I fun τ => MvPolynomial.rename e (P τ) := by
  intro m
  by_cases hm : ∃ u, Finsupp.mapDomain e u = m
  · obtain ⟨u, rfl⟩ := hm
    simpa only [MvPolynomial.coeff_rename_mapDomain e he] using hP u
  · push Not at hm
    have h0 : ∀ τ, (MvPolynomial.rename e (P τ)).coeff m = 0 := fun τ =>
      MvPolynomial.coeff_rename_eq_zero e (P τ) m fun u hu => absurd hu (hm u)
    simp only [h0]
    exact CorollariesCondition_10.const I.zero_mem

end Corollaries
