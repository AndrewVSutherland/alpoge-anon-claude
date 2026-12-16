import P.MilnorWoodMethod.GenericSimpleBranching.HBBGt

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {k d g : ℕ}

theorem mEqN_3 {u : ComputableIrreducibleCondition k d} {β : ℂ} {n n' : ℕ} (h : u.CardConnectedComponentsCondition β n) (h' : u.CardConnectedComponentsCondition β n') :
    n = n' :=
  let ⟨_, h₁, h₂⟩ := (h.and h').exists
  h₁.symm.trans h₂

theorem subalgebraEqZero_2 {A B : Subalgebra ℂ ℂ⸨X⸩} (i : A ≤ B) {c : CardZModCondition k → ℂ} {φ f : A} (h : existsMvPolynomialAeval_2 c φ f = 0) :
    existsMvPolynomialAeval_2 c (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) = 0 := by
  have := congrArg (Subalgebra.inclusion i) h
  simpa only [existsMvPolynomialAeval_2, map_add, map_sub, map_pow, map_sum, map_smul, map_mul, map_zero] using this

theorem algebraMapMembership_21 (existsCastSubmatrix : IsAdmissibleSubalgebraCondition) (dl : SubalgebraCoeffConditionCondition_2) (colIdentity : SubalgebraCoeffConditionCondition_3) {A B : Subalgebra ℂ ℂ⸨X⸩}
    (hA : OrderEncardCondition A g) (hB : IsCompositumAlgebraMapCondition A B) (hk : 0 < k) (hd : d + 1 = 2 * g + k) {φ f : A} {u : ComputableIrreducibleCondition k d}
    (hu : CoeffConditionCondition φ f u) {β : ℂ} {n : ℕ} (h₂ : u.CardConnectedComponentsCondition β n)
    (h₃ : (orderEqLeadingCoeff u.2).rootMultiplicity β + n = d + 1) :
    OrderEncardCondition B 0 ∧ ∀ y ∈ B, ((φ - algebraMap ℂ A β) ^ g : A).1 * y ∈ A := by
  obtain ⟨i, hn, γ', hγ⟩ := hB.bGt existsCastSubmatrix hA
  obtain ⟨hφ, hf, he, hD⟩ := hu
  obtain ⟨D', η, hD', hd', hη, hmul, hdegImpl, hmem⟩ := dl.monicEqNatDegree_2 hA hγ i hk hφ hf (monicInProof_2 _) hD
  obtain ⟨hb, hm, -⟩ := colIdentity B γ' k d _ _ u D' β hγ hk hφ hf (subalgebraEqZero_2 i he) hn hd'
  have hNeInProof : D' * (η * η) ≠ 0 := (hD'.mul (hη.mul hη)).ne_zero
  rw [hmul, pow_two, rootMultiplicity_mul hNeInProof, rootMultiplicity_mul (right_ne_zero_of_mul hNeInProof),
    mEqN_3 h₂ hb] at h₃
  have hdvd : (X - C β) ^ g ∣ η := by
    rw [show g = η.rootMultiplicity β by omega]
    exact pow_rootMultiplicity_dvd η β
  have hg : ((X - C β) ^ g).natDegree = g := by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hle := natDegree_le_of_dvd hdvd hη.ne_zero
  obtain rfl : γ' = 0 := by omega
  obtain rfl := eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C β).pow g) hη hdvd (by omega)
  refine ⟨hγ, fun y hy => ?_⟩
  simpa using hmem y hy

end Arithmetic.MilnorWood.PointedCurveAlgebra
