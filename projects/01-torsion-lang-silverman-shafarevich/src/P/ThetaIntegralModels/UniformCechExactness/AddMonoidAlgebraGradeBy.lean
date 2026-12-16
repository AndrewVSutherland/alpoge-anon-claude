module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition
import Mathlib.Algebra.MonoidAlgebra.Grading

public section

noncomputable section

namespace Arithmetic.AbelianHeights.UniformCechExactness

open RankTwistDiffVertexData DirectSum

variable {ι B : Type*} [Fintype ι] [CommRing B]

private def toFunMapZero_3 (ι : Type*) [Fintype ι] : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

private lemma addMonoidAlgebraIff_2 {m : ℤ} {f : addMonoidAlgebra_2 ι B} :
    f ∈ AddMonoidAlgebra.gradeBy B (toFunMapZero_3 ι) m ↔ CoeffSupportCondition_2 m f :=
  Iff.rfl

private lemma decomposeEqCoeff (f : addMonoidAlgebra_2 ι B) (d : ℤ) (a : ι → ℤ) :
    (decompose (AddMonoidAlgebra.gradeBy B (toFunMapZero_3 ι)) f d : addMonoidAlgebra_2 ι B).coeff a =
      if toFunMapZero_3 ι a = d then f.coeff a else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [decompose_add, add_apply, Submodule.coe_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single b r =>
    rw [AddMonoidAlgebra.GradesBy.decompose_single, of_apply]
    by_cases hb : toFunMapZero_3 ι b = d
    · subst hb
      by_cases hab : b = a
      · subst hab
        simp
      · simp [hab]
    · simp only [hb, dite_false, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with ha
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with h
        · exact absurd (h ▸ ha) hb
        · rfl
      · rfl

private lemma decomposeAddMonoidAlgebra {J : Finset ι} {f : addMonoidAlgebra_2 ι B} (hf : RenamingDisjointCondition J f) (d : ℤ) :
    RenamingDisjointCondition J
      (decompose (AddMonoidAlgebra.gradeBy B (toFunMapZero_3 ι)) f d : addMonoidAlgebra_2 ι B) := by
  intro a ha
  rw [Finsupp.mem_support_iff, decomposeEqCoeff] at ha
  split_ifs at ha
  · exact hf a (Finsupp.mem_support_iff.2 ha)
  · exact absurd rfl ha

private lemma aIdentityFinsupp {p : MvPolynomial ι B} {n : ℕ} (hp : p.IsHomogeneous n) :
    CoeffSupportCondition_2 n (mvPolynomialInProof_123 ι B p) := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hn : (e.degree : ℤ) = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact_mod_cast hp (Finsupp.mem_support_iff.1 he)
  rw [Finsupp.degree_eq_sum] at hn
  simpa [toFunMapZero] using hn

theorem addMonoidAlgebraGradeBy : RankDiffCondition_2 := by
  intro ι B _ _ C j J m u hu hw
  set 𝒢 := AddMonoidAlgebra.gradeBy B (toFunMapZero_3 ι)
  set D := (C.diff j).map (mvPolynomialInProof_123 ι B)
  have hD : ∀ k l, D k l ∈ 𝒢 (C.twist (j + 1) l - C.twist j k) := by
    intro k l
    by_cases h0 : C.diff j k l = 0
    · simp [D, h0]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l h0
    rw [← hn]
    exact aIdentityFinsupp hh
  refine ⟨fun l => decompose 𝒢 (u l) (C.rankInProof (j + 1) m l),
    fun l => decomposeAddMonoidAlgebra (hu l) _, fun l => (decompose 𝒢 (u l) _).2, ?_⟩
  ext k : 1
  have key : ∀ l, (decompose 𝒢 (D k l * u l) (C.rankInProof j m k) : addMonoidAlgebra_2 ι B) =
      D k l * decompose 𝒢 (u l) (C.rankInProof (j + 1) m l) := by
    intro l
    have hdegImpl : C.rankInProof j m k = (C.twist (j + 1) l - C.twist j k) + C.rankInProof (j + 1) m l := by
      simp only [rankInProof]
      ring
    rw [hdegImpl, coe_decompose_mul_add_of_left_mem 𝒢 (hD k l)]
  rw [← decompose_of_mem_same 𝒢 (addMonoidAlgebraIff_2.2 (hw k))]
  simp only [Matrix.mulVec, dotProduct, decompose_sum, DirectSum.sum_apply,
    Submodule.coe_sum, key]

end Arithmetic.AbelianHeights.UniformCechExactness
