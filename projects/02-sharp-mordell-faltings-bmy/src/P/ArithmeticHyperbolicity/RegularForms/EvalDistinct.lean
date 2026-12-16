import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace arithmeticRep_2

open MvPolynomial Arithmetic.V.SchemeSetting

def evalDistinct_2 {n : ℕ} (e : ℕ) (g : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ i ∈ Finset.range (e + 1), X 0 ^ (e - i) * homogeneousComponent i g

theorem evalDistinctIsHomogeneous_2 {n : ℕ} (e : ℕ) (g : MvPolynomial (Fin (n + 1)) ℂ) :
    (evalDistinct_2 e g).IsHomogeneous e := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have := (isHomogeneous_X_pow (R := ℂ) (0 : Fin (n + 1)) (e - i)).mul
    (homogeneousComponent_isHomogeneous i g)
  rwa [Nat.sub_add_cancel hi'] at this

theorem supportEqP_3 {n e : ℕ} (g : MvPolynomial (Fin (n + 1)) ℂ) (he : g.totalDegree ≤ e) :
    ∑ i ∈ Finset.range (e + 1), homogeneousComponent i g = g := by
  conv_rhs => rw [← sum_homogeneousComponent g]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_range] at *
    omega
  · intro i _ hi
    apply homogeneousComponent_eq_zero
    simp only [Finset.mem_range] at hi
    omega

theorem aevalEqAlgebraMap_5 {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (y : Fin (n + 1) → A)
    (hy : y 0 = 1) {e : ℕ} (g : MvPolynomial (Fin (n + 1)) ℂ) (he : g.totalDegree ≤ e) :
    aeval y (evalDistinct_2 e g) = aeval y g := by
  conv_rhs => rw [← supportEqP_3 g he]
  simp [evalDistinct_2, map_sum, hy]

theorem mvPolynomialIdentity_10 {K : Type} [Field K] [Algebra ℂ K] (X : Model ℂ K)
    (h : MvPolynomial (Fin (X.M + 1)) ℂ) (hh : aeval X.x h ≠ 0) :
    ∃ y, AdditiveToMulCondition X y ∧ y 0 = 1 ∧ aeval y h ≠ 0 := by
  classical
  set P : Ideal (MvPolynomial (Fin (X.M + 1)) ℂ) := RingHom.ker (aeval (R := ℂ) X.x)
  have : P.IsPrime := RingHom.ker_isPrime _
  have hP : h ∉ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
    exact fun hm => hh (RingHom.mem_ker.mp hm)
  simp only [mem_vanishingIdeal_iff, not_forall] at hP
  obtain ⟨y, hy, hyh⟩ := hP
  have h0 : y 0 = 1 := by
    have hm : (MvPolynomial.X 0 - 1 : MvPolynomial (Fin (X.M + 1)) ℂ) ∈ P := by
      rw [RingHom.mem_ker]
      simp [Arithmetic.V.SchemeSetting.Model.x_zero]
    have := hy _ hm
    simp only [map_sub, aeval_X, map_one] at this
    exact sub_eq_zero.mp this
  refine ⟨y, ⟨fun hz => ?_, fun G e _ hG => hy G (RingHom.mem_ker.mpr hG)⟩, h0, hyh⟩
  have := congrFun hz 0
  simp [h0] at this

end arithmeticRep_2

theorem arithmeticRep_2 : ModelMvPolynomialCondition_3 := by
  intro K _ _ X
  classical
  refine ⟨fun G e _ hallImpl => ?_, fun T => ?_⟩
  · by_contra hNeInProof
    obtain ⟨y, hy, -, polynomialEval_19⟩ := Arithmetic.RegularForms.arithmeticRep_2.mvPolynomialIdentity_10 X G hNeInProof
    exact polynomialEval_19 (hallImpl y hy)
  · have rep : ∀ r : K, ∃ g h : MvPolynomial (Fin (X.M + 1)) ℂ,
        MvPolynomial.aeval X.x h ≠ 0 ∧
          r = MvPolynomial.aeval X.x g / MvPolynomial.aeval X.x h := by
      intro r
      obtain ⟨a, s, ha, hs, hs0, rfl⟩ := evalDistinct_3 X 0 r
      have hx : (fun i => X.x i / X.x 0) = X.x := by
        funext i
        rw [X.x_zero, div_one]
      rw [Arithmetic.V.SchemeSetting.Model.chartImpl, hx, Algebra.adjoin_range_eq_range_aeval] at ha hs
      obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).mp ha
      obtain ⟨h, rfl⟩ := (AlgHom.mem_range _).mp hs
      exact ⟨g, h, hs0, rfl⟩
    choose g h hh hr using rep
    have hprodImpl : MvPolynomial.aeval X.x (∏ r ∈ T, h r) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun r _ => hh r
    obtain ⟨y, hy, hy0, hyh⟩ := Arithmetic.RegularForms.arithmeticRep_2.mvPolynomialIdentity_10 X _ hprodImpl
    rw [map_prod] at hyh
    refine ⟨y, hy, fun r realInProof_70 => ?_⟩
    have hyr : MvPolynomial.aeval y (h r) ≠ 0 := Finset.prod_ne_zero_iff.mp hyh r realInProof_70
    set e := max (g r).totalDegree (h r).totalDegree
    have hg : (g r).totalDegree ≤ e := le_max_left _ _
    have hh' : (h r).totalDegree ≤ e := le_max_right _ _
    refine ⟨_, Arithmetic.RegularForms.arithmeticRep_2.evalDistinct_2 e (g r),
      Arithmetic.RegularForms.arithmeticRep_2.evalDistinct_2 e (h r), e,
      Arithmetic.RegularForms.arithmeticRep_2.evalDistinctIsHomogeneous_2 e _,
      Arithmetic.RegularForms.arithmeticRep_2.evalDistinctIsHomogeneous_2 e _, ?_, ?_, rfl⟩
    · rwa [Arithmetic.RegularForms.arithmeticRep_2.aevalEqAlgebraMap_5 y hy0 _ hh']
    · rw [Arithmetic.RegularForms.arithmeticRep_2.aevalEqAlgebraMap_5 X.x X.x_zero _ hg,
        Arithmetic.RegularForms.arithmeticRep_2.aevalEqAlgebraMap_5 X.x X.x_zero _ hh']
      exact hr r

end Arithmetic.RegularForms
