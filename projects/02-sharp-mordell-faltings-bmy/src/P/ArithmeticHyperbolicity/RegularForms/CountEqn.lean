import P.ArithmeticHyperbolicity.RegularForms.BirationalData
import P.ArithmeticHyperbolicity.AnalyticStepProofs.ExistsLift
import P.ArithmeticHyperbolicity.StalksLocalRings.HsmoothCharZero

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting Arithmetic.GeneralTypeModels Arithmetic.Hyperbolic Arithmetic.BombieriLang.FractionsHomogeneousTheory

namespace Arithmetic.RegularForms

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem aevalMemChart (X : Model L K) (b : Fin (X.M + 1)) {A : MvPolynomial (Fin (X.M + 1)) L} {d : ℕ}
    (hA : A.IsHomogeneous d) : aeval X.x A / X.x b ^ d ∈ X.chartImpl b := by
  have h : aeval X.x A / X.x b ^ d = aeval (fun i => X.x i / X.x b) A := by
    simp_rw [div_eq_inv_mul]
    rw [aevalEqAlgebraMap_3 hA, inv_pow]
  rw [h, Model.chartImpl, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨A, rfl⟩

theorem mvPolynomialDistinct_2 (X : Model L K) (T : Finset K) : ∃ (g : MvPolynomial (Fin (X.M + 1)) L) (d : ℕ),
    g.IsHomogeneous d ∧ aeval X.x g ≠ 0 ∧ ∀ a ∈ T, ∃ A : MvPolynomial (Fin (X.M + 1)) L, A.IsHomogeneous d ∧
      a * aeval X.x g = aeval X.x A := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, 0, isHomogeneous_one _ _, by simp, by simp⟩
  | insert a T _ ih =>
    obtain ⟨g, d, hg, hg0, hT⟩ := ih
    have ha : a ∈ IntermediateField.adjoin L (Set.range X.x) := X.adjoin_x ▸ trivial
    obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff L X.x a).1 ha
    by_cases hQ : aeval X.x Q = 0
    · refine ⟨g, d, hg, hg0, fun c hc => (Finset.mem_insert.1 hc).elim (fun h => ?_) (hT c)⟩
      exact ⟨0, isHomogeneous_zero _ _ _, by simp [h, hQ]⟩
    have hP' := (mvPolynomialIsHomogeneous_35 P).mul (isHomogeneous_X_pow (R := L) (0 : Fin (X.M + 1)) Q.totalDegree)
    have hQ' := (isHomogeneous_X_pow (R := L) (0 : Fin (X.M + 1)) P.totalDegree).mul (mvPolynomialIsHomogeneous_35 Q)
    refine ⟨_, _, hg.mul hQ', by simp [aevalIdentity_248 X.x_zero, X.x_zero, hg0, hQ], fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · refine ⟨_, hg.mul hP', ?_⟩
      simp only [map_mul, map_pow, aeval_X, aevalIdentity_248 X.x_zero, X.x_zero, one_pow, one_mul, mul_one]
      rw [mul_left_comm, div_mul_cancel₀ _ hQ]
    · obtain ⟨A, hA, h⟩ := hT c hc
      exact ⟨_, hA.mul hQ', by rw [map_mul, map_mul _ A, ← h, mul_assoc]⟩

theorem logBaseCondition : CharZeroModelCondition_16 := by
  rintro L K _ _ _ _ n T ⟨X₀⟩ hn
  obtain ⟨g, d, hg, hg0, hT⟩ := mvPolynomialDistinct_2 X₀ T
  obtain ⟨X, hX⟩ := Log.baseCondition_2 Log.hstepMat Log.haveIIsNoetherian_2 projSpec
    (Log.leRfl_12 haveIIsNoetherian) L K X₀ n 1 d (fun _ => g) hn (fun _ => hg) ⟨0, hg0⟩
  refine ⟨X, fun b => (hX b).1, fun b q hq => ?_⟩
  obtain ⟨-, b₀, hb₀, h⟩ := hX b
  obtain ⟨z, e, l, hz, hD, -, hm, -⟩ := h q hq
  refine ⟨z, fun i => (hz i).1, hD, fun O hO hu a ha => ?_⟩
  obtain ⟨A, hA, haAImpl⟩ := hT a ha
  have hx := X₀.x_ne b₀
  have hz0Impl : ∏ i, z i ^ e i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz i).2.1
  have h1 : (∏ i, z i ^ e i)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by simp [map_prod, hu])
  have h2 : a = aeval X₀.x A / X₀.x b₀ ^ d * ((∏ i, z i ^ e i) / (aeval X₀.x g / X₀.x b₀ ^ d)) * (∏ i, z i ^ e i)⁻¹ := by
    rw [← haAImpl]
    field_simp
  rw [h2]
  exact mul_mem (mul_mem (hO (aMemLocalRing q (hb₀ (aevalMemChart X₀ b₀ hA)))) (hO hm)) h1

theorem countEqn : EvalMvPolynomialCondition := by
  intro K _ _ X n hn hX
  obtain ⟨C, hC⟩ := hsmoothCharZero ℂ K n X hn hX
  exact ⟨C.count, C.naturalInProof_8, C.eqn, C.dim, C.homogeneous, fun y => (hC y).symm, fun y hy =>
    C.smooth y hy.1 ((hC y).2 hy).2⟩

end Arithmetic.RegularForms
