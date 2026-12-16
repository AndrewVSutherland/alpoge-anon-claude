import P.DiophantineApplications.FourTermFunctionFields.ArithmeticCondition

noncomputable section

namespace Arithmetic.FourTermFunctionFields

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv

namespace padicAlgCl_9
open Polynomial IntermediateField

theorem fin {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {α : K} {x y : F} (h : NumberFieldSmoothCurveCondition_2 D α x y) : FiniteDimensional K⟮x⟯ F := by
  let L := K⟮x⟯
  have hx : x ∈ L := IntermediateField.mem_adjoin_simple_self K x
  let periodPairWeierstrassP_2 : L := ⟨x, hx⟩
  let P : L[X] := X ^ 2 + C (algebraMap K L α * periodPairWeierstrassP_2 + 1) * X - C (periodPairWeierstrassP_2 ^ 3)
  have hP : P.Monic := by
    simp only [P]
    monicity!
  have hy : IsIntegral L y := by
    refine ⟨P, hP, ?_⟩
    simp only [P, eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
      eval₂_pow]
    have e1 : algebraMap L F periodPairWeierstrassP_2 = x := rfl
    have e2 : algebraMap L F (algebraMap K L α) = algebraMap K F α := rfl
    simp only [map_add, map_mul, map_pow, map_one, e1, e2]
    linear_combination h.eq
  have htop : L⟮y⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := K),
      IntermediateField.adjoin_simple_adjoin_simple]
    exact h.gen
  have := IntermediateField.adjoin.finiteDimensional hy
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem aevalEqAlgebraMap {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} {α : K} {x y : F} (h : NumberFieldSmoothCurveCondition_2 D α x y) : IsCurveFunctionField K F := by
  refine ⟨⟨x, h.free, fin h⟩, fun z hz => ?_⟩
  have hi : IsIntegral K z := hz.isIntegral
  have h1 : (minpoly K z).natDegree = 1 := by
    have := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
    exact natDegree_eq_of_degree_eq_some this
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact ⟨c, hc⟩

end padicAlgCl_9

theorem padicAlgCl_9 : ModelValConditionCondition := by
  intro hIsEllipticIdentity hclosedInProof_6 padicAlgCl_26 filterInProof_55 skelInProof_3 hHspec_3 p _ k L _ _ _ _ e f t y hp3 hsq hdegImpl xRepInProof_3
  obtain ⟨F, fractionRingMvPolynomial_13, iA, D, j, κ, E, ⟨α, x, y', hT, hD⟩, hj, hκ, hDE, hplImpl⟩ :=
    hclosedInProof_6 p k L e f t y hp3 hsq hdegImpl xRepInProof_3
  refine ⟨F, fractionRingMvPolynomial_13, iA, D, j, κ, E, fun hp2 => ?_, hj, hκ, hDE, hplImpl⟩
  have memComplSingletonIff_3 : α ^ 3 ≠ 27 := by
    rcases hT with ⟨_, h2⟩ | h1
    · intro h0
      rw [h0, sub_self, norm_zero] at h2
      exact zero_ne_one h2
    · intro h0
      have hn : ‖α‖ ^ 3 ≤ 1 := by
        rw [← norm_pow, h0]
        exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ h1 (by norm_num)
      linarith
  have depInProof_134 : PairSpaceCondition D := padicAlgCl_26 p F D α x y' hD memComplSingletonIff_3
  have hC : IsCurveFunctionField (PadicAlgCl p) F := padicAlgCl_9.aevalEqAlgebraMap hD
  obtain ⟨l, hl⟩ := hIsEllipticIdentity p
  obtain ⟨A, hA⟩ : ∃ A : GenIndexLocRedData l D, A.AtTopMeasureCondition := by
    rcases hT with ⟨h1, h2⟩ | h1
    · exact filterInProof_55 p F D l α x y' hl hD h1 h2
    · exact skelInProof_3 p F D l α x y' hl hD h1
  exact ⟨depInProof_134, hC, hHspec_3 p F D hp2 l A hA depInProof_134⟩

end Arithmetic.FourTermFunctionFields
