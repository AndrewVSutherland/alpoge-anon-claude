import P.PureShimuraBounds.EffectiveWitnesses.DifferentiableOnMetricCondition
import P.PureShimuraBounds.EffectiveWitnesses.ForAllDataOverCondition
import P.PadicFrobeniusMethod.WeightSupportedMatrices.Valuation

set_option autoImplicit false
namespace PureShimuraBounds.J
open PureShimura Matrix PureShimura.L PureShimura.LT PureShimura.LT.A
variable {F : Sc}
theorem wEqAdjoin (g : submoduleCompletion F) (sl : ComplexityBounds.ValuationSubringTranscendental F) (natDegreeEqQ : ComplexityBounds.PtsFullCondition F) : X.TopPrimeCondition_3 (casesZero F) := fun D R s starIdentity_2 ⟨_, _, _, _, _, _, _, _, dt⟩ => by
  obtain ⟨E, sd, -, ⟨m, r, A, U, P, cm, ⟨s1, s2⟩, ty⟩, -, sp⟩ := (sl D _ (ackBoundZeroLe g s 97) starIdentity_2).2.2.1
  obtain ⟨⟨y0Impl, siImpl⟩, factorialBoundIdentity, -⟩ := dt.cut.existsMvPolynomialIdeal
  have : Nonempty (Fin D.n) := not_isEmpty_iff.1 fun _ => y0Impl (Subsingleton.elim _ _)
  obtain ⟨j, u⟩ := not_forall.1 (mt iSup_eq_bot.2 (s1.trans_ne top_ne_bot))
  have hU : U j = ⊤ := (siImpl _ fun x y b => (show ⊤ ≤ (U j).comap (-(ad D.L ℚ y).mulVecLin) from s1.ge.trans (iSup_le fun i x a => by
    show -(ad D.L ℚ y *ᵥ x) ∈ U j
    by_cases e : i = j
    · subst e
      obtain ⟨φ, f⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := submoduleIff_3.1 ((P i).gen.1.1 _ (Submodule.subset_span ⟨y, b, rfl⟩) _ (Submodule.subset_span ⟨x, a, rfl⟩)) φ
      exact neg_mem (Eq.mp (congrArg (· ∈ U i) ((congrArg (φ ∘ ·) (algebraMapMapMulVecEq y x).symm).trans (funext fun k => LinearMap.congr_fun f _))) this)
    · rw [cenIff.1 (s2 i j e a) y b, neg_zero]; exact zero_mem _)) trivial |> Eq.mpr (congrArg (· ∈ U j) (mulVecDotProductEq x y))).resolve_left u
  replace sp := sp j
  obtain ⟨primeInProof, subIsSymm, r2, -⟩ := ty j
  dsimp only at sp
  generalize P j = P at sp primeInProof
  generalize U j = U at hU P sp primeInProof
  subst hU
  obtain ⟨y, t, m, ρ, ψ, a, z, e, d, -⟩ := natDegreeEqQ D _ ⟨y0Impl, siImpl⟩ factorialBoundIdentity ⟨sd, _, mem_connectedComponentIn D.mem, E, _, _, P, cm, primeInProof, subIsSymm, r2, sp⟩
  exact powIdentity_164 F R ▸ ⟨y, t, m, ρ, ψ, a, z, e, d⟩
end PureShimuraBounds.J
