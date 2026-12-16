import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint
import P.EffectiveAbelianVarieties.UniformTorsionBounds.MulKroneckerMulSmulKronecker
import P.PureShimuraVarieties.SymplecticEmbeddings.SymplecticGroupSymplecticGroup
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.SubmoduleSubgroupCondition_2
open Matrix PureShimura.SymplecticEmbeddings
variable {a b c : Type}
theorem polynomialDvdP {N : ℕ+} {A B : Matrix a b ℤ} (k : adjoinEqA (ZMod N) A = adjoinEqA (ZMod N) B) (i : a) (j : b) : ((N : ℕ) : ℤ) ∣ (A - B) i j :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun k i) j).symm
def degreeOfEqMinpoly (N : ℕ+) : subringZMod →+* ZMod N := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N).comp subringZMod.subtype
theorem mulIdentity_25 [Fintype b] (N : ℕ+) (A : Matrix a b subringZMod) (B : Matrix b c subringZMod) : fractionRingAlgebraMap N (A * B) = fractionRingAlgebraMap N A * fractionRingAlgebraMap N B := Matrix.map_mul (f := degreeOfEqMinpoly N)
theorem zModIdentity_71 (N : ℕ+) (A : Matrix a b ℤ) : fractionRingAlgebraMap N (adjoinEqA subringZMod A) = adjoinEqA (ZMod N) A := by ext i j; exact map_intCast (degreeOfEqMinpoly N) _
theorem mvPolynomialEqT (N : ℕ+) (A : Matrix a b subringZMod) : ∃ r, adjoinEqA (ZMod N) r = fractionRingAlgebraMap N A := ⟨(fractionRingAlgebraMap N A).map ZMod.cast, by ext i j; exact ZMod.intCast_zmod_cast _⟩
theorem matrixIdentity_1149 (A : Matrix a b ℤ) : matrixInProof_12 (idealEqTop A) = adjoinEqA ℝ A := by ext i j; exact Rat.cast_intCast _
end TorsionPoints.P.SubmoduleSubgroupCondition_2

open Matrix PureShimura.SymplecticEmbeddings TorsionPoints.P.SubmoduleSubgroupCondition_2 in
theorem TorsionPoints.P.matrixIdentity_63 (_ : TorsionPoints.EvalDetLogCondition) (a1 : SiegelModularVarieties.FromBlocksUCondition) : TorsionPoints.ElimInrGroundCondition := by
  rintro k ι _ _ L ⟨h, τ, E, φ, rfl, hτ, hE, hJImpl, hj, hm⟩
  obtain ⟨α, sp, ⟨a, b, boundedDegreePolynomial, f⟩, N₀, o, g⟩ := sMemEval rfl hE hJImpl
  obtain ⟨s1, s2⟩ := SiegelModularVarieties.ThetaGaloisAction.toRIdentity SiegelModularVarieties.zmultiplesInProof sp hτ
  simp only [matrixIdentity_1149] at f
  refine ⟨_, ⟨s1, fun σ fx => ?_⟩, a, b, boundedDegreePolynomial, f _ _ _ hj (by rw [mul_neg, neg_mul]; exact congrArg Neg.neg s2)⟩
  obtain ⟨s, rfl⟩ : ∃ s : subgroupRingAut k, s.1 = σ := ⟨⟨σ, (mem_fixingSubgroup_iff _).2 fx⟩, rfl⟩
  obtain ⟨u, ⟨u', mk, hu⟩, hφ⟩ := hm s
  refine PureShimura.SymplecticEmbeddings.topEqAlg SiegelModularVarieties.coefficientNormInProof_2 SiegelModularVarieties.zmultiplesInProof a1 mk sp o fun N inlInr_2 natDegreeBound => ?_
  obtain ⟨N, rfl⟩ : ∃ N' : ℕ+, N' = N := ⟨⟨N, inlInr_2⟩, rfl⟩
  obtain ⟨r, hr⟩ := mvPolynomialEqT N (L.ρ s)
  obtain ⟨r', hr'⟩ := mvPolynomialEqT N (L.ρ s⁻¹)
  obtain ⟨c, -, hc⟩ := mk.mul N inlInr_2
  refine g N natDegreeBound (u' N) r r' c (fun i => polynomialDvdP ?_) hc (polynomialDvdP ?_)
  · rw [mulIdentity_14, mulIdentity_14, hr, ← hu, ← zModIdentity_71, ← mulIdentity_25, ← mulIdentity_25, hφ]
  · rw [mulIdentity_14, hr, hr', ← mulIdentity_25, ← map_mul, mul_inv_cancel, map_one, ← zModIdentity_71]
    exact congrArg (fractionRingAlgebraMap N) (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
