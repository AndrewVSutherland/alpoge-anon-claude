import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.TranscendenceValuations.SmoothHypersurfaceCharts.DifferentialMapCoeffs
import P.TranscendenceValuations.SmoothHypersurfaceCharts.ValuationSubringIntegralClosure

set_option autoImplicit false
namespace ProjectiveVarieties.B
open LieToRCondition
theorem secIndMap : RingsProductRootAdaptData → ValuationSubringSubalgebraCondition → SubalgebraIsFractionRingCondition := by
  intro o sec K Ω _ _ _ _ _ _ p τ E fg ind hE σ _ _ A _ z D D' B ι _ s specInProof specInProof_3 isHomogeneousIdentity powEqMul eD sAImpl
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have := idealInclusion _ E hE
  obtain ⟨φ₀⟩ := existsFiniteDimensionalFinrank B specInProof_3
  have := (Subalgebra.fg_iff_finiteType A).1 specInProof
  have := Algebra.FiniteType.isNoetherianRing ℚ A
  have : Module.Finite A (integralClosure A K) := o.projectiveVarieties_4 ℚ K A specInProof
  have := IsNoetherianRing.of_finite A (integralClosure A K)
  have : IsFractionRing (integralClosure A K) K := integralClosure.isFractionRing_of_finite_extension K K
  have : IsIntegrallyClosed (integralClosure A K) := integralClosure.isIntegrallyClosedOfFiniteExtension K
  obtain ⟨T, f, hT⟩ : ∃ T : (B →ₐ[E] E) → Set Ω, (∀ φ, (T φ).Finite) ∧ ∀ φ (O : ValuationSubring Ω), T φ ⊆ O ↔ ∀ a, (φ (s a) : Ω) ∈ O ∧ ∀ b, D' b (φ (s a) : Ω) ∈ O :=
    ⟨fun φ => Set.range (fun a => (φ (s a) : Ω)) ∪ Set.range fun q : ι × σ => D' q.2 (φ (s q.1) : Ω), fun _ => (Set.finite_range _).union (Set.finite_range _), fun φ O => by
      simp only [Set.union_subset_iff, Set.range_subset_iff, Prod.forall, forall_and, SetLike.mem_coe]⟩
  obtain ⟨F, submoduleZMod_2, hF⟩ := coeffMembership (R := integralClosure A K) (K := K) φ₀ T (f φ₀) (fun q h => o.qMemAlgebraMap _ K q fun O a b => h O ⟨a, b⟩) (fun S => o.smoothHypersurfaces_2 Ω _ S T f) fun O l => by
    have mvPolynomialIff := fun b => (IsFractionalOfFgMapCoeffsCTheory.detLog A (D b) (o.projectiveVarieties_5 ℚ K A specInProof _ (powEqMul b)) _ l.2).2
    refine (o.valuationIff ℚ K fg σ z D isHomogeneousIdentity _ ⟨l.1, (IsFractionalOfFgMapCoeffsCTheory.detLog A 0 (fun _ _ => isIntegral_zero) _ l.2).1⟩).imp (fun h a => ?_) fun ⟨u, i, d, _⟩ => ?_
    · obtain ⟨u, h1, h2⟩ := h a
      have j : UniformBoundedness.ReductionModP.J.evalInProof D u ∈ O.comap (algebraMap K Ω) := by
        rw [UniformBoundedness.ReductionModP.J.evalInProof, Matrix.det_apply']
        exact sum_mem fun t _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => mvPolynomialIff (t i) _ (h1 i))
      rw [one_mul, pow_one] at h2
      exact (ValuationSubring.valuation_le_one_iff (O.comap (algebraMap K Ω)) a).1 (h2.trans ((ValuationSubring.valuation_le_one_iff _ _).2 j))
    · obtain ⟨φ, h⟩ := sec K Ω p τ E fg ind hE σ O u i B ι s specInProof_3 d fun a => by
        obtain ⟨x, m, e⟩ := sAImpl a
        rw [← e]
        exact ⟨l.intermediateFieldGt (algebraMap A _ ⟨x, m⟩), x, rfl⟩
      refine ⟨φ, (hT φ O).2 fun a => ⟨(h a).1, fun b => (h a).2 _ ?_⟩⟩
      rintro _ ⟨x, rfl⟩ m
      rw [eD]
      exact mvPolynomialIff b x m
  obtain ⟨q, φ, -, rfl⟩ := submoduleZMod_2.fin_param
  refine ⟨q, φ, fun c h O u => zModIff (R := integralClosure A K) O (fun r => zModIff (R := A) (O.comap (algebraMap K Ω)) (fun a => u ⟨a, a.2, rfl⟩) r.2) (hF c ?_)⟩
  rintro V _ ⟨j, rfl⟩ a b
  exact h V j (Set.image_subset_iff.2 fun x m => a (algebraMap A _ ⟨x, m⟩)) ((hT _ V).1 b)
end ProjectiveVarieties.B
