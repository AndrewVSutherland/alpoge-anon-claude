module
public import P.SmallPlaneModels.AdmissibleFamilies.HeightOneSpectrumMonicPolynomialData
public import P.SmallPlaneModels.DifferentialsAndResidues.TraceEqAeval
public import P.SmallPlaneModels.ChartEquations.ResultantDerivativeNatDegree

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

private theorem Frame.aevalAevalInProof_5 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.RelIndexCondition y) (P : F[X][Y]) : η.RelIndexCondition (aevalAeval η.T y P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine IsIntegral.mul ?_ (hy.pow n)
    have hmem : aeval η.T a ∈ Algebra.adjoin F {η.T} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨a, rfl⟩
    exact isIntegral_algebraMap (x := (⟨_, hmem⟩ : Algebra.adjoin F {η.T}))

theorem Frame.RelIndexCondition.degreeEqAevalAeval {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {η : Frame F K} {y : K} {G : F[X][Y]} (h : TranscendentalTranscendentalMonic η.T y G) {u : K} (hu : η.RelIndexCondition u) :
    ∃ N : F[X][Y], N.degree < G.natDegree ∧ aevalAeval η.T y N = u * aevalAeval η.T y (derivative G) := by
  have hy : η.RelIndexCondition y := Frame.mvPolynomialIff_6.2 ⟨G, h.monic, h.aeval_eq_zero⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : Algebra.IsSeparable F⟮η.T⟯ K := Algebra.IsSeparable.of_integral _ _
  have key := aevalEqRange_5 (K := F⟮η.T⟯) h.topIdentity_35 u
  rw [h.minpolyEqAeval, h.monic.natDegree_map] at key
  have hw : ∀ j, η.RelIndexCondition (u * aevalAeval η.T y (divXInProof G j)) := fun j =>
    IsIntegral.mul hu (Frame.aevalAevalInProof_5 hy _)
  refine ⟨∑ j ∈ Finset.range G.natDegree,
    monomial j (η.aevalIdentityTrace (u * aevalAeval η.T y (divXInProof G j))), ?_, ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Finset.mem_range.1 hj
    exact coeff_monomial_of_ne _ (by omega)
  · rw [← aevalEqAevalAeval η.T y (derivative G), ← derivative_map, key, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [divXIdentity, aevalEqAevalAeval, Frame.RelIndexCondition.algebraMapEqAeval_2 (hw j),
      ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    congr 1
    rw [← aeval_algebraMap_apply,
      AdjoinSimple.algebraMap_gen]

private theorem injectiveAeval_3 {F K : Type} [Field F] [Field K] [Algebra F K] {x : K}
    (hx : Transcendental F x) : Function.Injective (aeval (R := F) (AdjoinSimple.gen F x)) := by
  refine Function.Injective.of_comp (f := algebraMap F⟮x⟯ K) ?_
  convert transcendental_iff_injective.1 hx using 1
  ext p
  rw [Function.comp_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} (C : PairHeightOneSpectrumRangeLaData la X e) (A B : s.σ.Γ)

private theorem fieldIdentity_2 (c : s.σ.Γ) : TranscendentalTranscendentalMonic (C.toAffinePoint_4 c) (C.toAffinePoint_5 c) (C.G c) :=
  (C.rangeInProof c).fieldIdentity_2

private theorem natDegreeIdentity_24 (c : s.σ.Γ) : (C.G c).natDegree = s.σ.irredInProof :=
  (C.rangeInProof c).natDegreeEqDegree s.σ.two_le

theorem existsCoeffCondition (j : Fin 3) :
    ∃ N, C.DegreeLtDegreeAevalAevalReduction A N (C.arithmeticInProof_58 A B j * C.existsIsRelPrimePderiv A) ∧ CoeffCondition_5 s.σ.irredInProof N := by
  have hB : CoeffConditionNatDegreeMvData _ _ _ := C.rangeInProof B
  have hs : arithmeticInProof_11 e (la B) j ∈ X.bijectiveKer 4 := hB.mem j
  obtain ⟨N, hN, hT, he⟩ := (C.rangeInProof A).evalEqDerivative s.σ.two_le hs
  exact ⟨N, ⟨hN, he.symm⟩, hT⟩

theorem DegreeLtDegreeAevalAevalReduction.isomorphicImpl {N N' : X.F[X][Y]} {u : X.K} (h : C.DegreeLtDegreeAevalAevalReduction A N u)
    (h' : C.DegreeLtDegreeAevalAevalReduction A N' u) : N = N' := by
  refine sub_eq_zero.1 ((C.fieldIdentity_2 A).uEqZero ?_ (by rw [map_sub, h.eq, h'.eq, sub_self]))
  rw [C.natDegreeIdentity_24 A]
  exact (degree_sub_le _ _).trans_lt (max_lt h.degree_lt h'.degree_lt)

theorem aevalAevalInProof_2 (N : X.F[X][Y]) :
    C.DegreeLtDegreeAevalAevalReduction A (N %ₘ C.G A) (aevalAeval (C.toAffinePoint_4 A) (C.toAffinePoint_5 A) N) := by
  have hp := C.fieldIdentity_2 A
  refine ⟨?_, ?_⟩
  · rw [← C.natDegreeIdentity_24 A]
    exact (degree_modByMonic_lt N hp.monic).trans_eq (degree_eq_natDegree hp.monic.ne_zero)
  · conv_rhs => rw [← modByMonic_add_div N (C.G A)]
    rw [map_add, map_mul, hp.aeval_eq_zero, zero_mul, add_zero]

theorem algebraMapIdentity_231 : algebraMap X.K X.L (C.arithmeticInProof_65 A B) =
    natDegreeAevalAeval (fun i => algebraMap X.K X.L (arithmeticInProof_11 e (la B) i))
      ((C.G B).map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) /
        algebraMap X.K X.L (arithmeticInProof_11 e (la A) 0) ^ s.σ.irredInProof := by
  rw [natDegreeAevalAeval, natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective),
    C.natDegreeIdentity_24 B, derivative_map, NumberFieldFinrankCondition.aevalAevalEqAlgebraMap_2, arithmeticInProof_6, arithmeticInProof_10, ← map_div₀, ← map_div₀,
    ← NumberFieldFinrankCondition.algebraMapEqAevalAeval, arithmeticInProof_65, arithmeticInProof_58, map_mul, map_pow, map_div₀, div_pow,
    div_mul_eq_mul_div]
  rfl

theorem fieldIdentityInl_3 : (C.fieldIdentity (.inl A)).AddSubmonoidTotalDegreeCondition s.σ.irredInProof (C.arithmeticInProof_65 A B) := by
  refine Frame.transcendentalAlgebraMap_3 X.existsCharZeroIsAlgClosed_2 X.L fun P => ?_
  have hA : CoeffConditionNatDegreeMvData _ _ _ := C.rangeInProof A
  have hB : CoeffConditionNatDegreeMvData _ _ _ := C.rangeInProof B
  have hmem := hB.natDegreeMembership
  rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective),
    C.natDegreeIdentity_24 B] at hmem
  have h2 := (hA.placeIff s.σ.irredInProof _).1 hmem
  rw [← C.algebraMapIdentity_231 A B, arithmeticInProof_6, ← map_div₀] at h2
  change algebraMap X.K X.L (C.arithmeticInProof_65 A B) ∈
    pImpl ((s.σ.irredInProof : ℤ) • (natDegreeBound X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (C.fieldIdentity (.inl A)).T))⁻) at h2
  set a := P.valuationIdentity (algebraMap X.K X.L (C.fieldIdentity (.inl A)).T)
  have hminImpl : min 0 a = -max (-a) 0 := by omega
  rcases eq_or_ne (algebraMap X.K X.L (C.arithmeticInProof_65 A B)) 0 with h0 | h0
  · rw [h0, valuationSubringInProof.valuationIdentity, map_zero, WithZero.log_zero, neg_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (min_le_left _ _)
  · have h3 := (valuationIdentityIff_3 h0).1 h2 P
    rw [Finsupp.smul_apply, smul_eq_mul, negPart_def, Finsupp.sup_apply, Finsupp.neg_apply,
      Finsupp.zero_apply, valuationIdentityIdentity_3] at h3
    rw [hminImpl]
    linarith

theorem coeffEqResultant {N : X.F[X][Y]} (hN : C.DegreeLtDegreeAevalAevalReduction A N (C.arithmeticInProof_65 A B * C.existsIsRelPrimePderiv A)) :
    (-1) ^ s.σ.irredInProof * (C.fieldIdentityInl_2 A B).coeff 0 * C.metricStrictBound A =
      resultant (C.G A) N s.σ.irredInProof s.σ.irredInProof := by
  have hp := C.fieldIdentity_2 A
  have hreg : (C.fieldIdentity (.inl A)).RelIndexCondition (C.arithmeticInProof_65 A B) := (C.fieldIdentityInl_3 A B).1
  have hdegImpl : (C.fieldIdentity (.inl A)).transcendentalEqFinrank = s.σ.irredInProof := by
    rw [fieldIdentityEqMul, BasisBranchData.elimInProof_23, Sum.elim_inl, mul_one]
  have hnorm : Algebra.norm X.F⟮C.toAffinePoint_4 A⟯ (C.arithmeticInProof_65 A B) =
      (-1) ^ s.σ.irredInProof * aeval (AdjoinSimple.gen X.F (C.toAffinePoint_4 A)) ((C.fieldIdentityInl_2 A B).coeff 0) := by
    have := hreg.lamIdentity_9
    rw [hdegImpl] at this
    exact this
  have hres := hp.aevalEqNorm N (natDegree_le_of_degree_le hN.degree_lt.le)
  have hdisc := hp.aevalEqNorm (derivative (C.G A)) (natDegree_derivative_le _)
  rw [C.natDegreeIdentity_24 A] at hres hdisc
  rw [hN.eq, map_mul, hnorm] at hres
  apply injectiveAeval_3 hp.transcendental
  rw [map_mul, map_mul, map_pow, map_neg, map_one, hres]
  rw [← hdisc]
  rfl

theorem aevalNeZero_3 : C.metricStrictBound A ≠ 0 := by
  intro h0
  have hp := C.fieldIdentity_2 A
  have := hp.instFiniteDimensionalFractionRing
  have hdisc := hp.aevalEqNorm (derivative (C.G A)) (natDegree_derivative_le _)
  rw [C.natDegreeIdentity_24 A] at hdisc
  change aeval _ (C.metricStrictBound A) = _ at hdisc
  rw [h0, map_zero] at hdisc
  exact Algebra.norm_ne_zero_iff.2 (C.rangeInProof A).lamNeZero.2.1 hdisc.symm

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
