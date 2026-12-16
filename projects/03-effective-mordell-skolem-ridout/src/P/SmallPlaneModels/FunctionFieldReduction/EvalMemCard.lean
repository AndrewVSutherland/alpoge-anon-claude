module
public import P.SmallPlaneModels.FunctionFieldReduction.MinpolyEqPolynomial
public import P.SmallPlaneModels.FunctionFieldReduction.FinrankGtPow
public import P.SmallPlaneModels.FunctionFieldReduction.Subalgebra

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition]

variable {t f : L}

private theorem aevalLeOne_9 {K M : Type} [Field K] [Field M] [Algebra K M] (P : valuationSubringInProof K M) {x : M}
    (hx : P.1 x ≤ 1) (q : K[X]) : P.1 (aeval x q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine mul_le_one' ?_ (pow_le_one' hx _)
  rcases eq_or_ne (q.coeff i) 0 with h | h
  · simp [h]
  · exact (P.2.2 _ h).le

private theorem oneBound_257 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {q : K[X]} (hq : q.Monic) (hc : ∀ i, v (q.coeff i) ≤ 1) {y : K} (hy : q.eval y = 0) :
    v y ≤ 1 := by
  have hl : q ∈ lifts v.integer.subtype := (lifts_iff_coeff_lifts q).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨q', hq', -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hq
  refine (Valuation.integer.integers v).mem_of_integral ⟨q', hm, ?_⟩
  rw [← hy, ← hq', eval_map]
  rfl

private theorem aevalAevalEqAeval_3 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (x y : B)
    (G : A[X][X]) : aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  have h : ((aevalAeval x y : A[X][X] →ₐ[A] B) : A[X][X] →+* B) =
      (evalRingHom y).comp (mapRingHom (aeval x : A[X] →ₐ[A] B).toRingHom) :=
    ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun φ : A[X][X] →+* B => φ G) h

omit [IsAlgClosed cardFactorial] in
theorem MemTranscendentalTranscendentalData.monicEqZero_3 (ht : R.MemTranscendentalTranscendentalData t) (hf : f ∈ subalgebraInProof_27 k t) (hW : f ∈ R.W) :
    ∃ p : R.valuationSubringInProof_11[X][X], p.Monic ∧ aevalAeval t f p = 0 := by
  classical
  have htrImpl : Transcendental k t := transcendentalInProof ht.transcendental
  obtain ⟨n, y, hy⟩ := ht.existsMatrixFinrank_2
  let _ : Algebra k[X] L := (aeval t : k[X] →ₐ[k] L).toRingHom.toAlgebra
  let _ : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom.toAlgebra
  have : IsScalarTower k[X] k⟮t⟯ L := IsScalarTower.of_algebraMap_eq fun q => by
    change aeval t q = algebraMap k⟮t⟯ L (aeval (AdjoinSimple.gen k t) q)
    rw [← aeval_algebraMap_apply]
    rfl
  have : IsFractionRing k[X] k⟮t⟯ :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors k[X])
      (AlgEquiv.ofRingEquiv (f := (RatFunc.algEquivOfTranscendental t htrImpl).toRingEquiv) fun q => by
        change RatFunc.algEquivOfTranscendental t htrImpl (algebraMap k[X] (RatFunc k) q) = _
        rw [RatFunc.algEquivOfTranscendental_algebraMap]
        rfl)
  have hint : IsIntegral k[X] f := by
    let A : Subalgebra k L := (aeval t : k[X] →ₐ[k] L).range
    have htA : t ∈ A := ⟨X, aeval_X t⟩
    obtain ⟨q, hqm, hq⟩ := isIntegralInProof_8 A (fun P hP => hf P (hP t htA)) ⟨t, htA, htrImpl⟩
    let φ : k[X] →+* A := ((aeval t : k[X] →ₐ[k] L).rangeRestrict : k[X] →+* A)
    have hl : q ∈ lifts φ := (lifts_iff_coeff_lifts q).2 fun i =>
      (aeval t : k[X] →ₐ[k] L).rangeRestrict_surjective (q.coeff i)
    obtain ⟨q', hRep, -, hPolynomialIdentity_10⟩ := lifts_and_natDegree_eq_and_monic hl hqm
    refine ⟨q', hPolynomialIdentity_10, ?_⟩
    rw [← hRep, eval₂_map] at hq
    exact hq
  have hminImpl := minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hint
  have hcoeff : ∀ i j, ((minpoly k[X] f).coeff i).coeff j ∈ R.valuationSubringInProof_11 := fun i j => by
    have h1 := hy.minpolyEqPolynomial hW i
    rw [hminImpl, coeff_map] at h1
    have h2 : ((algebraMap k[X] k⟮t⟯ ((minpoly k[X] f).coeff i) : k⟮t⟯) : L) =
        aeval t ((minpoly k[X] f).coeff i) := (IsScalarTower.algebraMap_apply k[X] k⟮t⟯ L _).symm
    rw [h2] at h1
    exact ValuationSubring.mem_comap.mpr (iffValuationLeOneIff.mpr
      (((algebraMapIdentity_51 ht.transcendental _).1 j).trans (iffValuationLeOneIff.mp h1)))
  have hl : minpoly k[X] f ∈ lifts (mapRingHom (algebraMap R.valuationSubringInProof_11 k)) :=
    (lifts_iff_coeff_lifts _).2 fun i => by
      obtain ⟨c, hc, -⟩ := algebraMapEqNatDegree (hcoeff i)
      exact ⟨c, hc⟩
  obtain ⟨p, hMaximalIdealIdentity_2, -, hpmImpl⟩ := lifts_and_natDegree_eq_and_monic hl (minpoly.monic hint)
  refine ⟨p, hpmImpl, ?_⟩
  have hE : ((aevalAeval t f : R.valuationSubringInProof_11[X][X] →ₐ[R.valuationSubringInProof_11] L) : R.valuationSubringInProof_11[X][X] →+* L) =
      (eval₂RingHom (algebraMap k[X] L) f).comp (mapRingHom (mapRingHom (algebraMap R.valuationSubringInProof_11 k))) := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aevalAeval_C, RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom,
        eval₂_C]
      change _ = aeval t _
      rw [aeval_map_algebraMap]
    · simp
  have h3 := congrArg (fun φ : R.valuationSubringInProof_11[X][X] →+* L => φ p) hE
  simp only [RingHom.coe_coe, RingHom.comp_apply, coe_mapRingHom, coe_eval₂RingHom] at h3
  rw [h3, hMaximalIdealIdentity_2, ← aeval_def, minpoly.aeval]

omit [IsAlgClosed cardFactorial] in
theorem MemTranscendentalTranscendentalData.subalgebraMembership_5 (ht : R.MemTranscendentalTranscendentalData t) (hf : f ∈ subalgebraInProof_27 k t) :
    R.existsPresheafStalk f ∈ subalgebraInProof_27 cardFactorial (R.existsPresheafStalk t) := by
  by_cases hW : f ∈ R.W
  · obtain ⟨p, hpmImpl, hp⟩ := ht.monicEqZero_3 hf hW
    have h := (aevalAevalIdentity_5 ht.mem hW p).2
    rw [hp, coeffEqZero_4] at h
    intro P hP
    rw [aevalAevalEqAeval_3] at h
    refine oneBound_257 P.1 ((hpmImpl.map _).map _) (fun i => ?_) h.symm
    rw [coeff_map]
    exact aevalLeOne_9 P hP _
  · rw [valueEqZero_116 hW]
    exact zero_mem _

omit [IsAlgClosed cardFactorial] in
theorem MemTranscendentalTranscendentalData.evalMemCard (ht : R.MemTranscendentalTranscendentalData t) (hf : f ∈ subalgebraInProof_27 k t) (hW : f ∈ R.W) {P : valuationSubringInProof k L}
    (hP : P.1 t ≤ 1) (hvImpl : P.ev t ∈ R.valuationSubringInProof_11) : P.ev f ∈ R.valuationSubringInProof_11 := by
  obtain ⟨p, hpmImpl, hp⟩ := ht.monicEqZero_3 hf hW
  obtain ⟨φ, hφ⟩ := P.homogeneousSubmoduleEqPow
  let ι : k →+* P.1.valuationSubring :=
    (algebraMap k L).codRestrict P.1.valuationSubring fun a => (Valuation.mem_valuationSubring_iff _ _).2 (by
      rcases eq_or_ne a 0 with rfl | h
      · simp
      · exact (P.2.2 a h).le)
  have hTensorProductLift : ∀ a, φ (ι a) = a := fun a => (hφ _).trans (P.optionEquivLeftEqAeval (by simp [ι]))
  let a : R.valuationSubringInProof_11 := ⟨P.ev t, hvImpl⟩
  let E : R.valuationSubringInProof_11[X][X] →+* P.1.valuationSubring :=
    eval₂RingHom (eval₂RingHom (ι.comp R.valuationSubringInProof_11.subtype) ⟨t, hP⟩) ⟨f, hf P hP⟩
  have hE : ∀ u, (E u : L) = aevalAeval t f u := by
    have h : P.1.valuationSubring.subtype.comp E =
        ((aevalAeval t f : R.valuationSubringInProof_11[X][X] →ₐ[R.valuationSubringInProof_11] L) : R.valuationSubringInProof_11[X][X] →+* L) := by
      refine ringHom_ext (fun b => ?_) (by simp [E])
      simp only [RingHom.comp_apply, E, coe_eval₂RingHom, eval₂_C, RingHom.coe_coe, aevalAeval_C]
      rw [aeval_def, hom_eval₂]
      rfl
    exact fun u => congrArg (fun φ : R.valuationSubringInProof_11[X][X] →+* L => φ u) h
  have hEvalIdentity_8 : φ.comp E = (eval₂RingHom (algebraMap R.valuationSubringInProof_11 k) (P.ev f)).comp (mapRingHom (evalRingHom a)) := by
    refine ringHom_ext (fun b => ?_) ?_
    · simp only [RingHom.comp_apply, E, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C, coe_evalRingHom]
      rw [hom_eval₂]
      have hc : φ.comp (ι.comp R.valuationSubringInProof_11.subtype) = algebraMap R.valuationSubringInProof_11 k :=
        RingHom.ext fun c => hTensorProductLift c
      rw [hc, hφ]
      exact eval₂_at_apply (algebraMap R.valuationSubringInProof_11 k) a
    · simp [E, hφ]
  have h0 : eval₂ (algebraMap R.valuationSubringInProof_11 k) (P.ev f) (p.map (evalRingHom a)) = 0 := by
    have h := congrArg (fun g : R.valuationSubringInProof_11[X][X] →+* k => g p) hEvalIdentity_8
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom] at h
    rw [← h, hφ, hE, hp]
    exact P.optionEquivLeftEqAeval (by simp)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨_, hpmImpl.map _, h0⟩
  rw [← hb]
  exact b.2

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
