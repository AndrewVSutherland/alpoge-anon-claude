module
public import P.SmallPlaneModels.AdmissibleFamilies.FieldIdentityChart
public import P.SmallPlaneModels.ChartEquations.MapRingHomIsPrimitive
public import P.SmallPlaneModels.SectionLatticeNorms.OneBound

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace PairHeightOneSpectrumRangeLaData

private theorem algebraMapMemReduction {g d : ℕ} {X : BaseRedAlgebraMapOnFunData g d} {l : HeightOneSpectrum (𝓞 X.F)}
    (r : SubmoduleNumberFieldCondition X.K X.existsCharZeroIsAlgClosed_2 X.L l) {p : X.F[X]} {q : r.reduction.valuationSubringInProof_11[X]}
    (hpq : q.map (algebraMap _ X.existsCharZeroIsAlgClosed_2) = p.map (algebraMap X.F X.existsCharZeroIsAlgClosed_2)) (i : ℕ) :
    algebraMap X.F X.L (p.coeff i) ∈ r.reduction.W := by
  have h := congrArg (fun t => t.coeff i) hpq
  simp only [coeff_map] at h
  rw [IsScalarTower.algebraMap_apply X.F X.existsCharZeroIsAlgClosed_2 X.L, ← h]
  exact ValuationSubring.mem_comap.1 (q.coeff i).2

private theorem algebraMapMemW_2 {g d : ℕ} {X : BaseRedAlgebraMapOnFunData g d} {W : ValuationSubring X.L} {x : X.K}
    (hx : algebraMap X.K X.L x ∈ W) {p : X.F[X]} (hp : ∀ i, algebraMap X.F X.L (p.coeff i) ∈ W) :
    algebraMap X.K X.L (aeval x p) ∈ W := by
  rw [aeval_eq_sum_range, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  exact mul_mem (hp i) (pow_mem hx _)

private theorem wMembership_24 {L : Type} [Field L] (W : ValuationSubring L) {a b : L} (ha : a ∈ W)
    (hb : W.valuation b = 1) : a / b ∈ W := by
  rw [← ValuationSubring.valuation_le_one_iff] at ha ⊢
  rw [map_div₀, hb, div_one]
  exact ha

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} {C : PairHeightOneSpectrumRangeLaData la X e}
  {f : BranchCarrier s.σ.g → X.K} {b : CoreBranchComputableGtBranchData s X.F} {P : ModelMvPolynomialDualIsHomogeneous X.F} {J : ℝ} (he : X.SubmoduleReductionData J e)
  {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
include he

theorem DegreeLtDegreeAevalAevalReduction.finitePlaceLeOne {N : X.F[X][Y]} {u : X.K} (h : C.DegreeLtDegreeAevalAevalReduction (C.pair l).1 N u)
    (hu : algebraMap X.K X.L u ∈ (X.place l hl).reduction.W) : ∀ z ∈ rangeCoeff_4 N, FinitePlace.mk l z ≤ 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [finitePlaceIffValuation]
  by_cases hN : N = 0
  · simp [hN]
  have hg := C.fieldIdentityInl he hl
  have hdegImpl : N.natDegree < (C.fieldIdentity (.inl (C.pair l).1)).transcendentalEqFinrank := by
    rw [C.fieldIdentityEqMul, BasisBranchData.elimInProof_23, Sum.elim_inl, mul_one]
    exact (natDegree_lt_iff_degree_lt hN).2 h.degree_lt
  have hmem : aevalAeval (C.fieldIdentity (.inl (C.pair l).1)).T (C.toAffinePoint_5 (C.pair l).1) N ∈
      (X.place l hl).reduction.W.comap (algebraMap X.K X.L) := by
    change algebraMap X.K X.L (aevalAeval (C.toAffinePoint_4 (C.pair l).1) (C.toAffinePoint_5 (C.pair l).1) N) ∈
      (X.place l hl).reduction.W
    rw [h.eq]
    exact hu
  exact hg.hAevalAevalMembership N hdegImpl hmem j i

theorem NumDenNEqReductionData.finitePlaceLeOne (h : C.NumDenNEqReductionData (C.pair l).1 (C.pair l).2 P) (hb : C.SpecCommRingCatCondition f b)
    (hf : ∀ i, f i ∈ X.iffLinearIndependentSubmodule l hl i.1.1) (hU : FinitePlace.mk l b.U ≤ 1) :
    ∀ z ∈ P.cardLeN b (C.pair l).1 s.reductionInProof, FinitePlace.mk l z ≤ 1 := by
  obtain ⟨e', G, G', heImpl, hG, -, -⟩ := C.valuationBound_2 l hl
  have hr := C.distIdentity_20 he hl (C.pair l).1 heImpl hG
  have hp := C.pairInProof_6 he hl
  obtain ⟨m, n, hm, hmn, hmm, hnn⟩ := hp.coprime
  have key : ∀ z : X.F, algebraMap X.F X.L z ∈ (X.place l hl).reduction.W → FinitePlace.mk l z ≤ 1 :=
    fun z hz => (finitePlaceIffValuation l z).2 (((X.place l hl).liesOver z).1 hz)
  have hIoiEqENNReal : algebraMap X.K X.L (C.existsIsRelPrimePderiv (C.pair l).1) ∈ (X.place l hl).reduction.W :=
    (ValuationSubring.valuation_le_one_iff _ _).1 hr.hPlaceEqOne.le
  have hX : algebraMap X.K X.L (C.toAffinePoint_4 (C.pair l).1) ∈ (X.place l hl).reduction.W := hr.isPrimitive.mem
  have hAlgebraMapIdentity_255 : (n ^ s.reductionInProof).map (algebraMap _ X.existsCharZeroIsAlgClosed_2) = P.n.map (algebraMap X.F X.existsCharZeroIsAlgClosed_2) := by
    rw [h.n_eq, Polynomial.map_pow, Polynomial.map_pow, hnn]
  have hAlgebraMapIdentity_217 : (m ^ s.reductionInProof).map (algebraMap _ X.existsCharZeroIsAlgClosed_2) =
      (P.lcInvCoeff ^ s.reductionInProof).map (algebraMap X.F X.existsCharZeroIsAlgClosed_2) := by
    rw [h.eqnLcInvEq, Polynomial.map_pow, Polynomial.map_pow, hmm]
  have hn := algebraMapMemReduction (X.place l hl) hAlgebraMapIdentity_255
  have hpn := algebraMapMemReduction (X.place l hl) hAlgebraMapIdentity_217
  have infinitePlaceInProof_41 (j : Fin 3) : algebraMap X.K X.L (C.arithmeticInProof_58 (C.pair l).1 (C.pair l).2 j * C.existsIsRelPrimePderiv (C.pair l).1) ∈
      (X.place l hl).reduction.W := by
    rw [map_mul]
    exact mul_mem (hp.ratFuncMembership j) hIoiEqENNReal
  intro z hz
  simp only [ModelMvPolynomialDualIsHomogeneous.cardLeN, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with rfl | ((((((((hz | hz) | hz) | hz) | hz) | hz) | hz) | hz) | ⟨i, hz⟩)
  · exact hU
  · obtain ⟨⟨i, j⟩, rfl⟩ := hz
    rw [hb.kerEqIdeal]
    exact key _ (hr.coeff_mem j i)
  · exact h.num.finitePlaceLeOne he hl (infinitePlaceInProof_41 1) z hz
  · exact h.den.finitePlaceLeOne he hl (infinitePlaceInProof_41 0) z hz
  · refine h.polar.finitePlaceLeOne he hl ?_ z hz
    rw [map_div₀]
    refine wMembership_24 _ (algebraMapMemW_2 hX hn) ?_
    rw [map_pow, map_pow, hr.hPlaceEqOne, one_pow]
  · refine h.wronskian.finitePlaceLeOne he hl ?_ z hz
    rw [map_div₀]
    refine wMembership_24 _ ?_ ?_
    · rw [map_mul, map_mul]
      exact mul_mem (algebraMapMemW_2 hX hn) (algebraMapMemW_2 hX hpn)
    · rw [aevalAevalEqPow C _ _ h.num h.den]
      simp only [map_mul, map_pow]
      rw [hr.hPlaceEqOne, hp.hPlaceEqOne_2, hp.redEqWithZero]
      simp
  · obtain ⟨i, rfl⟩ := hz
    exact key _ (hn i)
  · obtain ⟨i, rfl⟩ := hz
    have hd : (m ^ s.reductionInProof).map (algebraMap _ X.existsCharZeroIsAlgClosed_2) ∣
        1 - P.a.map (algebraMap X.F X.existsCharZeroIsAlgClosed_2) * (n ^ s.reductionInProof).map (algebraMap _ X.existsCharZeroIsAlgClosed_2) := by
      rw [hAlgebraMapIdentity_217, hAlgebraMapIdentity_255]
      simpa [Polynomial.map_sub, Polynomial.map_mul] using Polynomial.map_dvd (algebraMap X.F X.existsCharZeroIsAlgClosed_2) h.normIdentity_2
    have hdegImpl : (P.a.map (algebraMap X.F X.existsCharZeroIsAlgClosed_2)).degree < ((m ^ s.reductionInProof).map (algebraMap _ X.existsCharZeroIsAlgClosed_2)).degree := by
      rw [hAlgebraMapIdentity_217, degree_map, degree_map]
      exact h.degree_lt
    obtain ⟨c, hc⟩ := coeffMemRange (algebraMap _ X.existsCharZeroIsAlgClosed_2) (hm.pow _) hmn.pow hdegImpl hd i
    rw [coeff_map] at hc
    apply key
    rw [IsScalarTower.algebraMap_apply X.F X.existsCharZeroIsAlgClosed_2 X.L, ← hc]
    exact ValuationSubring.mem_comap.1 c.2
  · obtain ⟨i, rfl⟩ := hz
    exact key _ (hpn i)
  · obtain ⟨⟨j, k⟩, rfl⟩ := hz
    rw [hb.kerEqIdeal]
    have hred := C.aevalAevalInProof_2 (C.pair l).1 (b.polynomialMvPolynomial_4 (C.pair l).1 (s.basis i))
    refine key _ ((hr.existsGen.algebraMapIff_30 X.transcendental (X.place l hl).isPrimitive
      hr.isPrimitive (y := C.existsIsRelPrimePderiv (C.pair l).1 ^ (i.1.1 * s.σ.irredInProof)) ?_ (hf i).1 hred.degree_lt ?_).1 (hf i) k j)
    · rw [map_pow, map_pow, hr.hPlaceEqOne, one_pow]
    · rw [hred.eq, hb.polynomialMvPolynomial_4]

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
