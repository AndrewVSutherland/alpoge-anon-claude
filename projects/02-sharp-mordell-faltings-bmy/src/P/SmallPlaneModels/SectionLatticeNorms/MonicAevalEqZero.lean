module
public import P.SmallPlaneModels.ChartEquations.ContinuousOnPtsCondition
import P.SmallPlaneModels.ChartEquations.Isomorphic2

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)} {W : ValuationSubring K} {y : K} {G : F[X][Y]}

private theorem ContinuousOnPtsCondition.aevalMemAdjoin (h : η.ContinuousOnPtsCondition l W y G) {Q : F[X]} (hQ : ValuationCoeffCondition l Q) :
    aeval η.T Q ∈ W :=
  h.uMemW (aevalMemAbcAndLogarithmicRadical hQ)

private theorem ContinuousOnPtsCondition.coeffInProof_32 (h : η.ContinuousOnPtsCondition l W y G) (j : ℕ) : ValuationCoeffCondition l (G.coeff j) := by
  have hP := h.finsuppEqAdd
  have hlt : (G - X ^ G.natDegree).natDegree < η.transcendentalEqFinrank := by
    rw [Frame.transcendentalEqFinrank, ← hP.natDegree_eq]
    by_cases h0 : G - X ^ G.natDegree = 0
    · rw [h0, natDegree_zero]
      exact hP.natDegreePos
    · rw [natDegree_lt_iff_degree_lt h0, ← degree_eq_natDegree hP.monic.ne_zero]
      exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hP.monic.ne_zero]) hP.monic.ne_zero
        (by rw [hP.monic.leadingCoeff, leadingCoeff_X_pow])
  have hW : aevalAeval η.T y (G - X ^ G.natDegree) ∈ W := by
    rw [map_sub, hP.aeval_eq_zero, map_pow, aevalAeval_Y, zero_sub]
    exact neg_mem (pow_mem h.yMembership_6 _)
  have hc := h.hAevalAevalMembership _ hlt hW j
  by_cases hj : j = G.natDegree
  · intro i
    rw [hj, hP.monic.coeff_natDegree, coeff_one]
    split_ifs <;> simp
  · simpa [coeff_X_pow, hj] using hc

theorem ContinuousOnPtsCondition.uMemAbcAndLogarithmicRadicalBound (h : η.ContinuousOnPtsCondition l W y G) {u : K} (hu : η.RelIndexCondition u)
    (ht : ∀ j, j < η.transcendentalEqFinrank → ValuationCoeffCondition l (η.aevalIdentityTrace (u * y ^ j))) : u ∈ η.abc_and_logarithmicRadicalBound l := by
  have hP := h.finsuppEqAdd
  have hy : η.RelIndexCondition y := subringInclusion h.yMemAbcAndLogarithmicRadicalBound
  refine h.abcAndLogarithmicRadicalBoundIffIs hu ?_
  obtain ⟨pb, hgen, hdim⟩ := hP.genEqDim
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hdivImpl : ∀ i, (minpolyDiv F⟮η.T⟯ y).coeff i ∈ W := by
    set N := (minpolyDiv F⟮η.T⟯ y).natDegree + 1
    suffices ∀ k i, N ≤ i + k → (minpolyDiv F⟮η.T⟯ y).coeff i ∈ W from fun i => this N i (by omega)
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
    | succ k ih =>
      intro i hi
      rw [coeff_minpolyDiv, hP.minpolyEqAeval, coeff_map]
      refine add_mem ?_ (mul_mem (ih (i + 1) (by omega)) h.yMembership_6)
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      exact h.aevalMemAdjoin (h.coeffInProof_32 _)
  rw [← pb.basis.traceDual.sum_repr u]
  refine Subring.sum_mem W.toSubring fun i _ => ?_
  rw [Basis.traceDual_repr_apply, Basis.traceDual_powerBasis_eq, Algebra.smul_def,
    Algebra.traceForm_apply, PowerBasis.coe_basis, hgen, hP.minpolyEqAeval, derivative_map, aevalEqAevalAeval,
    div_eq_mul_inv]
  refine mul_mem ?_ (mul_mem (hdivImpl _) h.hAevalAevalMemW)
  have hi : (i : ℕ) < η.transcendentalEqFinrank := by
    have h2 := i.2
    rw [Frame.transcendentalEqFinrank, ← hP.natDegree_eq, ← hdim]
    exact h2
  rw [RelIndexCondition.algebraMapEqAeval_2 (IsIntegral.mul hu (IsIntegral.pow hy _)), ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]
  exact h.aevalMemAdjoin (ht _ hi)

omit [NumberField F] in
theorem monicAevalEqZero (h : TranscendentalTranscendentalMonic η.T y G) (hG : CoeffCondition_5 G.natDegree G) : η.AddSubmonoidTotalDegreeCondition 1 y := by
  refine aevalToRingHom_4 h.monic h.aeval_eq_zero fun j => ?_
  rcases eq_or_ne (G.coeff j) 0 with h0 | h0
  · simp [h0]
  · have := hG _ j (leadingCoeff_ne_zero.2 h0)
    omega

end Frame

end Arithmetic.CurveReduction
