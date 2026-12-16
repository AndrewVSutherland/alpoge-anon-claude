module
public import P.SmallPlaneModels.ChartEquations.YMembership

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [submoduleInProof_4 k L]
variable {x y : L} {G : k[X][Y]}

theorem TranscendentalTranscendentalMonic.degreeEqAevalAeval (h : TranscendentalTranscendentalMonic x y G) (hd : CoeffCondition_5 G.natDegree G)
    (hx : CoeffSubfieldCondition k x) {m : ℕ} {w : L} (hw : w ∈ pImpl ((m : ℤ) • (natDegreeBound k x)⁻)) :
    ∃ q : k[X][Y], q.degree < G.natDegree ∧ CoeffCondition_5 (m + G.natDegree - 1) q ∧
      w * aevalAeval x y (derivative G) = aevalAeval x y q := by
  have := h.instFiniteDimensionalFractionRing
  have := hx.2
  have hn0Impl := h.natDegreePos
  have hx0 : x ≠ 0 := by rintro rfl; exact h.transcendental isAlgebraic_zero
  have hy := yMembership_7 hx0 h.monic hd h.aeval_eq_zero
  obtain ⟨pb, hgen, hdim⟩ := h.genEqDim
  have hminImpl := h.minpolyEqAeval
  have hcoeff : ∀ j : ℕ, aeval x (G.coeff j) ∈ pImpl (((G.natDegree : ℤ) - j) • (natDegreeBound k x)⁻) := by
    intro j
    rcases le_or_gt j G.natDegree with hj | hj
    · have := aevalAevalMembership hx0 hy (coeffCondition_9 (hd.coeffLeSub j))
      rw [aevalAeval_C] at this
      convert this using 3
      omega
    · rw [coeff_eq_zero_of_natDegree_lt hj, map_zero]
      exact zero_mem _
  have hnm : (minpoly k⟮x⟯ y).natDegree = G.natDegree := by
    rw [← hgen, pb.natDegree_minpoly, hdim]
  have hlt : (minpolyDiv k⟮x⟯ y).natDegree < G.natDegree := by
    have := natDegree_minpolyDiv_lt (Algebra.IsIntegral.isIntegral (R := k⟮x⟯) y)
    rwa [hnm] at this
  have hc : ∀ d i, G.natDegree ≤ i + d →
      (minpolyDiv k⟮x⟯ y).coeff i ∈ pImpl (((G.natDegree : ℤ) - 1 - i) • (natDegreeBound k x)⁻) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _
    | succ d ih =>
      intro i hi
      rw [coeff_minpolyDiv, hminImpl, coeff_map]
      refine add_mem ?_ ?_
      · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
          AdjoinSimple.algebraMap_gen]
        convert hcoeff (i + 1) using 3
        push_cast
        ring
      · convert mulMemAdd_2 (ih (i + 1) (by omega)) hy using 2
        rw [show ((G.natDegree : ℤ) - 1 - i) = ((G.natDegree : ℤ) - 1 - ↑(i + 1)) + 1 by
          push_cast; ring, add_smul, one_smul]
  have hmem : ∀ i : Fin pb.dim, w * (minpolyDiv k⟮x⟯ y).coeff i ∈
      pImpl (((m + G.natDegree - 1 - i : ℕ) : ℤ) • (natDegreeBound k x)⁻) := by
    intro i
    convert mulMemAdd_2 hw (hc _ i (le_add_self)) using 2
    rw [← add_smul]
    congr 1
    have := i.2
    omega
  choose Q hQ hTraceEqFinrank using fun i => natDegreeEqPolynomial_4 hx _ _ (hmem i)
  refine ⟨∑ i : Fin pb.dim, C (Q i) * Y ^ (i : ℕ), ?_, ?_, ?_⟩
  · rw [← hdim]
    exact degree_sum_fin_lt Q
  · refine CoeffCondition_5.mprInProof _ fun i _ => ((coeffCondition_9 (hQ i)).mul (coeffCondition_10.pow (i : ℕ))).mono ?_
    have := i.2
    omega
  · have hg0 : aevalAeval x y (derivative G) ≠ 0 := h.aevalAevalIff.2 hx
    have hg : aeval y (derivative (minpoly k⟮x⟯ y)) = aevalAeval x y (derivative G) := by
      rw [hminImpl, derivative_map, aevalEqAevalAeval]
    rw [← pb.basis.sum_repr (w * aevalAeval x y (derivative G))]
    simp only [map_sum, map_mul, aevalAeval_C, map_pow, aevalAeval_Y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerBasis.coe_basis, hgen, Algebra.smul_def]
    congr 1
    rw [← pb.basis.traceDual_traceDual, Basis.traceDual_repr_apply, Algebra.traceForm_apply,
      Basis.traceDual_powerBasis_eq, hgen, hg, mul_div_assoc', mul_right_comm, mul_div_cancel_right₀ _ hg0, hTraceEqFinrank,
      ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

end Arithmetic.CurveReduction
