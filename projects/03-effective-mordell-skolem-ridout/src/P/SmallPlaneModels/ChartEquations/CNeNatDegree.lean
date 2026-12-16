module
public import P.SmallPlaneModels.ChartEquations.OneIdentity
public import P.SmallPlaneModels.ChartEquations.DegreeEqNatDegree
public import P.SmallPlaneModels.ChartEquations.ResultantDerivativeNatDegree

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [submoduleInProof_4 k L] {A : Dv k L} {s s' : Fin 3 → L}
  {G G' : k[X][Y]} {n : ℕ}

theorem CoeffConditionNatDegreeMvData.powIff_28 (h : CoeffConditionNatDegreeMvData A s G) (h' : CoeffConditionNatDegreeMvData A s' G')
    (hn : G.natDegree = n) {P : valuationSubringInProof k L} (hP : P.1 (arithmeticInProof_6 s) ≤ 1) :
    P.1 (natDegreeAevalAeval s' G' / s 0 ^ n) = 1 ↔ MvPolynomialSubtypeCondition (arithmeticInProof_6 s') (arithmeticInProof_10 s') G' P := by
  have hn' : G'.natDegree = n := by
    have e := h.natDegreeEqDegree
    have e' := h'.natDegreeEqDegree
    omega
  have hx : P.1 (s 0) = WithZero.exp (A P) := (h.iffMaxIdentityFinsupp P).1 hP
  rw [← h'.natDegreeIff, WithZeroExpCondition, hn', map_div₀, map_pow, hx,
    div_eq_one_iff_eq (pow_ne_zero _ WithZero.exp_ne_zero), ← WithZero.exp_nsmul]
  simp only [Finsupp.smul_apply, natCast_zsmul]

theorem CoeffConditionNatDegreeMvData.cNeNatDegree_2 (h : CoeffConditionNatDegreeMvData A s G) (h' : CoeffConditionNatDegreeMvData A s' G') (hn : G.natDegree = n)
    (sinInProof_4 : ∀ P : valuationSubringInProof k L, (P.1 (arithmeticInProof_6 s) ≤ 1 ∧ P.1 (aeval (arithmeticInProof_6 s) (resultantDerivative n G)) = 1) ∨
      MvPolynomialSubtypeCondition (arithmeticInProof_6 s') (arithmeticInProof_10 s') G' P) {N : k[X][Y]} (hN : N.natDegree ≤ n)
    (hvalImpl : natDegreeAevalAeval s' G' / s 0 ^ n * aevalAeval (arithmeticInProof_6 s) (arithmeticInProof_10 s) (derivative G) =
      aevalAeval (arithmeticInProof_6 s) (arithmeticInProof_10 s) N) {c : k[X]} (hc : c * resultantDerivative n G = resultant G N n n) :
    c ≠ 0 ∧ c.natDegree = n * n ∧ IsCoprime c (resultantDerivative n G) := by
  set x := arithmeticInProof_6 s
  set y := arithmeticInProof_10 s
  set u := natDegreeAevalAeval s' G' / s 0 ^ n
  have hG := h.finsuppEqAdd
  have hsep := h.mvPolynomialInProof_17
  have := hG.instFiniteDimensionalFractionRing
  have hn' : G'.natDegree = n := by
    have e := h.natDegreeEqDegree
    have e' := h'.natDegreeEqDegree
    omega
  have hgy : aevalAeval x y (derivative G) ≠ 0 := hG.aevalAevalIff.2 hsep
  have e1 := hG.aevalEqNorm (derivative G) (m := n - 1)
    (by rw [← hn]; exact natDegree_derivative_le G)
  have e2 := hG.aevalEqNorm N hN
  rw [hn] at e1 e2
  have hnorm : Algebra.norm k⟮x⟯ u = aeval (AdjoinSimple.gen k x) c := by
    have e := congrArg (Algebra.norm k⟮x⟯) hvalImpl
    rw [map_mul, ← e2, ← hc, map_mul, resultantDerivative, e1] at e
    exact (mul_right_cancel₀ (Algebra.norm_ne_zero_iff.2 hgy) e)
  have valuationWithZero_4 : ∀ Q : valuationSubringInProof k L, 1 < Q.1 x → Q.1 u = Q.1 x ^ n := by
    intro Q hQ
    have hgood := (sinInProof_4 Q).resolve_left fun hh => absurd hh.1 (not_le.2 hQ)
    have hex := (h'.natDegreeIff Q).2 hgood
    have hs0 : ¬ WithZeroExpCondition A (s 0) Q := fun hh => absurd ((h.iffMaxIdentityFinsupp Q).2 hh) (not_le.2 hQ)
    have hs1 := (h.free Q).resolve_left hs0
    have hex' : Q.1 (natDegreeAevalAeval s' G') = WithZero.exp (A Q) ^ n := by
      rw [← WithZero.exp_nsmul, ← natCast_zsmul, ← hn', ← Finsupp.smul_apply]
      exact hex
    rw [WithZeroExpCondition] at hs1
    simp only [u, x, arithmeticInProof_6, map_div₀, map_pow, hex', hs1, div_pow]
  obtain ⟨hc0, hdegImpl⟩ := cNeNatDegree hsep hnorm valuationWithZero_4
  rw [← hG.natDegree_eq, hn] at hdegImpl
  refine ⟨hc0, hdegImpl, ?_⟩
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k c (resultantDerivative n G)).2 fun a => ?_
  simp only [coe_aeval_eq_eval]
  by_contra hcon
  push Not at hcon
  obtain ⟨hca, hda⟩ := hcon
  refine evalNeZero_42 hsep hnorm (a := a) (fun Q hQ => ?_) hca
  have hc1 : Q.1 (algebraMap k L a) ≤ 1 := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (Q.2.2 a ha).le
  have hxQ : Q.1 x ≤ 1 := by
    rw [← sub_add_cancel x (algebraMap k L a)]
    exact (Q.1.map_add _ _).trans (max_le hQ.le hc1)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (hda : (resultantDerivative n G).IsRoot a)
  have hq' : aeval x (resultantDerivative n G) = (x - algebraMap k L a) * aeval x q := by
    simpa using congrArg (aeval x) hq
  have hq1Impl : Q.1 (aeval x q) ≤ 1 := by
    simpa using aevalAevalLeOne Q hxQ
      (oneBound_18 Q hG.monic hG.aeval_eq_zero hxQ) (C q)
  have hMvPolynomialIdentity_8 : Q.1 (aeval x (resultantDerivative n G)) < 1 := by
    rw [hq', map_mul]
    exact (mul_le_of_le_one_right' hq1Impl).trans_lt hQ
  have hgood := (sinInProof_4 Q).resolve_left fun hh => (hh.2 ▸ hMvPolynomialIdentity_8).ne rfl
  exact (h.powIff_28 h' hn hxQ).2 hgood

end Arithmetic.CurveReduction
