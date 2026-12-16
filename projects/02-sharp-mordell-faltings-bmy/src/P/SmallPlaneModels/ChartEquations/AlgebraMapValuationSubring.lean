module
public import P.SmallPlaneModels.ChartEquations.Isomorphic2
public import P.SmallPlaneModels.DifferentialsAndResidues.FilterAtTop

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [submoduleInProof_4 k L]

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
private theorem aevalAevalEqAeval_10 (x : L) (c : k[X]) (p : k[X][Y]) :
    aevalAeval x (aeval x c) p = aeval x (p.eval c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, map_add, hp, hq]
  | monomial n q => simp [← C_mul_X_pow_eq_monomial]

private theorem vLtWithZero {v : ℤᵐ⁰} (h1 : v < 1) (h2 : v ≠ WithZero.exp (-1)) :
    v < WithZero.exp (-1) := by
  rcases eq_or_ne v 0 with rfl | h0
  · exact zero_lt_iff.2 WithZero.exp_ne_zero
  rw [← WithZero.exp_log h0] at h1 h2 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  rw [WithZero.exp_lt_exp]
  have : WithZero.log v ≠ -1 := fun e => h2 (by rw [e])
  omega

private theorem withZeroStrictBound {v : ℤᵐ⁰} (h1 : v < 1) : v * WithZero.exp (-1) < WithZero.exp (-1) := by
  rcases eq_or_ne v 0 with rfl | h0
  · simp
  rw [← WithZero.exp_log h0] at h1 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  rw [← WithZero.exp_add, WithZero.exp_lt_exp]
  omega

theorem TranscendentalTranscendentalMonic.algebraMapValuationSubring {x y : L} {G : k[X][Y]} (h : TranscendentalTranscendentalMonic x y G)
    (P : valuationSubringInProof k L) {a b : k} (hx : P.valuationIdentity (x - algebraMap k L a) = 1)
    (hy : P.1 (y - algebraMap k L b) < 1)
    (hsep : ∀ Q : valuationSubringInProof k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 (y - algebraMap k L b) < 1 → Q = P) :
    MvPolynomialSubtypeCondition x y G P := by
  have hx0 : x - algebraMap k L a ≠ 0 := fun e => by simp [e, valuationSubringInProof.valuationIdentity] at hx
  have hxv : P.1 (x - algebraMap k L a) = WithZero.exp (-1) := by rw [P.subtypeIdentity hx0, hx]
  have hValuationEqLtOfLeOfNe : P.1 (x - algebraMap k L a) < 1 := by
    rw [hxv, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hLamIdentity_2 : P.1 x ≤ 1 := oneBound_38 P hValuationEqLtOfLeOfNe
  refine ⟨hLamIdentity_2, (aevalAevalLeOne P hLamIdentity_2 (oneBound_38 P hy) _).eq_of_not_lt fun hlt => ?_⟩
  have hconst : ∀ {z : L} {c : k}, P.1 z < 1 → P.1 (z - algebraMap k L c) < 1 → c = 0 :=
    fun {z c} hz hzcImpl => by
      by_contra hc
      have := P.1.map_sub_lt hz hzcImpl
      rw [sub_sub_cancel, P.2.2 c hc] at this
      exact lt_irrefl _ this
  obtain ⟨la, hla⟩ : ∃ la : k, P.1 (y - (algebraMap k L b + algebraMap k L la *
      (x - algebraMap k L a))) = WithZero.exp (-1) := by
    by_cases h1 : P.1 (y - algebraMap k L b) = WithZero.exp (-1)
    · exact ⟨0, by simpa using h1⟩
    · refine ⟨1, ?_⟩
      rw [map_one, one_mul, ← sub_sub,
        Valuation.map_sub_eq_of_lt_right _ (hxv ▸ vLtWithZero hy h1), hxv]
  set c : k[X] := C b + C la * (X - C a) with hc
  have hcx : aeval x c = algebraMap k L b + algebraMap k L la * (x - algebraMap k L a) := by
    simp [hc]
  rw [← hcx] at hla
  set u := y - aeval x c with hu
  have hordImpl : P.valuationIdentity u = 1 := by simp [valuationSubringInProof.valuationIdentity, hla]
  have hcb : P.1 (aeval x c - algebraMap k L b) < 1 := by
    rw [hcx, add_sub_cancel_left, map_mul]
    exact (mul_le_of_le_one_left' (algebraMapLeOne P la)).trans_lt hValuationEqLtOfLeOfNe
  obtain ⟨r, hr⟩ := binomExpansion (G.map (C : k[X] →+* k[X][Y])) (C c) (Y - C c)
  rw [add_sub_cancel, eval_map, eval₂_C_X, derivative_map, eval_map, eval_map, eval₂_hom,
    eval₂_hom] at hr
  have e1 := congrArg (aevalAeval x y) hr
  simp only [map_add, map_mul, map_sub, map_pow, aevalAeval_C, aevalAeval_Y, h.aeval_eq_zero] at e1
  rw [← hu] at e1
  have hg' : P.1 (aeval x ((derivative G).eval c)) < 1 := by
    have := aevalAevalLtOne P hValuationEqLtOfLeOfNe hcb (derivative G)
    have h0 := hconst hlt (aevalAevalLtOne P hValuationEqLtOfLeOfNe hy (derivative G))
    rwa [h0, aevalAevalEqAeval_10, map_zero, sub_zero] at this
  have finsuppSingle_53 : P.1 (aeval x (G.eval c)) < WithZero.exp (-1) := by
    have : aeval x (G.eval c) = -(aeval x ((derivative G).eval c) * u + aevalAeval x y r * u ^ 2) := by
      linear_combination -e1
    rw [this, Valuation.map_neg]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, hla]
      exact withZeroStrictBound hg'
    · rw [map_mul, map_pow, hla]
      refine (mul_le_of_le_one_left' (aevalAevalLeOne P hLamIdentity_2 (oneBound_38 P hy) r)).trans_lt ?_
      rw [← WithZero.exp_nsmul, WithZero.exp_lt_exp]; norm_num
  have hK : k⟮x⟯ ≠ ⊥ := fun e =>
    (transcendentalIffRange.1 h.transcendental) (IntermediateField.mem_bot.1 (adjoin_simple_eq_bot_iff.1 e))
  have : submoduleInProof_4 k k⟮x⟯ := submoduleInProof_4.intermediateFieldGt _ hK
  have := h.instFiniteDimensionalFractionRing
  let m : EncPrimrecCondition k k⟮x⟯ k L := EncPrimrecCondition.natDegreeNeEval k⟮x⟯.val
  have hxm : m.φ (AdjoinSimple.gen k x - algebraMap k _ a) = x - algebraMap k L a := by
    simp [m, EncPrimrecCondition.natDegreeNeEval]
  have hQ : ∀ Q : valuationSubringInProof k L, m.finrankBound Q = m.finrankBound P → Q ≠ P → Q.valuationIdentity u = 0 := fun Q hQP hNeInProof => by
    have hQx : Q.1 (x - algebraMap k L a) < 1 := by
      rw [← hxm, finrankBoundIff_5, hQP, ← finrankBoundIff_5, hxm]; exact hValuationEqLtOfLeOfNe
    have complexInProof_11 : Q.1 y ≤ 1 := oneBound_18 Q h.monic h.aeval_eq_zero (oneBound_38 Q hQx)
    have hAlgebraMapIdentity_292 : Q.1 (y - algebraMap k L b) = 1 :=
      (Q.1.map_sub_le complexInProof_11 (algebraMapLeOne Q b)).antisymm (not_lt.1 fun hl => hNeInProof (hsep Q hQx hl))
    have hAevalEqBy_23 : Q.1 (aeval x c - algebraMap k L b) < 1 := by
      rw [hcx, add_sub_cancel_left, map_mul]
      exact (mul_le_of_le_one_left' (algebraMapLeOne Q la)).trans_lt hQx
    have : Q.1 u = 1 := by
      rw [hu, show y - aeval x c = (y - algebraMap k L b) - (aeval x c - algebraMap k L b) by ring,
        Valuation.map_sub_eq_of_lt_left _ (by rw [hAlgebraMapIdentity_292]; exact hAevalEqBy_23), hAlgebraMapIdentity_292]
    simp [valuationSubringInProof.valuationIdentity, this]
  have hsum := valuationIdentityEqSMembership m (m.finrankBound P) u
  rw [Finset.sum_eq_single P (fun Q isMaximalInProof_12 hNeInProof => hQ Q ((m.sMembership _).mem_toFinset.1 isMaximalInProof_12) hNeInProof)
    (fun hP => absurd ((m.sMembership _).mem_toFinset.2 rfl) hP), hordImpl] at hsum
  have he : m.e P = 1 := by
    have := m.valuationIdentityEqComapDistinct P (AdjoinSimple.gen k x - algebraMap k _ a)
    rw [hxm, hx] at this
    exact Int.eq_one_of_mul_eq_one_right (m.valuePos P).le this.symm
  have hnm : P.valuationIdentity (m.φ (m.dNotMemAdjoin u)) = 1 := by rw [m.valuationIdentityEqComapDistinct, he, hsum, one_mul]
  have hiu : IsIntegral k⟮x⟯ u := Algebra.IsIntegral.isIntegral u
  have hu' : u = y - algebraMap k⟮x⟯ L (aeval (AdjoinSimple.gen k x) c) := by
    rw [hu, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hvalImpl : m.φ (m.dNotMemAdjoin u) = ((-1) ^ (minpoly k⟮x⟯ u).natDegree * aeval x (G.eval c)) ^
      finrank k⟮x⟯⟮u⟯ L := by
    have hcoefImpl : algebraMap k⟮x⟯ L ((minpoly k⟮x⟯ u).coeff 0) = aeval x (G.eval c) := by
      rw [hu', minpoly.sub_algebraMap, coeff_zero_eq_eval_zero, eval_comp, h.minpolyEqAeval]
      simp only [eval_add, eval_X, eval_C, zero_add]
      rw [← coe_aeval_eq_eval, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply,
        AdjoinSimple.algebraMap_gen, aevalEqAevalAeval, aevalAevalEqAeval_10]
    change algebraMap k⟮x⟯ L (Algebra.norm k⟮x⟯ u) = _
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hiu,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen,
      adjoin.powerBasis_dim, map_pow, map_mul, map_pow, map_neg, map_one, hcoefImpl]
  have hNeInProof : m.φ (m.dNotMemAdjoin u) ≠ 0 := fun e => by simp [e, valuationSubringInProof.valuationIdentity] at hnm
  have h1 := P.subtypeIdentity hNeInProof
  rw [hnm, hvalImpl, map_pow, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul] at h1
  rcases Nat.eq_zero_or_pos (finrank k⟮x⟯⟮u⟯ L) with h0 | h0
  · rw [h0, pow_zero] at h1
    simpa using congrArg WithZero.log h1
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt h0
    have hv1 : P.1 (aeval x (G.eval c)) ≤ 1 := finsuppSingle_53.le.trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num)
    rw [hn, zero_add, pow_succ] at h1
    exact lt_irrefl _ (h1 ▸ (mul_le_of_le_one_left' (pow_le_one' hv1 n)).trans_lt finsuppSingle_53)

end Arithmetic.CurveReduction
