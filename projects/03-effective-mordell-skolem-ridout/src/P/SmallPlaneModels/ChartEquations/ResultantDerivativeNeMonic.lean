module
public import P.SmallPlaneModels.ChartEquations.NatDegreeEqMatrixCharpoly
public import P.SmallPlaneModels.ChartEquations.LeRflOneBound
public import P.SmallPlaneModels.ChartEquations.ValuationIdentityEqZero

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [submoduleInProof_4 k L]
variable {x y : L} {G : k[X][Y]} {π : k[X]}

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
private theorem aevalLeMax (P : valuationSubringInProof k L) (x : L) (q : k[X]) {m : ℕ} (hm : q.natDegree ≤ m) :
    P.1 (aeval x q) ≤ max 1 (P.1 x) ^ m := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  have hi' : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hm
  refine mul_le_of_le_one_of_le ((P.vAddIffValuation _).1 (by rw [P.algebraMapEqZero])) ?_
  exact (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) hi')

private theorem mvPolynomialIdentity_35 (P : valuationSubringInProof k L) (hx : P.1 x ≤ 1) (q : k[X]) :
    P.1 (aeval x q) ≤ 1 ∧ P.ev (aeval x q) = q.eval (P.ev x) := by
  refine Polynomial.induction_on q (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · rw [aeval_C, eval_C]
    exact ⟨(P.vAddIffValuation _).1 (by rw [P.algebraMapEqZero]), P.optionEquivLeftEqAeval (by simp)⟩
  · rw [map_add, eval_add]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [P.addIdentity_16 hp.1 hq.1, hp.2, hq.2]⟩
  · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, eval_mul, eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' h.1 hx), by rw [P.searchProcedureMvPolynomial h.1 hx, h.2]⟩

private theorem oneIdentity_281 (P : valuationSubringInProof k L) {f : L} (hf : P.1 f ≤ 1) (h : P.ev f ≠ 0) :
    P.1 f = 1 :=
  le_antisymm hf (not_lt.1 fun c => h ((P.valuationIff_7 hf).2 c))

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
private theorem degreeBoundInProof {D : Dv k L} (h : 0 ≤ D) (P : valuationSubringInProof k L) : D P ≤ D.degree := by
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => by simpa using Finsupp.le_def.1 h Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => by simpa using Finsupp.le_def.1 h Q

theorem aevalEqNatDegree (x : L) (hπ : 0 < π.natDegree) :
    (natDegreeBound k (aeval x π))⁻ = (π.natDegree : ℤ) • (natDegreeBound k x)⁻ := by
  ext P
  simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
    Finsupp.smul_apply, smul_eq_mul, valuationIdentityIdentity_3]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have h1 := (P.vAddIffValuation _).2
      ((aevalLeMax P x π le_rfl).trans (by rw [max_eq_left h, one_pow]))
    have h2 := (P.vAddIffValuation x).2 h
    rw [max_eq_right (neg_nonpos.2 h1), max_eq_right (neg_nonpos.2 h2), mul_zero]
  · have hc : π.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hπ)
    have hlead : P.1 (aeval x π) = P.1 x ^ π.natDegree := by
      conv_lhs => rw [← eraseLead_add_C_mul_X_pow π]
      rw [map_add, map_mul, aeval_C, map_pow, aeval_X, Valuation.map_add_eq_of_lt_right, map_mul,
        P.2.2 _ hc, one_mul, map_pow]
      rw [map_mul, P.2.2 _ hc, one_mul, map_pow]
      refine (aevalLeMax P x _ (eraseLead_natDegree_le π)).trans_lt ?_
      rw [max_eq_right h.le]
      exact pow_lt_pow_right₀ h (by omega)
    have ho : P.valuationIdentity (aeval x π) = π.natDegree * P.valuationIdentity x := by
      rw [← P.valuationIdentityIdentity, zpow_natCast]
      simp only [valuationSubringInProof.valuationIdentity, hlead, map_pow]
    have hneg : P.valuationIdentity x < 0 := not_le.1 fun c => (not_le.2 h) ((P.vAddIffValuation x).1 c)
    have hd : (0 : ℤ) < π.natDegree := by exact_mod_cast hπ
    rw [ho, max_eq_left (by nlinarith), max_eq_left (by omega)]
    ring

theorem transcendentalEqNatDegree (hx : Transcendental k x) (hπ : 0 < π.natDegree) :
    Transcendental k (aeval x π) ∧ finrank k⟮aeval x π⟯ L = π.natDegree * finrank k⟮x⟯ L := by
  have ht : Transcendental k (aeval x π) := hx.aeval π hπ.ne'
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hπ)))
  refine ⟨ht, ?_⟩
  have := congrArg Finsupp.degree (aevalEqNatDegree x hπ)
  rw [degreeEqFinrank ht, map_zsmul, degreeEqFinrank hx, smul_eq_mul] at this
  exact_mod_cast this

theorem valuationIdentityLeFinrank {t : L} (ht : Transcendental k t) (P : valuationSubringInProof k L) (a : k) :
    P.valuationIdentity (t - algebraMap k L a) ≤ finrank k⟮t⟯ L := by
  have hs : Transcendental k (t - algebraMap k L a) := by
    rw [transcendentalIffRange] at ht ⊢
    rintro ⟨c, hc⟩
    exact ht ⟨c + a, by rw [map_add, hc, sub_add_cancel]⟩
  have e : k⟮t - algebraMap k L a⟯ = k⟮t⟯ := by
    rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]
  rw [← e, ← degreeEqFinrank_2 hs]
  refine le_trans ?_ (degreeBoundInProof (posPart_nonneg _) P)
  rw [posPart_def, Finsupp.sup_apply, valuationIdentityIdentity_3]
  exact le_max_left _ _

theorem TranscendentalTranscendentalMonic.aevalEqValuationIdentity_2 (h : TranscendentalTranscendentalMonic x y G) {ι : Type} {a : ι → k}
    (hspec : ∀ b : k, (resultantDerivative G.natDegree G).eval b = 0 ∨ (derivative π).eval b = 0 →
      ∃ i, π.eval b = a i)
    {P : valuationSubringInProof k L} (hx : P.1 x ≤ 1) (ha : ∀ i, P.ev (aeval x π) ≠ a i) :
    MvPolynomialSubtypeCondition x y G P ∧ P.1 (aeval x (derivative π)) = 1 ∧
      P.valuationIdentity (aeval x π - algebraMap k L (P.ev (aeval x π))) = 1 := by
  set b := P.ev x
  have logHeightLeFinrank : P.ev (aeval x π) = π.eval b := (mvPolynomialIdentity_35 P hx π).2
  have hspImpl : (resultantDerivative G.natDegree G).eval b ≠ 0 ∧ (derivative π).eval b ≠ 0 := by
    by_contra c
    rw [not_and_or, not_not, not_not] at c
    obtain ⟨i, hi⟩ := hspec b c
    exact ha i (logHeightLeFinrank.trans hi)
  have one : ∀ q : k[X], q.eval b ≠ 0 → P.1 (aeval x q) = 1 := fun q hq =>
    oneIdentity_281 P (mvPolynomialIdentity_35 P hx q).1 (by rw [(mvPolynomialIdentity_35 P hx q).2]; exact hq)
  have hgood := h.leRflOneBound hx (one _ hspImpl.1)
  refine ⟨hgood, one _ hspImpl.2, ?_⟩
  set u := (π - C (π.eval b)) /ₘ (X - C b)
  have hu : (X - C b) * u = π - C (π.eval b) := mul_divByMonic_eq_iff_isRoot.2 (by simp)
  have hubImpl : u.eval b = (derivative π).eval b := by
    simpa [derivative_mul] using congrArg (fun q => (derivative q).eval b) hu
  have hfac : aeval x π - algebraMap k L (π.eval b) = (x - algebraMap k L b) * aeval x u := by
    simpa using (congrArg (aeval x) hu).symm
  have hu1 : P.1 (aeval x u) = 1 := one u (by rw [hubImpl]; exact hspImpl.2)
  have hx1 : P.valuationIdentity (x - algebraMap k L b) = 1 :=
    hgood.valuationIdentityEqOne_2 h.monic h.aeval_eq_zero h.intermediateFieldEqTop
  have hx0 : x - algebraMap k L b ≠ 0 := fun e => by simp [e, valuationSubringInProof.valuationIdentity] at hx1
  have hu0 : aeval x u ≠ 0 := fun e => by simp [e] at hu1
  rw [logHeightLeFinrank, hfac, P.orderIdentity_2 hx0 hu0, hx1, valuationSubringInProof.valuationIdentity, hu1]
  simp

omit [IsAlgClosed k] in
theorem TranscendentalTranscendentalMonic.resultantDerivativeNeMonic {F : Type} [Field F] [CharZero F] [Algebra F k] {n : ℕ}
    {G₀ : F[X][Y]} (h : TranscendentalTranscendentalMonic x y (G₀.map (mapRingHom (algebraMap F k))))
    (hn : G₀.natDegree = n) (hd : CoeffCondition_5 n G₀) {B : F[X]}
    (hB : B = natDegreeLeadingCoeff (2 * n ^ 2) (resultantDerivative n G₀)) :
    resultantDerivative n G₀ ≠ 0 ∧ B.Monic ∧ B.natDegree = 2 * n ^ 2 ∧ (matrixCharpoly (2 * n ^ 2) B).Monic ∧
      (matrixCharpoly (2 * n ^ 2) B).natDegree = (2 * n ^ 2).factorial ∧
      ∀ b : k, (resultantDerivative n (G₀.map (mapRingHom (algebraMap F k)))).eval b = 0 ∨
          (derivative ((matrixCharpoly (2 * n ^ 2) B).map (algebraMap F k))).eval b = 0 →
        ∃ i, ((matrixCharpoly (2 * n ^ 2) B).map (algebraMap F k)).eval b =
          algebraMap F k (consMatrixCharpoly (2 * n ^ 2) B i) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : FiniteDimensional k⟮x⟯ L := finiteDimensionalInProof h.transcendental
  have hPolynomialDvdG : (G₀.map (mapRingHom (algebraMap F k))).natDegree = n := by
    rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap F k).injective), hn]
  have hsep : CoeffSubfieldCondition k x := finrankPosOfNeZero h.transcendental h.intermediateFieldEqTop
    (Nat.cast_ne_zero.2 Module.finrank_pos.ne')
  have hN : resultantDerivative n G₀ ≠ 0 := by
    have h0 := h.resultantDerivativeNeZero hsep
    rw [hPolynomialDvdG, resultantDerivativeIdentity] at h0
    exact fun e => h0 (by rw [e, Polynomial.map_zero])
  have hdegImpl : (resultantDerivative n G₀).natDegree ≤ 2 * n ^ 2 := resultantDerivativeLePow fun j =>
    natDegree_le_iff_coeff_eq_zero.2 fun i hi => by_contra fun c => by have := hd i j c; omega
  obtain ⟨hMatrixBound_2, hBd, hdvd⟩ := monicIdentity hN hdegImpl
  rw [← hB] at hMatrixBound_2 hBd hdvd
  obtain ⟨hSubringGtMvPolynomial, hNatDegreeLeN⟩ := matrixCharpolyEqFactorial hMatrixBound_2 hBd
  refine ⟨hN, hMatrixBound_2, hBd, hSubringGtMvPolynomial, hNatDegreeLeN, fun b hb => ?_⟩
  have hAlgebraMapEqPow : (B.map (algebraMap F k)).natDegree = 2 * n ^ 2 := by
    rw [natDegree_map_eq_of_injective (algebraMap F k).injective, hBd]
  obtain ⟨i, hi⟩ := matrixCharpolyIdentity_3 (hMatrixBound_2.map _) hAlgebraMapEqPow b (by
    rcases hb with hb | hb
    · rw [resultantDerivativeIdentity] at hb
      exact Or.inl (eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd _ hdvd) hb)
    · rw [matrixCharpolyIdentity_2 hMatrixBound_2 hBd]
      exact Or.inr hb)
  exact ⟨i, by rw [← matrixCharpolyIdentity_2 hMatrixBound_2 hBd, hi, succConsZeroEq hMatrixBound_2 hBd]⟩

end Arithmetic.CurveReduction
