import P.CurvesOverFunctionFields.LieDerivativeTraces.Matrix
import P.CurvesOverFunctionFields.LieDerivativeTraces.ToFunProdGt
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.Height

open LieDerivativeTraces
open scoped Classical NNReal

theorem LeOrderSmulMonomialOneEqTheory.gen {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] {t : Ω}
    {b : FieldPointAbsoluteValueStrictData L t} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {X : Frame Ω F} (cl : CardInjectiveSupportMonomialPrimes) (arrGt : SubgroupCoreConditionCondition) (co : PlaceValuationIdentityCondition_4)
    (ht : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F) (hM : IdealMvPolynomialCutMoveData X b.1 M) (x : PlaceImpl Ω F) {n : ℤ} (hn : 1 ≤ n) {q : F}
    (hq : q ∈ X.R n 0) (h1 : sSupInProof X n b.1 q ≤ 1) : q * M.gen X (M.sp x) ^ n ∈ M.idealMvPowerSeries (M.sp x) ∧
      M.red (M.sp x).1 (q * M.gen X (M.sp x) ^ n) = M.ratFuncEqTop X n q _ * M.ratFuncEqTop X (-1) (M.gen X (M.sp x)) _ ^ n ∧
      ∀ j, x.oneLeFinrank (j - n * X.K x) q → x.oneLeFinrank j (q * M.gen X (M.sp x) ^ n) ∧ x.aevalEqZero_4 x.aevalIff_4 j (q * M.gen X (M.sp x) ^ n) =
        prodGt X n x.aevalIff_4 x j q * x.val (M.gen X (M.sp x) * X.D x.aevalIff_4) ^ n := by
  obtain ⟨-, f2, f3Impl, -⟩ := arrGt L Ω F t ht hg X b S M hM
  obtain ⟨v1, v2, -⟩ := f3Impl (M.sp x)
  replace f2 := f2 (M.sp x)
  generalize M.gen X (M.sp x) = g at *
  have g0Impl : g ≠ 0 := fun h => by simp [h, EtaleCoordinates.mvPolynomialEqEval_2] at v1
  have e : ∀ z, z ≠ 0 → q * g ^ n = q / z ^ n * (g / z ^ (-1 : ℤ)) ^ n := fun z hz => by
    have := zpow_ne_zero n hz
    rw [zpow_neg_one, div_inv_eq_mul, mul_zpow]
    field_simp
  have hvImpl := (univBound hM arrGt ht hg hn hq 1).1 h1
  have z0 : ∀ i, M.mvPolynomialEqEval_2 X (-1) i g = 1 → X.D (M.z i) ≠ 0 := fun i h h' => by simp [h', EtaleCoordinates.mvPolynomialEqEval_2] at h
  have morGt : ∀ i, M.mvPolynomialEqEval_2 X (-1) i g = 1 → M.v i (q * g ^ n) ≤ 1 := fun i h => by
    rw [e _ (z0 i h), map_mul, map_zpow₀, show M.v i _ = 1 from h, one_zpow, mul_one]
    exact hvImpl i
  have genIdentity : ∀ y, M.Over y (M.sp x) → y.oneLeFinrank (n * X.K y) (g ^ n) := fun y hy =>
    Or.inr (by rw [y.valuationIdentityIdentity cl.unfoldVAdd g0Impl, f2 y hy])
  refine ⟨⟨fun y hy => by simpa using y.algebraMapInProof_3 cl.unfoldVAdd ((coeffIff_2 cl).1 hq y) (genIdentity y hy), morGt _ v1, morGt _ v2⟩, ?_,
    fun j hj => ⟨by simpa using x.algebraMapInProof_3 cl.unfoldVAdd hj (genIdentity x (M.overInProof x)), ?_⟩⟩
  · rw [e _ (z0 _ v1), hM.polynomialIdentityIdentity _ _ _ (hvImpl _) (by rw [map_zpow₀, show M.v _ _ = 1 from v1, one_zpow]),
      hM.toValuationAlgebraMapInjRedData.redIdentity_6 v1]
    rfl
  · have z1Impl := x.evalIdentity_6 cl.ratFunc_3
    obtain ⟨d0, addSubmonoidInProof_2⟩ := X.valuationIdentityDistinct cl.ratFunc cl.frameCondition cl.derivationCondition cl.ratFunc_9 x z1Impl
    obtain ⟨-, -, -, -, -, -, a7, ackBound_5, valuationBoundContainsSpecialLe, -⟩ := co Ω F X x _ z1Impl
    have u0 := mul_ne_zero g0Impl d0
    have ou : x.valuationIdentity (g * X.D x.aevalIff_4) = 0 := by rw [cl.unfoldVAdd Ω F x _ _ g0Impl d0, f2 x (M.overInProof x), addSubmonoidInProof_2, neg_add_cancel]
    have isUnitDet_2 : x.oneLeFinrank 0 ((g * X.D x.aevalIff_4) ^ n) := Or.inr (by rw [x.valuationIdentityIdentity cl.unfoldVAdd u0, ou, mul_zero])
    have := ackBound_5 j 0 _ _ ((valuationBoundContainsSpecialLe n j q).1 hj) isUnitDet_2
    rwa [add_zero, ← a7 _ isUnitDet_2, x.valuationIdentity_22 cl u0 ou, ← div_inv_eq_mul g, ← zpow_neg_one, ← e _ d0, zpow_neg_one,
      div_inv_eq_mul] at this

theorem submoduleCarrier_2 : ArithmeticConditionCondition_50 := by
  intro cl matrixIdentity_5 arrGt co la lo L Ω F _ _ _ _ _ _ t ht hg X b S M hM x n hn j
  have := ht.char
  obtain ⟨-, f2, f3Impl, f4, -⟩ := arrGt L Ω F t ht hg X b S M hM
  have z1Impl := x.evalIdentity_6 cl.ratFunc_3
  have d0 := X.valueNeZero_19 cl.ratFunc cl.frameCondition cl.derivationCondition x z1Impl
  obtain ⟨-, -, -, -, ackBound_2, ackBound_3, a7, ackBound_5, -⟩ := co Ω F X x _ z1Impl
  have reg : ∀ y, M.Over y (M.sp x) → y.oneLeFinrank 0 (M.gen X (M.sp x) * X.D y.aevalIff_4) := fun y hy =>
    (addIffMul co (y.evalIdentity_6 cl.ratFunc_3) 0 _).1 (Or.inr (by rw [f2 _ y hy, zero_add]))
  have le : ∀ i, M.mvPolynomialEqEval_2 X (-1) i (M.gen X (M.sp x)) = 1 → ∀ h, M.v i (M.gen X (M.sp x) * X.D h) ≤ M.v i h :=
    fun i h => hM.aevalEqPolynomial i (valuationIdentity_11 X _) (by simp) (by simpa [EtaleCoordinates.mvPolynomialEqEval_2] using h.le)
  have ind : ∀ j : ℕ, ∀ h ∈ M.idealMvPowerSeries (M.sp x), x.oneLeFinrank j h → b.1 (x.aevalEqZero_4 x.aevalIff_4 j h) * ringHomBound_2 M X b.1 x ^ j ≤ 1 := by
    intro j
    induction j with
    | zero =>
      intro h hh h0
      rw [pow_zero, mul_one, Nat.cast_zero, ← a7 h h0]
      exact CondSuccCondition.le ((hM.value _ h hh).2 x (M.overInProof x))
    | succ j ih =>
      intro h hh h0
      have h1 : x.oneLeFinrank j (X.D h / X.D x.aevalIff_4) := (ackBound_2 _ _).2 fun l hl => by
        rw [ackBound_3, (ackBound_2 _ _).1 h0 _ (by push_cast; omega), mul_zero]
      have e : M.gen X (M.sp x) * X.D h = X.D h / X.D x.aevalIff_4 * (M.gen X (M.sp x) * X.D x.aevalIff_4) := by field_simp
      have := ih (M.gen X (M.sp x) * X.D h) ⟨fun y hy => (((lo Ω F X 0 _ ((la Ω F X).2.1 _).1).2 y _
        (y.evalIdentity_6 cl.ratFunc_3)).2.1 (reg y hy) h).1 (hh.1 y hy), (le _ (f3Impl _).1 h).trans hh.2.1,
        (le _ (f3Impl _).2.1 h).trans hh.2.2⟩ (by simpa [← e] using x.algebraMapInProof_3 cl.unfoldVAdd h1 (reg x (M.overInProof x)))
      have e2 := ackBound_5 _ _ _ _ h1 (reg x (M.overInProof x))
      rw [add_zero, ← e, ackBound_3, ← a7 _ (reg x (M.overInProof x))] at e2
      rw [e2, map_mul, map_mul, (arithmeticInProof_90 (b := b) _).cEqOne (by norm_cast), one_mul, mul_assoc] at this
      rwa [pow_succ', Nat.cast_succ]
  have one : ∀ q ∈ X.R n 0, x.oneLeFinrank (j - n * X.K x) q → sSupInProof X n b.1 q ≤ 1 →
      b.1 (prodGt X n x.aevalIff_4 x j q) * ringHomBound_2 M X b.1 x ^ (n + j) ≤ 1 := fun q hq h0 h1 => by
    obtain ⟨g1, -, g2⟩ := LeOrderSmulMonomialOneEqTheory.gen cl arrGt co ht hg hM x hn hq h1
    have := ind j _ g1 (g2 _ h0).1
    rw [(g2 _ h0).2, map_mul, map_zpow₀, mul_assoc] at this
    rwa [zpow_add' (Or.inr (Or.inl (by omega))), zpow_natCast]
  intro q hq h0
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.mvPolynomialEqEval_2 X n i q
  obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ n)
  have e : sSupInProof X n b.1 q = b.1 c := by rw [f4 n hn q hq, hi, ← hc]; rfl
  by_cases c0 : c = 0
  · obtain rfl : q = 0 := by
      simpa [c0, zpow_ne_zero n (matrixIdentity_5.vertex L Ω F t ht X b S M hM.pre i).2.2] using (map_eq_zero _).1 (hc.trans
        (by rw [c0, map_zero]))
    simp [← prodGtIdentity X co z1Impl]
  have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
  have := one _ (Submodule.smul_mem _ c⁻¹ hq) (algebraMapInProof_22 cl _ h0)
    ((univBound hM arrGt ht hg hn (Submodule.smul_mem _ _ hq) 1).2 fun i => by
      rw [mulIdentity_170 hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
      exact (univBound hM arrGt ht hg hn hq _).1 e.le i)
  rwa [← prodGtIdentity X co z1Impl, map_smul, smul_eq_mul, map_mul, map_inv₀, mul_assoc, inv_mul_le_iff₀ cp, mul_one,
    ← e] at this

end Arithmetic.FunctionFieldCurves.Height
