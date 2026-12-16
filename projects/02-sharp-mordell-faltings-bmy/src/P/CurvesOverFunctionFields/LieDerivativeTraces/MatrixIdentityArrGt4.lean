import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open scoped Classical NNReal

theorem matrixIdentityArrGt_6 : RedConditionCondition_4 := by
  intro cl matrixIdentity_5 arrGt co pderivGt L Ω F _ _ _ _ _ _ t ht hg X b S M hM x hx
  have op := S.rangeBoundIffTop.1 hx
  have pMemIdeal : ∀ y, M.Over y (M.sp x) ↔ M.sp y = M.sp x := fun y => by simp [EtaleCoordinates.Over, op]
  obtain ⟨c1, c2, c3Impl, -⟩ := matrixIdentity_5.coord L Ω F t ht X b S M hM.pre (M.sp x)
  obtain ⟨mid, z1Impl⟩ := c1 x (M.overInProof x)
  change x.valuationIdentity (cenImpl M x) = 1 at z1Impl
  have small : M.v (M.sp x).1 (algebraMap Ω F (x.val (M.par (M.sp x)))) < 1 := by rw [hM.ext]; exact mid.1
  have evalIff_4 : M.v (M.sp x).1 (cenImpl M x) = 1 := by rw [cenImpl, Valuation.map_sub_eq_of_lt_left _ (c3Impl ▸ small), c3Impl]
  have algebraMapEqSingle : M.red (M.sp x).1 (cenImpl M x) = redPar M (M.sp x) := by
    rw [cenImpl, hM.toValuationAlgebraMapInjRedData.redIdentity c3Impl.le small.le, (hM.polynomialIdentityEqZero _ _ small.le).2 small, sub_zero, redPar]
  have SizedSubringUnivDescPochhammerClass : X.D (cenImpl M x) = X.D (M.par (M.sp x)) := by simp [cenImpl]
  have z0 : cenImpl M x ≠ 0 := fun h => by simp [h] at evalIff_4
  have aevalMembership : ∀ y ≠ x, M.sp y = M.sp x → y.valuationIdentity (cenImpl M x) = 0 := fun y hy e => by
    have r := (hM.par (M.sp x)).1.1 y ((pMemIdeal y).2 e)
    have rc := y.algebraMapInProof_4 cl.ratFunc (x.val (M.par (M.sp x)))
    refine (y.valuationIdentityIff_2 cl z0 (y.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop r rc)).1 ?_
    rw [cenImpl, y.valuationBound_11 cl r rc, y.algebraMapEqC cl.unfoldVAdd cl.addValuationWithTop cl.ratFunc cl.ratFunc_2, sub_ne_zero]
    exact fun h => hy ((c2 _ mid).unique ⟨(pMemIdeal y).2 e, h⟩ ⟨M.overInProof x, rfl⟩)
  have mem : ∀ (j : ℤ) h, M.v (M.sp x).1 h ≤ 1 → x.oneLeFinrank (-j) h → (∀ y ≠ x, M.sp y = M.sp x → y.oneLeFinrank 0 h) →
      cenImpl M x ^ j * h ∈ M.idealMvPowerSeries (M.sp x) := fun j h h1 h2 h3 => by
    have : M.v (M.sp x).1 (cenImpl M x ^ j * h) ≤ 1 := by simpa [evalIff_4] using h1
    refine ⟨fun y hy => ?_, this, by rwa [op]⟩
    by_cases e : y = x
    · subst e
      simpa using y.algebraMapInProof_3 cl.unfoldVAdd (n := j) (Or.inr (by rw [y.valuationIdentityIdentity cl.unfoldVAdd z0, z1Impl, mul_one])) h2
    · simpa using y.algebraMapInProof_3 cl.unfoldVAdd (n := 0) (a := cenImpl M x ^ j)
        (Or.inr (by rw [y.valuationIdentityIdentity cl.unfoldVAdd z0, aevalMembership y e ((pMemIdeal y).1 hy), mul_zero])) (h3 y e ((pMemIdeal y).1 hy))
  have zMod_10 : ∀ (j : ℤ) h, M.v (M.sp x).1 h ≤ 1 →
      M.red (M.sp x).1 (cenImpl M x ^ j * h) = redPar M (M.sp x) ^ j * M.red (M.sp x).1 h := fun j h h1 => by
    rw [hM.polynomialIdentityIdentity _ _ _ (by simp [evalIff_4]) h1, hM.toValuationAlgebraMapInjRedData.redIdentity_6 evalIff_4, algebraMapEqSingle]
  obtain ⟨a1, -, a3, a4Impl, ackBound_2, -, a7, -⟩ := co Ω F X x _ z1Impl
  obtain ⟨b1Impl, -, b3Impl, b4Impl, pointSubmoduleLePow, -, phiInProof_2, -⟩ := co L _ (S.X _) (M.sp x).2 (redPar M (M.sp x)) (hM.par _).2.1
  have nat : ∀ m : ℕ, ∀ h ∈ M.idealMvPowerSeries (M.sp x),
      CondSuccCondition b.1 (x.aevalEqZero_4 (cenImpl M x) m h) ((M.sp x).2.aevalEqZero_4 (redPar M (M.sp x)) m (M.red (M.sp x).1 h)) := by
    intro m
    induction m with
    | zero =>
      intro h hh
      rw [Nat.cast_zero, ← a7 h (hh.1 x (M.overInProof x)), ← phiInProof_2 _ (hM.value _ h hh).1]
      exact (hM.value _ h hh).2 x (M.overInProof x)
    | succ m ih =>
      intro h hh
      have normedFieldEqNorm : CondSuccCondition b.1 (-x.val h) (-(M.sp x).2.val (M.red (M.sp x).1 h)) := by
        simpa using (arithmeticInProof_90 0).intermediateFieldGt ((hM.value _ h hh).2 x (M.overInProof x))
      have comapIffValuation_3 : M.v (M.sp x).1 (algebraMap Ω F (-x.val h)) ≤ 1 := by rw [hM.ext]; exact normedFieldEqNorm.le
      have v1 := (M.v (M.sp x).1).map_add_le hh.2.1 comapIffValuation_3
      have := ih _ (mem (-1) _ v1 (by simpa [sub_eq_add_neg] using x.algebraMapInProof_11 cl (hh.1 x (M.overInProof x)))
        fun y _ e => cl.addValuationWithTop Ω F y _ _ _ (hh.1 y ((pMemIdeal y).2 e)) (y.algebraMapInProof_4 cl.ratFunc _))
      rw [zMod_10 _ _ v1, hM.polynomialIdentityIdentity_2 _ _ _ hh.2.1 comapIffValuation_3, hM.toValuationAlgebraMapInjRedData.redEqAlgebraMap (b.algebraMapLeOne_2 _) normedFieldEqNorm, a3, b3Impl, a1, b1Impl,
        a4Impl, b4Impl, if_neg (by omega), if_neg (by omega), add_zero, add_zero] at this
      simpa using this
  have all : ∀ h, M.v (M.sp x).1 h ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.oneLeFinrank 0 h) → ∀ i,
      CondSuccCondition b.1 (x.aevalEqZero_4 (cenImpl M x) i h) ((M.sp x).2.aevalEqZero_4 (redPar M (M.sp x)) i (M.red (M.sp x).1 h)) := by
    intro h h1 h2 i
    have := nat (i.natAbs + (x.valuationIdentity h).natAbs) _ (mem (i.natAbs + (x.valuationIdentity h).natAbs - i) h h1 (Or.inr (by omega)) h2)
    rw [zMod_10 _ _ h1, a3, b3Impl] at this
    simpa using this
  refine ⟨z1Impl, SizedSubringUnivDescPochhammerClass, evalIff_4, algebraMapEqSingle, all, fun n q hq hr i => ?_⟩
  obtain ⟨e1, e2⟩ := (pderivGt L Ω F t ht hg X b S M hM).2.2.2.2.2.2.1 (M.sp x) n q
  rw [prodGt_12, prodGt, prodGt, SizedSubringUnivDescPochhammerClass, ← e2 hq]
  refine all _ (e1 ▸ hq) (fun y hy e => ?_) i
  have := ((co Ω F X y _ (c1 y ((pMemIdeal y).2 e)).2).2.2.2.2.2.2.2.2.1 n 0 q).1 (by simpa using hr y hy e)
  simpa using this

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
