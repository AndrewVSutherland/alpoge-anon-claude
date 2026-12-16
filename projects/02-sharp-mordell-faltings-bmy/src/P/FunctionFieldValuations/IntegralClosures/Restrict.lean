import P.FunctionFieldValuations.IntegralClosures.GeneralPosition

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateAevalAevalTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module BivariateRatTheory
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]
  {W : ValuationSubring K} [H : RealDepData W] {f x y z : L} {U U' : ValuationSubring L} {b b' : AnalyticOnNhdSubfieldCondition L W} {V : OrderEmbOfFinCondition L W}
  {m : ℕ} {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W f Q)

theorem GeneralPositionImpl.mvPolynomialIdentity {d : Derivation K L L} {C : Dv K L} {O : Subring L} {l : L} (g : GeneralPositionImpl ν d C O l) (hd : d ≠ 0)
    (hb : b.1 ∈ isReducedCompleteOrthogonal W f) (e : b.detLog f = O) : b.1.V.valuation (l / d f) = 1 := by
  obtain ⟨δ, -, D⟩ := polynomialIdentityIdentity_22 hd hb
  exact b.1.polynomialIdentityIffValuation_2.1 (g.closed b hb e f δ D).1

theorem GeneralPositionImpl.matrixIdentity_3 {d : Derivation K L L} {C : Dv K L} {l η : L} {k : ℕ} (g : GeneralPositionImpl ν d C (b.detLog f) l) (hd : d ≠ 0)
    (hb : b.1 ∈ isReducedCompleteOrthogonal W f) (hr : f ∈ b.ring) (hη : MonicSubalgebraMetricCondition W d k (C + ∑ j, mvPolynomialEqAeval (Q j)) f η) :
    SubringCondition_4 (b.detLog f) (η / l ^ k) := by
  have hValuePos_3 : η ≠ 0 := fun i => by simpa [i] using hη.1 _ hb
  have n := div_ne_zero hValuePos_3 (pow_ne_zero k g.ne)
  have k1Impl (b' : AnalyticOnNhdSubfieldCondition L W) (h1 : b'.1 ∈ isReducedCompleteOrthogonal W f) (h2 : b'.detLog f = b.detLog f) : b'.1.V.valuation (η / l ^ k) = 1 := by
    rw [← div_div_div_cancel_right₀ (pow_ne_zero k (evalNeZero_4 hd ν.tr)), ← div_pow, map_div₀, map_pow, hη.1 _ h1,
      g.mvPolynomialIdentity ν hd h1 h2, one_pow, div_one]
  have k2Impl (P : valuationSubringInProof K L) (e : detLog W f (bijectiveKer W P) = b.detLog f) : P.1 (η / l ^ k) = 1 := by
    rw [P.subtypeIdentity n, valuationIdentityIdentity_2 _ hValuePos_3 (pow_ne_zero k g.ne), ← zpow_natCast, P.valuationIdentityIdentity, g.specIdentity P e,
      hη.2 P (bijectiveKerMem ν.tr e (subringLeDetLog ν.tr (basicRat b) hr subringMembership_8)).1, Finsupp.smul_apply, nsmul_eq_mul,
      mul_neg, sub_self, neg_zero, WithZero.exp_zero]
  have loc := H.h.locality K L W H.rat f ν.tr b.ring (basicRat b) (notBasicRat b f)
  exact ⟨n, loc _ (fun b' h1 h2 => valuationIffComap.1 (k1Impl b' h1 h2).le) fun P e => (k2Impl P e).le,
    loc _ (fun b' h1 h2 => valuationIffComap.1 (by rw [map_inv₀, k1Impl b' h1 h2, inv_one])) fun P e => by
      rw [map_inv₀, k2Impl P e, inv_one]⟩

variable {a : W} {G h p : K[X][Y]} (c : EqnToSubringSubringAevalAevalData f z b a G h) {d : Derivation K L L}
include c ν

theorem restrictImpl_2 {S : Set L} (hS : S.Finite) : ∃ h', EqnToSubringSubringAevalAevalData f z b a G h' ∧
    ∀ x ∈ S, x ∈ b.detLog f → x ∈ gen W.toSubring {f, z, (aevalAeval f z h')⁻¹} := by
  have : ∃ s ∈ gen W.toSubring {f, z}, b.ring.valuation s = 1 ∧
      ∀ x ∈ S, x ∈ b.detLog f → s * x ∈ gen W.toSubring {f, z} := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨1, one_mem _, map_one _, by simp⟩
    | @insert y S _ _ ih =>
      obtain ⟨s, h1, h2, h3⟩ := ih
      by_cases i : y ∈ b.detLog f
      · obtain ⟨t, k1Impl, k2Impl, k3⟩ := clear ν c i
        refine ⟨s * t, mul_mem h1 k1Impl, by rw [map_mul, h2, k2Impl, one_mul], ?_⟩
        rintro x (rfl | hx) j
        · exact mul_assoc s t x ▸ mul_mem h1 k3
        · exact mul_right_comm s x t ▸ mul_mem (h3 x hx j) k1Impl
      · refine ⟨s, h1, h2, ?_⟩
        rintro x (rfl | hx) j
        exacts [(i j).elim, h3 x hx j]
  obtain ⟨s, h1, h2, h3⟩ := this
  obtain ⟨p, hp, rfl⟩ := valuationIdentity_17 h1
  have c' : EqnToSubringSubringAevalAevalData f z b a G (p * h) := ⟨c.toOverSpecOpensData, c.eqn, mul_mem hp c.hmem,
    by rw [map_mul, map_mul, h2, c.hunit, one_mul], fun x hx => by
      rw [map_mul, mul_assoc]; exact mul_mem h1 (c.denom x hx)⟩
  refine ⟨_, c', fun x i j => ?_⟩
  have := mul_mem (genMembership (s := {f, z, (aevalAeval f z (p * h))⁻¹}) (x := (aevalAeval f z (p * h))⁻¹) (by simp))
    (genBound_2 le_rfl (by simp [Set.insert_subset_iff]) (mul_mem (h3 x i j) (aevalAevalMemGen c.hmem)))
  rwa [mul_right_comm _ x, ← map_mul, inv_mul_cancel_left₀ c'.evalIffFilter] at this

theorem jLeFinrank (T : ν.ContinuousOnClosedBallCondition) (hd : d ≠ 0) {w : L} (hw : SubringCondition_4 (b.detLog f) w) : ∃ h', EqnToSubringSubringAevalAevalData f z b a G h' ∧
    (chartImpl ν z b G h').ValuationCondition W.toSubring Q ∧ SubringCondition_4 ((chartImpl ν z b G h').ring W.toSubring) w := by
  have (j : Fin m) : ∃ x, ν.logLeLogHeight j ≠ b → x ∈ b.detLog f ∧ 1 < (Q j).1 x := by
    by_contra! i
    exact (i 0).1 (bIdentity_18 ν c.on (((H.h.contractInProof_2 K L W H.rat f ν.tr b.ring (basicRat b) (notBasicRat b f)).2.2.2 (Q j)
      fun x hx => (i x).2 hx).symm.trans (ν.centre j).symm))
  choose pole hp using this
  obtain ⟨h', c', k⟩ := restrictImpl_2 ν c (S := ({w, w⁻¹} ∪ (fun p => (aevalAeval f z p)⁻¹) '' {diagonalEqSubmoduleZMod G, derivative G, evalIdentity_27 G}) ∪
    (Set.range pole ∪ Set.range fun j => (z - algebraMap K L ((Q j).ev z)) / (f - algebraMap K L ((Q j).ev f))))
    (Set.toFinite _)
  have unit {p} (hp : p ∈ subringInProof_36 W.toSubring) (i : p ∈ ({diagonalEqSubmoduleZMod G, derivative G, evalIdentity_27 G} : Set K[X][Y]))
      (u : b.ring.valuation (aevalAeval f z p) = 1) :
      SubringCondition_4 (gen W.toSubring {f, z, (aevalAeval f z h')⁻¹}) (aevalAeval f z p) :=
    ⟨fun e => by simp [e] at u, c'.subringLeGen (genLeSubring_2 c.mem (aevalAevalMemGen hp)),
      k _ (.inl (.inr ⟨p, i, rfl⟩)) (detLogMembership ν.tr (basicRat b) (c.aevalAevalMemDetLog ν.tr hp) u)⟩
  refine ⟨h', c', ⟨ν.tr, c.eqn.monic, c.eqn.degree, pNeNatDegree c.eqn, c.eqn.top,
    fun i j => ⟨subringIffCoeff.1 c.eqn.mem i j, subringIffCoeff.1 c'.hmem i j⟩, c'.evalIffFilter, ?_, fun j n => ?_, fun j e => ?_⟩,
    hw.1, k _ (by simp) hw.2.1, k _ (by simp) hw.2.2⟩
  · by_cases n : b ∈ ν.N
    · exact ⟨_, .inr (.inr rfl), unit (evalIdentityMemSubring c.eqn.mem) (.inr (.inr rfl)) (existsIdealMvPolynomial ν c hd n).1⟩
    · exact ⟨_, .inl rfl, unit (coeffMemR c.eqn.mem) (.inl rfl) (valuationEqOne_66 ν c n)⟩
  · obtain ⟨h1, h2⟩ := hp j fun e => n ((chartIff ν).2 e)
    by_contra! i
    refine h2.not_ge ((genBound (C := (Q j).1.valuationSubring.toSubring)).2 ⟨fun a _ => algebraMapLeOne _ a, ?_⟩
      (k _ (.inr (.inl ⟨j, rfl⟩)) h1))
    rintro _ (rfl | rfl | rfl)
    exacts [i.1, ((valuationBound_12 ν.tr).1 c.mem).1 _ i.1, (map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ i.2)]
  · have i := (chartIff ν).1 e
    have n : b ∉ ν.N := i ▸ ν.off j
    obtain ⟨h1, h2, h3, h4⟩ := detLogIdentity_6 ν T c.finrankIdentity i
    obtain ⟨z1Impl, z2Impl, -⟩ := algebraMapLtValuation ν.tr c.finrankIdentity h1 (subringLeDetLog ν.tr (basicRat b) c.finrankIdentity c.mem)
    refine ⟨unit (derivativeMemR c.eqn.mem) (.inr (.inl rfl)) (valuationEqOne_115 ν c hd n (valuationIdentityEqOne_4 ν T (.inr ⟨j, i⟩) c.on c.lt)),
      fun y hy => bijectiveKerMem ν.tr h1 (c'.genLeDetLog ν.tr (genMembership hy)), ?_⟩
    rw [EtaleCoordinates.existsMvPolynomialAeval_2, e]
    exact k _ (.inr (.inr ⟨j, rfl⟩)) (detLogMembership_2 ν c.on n h1 h2 h4 h3 z1Impl z2Impl)

omit c

theorem iciBound (T : ν.ContinuousOnClosedBallCondition) (hU : HermiteCondition W U) (s : ¬ MatrixAlgCondition K U f) (hr : f ∈ U) :
    ∃ (b : AnalyticOnNhdSubfieldCondition L W) (z : L) (a : W) (G h : K[X][Y]), EqnToSubringSubringAevalAevalData f z b a G h ∧ b.detLog f = detLog W f U := by
  obtain ⟨b, hb, e⟩ := (H.h.contractInProof_2 K L W H.rat f ν.tr U hU s).1
  obtain ⟨z, a, G, h, c⟩ := existsAddBoundIdealMembership ν hb (fMembership_11 ν.tr hU (basicRat b) e.symm hr) fun b' n _ =>
    (T.1 b' (.inl n)).imp fun a i => ⟨(W.valuation_le_one_iff _).1 i.1.le, i.2⟩
  exact ⟨b, z, a, G, h, c, e⟩

theorem valuationConditionIdentity_2 (T : ν.ContinuousOnClosedBallCondition) (hd : d ≠ 0) {C : Dv K L} (hC : ValuationSubringValuationIdentity d C) {k : ℕ} {η : L}
    (hη : MonicSubalgebraMetricCondition W d k (C + ∑ j, mvPolynomialEqAeval (Q j)) f η) (hU : HermiteCondition W U) (s : ¬ MatrixAlgCondition K U f) (hr : f ∈ U) :
    ∃ c : EtaleCoordinates K L m, c.φ = f ∧ c.AlgebraMapHahnSeriesCondition W U ∧ c.ValuationCondition W.toSubring Q ∧
      SubringCondition_4 (c.ring W.toSubring) (η / c.valuationBound_8 Q d ^ k) := by
  obtain ⟨b, z, a, G, h, c, e⟩ := iciBound ν T hU s hr
  obtain ⟨h', c', k1Impl, k2Impl⟩ := jLeFinrank ν c T hd ((generalPositionDetLog ν c T hd hC).matrixIdentity_3 ν hd c.on c.finrankIdentity hη)
  exact ⟨chartImpl ν z b G h', rfl, ⟨c.mem, c'.subringLeGen, fun _ i => logHeightLeFinrank_4 ν.tr hU (e ▸ c'.genLeDetLog ν.tr i)⟩, k1Impl, k2Impl⟩

end Arithmetic.FunctionFieldValuations.BivariateAevalAevalTheory
