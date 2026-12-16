import P.FunctionFieldValuations.IntegralClosures.Clear2

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateAevalAevalTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module BivariateRatTheory
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]
  {W : ValuationSubring K} [H : RealDepData W] {f x y z : L} {U U' : ValuationSubring L} {b b' : AnalyticOnNhdSubfieldCondition L W} {V : OrderEmbOfFinCondition L W}
  {m : ℕ} {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W f Q)

theorem valuationIdentityIdentity_2 {k F : Type} [Field k] [Field F] [Algebra k F] (P : valuationSubringInProof k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.valuationIdentity (x / y) = P.valuationIdentity x - P.valuationIdentity y := by
  rw [eq_sub_iff_add_eq, ← P.orderIdentity_2 (div_ne_zero hx hy) hy, div_mul_cancel₀ _ hy]

theorem valuationIdentityIdentity_25 {k F : Type} [Field k] [Field F] [Algebra k F] {P : valuationSubringInProof k F} {x y : F} (h : P.1 x = P.1 y) :
    P.valuationIdentity x = P.valuationIdentity y := by rw [valuationSubringInProof.valuationIdentity, h, valuationSubringInProof.valuationIdentity]

def chartImpl (z : L) (b : AnalyticOnNhdSubfieldCondition L W) (G h : K[X][Y]) : EtaleCoordinates K L m :=
  ⟨f, z, G, h, if e : ∃ j, ν.logLeLogHeight j = b then some e.choose else none⟩

theorem chartIff {G h : K[X][Y]} {j} : (chartImpl ν z b G h).logLeLogHeight = some j ↔ ν.logLeLogHeight j = b := by
  simp only [chartImpl]
  split_ifs with e
  · rw [Option.some_inj]
    exact ⟨fun i => i ▸ e.choose_spec, fun i => ν.inj (e.choose_spec.trans i.symm)⟩
  · exact iff_of_false (by simp) fun i => e ⟨j, i⟩

theorem bIdentity_18 (hb : b.1 ∈ isReducedCompleteOrthogonal W f) {j} (e : b.detLog f = (ν.logLeLogHeight j).detLog f) : ν.logLeLogHeight j = b :=
  (only ν (ν.hMem_4 j) (ν.off j) hb e).symm

theorem valuationIdentityEqOne_4 (T : ν.ContinuousOnClosedBallCondition) (s : b ∈ ν.N ∨ b ∈ Set.range ν.logLeLogHeight) (hb : b.1 ∈ isReducedCompleteOrthogonal W f) {a : W}
    (h : b.ring.valuation (f - algebraMap K L a) < 1) : b.2.valuationIdentity (b.1.polynomialIdentity (f - algebraMap K L a)) = 1 := by
  obtain ⟨a', h1, h2⟩ := T.1 b s
  rwa [polynomialIdentityIdentity_21 hb.1 (a' := ⟨a', (W.valuation_le_one_iff _).1 h1.le⟩) (valuationIffPolynomialIdentity.1 h).2 (uNeWithZero h2).2.2]

theorem detLogIdentity_6 (T : ν.ContinuousOnClosedBallCondition) (hr : f ∈ b.ring) {j} (e : ν.logLeLogHeight j = b) :
    detLog W f (bijectiveKer W (Q j)) = b.detLog f ∧ f - algebraMap K L ((Q j).ev f) ∈ b.detLog f ∧
      (Q j).1 (f - algebraMap K L ((Q j).ev f)) < 1 ∧ b.2.valuationIdentity (b.1.polynomialIdentity (f - algebraMap K L ((Q j).ev f))) = 1 := by
  subst e
  have m := subringLeDetLog ν.tr (basicRat _) hr subringMembership_8
  obtain ⟨h1, h2, h3⟩ := algebraMapLtValuation ν.tr hr (ν.centre j).symm m
  exact ⟨(ν.centre j).symm, h1, h2,
    valuationIdentityEqOne_4 ν T (.inr ⟨j, rfl⟩) (ν.hMem_4 j) (a := ⟨_, (bijectiveKerMem ν.tr (ν.centre j).symm m).2⟩) h3⟩

theorem polynomialIdentityNeValuation (T : ν.ContinuousOnClosedBallCondition) (hb : b.1 ∈ isReducedCompleteOrthogonal W f) (hr : f ∈ b.ring) (G h : K[X][Y]) :
    (∀ P, detLog W f (bijectiveKer W P) = b.detLog f → P.valuationIdentity ((chartImpl ν z b G h).existsMvPolynomialAeval_2 Q) = (∑ j, mvPolynomialEqAeval (Q j)) P) ∧
    ∀ b' : AnalyticOnNhdSubfieldCondition L W, b'.1 ∈ isReducedCompleteOrthogonal W f → b'.detLog f = b.detLog f → b'.1.polynomialIdentity ((chartImpl ν z b G h).existsMvPolynomialAeval_2 Q) ≠ 0 ∧
      b'.2.valuationIdentity (b'.1.polynomialIdentity ((chartImpl ν z b G h).existsMvPolynomialAeval_2 Q)) = ∑ j, if ν.logLeLogHeight j = b' then 1 else 0 := by
  have k1Impl {P j} (e : detLog W f (bijectiveKer W P) = b.detLog f) (i : Q j = P) : ν.logLeLogHeight j = b :=
    bIdentity_18 ν hb (by rw [ν.centre, i, e])
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  cases hm : (chartImpl ν z b G h).logLeLogHeight with
  | none =>
    have n (j) : ν.logLeLogHeight j ≠ b := fun i => by simp [(chartIff ν).2 i] at hm
    simp only [EtaleCoordinates.existsMvPolynomialAeval_2, hm, Option.elim, OrderEmbOfFinCondition.redEqOne]
    refine ⟨fun P e => ?_, fun b' _ e => ⟨one_ne_zero, ?_⟩⟩
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun i => n j (k1Impl e i)]; simp [valuationSubringInProof.valuationIdentity]
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun i => n j (bIdentity_18 ν hb (by rw [i, e]))]; simp [valuationSubringInProof.valuationIdentity]
  | some j =>
    have i := (chartIff ν).1 hm
    obtain ⟨h1, h2, h3, h4⟩ := detLogIdentity_6 ν T hr i
    obtain ⟨h5, h6Impl⟩ := ((H.h.gEqInl K L W H.rat f m Q ν).2 b hb (i ▸ ν.off j) _ h1).2 _ h2 h4 h3
    rw [show (chartImpl ν z b G h).existsMvPolynomialAeval_2 Q = f - algebraMap K L ((Q j).ev f) by rw [EtaleCoordinates.existsMvPolynomialAeval_2, hm]; rfl]
    refine ⟨fun P e => ?_, fun b' hb' e => ?_⟩
    · rw [Finset.sum_eq_single j (fun j' _ n => if_neg fun i' => n (ν.inj ((k1Impl e i').trans i.symm))) (by simp)]
      split_ifs with s
      · exact s ▸ h5
      · rw [valuationSubringInProof.valuationIdentity, (bijectiveKerMem ν.tr e h2).1.antisymm (not_lt.1 fun l => s (h6Impl P e l).symm)]; simp
    · obtain rfl := only ν hb (i ▸ ν.off j) hb' e
      rw [Finset.sum_eq_single j (fun j' _ n => if_neg fun i' => n (ν.inj (i'.trans i.symm))) (by simp), if_pos i]
      exact ⟨(uNeWithZero h4).1, h4⟩

structure GeneralPositionImpl (d : Derivation K L L) (C : Dv K L) (O : Subring L) (l : L) : Prop where
  ne : l ≠ 0
  specIdentity : ∀ P, detLog W f (bijectiveKer W P) = O → P.valuationIdentity l = -(C + ∑ j, mvPolynomialEqAeval (Q j) : Dv K L) P
  closed : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b.detLog f = O → ∀ x δ, PolynomialIdentityCondition d x b.1 δ → b.1.polynomialIdentity (l / d x) ≠ 0 ∧
    b.2.valuationIdentity (b.1.polynomialIdentity (l / d x)) = b.2.valuationIdentity (δ b.2.u) - (if b ∈ ν.N then 1 else 0) - ∑ j, if ν.logLeLogHeight j = b then 1 else 0

variable {a : W} {G h p : K[X][Y]} (c : EqnToSubringSubringAevalAevalData f z b a G h) {d : Derivation K L L}
include c ν

theorem aevalAevalIdentity_31 {P : valuationSubringInProof K L} (e : detLog W f (bijectiveKer W P) = b.detLog f) :
    P.1 (d f / aevalAeval f z (derivative G)) = P.1 (d P.u) := by
  have l := subringLeDetLog ν.tr (basicRat b) c.finrankIdentity
  have f1 := (bijectiveKerMem ν.tr e (l subringMembership_8)).1
  have u : P.1 (aevalAeval f z h) = 1 := (bijectiveKerMem ν.tr e (c.aevalAevalMemDetLog ν.tr c.hmem)).1.antisymm (not_lt.1 fun i =>
    (valuationLtOne_23 ν.tr (bijectiveKer_2 W P) (basicRat b) e (e ▸ c.aevalAevalMemDetLog ν.tr c.hmem) (bijectiveKerLtOne i)).ne c.hunit)
  have key (y) (hy : ∀ P : valuationSubringInProof K L, P.1 f ≤ 1 → P.1 y ≤ 1) : aevalAeval f z h * y ∈ gen (⊤ : Subring K) {f, z} := by
    rcases eq_or_ne y 0 with rfl | y0Impl
    · simp
    obtain ⟨μ, valueNeZero_2, -, m⟩ := evalIff (W := W) ν.tr y0Impl hy
    have := mul_mem (genBound_2 le_top le_rfl (c.denom _ m)) (algebraMapMemGen (Subring.mem_top μ))
    rwa [mul_assoc, div_mul_cancel₀ _ (by simpa)] at this
  refine specIdentity c.eqn ν.tr d P f1 (bijectiveKerMem ν.tr e (l c.mem)).1 fun x hx => ?_
  have := finiteDimensionalInProof ν.tr
  obtain ⟨s, hs⟩ := aevalIdentity_131 ν.tr inferInstance
  have reg (q : L → K[X]) (P : valuationSubringInProof K L) (i : P.1 f ≤ 1) : P.1 (∑ g ∈ s, aeval f (q g) * g) ≤ 1 :=
    P.1.map_sum_le fun g hg => (map_mul _ _ _).trans_le (mul_le_one' (aevalLeOne P i _) ((hs P i).1 g hg))
  obtain ⟨q, q', k1Impl, k2Impl⟩ := (hs P f1).2 x hx
  exact ⟨_, key _ (reg q'), by rw [map_mul, u, k1Impl, one_mul], by rw [mul_assoc, mul_comm _ x, k2Impl]; exact key _ (reg q)⟩

theorem polynomialIdentityNeValuation_2 (hd : d ≠ 0) (hb : b'.1 ∈ isReducedCompleteOrthogonal W f) (e : b'.detLog f = b.detLog f) {δ} (D : PolynomialIdentityCondition d x b'.1 δ) :
    b'.1.polynomialIdentity (aevalAeval f z (derivative G)) ≠ 0 ∧
      b'.2.valuationIdentity (δ (b'.1.polynomialIdentity f) / b'.1.polynomialIdentity (aevalAeval f z (derivative G))) =
      b'.2.valuationIdentity (δ b'.2.u) - if b' ∈ ν.N then 1 else 0 := by
  have pairIdentity := evalNeZero_4 D.1 (transcendentalResidueField hb)
  by_cases n : b ∈ ν.N
  · obtain ⟨h1, h2, h3⟩ := (existsIdealMvPolynomial ν c hd n).2 b' hb e.symm
    have := valuationIdentityIdentity_25 (isSeparableMapDivNe D.1 _ h2).2
    rw [polynomialIdentityIdentity_14 hb.1, map_sub, δ.map_algebraMap, sub_zero] at this
    exact ⟨(uNeWithZero h1).1, by rw [valuationIdentityIdentity_2 _ pairIdentity (uNeWithZero h1).1, this, h1, if_pos h3]⟩
  · obtain rfl := only ν c.on n hb e
    have u := (valuationIffPolynomialIdentity_2.1 (valuationEqOne_66 ν c n)).2
    have k := congrArg b'.2.1 (eq_neg_of_add_eq_zero_left (polynomialIdentityEqZero_5 ν c hb D))
    rw [Valuation.map_neg, map_mul, map_mul, u, one_mul, (isSeparableMapDivNe D.1 _ c.one).2] at k
    have y0Impl : b'.1.polynomialIdentity (aevalAeval f z (derivative G)) ≠ 0 := fun i => pairIdentity (by rw [i] at k; simpa using k)
    refine ⟨y0Impl, ?_⟩
    rw [if_neg n, sub_zero]
    exact valuationIdentityIdentity_25 (by rw [map_div₀, k, mul_div_cancel_left₀ _ (by simpa)])

theorem generalPositionDetLog (T : ν.ContinuousOnClosedBallCondition) (hd : d ≠ 0) {C : Dv K L} (hC : ValuationSubringValuationIdentity d C) :
    GeneralPositionImpl ν d C (b.detLog f) ((chartImpl ν z b G h).valuationBound_8 Q d) := by
  obtain ⟨k1Impl, k2Impl⟩ := polynomialIdentityNeValuation (z := z) ν T c.on c.finrankIdentity G h
  have el : (chartImpl ν z b G h).valuationBound_8 Q d = d f / aevalAeval f z (derivative G) / (chartImpl ν z b G h).existsMvPolynomialAeval_2 Q :=
    (div_div _ _ _).symm
  rw [el]
  generalize (chartImpl ν z b G h).existsMvPolynomialAeval_2 Q = ε at k1Impl k2Impl
  have ε0 : ε ≠ 0 := fun i => (k2Impl b c.on rfl).1 (i ▸ b.1.polynomialIdentityEqZero)
  have valueNeZero_6 := div_ne_zero (evalNeZero_4 hd ν.tr) (aevalAevalNeZero_2 c.eqn ν.tr)
  refine ⟨div_ne_zero valueNeZero_6 ε0, fun P e => ?_, fun b' hb e x δ D => ?_⟩
  · rw [valuationIdentityIdentity_2 _ valueNeZero_6 ε0, k1Impl P e, valuationIdentityIdentity_25 (aevalAevalIdentity_31 ν c e), Finsupp.add_apply, hC P]; ring
  · obtain ⟨y0Impl, h1⟩ := polynomialIdentityNeValuation_2 ν c hd hb e D
    obtain ⟨e0, h2⟩ := k2Impl b' hb e
    obtain ⟨f1, f2⟩ := D.2 f hb.1
    have y1Impl := b'.1.polynomialIdentityIffValuation_2.1 y0Impl
    have n := div_ne_zero (evalNeZero_4 D.1 (transcendentalResidueField hb)) y0Impl
    rw [div_right_comm _ ε, div_right_comm _ _ (d x), b'.1.redIdentity_3 (by rwa [← valuationIffComap, map_div₀, y1Impl, div_one, valuationIffComap])
      (b'.1.polynomialIdentityIffValuation_2.1 e0), b'.1.redIdentity_3 f1 y1Impl, f2, valuationIdentityIdentity_2 _ n e0, h1, h2]
    exact ⟨div_ne_zero n e0, rfl⟩

end Arithmetic.FunctionFieldValuations.BivariateAevalAevalTheory
