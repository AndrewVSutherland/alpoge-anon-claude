import P.FunctionFieldValuations.IntegralClosures.Small

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateAevalAevalTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module BivariateRatTheory
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L]
  {W : ValuationSubring K} [H : RealDepData W] {f x y z : L} {U U' : ValuationSubring L} {b b' : AnalyticOnNhdSubfieldCondition L W} {V : OrderEmbOfFinCondition L W}
  {m : ℕ} {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W f Q)

def PolynomialIdentityCondition (d : Derivation K L L) (x : L) (V : OrderEmbOfFinCondition L W) (δ : Derivation (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier V.AlgebraicClosureMvPolynomialCarrier) : Prop :=
  δ ≠ 0 ∧ ∀ y ∈ V.V, d y / d x ∈ V.V ∧ V.polynomialIdentity (d y / d x) = δ (V.polynomialIdentity y)

theorem polynomialIdentityIdentity_22 {d : Derivation K L L} (hd : d ≠ 0) (h : MatrixAlgCondition K V.V x) :
    ∃ δ, δ (V.polynomialIdentity x) = 1 ∧ PolynomialIdentityCondition d x V δ := by
  obtain ⟨δ, h1, h2⟩ := (H.h.derive K L W H.rat d hd V x h).2.2
  exact ⟨δ, h1, fun e => by simp [e] at h1, h2⟩

theorem only (hb : b.1 ∈ isReducedCompleteOrthogonal W f) (n : b ∉ ν.N) (hb' : b'.1 ∈ isReducedCompleteOrthogonal W f) (e : b'.detLog f = b.detLog f) : b' = b :=
  by_contra fun c => n (bIdentity_16 ν hb hb' e.symm (Ne.symm c)).1

theorem bijectiveKerMem (hf : Transcendental K f) {P : valuationSubringInProof K L} (e : detLog W f (bijectiveKer W P) = detLog W f U) (h : x ∈ detLog W f U) :
    P.1 x ≤ 1 ∧ P.ev x ∈ W := bijectiveKerIff.1 (logHeightLeFinrank_4 hf (bijectiveKer_2 W P) (e ▸ h))

theorem algebraMapLtValuation (hf : Transcendental K f) (hr : f ∈ b.ring) {P : valuationSubringInProof K L} (e : detLog W f (bijectiveKer W P) = b.detLog f)
    (h : x ∈ b.detLog f) : x - algebraMap K L (P.ev x) ∈ b.detLog f ∧ P.1 (x - algebraMap K L (P.ev x)) < 1 ∧
      b.ring.valuation (x - algebraMap K L (P.ev x)) < 1 := by
  obtain ⟨h1, h2⟩ := bijectiveKerMem hf e h
  have m := sub_mem h (subringLeDetLog hf (basicRat b) hr (algebraMapMemSubring_2 h2))
  exact ⟨m, P.specMapIdentity h1, valuationLtOne_23 hf (bijectiveKer_2 W P) (basicRat b) e (e ▸ m) (bijectiveKerLtOne (P.specMapIdentity h1))⟩

theorem detLogMembership_2 (hb : b.1 ∈ isReducedCompleteOrthogonal W f) (n : b ∉ ν.N) {P : valuationSubringInProof K L} (e : detLog W f (bijectiveKer W P) = b.detLog f) {u : L}
    (hu : u ∈ b.detLog f) (o : b.2.valuationIdentity (b.1.polynomialIdentity u) = 1) (l : P.1 u < 1) (hx : x ∈ b.detLog f) (l' : P.1 x < 1) :
    x / u ∈ b.detLog f := by
  obtain ⟨k1Impl, k2Impl⟩ := ((H.h.gEqInl K L W H.rat f m Q ν).2 b hb n P e).2 u hu o l
  refine H.h.locality K L W H.rat f ν.tr b.ring (basicRat b) (notBasicRat b f) _ (fun b' h1 h2 => ?_) fun P' h => ?_
  · obtain rfl := only ν hb n h1 h2
    rw [← valuationIffComap, map_div₀, b'.1.polynomialIdentityIffValuation_2.1 (uNeWithZero o).1, div_one, valuationIffComap]
    exact (isIntegralIff_3.1 (logHeightLeFinrank_4 ν.tr (basicRat b') hx)).1
  · rcases (bijectiveKerMem ν.tr h hu).1.eq_or_lt with i | i
    · rw [map_div₀, i, div_one]; exact (bijectiveKerMem ν.tr h hx).1
    · obtain rfl := k2Impl P' h i
      exact oneBound_205 k1Impl l'

variable {a : W} {G h p : K[X][Y]} (c : EqnToSubringSubringAevalAevalData f z b a G h) {d : Derivation K L L}
include c ν

theorem valuationLeOne_61 (y : L) (hy : y ∈ gen W.toSubring {f, z}) : b.ring.valuation y ≤ 1 :=
  valuationIffComap.2 (logHeightLeFinrank_4 ν.tr (basicRat b) (subringLeDetLog ν.tr (basicRat b) c.finrankIdentity (genLeSubring_2 c.mem hy)))

theorem clear (hx : x ∈ b.detLog f) :
    ∃ s ∈ gen W.toSubring {f, z}, b.ring.valuation s = 1 ∧ s * x ∈ gen W.toSubring {f, z} := by
  obtain ⟨s, h1, h2, h3⟩ := (detLogIffSubring ν.tr (basicRat b) c.finrankIdentity).1 hx
  exact ⟨_, c.denom s h1, by rw [map_mul, c.hunit, h2, one_mul], mul_assoc _ s x ▸ c.denom _ h3⟩

theorem valuationEqOne_66 (n : b ∉ ν.N) : b.ring.valuation (aevalAeval f z (diagonalEqSubmoduleZMod G)) = 1 := by
  obtain ⟨P, e⟩ := (H.h.contractInProof_2 K L W H.rat f ν.tr b.ring (basicRat b) (notBasicRat b f)).2.1
  have l := subringLeDetLog ν.tr (basicRat b) c.finrankIdentity
  obtain ⟨f1, f2, f3Impl⟩ := algebraMapLtValuation ν.tr c.finrankIdentity e (l subringMembership_8)
  obtain ⟨z1Impl, z2Impl, powMemAddSubmonoid⟩ := algebraMapLtValuation ν.tr c.finrankIdentity e (l c.mem)
  have m := (bijectiveKerMem ν.tr e (l c.mem)).2
  have o : b.2.valuationIdentity (b.1.polynomialIdentity (z - algebraMap K L (P.ev z))) = 1 := by
    rw [polynomialIdentityIdentity_21 (a := ⟨_, m⟩) (a' := 0) (cardLePow_5 ν.tr c.on c.mem) (valuationIffPolynomialIdentity.1 powMemAddSubmonoid).2
      (by simpa using (uNeWithZero c.one).2.2)]
    simpa using c.one
  have z0 : z - algebraMap K L (P.ev z) ≠ 0 := fun i => (uNeWithZero o).1 (i ▸ b.1.polynomialIdentityEqZero)
  obtain ⟨s, s1, s2, s3Impl⟩ := clear ν c (detLogMembership_2 ν c.on n e z1Impl o z2Impl f1 f2)
  exact aevalAevalEqOne_2 c.eqn _ (valuationLeOne_61 ν c) s1 s3Impl (bijectiveKerMem ν.tr e (l subringMembership_8)).2 m s2 f3Impl powMemAddSubmonoid (by field_simp)

theorem aevalAevalMembership_2 (hV : V ∈ isReducedCompleteOrthogonal W f) (hp : p ∈ subringInProof_36 W.toSubring) : aevalAeval f z p ∈ V.V :=
  cardLePow_5 ν.tr hV (genLeSubring_2 c.mem (aevalAevalMemGen hp))

theorem polynomialIdentityIdentity_81 (hV : V ∈ isReducedCompleteOrthogonal W f) {δ} (D : PolynomialIdentityCondition d x V δ) (hp : p ∈ subringInProof_36 W.toSubring) :
    δ (V.polynomialIdentity (aevalAeval f z p)) = V.polynomialIdentity (aevalAeval f z (diagonalEqSubmoduleZMod p)) * δ (V.polynomialIdentity f) +
      V.polynomialIdentity (aevalAeval f z (derivative p)) * δ (V.polynomialIdentity z) := by
  obtain ⟨f1, f2⟩ := D.2 f hV.1
  obtain ⟨z1Impl, z2Impl⟩ := D.2 z (cardLePow_5 ν.tr hV c.mem)
  have m1 := aevalAevalMembership_2 ν c hV (coeffMemR hp)
  have prodEqMul := aevalAevalMembership_2 ν c hV (derivativeMemR hp)
  rw [← (D.2 _ (aevalAevalMembership_2 ν c hV hp)).2, ← f2, ← z2Impl, ← V.polynomialIdentityIdentity m1 f1, ← V.polynomialIdentityIdentity prodEqMul z1Impl,
    ← V.polynomialIdentityIdentity_2 (mul_mem m1 f1) (mul_mem prodEqMul z1Impl), differentialEqAevalAeval, add_div, mul_div_assoc, mul_div_assoc]

theorem polynomialIdentityEqZero_5 (hV : V ∈ isReducedCompleteOrthogonal W f) {δ} (D : PolynomialIdentityCondition d x V δ) : V.polynomialIdentity (aevalAeval f z (diagonalEqSubmoduleZMod G)) * δ (V.polynomialIdentity f) +
    V.polynomialIdentity (aevalAeval f z (derivative G)) * δ (V.polynomialIdentity z) = 0 := by
  rw [← polynomialIdentityIdentity_81 ν c hV D c.eqn.mem, pNeNatDegree c.eqn, V.polynomialIdentityEqZero, map_zero]

variable (f z b) in
omit c ν in
def idealSpan (p : K[X][Y]) : ResidueField W := b.2.ev (b.1.polynomialIdentity (aevalAeval f z p))

theorem idealSpanIffValuation_2 (hp : p ∈ subringInProof_36 W.toSubring) : idealSpan f z b p = 0 ↔ b.ring.valuation (aevalAeval f z p) < 1 := by
  rw [idealSpan, b.2.valuationIff_7 (polynomialIdentityLeOne ν.tr c.finrankIdentity (genLeSubring_2 c.mem (aevalAevalMemGen hp))), valuationIffPolynomialIdentity, and_iff_right (aevalAevalMembership_2 ν c c.on hp)]

theorem idealSpanIffValuation (hp : p ∈ subringInProof_36 W.toSubring) : idealSpan f z b p ≠ 0 ↔ b.ring.valuation (aevalAeval f z p) = 1 := by
  rw [Ne, idealSpanIffValuation_2 ν c hp, not_lt, (valuationLeOne_61 ν c _ (aevalAevalMemGen hp)).ge_iff_eq]

theorem valuationIdentity_5 (hd : d ≠ 0) (hb : b'.1 ∈ isReducedCompleteOrthogonal W f) (e : b.detLog f = b'.detLog f)
    (o : b'.2.valuationIdentity (b'.1.polynomialIdentity (f - algebraMap K L a)) = 1) : ∃ σ, (b'.2.valuationIdentity (b'.1.polynomialIdentity z) = 1 ↔ σ ≠ 0) ∧
    idealSpan f z b (diagonalEqSubmoduleZMod G) + idealSpan f z b (derivative G) * σ = 0 ∧ (idealSpan f z b (derivative G) = 0 →
      idealSpan f z b (diagonalEqSubmoduleZMod (diagonalEqSubmoduleZMod G)) + idealSpan f z b (diagonalEqSubmoduleZMod (derivative G)) * σ +
        σ * (idealSpan f z b (diagonalEqSubmoduleZMod (derivative G)) + idealSpan f z b (derivative (derivative G)) * σ) = 0 ∧
      (idealSpan f z b (diagonalEqSubmoduleZMod (derivative G)) + idealSpan f z b (derivative (derivative G)) * σ ≠ 0 →
        b'.2.valuationIdentity (b'.1.polynomialIdentity (aevalAeval f z (derivative G))) = 1)) := by
  obtain ⟨δ, d1, D⟩ := polynomialIdentityIdentity_22 hd hb
  have r := fMembership_11 ν.tr (basicRat b) (basicRat b') e c.finrankIdentity
  have u : b'.2.1 (δ b'.2.u) = 1 := by
    rw [← (isSeparableMapDivNe D.1 _ o).2, polynomialIdentityIdentity_14 hb.1, map_sub, d1]; simp
  have le {y} (hy : b'.2.1 y ≤ 1) : b'.2.1 (δ y) ≤ 1 := (evalLeAevalIdentity δ _ hy).trans u.le
  have one {y} (hy : b'.2.1 y < 1) : b'.2.valuationIdentity y = 1 ↔ b'.2.ev (δ y) ≠ 0 := by
    rw [valuationIdentityIffExp D.1 _ hy, u, Ne, b'.2.valuationIff_7 (le hy.le), not_lt, (le hy.le).ge_iff_eq]
  have reg {p} (hp : p ∈ subringInProof_36 W.toSubring) := polynomialIdentityLeOne ν.tr r (genLeSubring_2 c.mem (aevalAevalMemGen hp))
  have hSubringEqIdealSpan {p} (hp : p ∈ subringInProof_36 W.toSubring) : b'.2.ev (b'.1.polynomialIdentity (aevalAeval f z p)) = idealSpan f z b p :=
    (notIsUnitConstantCoeff ν.tr c.finrankIdentity e (c.aevalAevalMemDetLog ν.tr hp)).symm
  have z1Impl := le (polynomialIdentityLeOne ν.tr r c.mem)
  have mul {x y} (hx : b'.2.1 x ≤ 1) (hy : b'.2.1 y ≤ 1) : b'.2.1 (x * y) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hx hy
  have ch {p} (hp : p ∈ subringInProof_36 W.toSubring) : b'.2.ev (δ (b'.1.polynomialIdentity (aevalAeval f z p))) =
      idealSpan f z b (diagonalEqSubmoduleZMod p) + idealSpan f z b (derivative p) * b'.2.ev (δ (b'.1.polynomialIdentity z)) := by
    rw [polynomialIdentityIdentity_81 ν c hb D hp, d1, mul_one, b'.2.addIdentity_16 (reg (coeffMemR hp)) (mul (reg (derivativeMemR hp)) z1Impl),
      b'.2.searchProcedureMvPolynomial (reg (derivativeMemR hp)) z1Impl, hSubringEqIdealSpan (coeffMemR hp), hSubringEqIdealSpan (derivativeMemR hp)]
  have e0 : b'.2.ev 0 = 0 := b'.2.optionEquivLeftEqAeval (by simp)
  have mvPolynomialInl := coeffMemR c.eqn.mem
  have mvPolynomialInl_2 := derivativeMemR c.eqn.mem
  refine ⟨b'.2.ev (δ (b'.1.polynomialIdentity z)), one (valuationIffPolynomialIdentity.1 (valuationLtOne_23 ν.tr (basicRat b) (basicRat b') e
    (subringLeDetLog ν.tr (basicRat b) c.finrankIdentity c.mem) c.valuationLtOne_41)).2, ?_, fun y0Impl => ⟨?_, fun n => ?_⟩⟩
  · rw [← ch c.eqn.mem, pNeNatDegree c.eqn, b'.1.polynomialIdentityEqZero, map_zero, e0]
  · have := congrArg (fun y => b'.2.ev (δ y)) (polynomialIdentityEqZero_5 ν c hb D)
    simp only [d1, mul_one, map_add, δ.leibniz, smul_eq_mul, map_zero, e0] at this
    rwa [b'.2.addIdentity_16 (le (reg mvPolynomialInl)) (b'.2.1.map_add_le (mul (reg mvPolynomialInl_2) (le z1Impl)) (mul z1Impl (le (reg mvPolynomialInl_2)))),
      b'.2.addIdentity_16 (mul (reg mvPolynomialInl_2) (le z1Impl)) (mul z1Impl (le (reg mvPolynomialInl_2))), b'.2.searchProcedureMvPolynomial (reg mvPolynomialInl_2) (le z1Impl),
      b'.2.searchProcedureMvPolynomial z1Impl (le (reg mvPolynomialInl_2)), hSubringEqIdealSpan mvPolynomialInl_2, y0Impl, zero_mul, zero_add, ch mvPolynomialInl, ch mvPolynomialInl_2, derivativeIdentity_26] at this
  · rwa [one ((b'.2.valuationIff_7 (reg mvPolynomialInl_2)).1 ((hSubringEqIdealSpan mvPolynomialInl_2).trans y0Impl)), ch mvPolynomialInl_2]

theorem valuationEqOne_115 (hd : d ≠ 0) (n : b ∉ ν.N) (o : b.2.valuationIdentity (b.1.polynomialIdentity (f - algebraMap K L a)) = 1) :
    b.ring.valuation (aevalAeval f z (derivative G)) = 1 := by
  obtain ⟨σ, -, k, -⟩ := valuationIdentity_5 ν c hd c.on rfl o
  exact (idealSpanIffValuation ν c (derivativeMemR c.eqn.mem)).1 fun e => (idealSpanIffValuation ν c (coeffMemR c.eqn.mem)).2 (valuationEqOne_66 ν c n) (by
    simpa [e] using k)

theorem idealSpanNeZero (o : b.2.valuationIdentity (b.1.polynomialIdentity (f - algebraMap K L a)) = 1) (y0Impl : idealSpan f z b (derivative G) = 0) :
    idealSpan f z b (derivative (derivative G)) ≠ 0 := by
  have m := sub_mem c.mem (one_mem _)
  obtain ⟨u, hu, μ, hμ, r, hr, e⟩ := mvPolynomialEqTotalDegree ν a (mul_mem (mul_mem m c.mem) c.mem) fun b' k1Impl k2Impl => by
    have k := algebraMapMemV_2 k2Impl
    have z1Impl := polynomialIdentityLeOne ν.tr k c.mem
    have z2Impl := polynomialIdentityLeOne ν.tr k m
    rw [b'.1.polynomialIdentityIdentity (cardLePow_5 ν.tr k1Impl (mul_mem m c.mem)) (cardLePow_5 ν.tr k1Impl c.mem),
      b'.1.polynomialIdentityIdentity (cardLePow_5 ν.tr k1Impl m) (cardLePow_5 ν.tr k1Impl c.mem), map_mul, map_mul]
    by_cases i : b.detLog f = b'.detLog f
    · rcases eq_or_ne b' b with rfl | ne
      · rw [(uNeWithZero o).2.1, ← (uNeWithZero c.one).2.1]
        exact mul_lt_of_lt_one_left (by simpa [zero_lt_iff] using (uNeWithZero c.one).1)
          ((mul_le_of_le_one_left' z2Impl).trans_lt (uNeWithZero c.one).2.2)
      · exact (mul_le_of_le_one_left' (mul_le_one' z2Impl z1Impl)).trans_lt (c.two b' k1Impl ne i).1
    · rw [c.unit' k1Impl k2Impl i, mul_one, mul_one, b'.1.redIdentity (cardLePow_5 ν.tr k1Impl c.mem) (one_mem _), b'.1.redEqOne]
      exact c.unit b' k1Impl k2Impl i
  have two : b.ring.valuation 2 = 1 := valuationIffPolynomialIdentity_2.2 ⟨ofNat_mem _ 2, by
    rw [← one_add_one_eq_two, b.1.polynomialIdentityIdentity_2 (one_mem _) (one_mem _), b.1.redEqOne, one_add_one_eq_two,
      ← map_ofNat (algebraMap (ResidueField W) _)]
    exact b.2.2.2 _ two_ne_zero⟩
  refine (idealSpanIffValuation ν c (derivativeMemR (derivativeMemR c.eqn.mem))).2 (aevalAevalEqOne_3 c.eqn _ (valuationLeOne_61 ν c) (c.denom _ m) (c.denom _ hu)
    (c.denom _ hr) a.2 μ.2 ?_ c.lt c.valuationLtOne_41 ((valuationIff_19 (basicRat b)).2 hμ) (by linear_combination aevalAeval f z h * e)
    ((idealSpanIffValuation_2 ν c (derivativeMemR c.eqn.mem)).1 y0Impl))
  rw [map_mul, map_mul, two, c.hunit, Valuation.map_sub_swap, Valuation.map_one_sub_of_lt _ c.valuationLtOne_41, mul_one, mul_one]

theorem existsIdealMvPolynomial (hd : d ≠ 0) (n : b ∈ ν.N) : b.ring.valuation (aevalAeval f z (evalIdentity_27 G)) = 1 ∧ ∀ b' : AnalyticOnNhdSubfieldCondition L W,
    b'.1 ∈ isReducedCompleteOrthogonal W f → b.detLog f = b'.detLog f → b'.2.valuationIdentity (b'.1.polynomialIdentity (aevalAeval f z (derivative G))) = 1 ∧
      b'.2.valuationIdentity (b'.1.polynomialIdentity (f - algebraMap K L a)) = 1 ∧ b' ∈ ν.N := by
  obtain ⟨b₂, n₂, ne, e⟩ := ν.pair b n
  obtain ⟨l, o₂, o⟩ := c.two b₂ (ν.on _ n₂) ne e.symm
  obtain ⟨σ, s0, s1, s2⟩ := valuationIdentity_5 ν c hd c.on rfl o
  obtain ⟨τ, t0, t1, t2⟩ := valuationIdentity_5 ν c hd (ν.on _ n₂) e.symm o₂
  replace s0 := s0.1 c.one
  obtain rfl : τ = 0 := by_contra fun i => l.ne ((uNeWithZero (t0.2 i)).2.1.trans (uNeWithZero o₂).2.1.symm)
  have y0Impl : idealSpan f z b (derivative G) = 0 := mul_right_cancel₀ s0 (by linear_combination s1 - t1)
  obtain ⟨s2, s3Impl⟩ := s2 y0Impl
  obtain ⟨t2, t3Impl⟩ := t2 y0Impl
  have matrixInProof_43 := idealSpanNeZero ν c o y0Impl
  have matrixLog : idealSpan f z b (diagonalEqSubmoduleZMod (diagonalEqSubmoduleZMod G)) = 0 := by simpa using t2
  have k : idealSpan f z b (diagonalEqSubmoduleZMod (derivative G)) + idealSpan f z b (derivative (derivative G)) * σ = -idealSpan f z b (diagonalEqSubmoduleZMod (derivative G)) :=
    mul_right_cancel₀ s0 (by linear_combination s2 - matrixLog)
  have idealQuotient : idealSpan f z b (diagonalEqSubmoduleZMod (derivative G)) ≠ 0 := fun i => mul_ne_zero matrixInProof_43 s0 (by simpa [i] using k)
  refine ⟨?_, fun b' h1 h2 => ?_⟩
  · have u := (idealSpanIffValuation ν c (coeffMemR (derivativeMemR c.eqn.mem))).1 idealQuotient
    have := small _ (valuationLeOne_61 ν c) ((idealSpanIffValuation_2 ν c (coeffMemR (coeffMemR c.eqn.mem))).1 matrixLog) (derivativeMemR (derivativeMemR c.eqn.mem))
    rw [evalIdentity_27, map_sub, map_mul, map_pow, Valuation.map_sub_eq_of_lt_right _ (by rwa [map_pow, u, one_pow]), map_pow, u,
      one_pow]
  · rcases (bIdentity_16 ν c.on (ν.on _ n₂) e.symm ne.symm).2 b' h1 h2 with rfl | rfl
    · exact ⟨s3Impl (k ▸ neg_ne_zero.2 idealQuotient), o, n⟩
    · exact ⟨t3Impl (by simpa using idealQuotient), o₂, n₂⟩

end Arithmetic.FunctionFieldValuations.BivariateAevalAevalTheory
