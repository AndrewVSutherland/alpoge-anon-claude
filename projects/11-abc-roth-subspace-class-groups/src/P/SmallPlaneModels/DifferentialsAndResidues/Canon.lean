module
public import P.SmallPlaneModels.DifferentialsAndResidues.AlgebraMapIdentity
public import P.SmallPlaneModels.DifferentialsAndResidues.ExistsValuationSubringFinrankBound
public import P.SmallPlaneModels.DifferentialsAndResidues.Canon2

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace AlgebraicFunctionFields.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]
set_option linter.unusedSectionVars false

theorem existsDerivation_3 {t : F} (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F] :
    ∃ d : Derivation k F F, d t = 1 := by
  obtain ⟨_, _, _, _, _, _, e⟩ := finiteDimensionalEqAeval ht ‹_›
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (nonZeroDivisors (Polynomial k))
  have := Algebra.FormallyEtale.of_isSeparable (RatFunc k) F
  have := Algebra.FormallyEtale.comp (Polynomial k) (RatFunc k) F
  refine ⟨((Algebra.linearMap (Polynomial k) F ∘ₗ
    (KaehlerDifferential.polynomialEquiv k).toLinearMap).liftBaseChange F ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Polynomial k) F).symm.toLinearMap).compDer
    (KaehlerDifferential.D k F), ?_⟩
  rw [← (e Polynomial.X).trans (Polynomial.aeval_X t)]
  simp [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem evalLeAevalIdentity (d : Derivation k F F) (P : valuationSubringInProof k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (d f) ≤ P.1 (d P.u) := by
  obtain ⟨s, hs⟩ := aevalIdentity_131 (transcendentalInProof_7 P P.withZeroIdentity.2.1) (isSeparableInProof P P.withZeroIdentity.2.1)
  obtain ⟨s1, s2⟩ := hs P (oneStrictBound_9 P).le
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ, ∀ f, P.1 f ≤ 1 → P.1 (d f) ≤ WithZero.exp γ := by
    obtain ⟨γ, hγ⟩ := ((s.finite_toSet.insert P.u).image fun g => WithZero.log (P.1 (d g))).bddAbove
    exact ⟨γ, fun f hf => keyAevalLe d P (oneStrictBound_9 P).le s1
      (WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert _ _, rfl⟩))
      (fun g hg => WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert_of_mem _ hg, rfl⟩)) hf (s2 f hf)⟩
  have key : ∀ (n : ℕ) f, P.1 f ≤ 1 → P.1 (d f) ≤ max (WithZero.exp (γ - n)) (P.1 (d P.u)) := by
    intro n
    induction n with
    | zero => exact fun f hf => le_max_of_le_left (by simpa using hγ f hf)
    | succ n ih =>
      intro f hf
      obtain ⟨a, g, h1, rfl⟩ := algebraMapIdentity_107 P hf
      simp only [map_add, d.map_algebraMap, zero_add, d.leibniz, smul_eq_mul]
      refine P.1.map_add_le ?_ (le_max_of_le_right ((map_mul _ _ _).trans_le
        (mul_le_of_le_one_left' h1)))
      rw [map_mul]
      rcases le_max_iff.1 (ih g h1) with c | c
      · refine le_max_of_le_left ((mul_le_mul' P.withZeroIdentity.1.le c).trans_eq ?_)
        rw [← WithZero.exp_add]
        congr 1
        push_cast
        ring
      · exact le_max_of_le_right ((mul_le_of_le_one_left' (oneStrictBound_9 P).le).trans c)
  by_contra c
  have d0 : P.1 (d f) ≠ 0 := fun z => c (z.trans_le zero_le)
  have := (le_max_iff.1 (key (γ - WithZero.log (P.1 (d f)) + 1).toNat f hf)).resolve_right c
  rw [← WithZero.log_le_iff_le_exp d0] at this
  omega

theorem uDistinct_3 (P : valuationSubringInProof k F) {u : F} (hu : P.valuationIdentity u = 1) : u ≠ 0 ∧ P.1 u = P.1 P.u := by
  have : u ≠ 0 := by
    rintro rfl
    simp [valuationSubringInProof.valuationIdentity] at hu
  exact ⟨this, by rw [P.subtypeIdentity this, hu, P.withZeroIdentity.1]⟩

theorem powIdentity_201 {d : Derivation k F F} (hd : d ≠ 0) (P : valuationSubringInProof k F) [CharZero k] {w : F}
    (hw : P.1 w = 1) {n : ℕ} : P.1 (d (w * P.u ^ (n + 1))) = P.1 P.u ^ n * P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (dEqZero_3 (isSeparableInProof P P.withZeroIdentity.2.1) d e)
  have e : d (w * P.u ^ (n + 1)) = P.u ^ n *
      (algebraMap k F (n + 1) * w * d P.u + P.u * d w) := by
    rw [d.leibniz, d.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_add, map_natCast, map_one]
    push_cast
    ring
  have c : P.1 (algebraMap k F (n + 1) * w * d P.u) = P.1 (d P.u) := by
    rw [map_mul, map_mul, P.2.2 _ (Nat.cast_add_one_ne_zero n), hw, one_mul, one_mul]
  rw [e, map_mul, map_pow, P.1.map_add_eq_of_lt_left, c]
  rw [c, map_mul]
  exact (mul_le_mul_right (evalLeAevalIdentity d P hw.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (oneStrictBound_9 P))

theorem isSeparableMapDivNe {d : Derivation k F F} (hd : d ≠ 0) (P : valuationSubringInProof k F) {u : F} (hu : P.valuationIdentity u = 1) :
    d u ≠ 0 ∧ P.1 (d u) = P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (dEqZero_3 (isSeparableInProof P P.withZeroIdentity.2.1) d e)
  have h1 : P.1 (u / P.u) = 1 := by
    rw [map_div₀, (uDistinct_3 P hu).2, div_self ((P.1.ne_zero_iff).2 (valueNeZero_83 P))]
  refine ⟨fun e => hd (dEqZero_3 (isSeparableInProof P hu) d e), ?_⟩
  rw [← div_mul_cancel₀ u (valueNeZero_83 P), d.leibniz, smul_eq_mul, smul_eq_mul,
    P.1.map_add_eq_of_lt_left, map_mul, h1, one_mul]
  rw [map_mul, map_mul, h1, one_mul]
  exact (mul_le_mul_right (evalLeAevalIdentity d P h1.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (oneStrictBound_9 P))

theorem evalNeZero_4 [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {f : F}
    (hf : Transcendental k f) : d f ≠ 0 := fun e => by
  have := finiteDimensionalInProof hf
  have : CharZero k⟮f⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact hd (dEqZero_3 inferInstance d e)

theorem existsAevalIdentityFin {d : Derivation k F F} (hd : d ≠ 0) : ∃ W, ValuationSubringValuationIdentity d W := by
  obtain ⟨t, t₁, t₂⟩ := existsMonicEvalEval (k := k) (F := F)
  obtain ⟨s, hs⟩ := aevalIdentity_131 t₁ t₂
  have t0 : d t ≠ 0 := fun e => hd (dEqZero_3 t₂ d e)
  have fin : ∀ f : F, {P : valuationSubringInProof k F | ¬ P.1 f ≤ 1}.Finite := fun f => by
    rcases eq_or_ne f 0 with rfl | pairIdentity
    · simp
    exact (rangeStep_2 pairIdentity).subset fun P hP e => hP e.le
  refine ⟨Finsupp.ofSupportFinite (fun P => -P.valuationIdentity (d P.u)) ((((fin t).union
    (s.finite_toSet.biUnion fun g _ => fin (d g))).union (rangeStep_2 t0)).subset fun P hP => ?_),
    fun P => rfl⟩
  by_contra c
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at c
  obtain ⟨s1, s2⟩ := hs P c.1.1
  exact hP (show -P.valuationIdentity (d P.u) = 0 by
    rw [valuationSubringInProof.valuationIdentity, (keyAevalLe d P c.1.1 s1 c.2.le c.1.2 (oneStrictBound_9 P).le (s2 _ (oneStrictBound_9 P).le)).antisymm
      (c.2.ge.trans (evalLeAevalIdentity d P c.1.1)), WithZero.log_one, neg_neg])

theorem addSubRightComm {W D : Dv k F} (h : BaseBaseIsAlgebraicYData (W + D)) (hD : D ∈ submoduleInProof_244 k F) : BaseBaseIsAlgebraicYData W := fun E => by
  rw [h E, add_sub_right_comm, canonicalHeightsIdentity_5 hD]

theorem ValuationSubringValuationIdentity.canonInProof [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {W : Dv k F}
    (h : ValuationSubringValuationIdentity d W) : BaseBaseIsAlgebraicYData W := by
  classical
  obtain ⟨t, ht, -⟩ := existsMonicEvalEval (k := k) (F := F)
  have t0 := evalNeZero_4 hd ht
  have : submoduleInProof_4 k (RatFunc k) := ⟨RatFunc.X, RatFunc.transcendental_X, by
    rw [RatFunc.adjoin_X]
    exact Module.Finite.of_surjective (Algebra.linearMap _ _) fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  let φ : RatFunc k →ₐ[k] F := (k⟮t⟯.val).comp (RatFunc.algEquivOfTranscendental t ht)
  have hRatFuncIdentity_3 : φ RatFunc.X = t := by simp [φ]
  obtain ⟨dimInProof_29, W₀, h₀⟩ := valuationSubringIdentity_2 (k := k) (F := RatFunc k)
  obtain ⟨e, e₁, e₂⟩ := valuationIdentityEqAlgebraMap (RatFunc.adjoin_X (K := k))
  have g0Impl := genusEqZero (RatFunc.adjoin_X (K := k))
  have dg : (W₀ + 2 • mvPolynomialEqAeval (e none)).degree = 0 := by simp [h₀.canonInProof.asIdealEqP.1, g0Impl]
  obtain ⟨f, pairIdentity, hf⟩ := iffRangeIffMapOne.1 (dMembership_2 dg (by
    have := degreeLeGenus (W₀ + 2 • mvPolynomialEqAeval (e none))
    rw [dg, g0Impl] at this
    omega))
  have key : ∀ (Q : valuationSubringInProof k F) (π : RatFunc k), ((EncPrimrecCondition.natDegreeNeEval φ).finrankBound Q).valuationIdentity π = 1 →
      Q.valuationIdentity (d (φ π)) = (EncPrimrecCondition.natDegreeNeEval φ).e Q - 1 - W Q := fun Q π hπ => by
    have o : Q.valuationIdentity (φ π) = (EncPrimrecCondition.natDegreeNeEval φ).e Q := ((EncPrimrecCondition.natDegreeNeEval φ).valuationIdentityEqComapDistinct Q π).trans (by rw [hπ, mul_one])
    obtain ⟨n, hn⟩ := Int.eq_succ_of_zero_lt ((EncPrimrecCondition.natDegreeNeEval φ).valuePos Q)
    have p0 : φ π ≠ 0 := (_root_.map_ne_zero φ).2 (uDistinct_3 _ hπ).1
    have u0 := pow_ne_zero (n + 1) (valueNeZero_83 Q)
    have := powIdentity_201 hd Q (w := φ π / Q.u ^ (n + 1)) (n := n) (by
      rw [map_div₀, Q.subtypeIdentity p0, o, hn, map_pow, Q.withZeroIdentity.1, ← WithZero.exp_nsmul,
        div_eq_one_iff_eq WithZero.exp_ne_zero]
      simp)
    rw [div_mul_cancel₀ _ u0, ← map_pow, ← map_mul] at this
    rw [valuationSubringInProof.valuationIdentity, this, ← valuationSubringInProof.valuationIdentity, Q.orderIdentity_2 (pow_ne_zero _ (valueNeZero_83 Q)) (isSeparableMapDivNe hd Q Q.withZeroIdentity.2.1).1,
      ← zpow_natCast, Q.valuationIdentityIdentity, Q.withZeroIdentity.2.1, h Q, hn]
    ring
  obtain ⟨ω, hω⟩ := existsValuationSubringFinrankBound (EncPrimrecCondition.natDegreeNeEval φ) h₀ (W := W + (natDegreeBound k (d t) + natDegreeBound k (φ f))) fun Q => by
    have a := congrArg (· ((EncPrimrecCondition.natDegreeNeEval φ).finrankBound Q)) hf
    have b : Q.valuationIdentity (φ f) = _ := (EncPrimrecCondition.natDegreeNeEval φ).valuationIdentityEqComapDistinct Q f
    simp only [valuationIdentityIdentity_3, Finsupp.add_apply] at a ⊢
    rw [b, a]
    obtain ⟨o, ho⟩ := e.surjective ((EncPrimrecCondition.natDegreeNeEval φ).finrankBound Q)
    cases o with
    | none =>
      have xNeZeroIsHomogeneousXNotMem : t ≠ 0 := fun z => t0 (by simp [z])
      have c := key Q RatFunc.X⁻¹ (by rw [← ho, ← zpow_neg_one, valuationSubringInProof.valuationIdentityIdentity, e₁]; rfl)
      have c' : Q.valuationIdentity t = -(EncPrimrecCondition.natDegreeNeEval φ).e Q := 
        hRatFuncIdentity_3 ▸ ((EncPrimrecCondition.natDegreeNeEval φ).valuationIdentityEqComapDistinct Q RatFunc.X).trans (by rw [← ho, e₁, mul_neg_one])
      rw [map_inv₀, hRatFuncIdentity_3, d.leibniz_inv, smul_eq_mul, neg_mul, valuationSubringInProof.valuationIdentity, Valuation.map_neg, ← valuationSubringInProof.valuationIdentity,
        Q.orderIdentity_2 (pow_ne_zero _ (inv_ne_zero xNeZeroIsHomogeneousXNotMem)) t0, inv_pow, ← zpow_natCast, ← zpow_neg,
        Q.valuationIdentityIdentity, c'] at c
      simp only [← ho, Finsupp.smul_apply, Finsupp.single_eq_same]
      push_cast at c ⊢
      simp only [nsmul_eq_mul]
      push_cast
      linarith
    | some x =>
      have c := key Q (RatFunc.X - algebraMap k _ x) (by
        rw [← ho, ← valuationIdentityIdentity_3, e₂]
        simp)
      rw [map_sub, hRatFuncIdentity_3, φ.commutes, map_sub, d.map_algebraMap, sub_zero] at c
      simp only [← ho, Finsupp.smul_apply]
      rw [Finsupp.single_eq_of_ne (by simp)]
      simp only [smul_zero, add_zero]
      linarith
  exact addSubRightComm hω.canonInProof (add_mem (iffRangeIffMapOne.2 ⟨_, t0, rfl⟩)
    (iffRangeIffMapOne.2 ⟨_, (_root_.map_ne_zero φ).2 pairIdentity, rfl⟩))

end AlgebraicFunctionFields.V

end
