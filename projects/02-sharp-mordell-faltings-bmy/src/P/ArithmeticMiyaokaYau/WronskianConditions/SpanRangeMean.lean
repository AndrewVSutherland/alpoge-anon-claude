import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem finToFinsetEq {ι : Type} {Pl : ι → Type} (o o' : Σ i, Pl i) (ho : o'.1 = o.1) (hNeInProof : o' ≠ o) (f : (Σ i, Pl i) → ℤ)
    (fin : {P | f ⟨o.1, P⟩ ≠ 0}.Finite) (sum : ∑ᶠ P, f ⟨o.1, P⟩ = 0)
    (lo : ∀ γ, γ.1 = o.1 → (if γ = o then 1 else if γ = o' then -1 else 0) ≤ f γ) :
    ∀ γ, γ.1 = o.1 → f γ = if γ = o then 1 else if γ = o' then -1 else 0 := by
  obtain ⟨i, Q⟩ := o
  obtain ⟨_, Q'⟩ := o'
  obtain rfl := ho
  rintro ⟨_, P⟩ rfl
  have hq : Q' ≠ Q := fun h => hNeInProof (h ▸ rfl)
  let s := fin.toFinset ∪ {Q, Q', P}
  rw [finsum_eq_sum_of_support_subset (s := s) _ fun x hx => by simp [s, Function.mem_support.mp hx]] at sum
  refine ((Finset.sum_eq_sum_iff_of_le (s := s) fun x _ => lo ⟨_, x⟩ rfl).mp ?_ P (by simp [s])).symm
  have : ∀ x, (if x = Q then 1 else if x = Q' then -1 else 0 : ℤ) =
      (if x = Q then 1 else 0) - if x = Q' then 1 else 0 := fun x => by
    by_cases h : x = Q
    · simp [h, hq.symm]
    · simp only [h, if_false]
      split_ifs <;> rfl
  simp only [sum, Sigma.mk.injEq, heq_eq_eq, true_and, this, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [s]

theorem spanRangeMean : LiftConditionCondition_13 := by
  intro T hb hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS β hβ hl k t ht hJImpl h1
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have hR := T.evalEqPow.spanRange_3.mean L Ω t₀ hB
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have K := T.evalEqPow.heightInProof_4 L Ω F b.1 S M.toValuationRedRedData (T.evalEqPow.bundleInProof L Ω t₀ hB b) hM.toValuationAlgebraMapInjRedData
  have grImpl := T.evalEqPow.form.redInProof L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have comapIffValuation := T.loc.parInProof_4 L Ω F t₀ hB X b S M hM
  have sk := T.loc.skel L S
  obtain ⟨n1, d1⟩ := Finset.mem_filter.mp hβ
  obtain ⟨f1, f2, -, f4⟩ := sk.2.2.2.1 β n1 ((sk.2.2.2.2.1 hS β n1).2 hβ).1
  have tt := (f4 _ (S.topMemRangeBound.mpr f1)).mpr (.inr rfl)
  have d0 : S.d (S.topInProof β).1 = 0 := (hS.2 _ (S.topMemRangeBound.mpr n1)).mpr (by rwa [S.hTopIdentity])
  have hO := ((hb L Ω F t₀ hB X b S M hM k).1 t).mp ht
  obtain ⟨⟨submonoidInProof, -, G2⟩, -⟩ := T.integerInProof_3 L Ω F t₀ hB X b S M hM
  have g0Impl : ∀ γ, M.gen X γ ≠ 0 := fun γ h => submonoidInProof.ne γ (by simp [h])
  have tendstoGtAtTop : idealIdentity_6 X M k (S.signIdentity β) t ≠ 0 := fun h => by simp [h, PlaceImpl.valuationEqWithZero] at h1
  have v1 := (hM.redIff (hO (S.signIdentity β)).2.1).mpr tendstoGtAtTop
  have t0 : t ≠ 0 := fun h => by simp [h] at v1
  have powerSeries : ∀ γ, t * M.gen X γ ^ k ≠ 0 := fun γ => mul_ne_zero t0 (pow_ne_zero _ (g0Impl γ))
  have logLeFinrank : ∀ γ, 0 ≤ M.idealInProof Ω γ (t * M.gen X γ ^ k) +
      if γ ∈ S.rangeBound then M.idealInProof Ω (S.topInProof γ) (t * M.gen X γ ^ k) else 0 := fun γ =>
    (M.valueNonneg_89 hC (powerSeries γ) (hO γ).1).trans_eq (hM.cardIdentity_16 hC hR hm.group γ (powerSeries γ))
  have sg : ∀ γ ∈ S.rangeBound, ∀ δ, M.idealInProof Ω δ (t * M.gen X (S.topInProof γ) ^ k) = M.idealInProof Ω δ (t * M.gen X γ ^ k) :=
    fun γ hγ δ => by
    have c0 : ((-1) ^ k : Ω) ≠ 0 := pow_ne_zero _ (by simp)
    rw [(T.loc.parInProof L Ω F t₀ hB X b S M hM γ hγ).1, neg_pow, mul_left_comm, show ((-1) ^ k : F) =
      algebraMap Ω F ((-1) ^ k) by simp, K.mulEqAdd_3 _ _ _ ((map_ne_zero _).mpr c0) (powerSeries γ), K.submoduleInProof_136 _ _ c0, zero_add]
  obtain ⟨MvPolynomialIdealCondition, -, subgroupInProof_6⟩ := ((T.mul L Ω F t₀ hB X b S M hM).2 _ submonoidInProof).1 k
  have dg := (T.deg L Ω F t₀ hB X b S M hM _ MvPolynomialIdealCondition).2.1 t t0 (S.topInProof β).1
  simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, div_inv_eq_mul] at dg
  refine finToFinsetEq _ _ tt (fun h => f2 (S.injectiveTop h)) (fun γ : S.endInProof => M.idealInProof Ω γ (t * M.gen X γ ^ k)) dg.1
    (dg.2.trans ?_) fun γ hγ => ?_
  · have := (subgroupInProof_6 (S.topInProof β).1).2.1
    rw [(G2 _).1, d0, mul_zero] at this
    simpa using this
  split_ifs with a1 a2
  · rw [a1, sg β n1]
    obtain ⟨a, ha, h, hh, e⟩ := hJImpl
    have s1 := (comapIffValuation _ f1 _ (hO _).1 v1).1
    rw [show (S.signIdentity β).2.valuationIdentity (M.red (S.signIdentity β).1 (t * M.gen X (S.signIdentity β) ^ k)) = 1 from h1, Int.cast_one, one_mul,
      ← zpow_natCast, (grImpl _ k t).2.1, tt, ← (grImpl β k t).2.1, zpow_natCast] at s1
    have x0 : M.par β ≠ 0 := fun h => by simpa [h] using (co β).2.2.1
    have y1Impl := (co (S.topInProof β)).2.2.1
    have hValueNonneg_29 : M.v (S.topInProof β).1 (t * M.gen X β ^ k) ≠ 0 := (map_ne_zero _).mpr (powerSeries β)
    have s2 : M.v (S.topInProof β).1 (M.par (S.topInProof β) * h - t * M.gen X β ^ k) < M.v (S.topInProof β).1 (t * M.gen X β ^ k) := by
      have : M.par (S.topInProof β) * h - t * M.gen X β ^ k = -(M.par β * a) := by rw [e]; ring
      rw [this, Valuation.map_neg, map_mul]
      refine (mul_le_of_le_one_right' ha.2.2).trans_lt (not_le.mp fun h' => ?_)
      exact (s1.trans_lt hl).not_ge ((iffUnfoldNegLeNegIff ((map_ne_zero _).mpr x0) hValueNonneg_29).mpr h')
    have s3Impl := Valuation.map_eq_of_sub_lt _ s2
    rw [map_mul, y1Impl, one_mul] at s3Impl
    have h0 : h ≠ 0 := fun h' => hValueNonneg_29 (by rw [← s3Impl, h', map_zero])
    have s4Impl : M.idealInProof Ω (S.topInProof β) (M.par (S.topInProof β) * h) = M.idealInProof Ω (S.topInProof β) (t * M.gen X β ^ k) :=
      hM.smulSubMulLtMulOfPosLeftEq hC hR (hm.group _) _ s2
    obtain ⟨c, hc⟩ := K.scale (S.topInProof β).1 h h0
    rw [← s4Impl, K.mulEqAdd_3 _ _ _ (fun h' => by simp [h'] at y1Impl) h0, K.qEqIdeal _ _ 1 (by rwa [one_smul]), one_smul,
      (hM.par _).2.1, K.qEqIdeal _ _ c hc]
    have cardGt := (comapIffValuation _ (S.topMemRangeBound.mpr n1) (c • h) (fun x hx => by
      rw [Algebra.smul_def]
      simpa using x.algebraMapInProof_3 hC.unfoldVAdd (x.algebraMapInProof_4 hC.ratFunc c) (hh.1 x (M.overIff.mp hx))) hc).1
    rw [K.smul, s3Impl] at hc
    have c0 : b.1 c ≠ 0 := left_ne_zero_of_mul_eq_one hc
    have synthInstanceCheckSynthOrder := congrArg logLeNatAbs hc
    have finsuppStrictBound : M.v β.1 h ≠ 0 := (map_ne_zero _).mpr h0
    have valuationSubringMembership := (iffUnfoldNegLeNegIff one_ne_zero finsuppStrictBound).mpr hh.2.1
    rw [mulBoundInProof_5 c0 hValueNonneg_29, valueEqZero_15] at synthInstanceCheckSynthOrder
    rw [S.hTopIdentity, K.smul, mulBoundInProof_5 c0 finsuppStrictBound, ((co β).2.2.2 n1).2] at cardGt
    rw [valueEqZero_15] at valuationSubringMembership
    have analyticAtInProof := ((co β).2.2.2 n1).1
    have : ((-1 : ℤ) : ℝ) < (S.topInProof β).2.valuationIdentity (M.red (S.topInProof β).1 (c • h)) :=
      lt_of_mul_lt_mul_right (by push_cast; linarith) analyticAtInProof.le
    have := Int.cast_lt.mp this
    omega
  · have := logLeFinrank (S.signIdentity β)
    rw [if_pos f1, K.qEqIdeal _ _ 1 (by rwa [one_smul]), one_smul,
      show (S.signIdentity β).2.valuationIdentity (M.red (S.signIdentity β).1 (t * M.gen X (S.signIdentity β) ^ k)) = 1 from h1] at this
    rw [a2, sg _ f1]
    omega
  · have := logLeFinrank γ
    rwa [if_neg fun h => ((f4 γ h).mp hγ).elim a1 a2, add_zero] at this

end Arithmetic.Parshin.Loc
