import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem primrecSuccSpanRange : LiftConditionCondition_15 := by
  intro T hb hI hD hT L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS β hβ hl k t ht hJImpl h1 μ hμ
  have primrecSucc := hT L Ω F t₀ hB X b S M hM hS β hβ hl k t ht hJImpl h1
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have hR := T.evalEqPow.spanRange_3.mean L Ω t₀ hB
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have K := T.evalEqPow.heightInProof_4 L Ω F b.1 S M.toValuationRedRedData (T.evalEqPow.bundleInProof L Ω t₀ hB b) hM.toValuationAlgebraMapInjRedData
  have grImpl := T.evalEqPow.form.redInProof L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have go := T.loc.parInProof L Ω F t₀ hB X b S M hM
  have sk := T.loc.skel L S
  obtain ⟨n1, d1⟩ := Finset.mem_filter.mp hβ
  obtain ⟨f1, f2, -, f4⟩ := sk.2.2.2.1 β n1 ((sk.2.2.2.2.1 hS β n1).2 hβ).1
  have tt := (f4 _ (S.topMemRangeBound.mpr f1)).mpr (.inr rfl)
  have hO := ((hb L Ω F t₀ hB X b S M hM k).1 t).mp ht
  have g0Impl : ∀ γ, M.gen X γ ≠ 0 := fun γ h => (T.integerInProof_3 L Ω F t₀ hB X b S M hM).1.1.ne γ (by simp [h])
  have tendstoGtAtTop : idealIdentity_6 X M k (S.signIdentity β) t ≠ 0 := fun h => by simp [h, PlaceImpl.valuationEqWithZero] at h1
  have v1 := (hM.redIff (hO (S.signIdentity β)).2.1).mpr tendstoGtAtTop
  have t0 : t ≠ 0 := fun h => by simp [h] at v1
  have powerSeries : ∀ γ, t * M.gen X γ ^ k ≠ 0 := fun γ => mul_ne_zero t0 (pow_ne_zero _ (g0Impl γ))
  have x0 : ∀ γ, M.par γ ≠ 0 := fun γ h => by simpa [h] using (co γ).2.2.1
  have sg : ∀ γ ∈ S.rangeBound, ∀ δ, M.idealInProof Ω δ (t * M.gen X (S.topInProof γ) ^ k) = M.idealInProof Ω δ (t * M.gen X γ ^ k) :=
    fun γ hγ δ => by
    have c0 : ((-1) ^ k : Ω) ≠ 0 := pow_ne_zero _ (by simp)
    rw [(go γ hγ).1, neg_pow, mul_left_comm, show ((-1) ^ k : F) =
      algebraMap Ω F ((-1) ^ k) by simp, K.mulEqAdd_3 _ _ _ ((map_ne_zero _).mpr c0) (powerSeries γ), K.submoduleInProof_136 _ _ c0, zero_add]
  have logLeFinrank : ∀ γ, (M.idealInProof Ω γ (t * M.gen X γ ^ k) +
      if γ ∈ S.rangeBound then M.idealInProof Ω (S.topInProof γ) (t * M.gen X γ ^ k) else 0) = 0 →
      ∀ x, M.Over x γ → x.valuationIdentity (t * M.gen X γ ^ k) = 0 := fun γ h =>
    (M.valuationIdentityEqZero_10 hC (powerSeries γ) (hO γ).1).mp ((hM.cardIdentity_16 hC hR hm.group γ (powerSeries γ)).trans h)
  have h1Impl : (S.signIdentity β).2.valuationIdentity (M.red (S.signIdentity β).1 (t * M.gen X (S.signIdentity β) ^ k)) = 1 := h1
  have ne : S.topInProof (S.signIdentity β) ≠ S.topInProof β := fun h => f2 (S.injectiveTop h)
  have z1Impl := logLeFinrank (S.signIdentity β) (by
    rw [if_pos f1, K.qEqIdeal _ _ 1 (by rwa [one_smul]), one_smul, h1Impl, ← sg _ f1, primrecSucc _ tt, if_neg ne, if_pos rfl]
    rfl)
  have analyticAtInProof := ((co _).2.2.2 f1).1
  have μb : b.1 μ ≠ 0 := fun h => by simp [hμ, h, valueEqZero_57] at analyticAtInProof
  have valueNeZero_2 : μ ≠ 0 := (map_ne_zero _).mp μb
  have μ1 : b.1 μ < 1 := (iffUnfoldNegPos μb).mp (hμ ▸ analyticAtInProof)
  have powBoundInProof_77 : M.mvPolynomialEqEval_2 X k (S.topInProof β).1 t = b.1 μ := by
    have comapIffValuation := T.loc.parInProof_4 L Ω F t₀ hB X b S M hM _ f1
    have a1 := (comapIffValuation _ (hO _).1 v1).1
    have a2 := (comapIffValuation _ (fun x hx => x.inrOrderIdentity hC (powerSeries _) (z1Impl x hx)) (by rw [map_inv₀, v1, inv_one])).1
    rw [hM.redIdentity_2 v1, PlaceImpl.orderIdentity _ hC.unfoldVAdd ((hM.redIff v1.le).mp v1), h1Impl, map_inv₀, logInvEq] at a2
    rw [h1Impl] at a1
    have finsuppStrictBound : M.v (S.topInProof (S.signIdentity β)).1 (t * M.gen X (S.signIdentity β) ^ k) ≠ 0 := (map_ne_zero _).mpr (powerSeries _)
    rw [← tt, ← (grImpl _ k t).2.1, zpow_natCast]
    push_cast at a1 a2
    exact le_antisymm ((iffUnfoldNegLeNegIff μb finsuppStrictBound).mp (by linarith)) ((iffUnfoldNegLeNegIff finsuppStrictBound μb).mp (by linarith))
  have natDegreeBound : ∀ γ, (∀ x, M.Over x γ → x.valuationIdentity (t * M.gen X γ ^ k) = 0) → b.1 μ ≤ M.mvPolynomialEqEval_2 X k γ.1 t →
      b.1 μ ≤ M.mvPolynomialEqEval_2 X k (S.topInProof γ).1 t → ∃ u ∈ M.idealMvPowerSeries γ, algebraMap Ω F μ = t * M.gen X γ ^ k * u := fun γ a1 a2 a3 => by
    rw [← (grImpl γ k t).1, zpow_natCast] at a2
    rw [← (grImpl γ k t).2.1, zpow_natCast] at a3
    refine ⟨algebraMap Ω F μ * (t * M.gen X γ ^ k)⁻¹, ⟨fun x hx => ?_, ?_, ?_⟩, by field_simp [g0Impl γ]⟩
    · simpa only [add_zero] using x.algebraMapInProof_3 hC.unfoldVAdd (x.algebraMapInProof_4 hC.ratFunc μ) (x.inrOrderIdentity hC (powerSeries γ) (a1 x hx))
    · rw [map_mul, map_inv₀, hM.ext]
      exact div_le_one_of_le₀ a2 zero_le
    · rw [map_mul, map_inv₀, hM.ext]
      exact div_le_one_of_le₀ a3 zero_le
  refine ⟨fun γ hγ hNeInProof => ?_, ?_⟩
  · by_cases a2 : γ = S.topInProof (S.signIdentity β)
    · refine natDegreeBound γ (fun x hx => ?_) (by rw [hγ, powBoundInProof_77]) ?_
      · rw [a2] at hx ⊢
        rw [← z1Impl x (M.overIff.mp hx), (go _ f1).1, neg_pow, mul_left_comm]
        rcases neg_one_pow_eq_or F k with h | h <;> simp [h, x.valuationIdentityIdentity_6 hC.unfoldVAdd]
      · rw [a2, S.hTopIdentity, ← (grImpl _ k t).1, zpow_natCast, v1]
        exact μ1.le
    · have nn : γ ∉ S.rangeBound := fun h => ((f4 γ h).mp hγ).elim hNeInProof a2
      refine natDegreeBound γ (logLeFinrank γ ?_) (by rw [hγ, powBoundInProof_77]) (by rw [S.rangeBoundIffTop.mp nn, hγ, powBoundInProof_77])
      rw [if_neg nn, primrecSucc γ hγ, if_neg hNeInProof, if_neg a2, add_zero]
  · obtain ⟨a, ha, h, hh, e⟩ := hJImpl
    have y1Impl := (co (S.topInProof β)).2.2.1
    rw [← (grImpl β k t).2.1, zpow_natCast] at powBoundInProof_77
    have polynomialMvPolynomial : M.v (S.topInProof β).1 (M.par β) < b.1 μ := not_le.mp fun h' =>
      (hμ ▸ hl).not_ge ((iffUnfoldNegLeNegIff ((map_ne_zero _).mpr (x0 β)) μb).mpr h')
    have smImpl : ∀ a ∈ M.idealMvPowerSeries β, ∀ h, t * M.gen X β ^ k = M.par β * a + M.par (S.topInProof β) * h →
        M.v (S.topInProof β).1 h = b.1 μ ∧ M.idealInProof Ω (S.topInProof β) h = 0 := fun a ha h e => by
      have s2 : M.v (S.topInProof β).1 (M.par (S.topInProof β) * h - t * M.gen X β ^ k) < M.v (S.topInProof β).1 (t * M.gen X β ^ k) := by
        have : M.par (S.topInProof β) * h - t * M.gen X β ^ k = -(M.par β * a) := by rw [e]; ring
        rw [this, Valuation.map_neg, map_mul, powBoundInProof_77]
        exact (mul_le_of_le_one_right' ha.2.2).trans_lt polynomialMvPolynomial
      have s3Impl := Valuation.map_eq_of_sub_lt _ s2
      rw [map_mul, y1Impl, one_mul, powBoundInProof_77] at s3Impl
      have s4Impl : M.idealInProof Ω (S.topInProof β) (M.par (S.topInProof β) * h) = M.idealInProof Ω (S.topInProof β) (t * M.gen X β ^ k) :=
        hM.smulSubMulLtMulOfPosLeftEq hC hR (hm.group _) _ s2
      rw [← sg β n1, primrecSucc _ rfl, if_pos rfl, K.mulEqAdd_3 _ _ _ (x0 _) fun h' => μb (by rw [← s3Impl, h', map_zero]),
        K.qEqIdeal _ _ 1 (by rwa [one_smul]), one_smul, (hM.par _).2.1] at s4Impl
      exact ⟨s3Impl, by omega⟩
    obtain ⟨g, hg, a', ha', e'⟩ := hD L Ω F t₀ hB X b S M hM β n1 h hh μ (smImpl a ha h e).1.le
    have y2 : M.par (S.topInProof β) ∈ M.ring hC β := by
      have := (hM.par (S.topInProof β)).1
      rwa [M.topIdentity_4] at this
    have m1 : a + M.par (S.topInProof β) * a' ∈ M.ring hC β := add_mem ha (mul_mem y2 ha')
    have e2 : t * M.gen X β ^ k = M.par β * (a + M.par (S.topInProof β) * a') + M.par (S.topInProof β) * μ • g := by
      rw [e, e']
      ring
    refine ⟨_, m1, g, hg, ?_, e2⟩
    obtain ⟨s1, s2⟩ := smImpl _ m1 _ e2
    rw [K.smul, mul_eq_left₀ μb] at s1
    rw [K.qEqIdeal _ _ μ⁻¹ (by rwa [inv_smul_smul₀ valueNeZero_2]), inv_smul_smul₀ valueNeZero_2] at s2
    rw [ValuationRedRedData.ev, hm.redEqTop_3 (fun c hc => b.algebraMapEqOne hc) hg]
    exact (PlaceImpl.valuationIdentityIff_2 _ hC ((hM.redIff s1.le).mp s1) (.inr s2.ge)).mpr s2

end Arithmetic.Parshin.Loc
