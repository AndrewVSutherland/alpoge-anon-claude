import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

abbrev IsLocalRingResidueFieldCarrier (w : Valuation F ℝ≥0) : Type := IsLocalRing.ResidueField w.valuationSubring

noncomputable def isLocalRingResidue_3 (w : Valuation F ℝ≥0) (f : F) : IsLocalRingResidueFieldCarrier w :=
  if h : w f ≤ 1 then IsLocalRing.residue w.valuationSubring ⟨f, h⟩ else 0

noncomputable def valuationSubringInProof_92 (b : Valuation Ω ℝ≥0) (hb : ValuationCharCharZeroOffDiagData L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) : L →+* w.valuationSubring :=
  ((algebraMap Ω F).comp (algebraMap L Ω)).codRestrict w.valuationSubring fun c => by
    change w _ ≤ 1
    rw [RingHom.comp_apply, hw]
    exact hb.logBound_5 c

noncomputable def isLocalRingResidue_2 (b : Valuation Ω ℝ≥0) (hb : ValuationCharCharZeroOffDiagData L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) : Algebra L (IsLocalRingResidueFieldCarrier w) :=
  ((IsLocalRing.residue w.valuationSubring).comp (valuationSubringInProof_92 b hb w hw)).toAlgebra

variable (w : Valuation F ℝ≥0)

theorem isLocalRingIdentity_14 (a : w.valuationSubring) : isLocalRingResidue_3 w a = IsLocalRing.residue _ a := by
  rw [isLocalRingResidue_3, dif_pos (show w (a : F) ≤ 1 from a.2)]

theorem isLocalRingIff_10 (a : w.valuationSubring) :
    a ∈ IsLocalRing.maximalIdeal w.valuationSubring ↔ w a < 1 := by
  rw [ValuationSubring.valuation_lt_one_iff]
  exact (w.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm

theorem addIdentity_887 {f f' : F} (hf : w f ≤ 1) (hf' : w f' ≤ 1) :
    isLocalRingResidue_3 w (f + f') = isLocalRingResidue_3 w f + isLocalRingResidue_3 w f' := by
  have h : w (f + f') ≤ 1 := (w.map_add f f').trans (max_le hf hf')
  rw [isLocalRingResidue_3, isLocalRingResidue_3, isLocalRingResidue_3, dif_pos h, dif_pos hf, dif_pos hf', ← map_add]
  rfl

theorem mulIdentity_1311 {f f' : F} (hf : w f ≤ 1) (hf' : w f' ≤ 1) :
    isLocalRingResidue_3 w (f * f') = isLocalRingResidue_3 w f * isLocalRingResidue_3 w f' := by
  have h : w (f * f') ≤ 1 := by rw [map_mul]; exact mul_le_one₀ hf zero_le hf'
  rw [isLocalRingResidue_3, isLocalRingResidue_3, isLocalRingResidue_3, dif_pos h, dif_pos hf, dif_pos hf', ← map_mul]
  rfl

theorem iffDifPosIsLocalRing {f : F} (hf : w f ≤ 1) : isLocalRingResidue_3 w f = 0 ↔ w f < 1 := by
  rw [isLocalRingResidue_3, dif_pos hf, IsLocalRing.residue_eq_zero_iff, isLocalRingIff_10]

theorem valueEqZero_1154 : isLocalRingResidue_3 w 0 = 0 :=
  (iffDifPosIsLocalRing w (by simp)).mpr (by simp)

theorem yIdentity_53 (y : IsLocalRingResidueFieldCarrier w) : ∃ f, w f ≤ 1 ∧ isLocalRingResidue_3 w f = y := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨a, a.2, isLocalRingIdentity_14 w a⟩

theorem algebraMapEqIsLocalRing_4 (b : Valuation Ω ℝ≥0) (hb : ValuationCharCharZeroOffDiagData L b) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    (c : Ω) (l : L) (h : b (c - algebraMap L Ω l) < 1) :
    isLocalRingResidue_3 w (algebraMap Ω F c) = IsLocalRing.residue _ (valuationSubringInProof_92 b hb w hw l) := by
  have h1 : w (algebraMap Ω F c) ≤ 1 := by rw [hw]; exact hb.eRealLeDeg h
  rw [isLocalRingResidue_3, dif_pos h1, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, isLocalRingIff_10]
  change w (algebraMap Ω F c - algebraMap Ω F (algebraMap L Ω l)) < 1
  rw [← map_sub, hw]
  exact h

theorem aevalEqEval_64 (b : Valuation Ω ℝ≥0) (hb : ValuationCharCharZeroOffDiagData L b) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    (hP : ValuationCoeffGenIdentityOffDiagData L b) {z : F} (hz : w z ≤ 1) (P : Polynomial Ω) (p' : Polynomial L) (hr : InlConditionLamCondition b P p') :
    isLocalRingResidue_3 w (aeval z P) =
      eval₂ ((IsLocalRing.residue _).comp (valuationSubringInProof_92 b hb w hw)) (isLocalRingResidue_3 w z) p' := by
  have hc : ∀ k, w (algebraMap Ω F (P.coeff k)) ≤ 1 := fun k => by
    rw [hw]; exact (hP.coeff P k).trans (hP.size P p' hr).1
  have h1 : aeval z P = ((∑ k ∈ Finset.range (P.natDegree + 1),
      (⟨algebraMap Ω F (P.coeff k), hc k⟩ : w.valuationSubring) * (⟨z, hz⟩ : w.valuationSubring) ^ k :
        w.valuationSubring) : F) := by
    rw [aeval_eq_sum_range]
    simp [Algebra.smul_def]
  have hdegImpl : p'.natDegree < P.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_)
    have h0 := hr N
    rw [coeff_eq_zero_of_natDegree_lt hN, zero_sub, Valuation.map_neg] at h0
    by_contra hNeInProof
    rw [hb.const _ hNeInProof] at h0
    exact lt_irrefl _ h0
  rw [h1, isLocalRingIdentity_14, map_sum, eval₂_eq_sum_range' _ hdegImpl,
    show isLocalRingResidue_3 w z = IsLocalRing.residue _ ⟨z, hz⟩ from isLocalRingIdentity_14 w ⟨z, hz⟩]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, RingHom.comp_apply, ← isLocalRingIdentity_14 w ⟨_, hc k⟩]
  exact congrArg (· * _) (algebraMapEqIsLocalRing_4 w b hb hw _ _ (hr k))

variable {b : Valuation Ω ℝ≥0}

theorem oneBound_482 {z : F} (hw : ContinuousOnPtsCondition b w z) : w z ≤ 1 := by
  have := (hw 0).2
  rw [map_zero, sub_zero, map_zero, max_eq_left zero_le_one] at this
  exact this.le

theorem letIInProof_66 (hC : CardInjectiveSupportMonomialPrimes) (hP : ValuationCoeffGenIdentityOffDiagData L b) (errInProof_16 : ValuationConditionValuationCondition_3) (hb : ValuationCharCharZeroOffDiagData L b) [IrreducibleSubmoduleCondition Ω F]
    (z : F) (hw : ContinuousOnPtsCondition b w z) :
    letI := isLocalRingResidue_2 b hb w (fun c => (hw c).1)
    IrreducibleSubmoduleCondition L (IsLocalRingResidueFieldCarrier w) ∧ Transcendental L (isLocalRingResidue_3 w z) := by
  letI := isLocalRingResidue_2 b hb w (fun c => (hw c).1)
  have fIdentity : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hw c).1
  have hz := oneBound_482 w hw
  obtain ⟨hValuationSubring_13, hValuationSubring_11, hValuationSubring_12⟩ := errInProof_16 L Ω F b hb w z hw
  have halImpl : ∀ p' : Polynomial L, aeval (isLocalRingResidue_3 w z) p' =
      eval₂ ((IsLocalRing.residue _).comp (valuationSubringInProof_92 b hb w fIdentity)) (isLocalRingResidue_3 w z) p' := fun p' => rfl
  have htrImpl : Transcendental L (isLocalRingResidue_3 w z) := by
    intro halg
    obtain ⟨p', hHpDistinct, hp'⟩ := halg
    have hr := hP.lift p'
    have hs := hP.size _ _ hr
    have hg1 : genIdentity b (p'.map (algebraMap L Ω)) = 1 :=
      le_antisymm hs.1 (not_lt.mp fun h => hHpDistinct (hs.2.mpr h))
    have h1 := hValuationSubring_13 (p'.map (algebraMap L Ω))
    rw [hg1] at h1
    have h2 := aevalEqEval_64 w b hb fIdentity hP hz _ _ hr
    rw [← halImpl, hp'] at h2
    have h3 := (iffDifPosIsLocalRing w h1.le).mp h2
    rw [h1] at h3
    exact lt_irrefl _ h3
  have hnc : ∀ c : Ω, z ≠ algebraMap Ω F c := fun c h => hValuationSubring_11 (h ▸ isAlgebraic_algebraMap c)
  haveI hfin : FiniteDimensional Ω⟮z⟯ F := (hC.sumMax Ω F z hnc).1
  have hind : ∀ s : Finset (IsLocalRingResidueFieldCarrier w),
      LinearIndependent L⟮isLocalRingResidue_3 w z⟯ (fun i : s => (i : IsLocalRingResidueFieldCarrier w)) → s.card ≤ finrank Ω⟮z⟯ F := by
    intro s hs
    choose Y hHahnSeriesIdentity hOneIdentity_12 using fun y : s => yIdentity_53 w (y : IsLocalRingResidueFieldCarrier w)
    suffices hli : LinearIndependent Ω⟮z⟯ Y by
      have := hli.fintype_card_le_finrank
      simpa using this
    rw [Fintype.linearIndependent_iff]
    intro g hg j0Impl
    by_contra hj0
    haveI : Nonempty s := ⟨j0Impl⟩
    obtain ⟨p, q, hq, hpq⟩ := hValuationSubring_12 s g
    have hsum : ∑ j, aeval z (p j) * Y j = 0 := by
      have : ∑ j, aeval z (p j) * Y j = aeval z q * ∑ j, g j • Y j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← (hpq j).2, Algebra.smul_def]
        simp only [IntermediateField.algebraMap_apply]
        ring
      rw [this, hg, mul_zero]
    have hp0 : p j0Impl ≠ 0 := by
      intro h
      apply hj0
      have := (hpq j0Impl).1
      rw [h, (hP.zero 0).mpr rfl] at this
      exact_mod_cast (Valuation.zero_iff w).mp this
    obtain ⟨j1Impl, hj1⟩ := Finite.exists_max fun j => genIdentity b (p j)
    obtain ⟨k, hk⟩ := hP.hitImpl (p j1Impl)
    have hc0 : (p j1Impl).coeff k ≠ 0 := by
      intro h0
      apply hp0
      rw [← hP.zero]
      refine le_antisymm ?_ zero_le
      calc genIdentity b (p j0Impl) ≤ genIdentity b (p j1Impl) := hj1 j0Impl
        _ = 0 := by rw [hk, h0, map_zero]
    have hbc : b ((p j1Impl).coeff k) ≠ 0 := (Valuation.ne_zero_iff b).mpr hc0
    let P : s → Polynomial Ω := fun j => C ((p j1Impl).coeff k)⁻¹ * p j
    have hgPImpl : ∀ j, genIdentity b (P j) = (b ((p j1Impl).coeff k))⁻¹ * genIdentity b (p j) := fun j => by
      rw [hP.mul, hP.const, map_inv₀]
    have hP1 : ∀ j, genIdentity b (P j) ≤ 1 := fun j => by
      rw [hgPImpl]
      calc (b ((p j1Impl).coeff k))⁻¹ * genIdentity b (p j) ≤ (b ((p j1Impl).coeff k))⁻¹ * b ((p j1Impl).coeff k) := by
            gcongr; rw [← hk]; exact hj1 j
        _ = 1 := inv_mul_cancel₀ hbc
    have hGenIdentityEqInvMulCancel : genIdentity b (P j1Impl) = 1 := by rw [hgPImpl, ← hk, inv_mul_cancel₀ (by rwa [hk])]
    choose p' hp' using fun j => hP.red (P j) (hP1 j)
    have hHP_4 : p' j1Impl ≠ 0 := fun h => by
      have := (hP.size _ _ (hp' j1Impl)).2.mp h
      rw [hGenIdentityEqInvMulCancel] at this
      exact lt_irrefl _ this
    have hsum' : ∑ j, aeval z (P j) * Y j = 0 := by
      have : ∀ j, aeval z (P j) * Y j = algebraMap Ω F ((p j1Impl).coeff k)⁻¹ * (aeval z (p j) * Y j) :=
        fun j => by simp only [P, map_mul, aeval_C]; ring
      simp_rw [this, ← Finset.mul_sum, hsum, mul_zero]
    have hwP : ∀ j, w (aeval z (P j)) ≤ 1 := fun j => by rw [hValuationSubring_13]; exact hP1 j
    have hred : ∑ j, eval₂ ((IsLocalRing.residue _).comp (valuationSubringInProof_92 b hb w fIdentity)) (isLocalRingResidue_3 w z) (p' j) *
        (j : IsLocalRingResidueFieldCarrier w) = 0 := by
      have e1 : ∑ j, aeval z (P j) * Y j = ((∑ j, (⟨aeval z (P j), hwP j⟩ : w.valuationSubring) *
          (⟨Y j, hHahnSeriesIdentity j⟩ : w.valuationSubring) : w.valuationSubring) : F) := by simp
      have e2 := congrArg (isLocalRingResidue_3 w) hsum'
      rw [e1, isLocalRingIdentity_14, map_sum, valueEqZero_1154] at e2
      rw [← e2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← isLocalRingIdentity_14 w ⟨aeval z (P j), hwP j⟩, ← isLocalRingIdentity_14 w ⟨Y j, hHahnSeriesIdentity j⟩]
      exact congrArg₂ (· * ·) (aevalEqEval_64 w b hb fIdentity hP hz _ _ (hp' j)).symm (hOneIdentity_12 j).symm
    rw [Fintype.linearIndependent_iff] at hs
    have h0 := hs (fun j => aeval (AdjoinSimple.gen L (isLocalRingResidue_3 w z)) (p' j)) (by
      rw [← hred]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
      rfl) j1Impl
    apply htrImpl
    refine ⟨p' j1Impl, hHP_4, ?_⟩
    have := congrArg (algebraMap L⟮isLocalRingResidue_3 w z⟯ (IsLocalRingResidueFieldCarrier w)) h0
    rwa [map_zero, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen] at this
  have hrank : Module.rank L⟮isLocalRingResidue_3 w z⟯ (IsLocalRingResidueFieldCarrier w) ≤ finrank Ω⟮z⟯ F := rank_le hind
  haveI : FiniteDimensional L⟮isLocalRingResidue_3 w z⟯ (IsLocalRingResidueFieldCarrier w) :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt Cardinal.natCast_lt_aleph0)
  exact ⟨⟨hb.isAlgClosedInProof_2, hb.char, ⟨_, htrImpl, inferInstance⟩⟩, htrImpl⟩

theorem letIInProof_34 (hC : CardInjectiveSupportMonomialPrimes) (hP : ValuationCoeffGenIdentityOffDiagData L b) (errInProof_16 : ValuationConditionValuationCondition_3) (hb : ValuationCharCharZeroOffDiagData L b) [IrreducibleSubmoduleCondition Ω F]
    (z : F) (hw : ContinuousOnPtsCondition b w z) :
    letI := isLocalRingResidue_2 b hb w (fun c => (hw c).1)
    ∃ D : Derivation L (IsLocalRingResidueFieldCarrier w) (IsLocalRingResidueFieldCarrier w), D (isLocalRingResidue_3 w z) = 1 := by
  letI := isLocalRingResidue_2 b hb w (fun c => (hw c).1)
  obtain ⟨hInjBound, htrImpl⟩ := letIInProof_66 w hC hP errInProof_16 hb z hw
  exact hC.frameCondition L (IsLocalRingResidueFieldCarrier w) (isLocalRingResidue_3 w z) fun c h => htrImpl (h ▸ isAlgebraic_algebraMap c)

noncomputable def frameInProof_78 (hC : CardInjectiveSupportMonomialPrimes) (hP : ValuationCoeffGenIdentityOffDiagData L b) (errInProof_16 : ValuationConditionValuationCondition_3) (hb : ValuationCharCharZeroOffDiagData L b) [IrreducibleSubmoduleCondition Ω F]
    (z : F) (hw : ContinuousOnPtsCondition b w z) : @Frame L (IsLocalRingResidueFieldCarrier w) _ _ (isLocalRingResidue_2 b hb w (fun c => (hw c).1)) :=
  letI := isLocalRingResidue_2 b hb w (fun c => (hw c).1)
  ⟨isLocalRingResidue_3 w z, Classical.choose (letIInProof_34 w hC hP errInProof_16 hb z hw),
    Classical.choose_spec (letIInProof_34 w hC hP errInProof_16 hb z hw)⟩

end

theorem fIdentityAlgebraMap : SchemeSettingIsCMConditionCondition := by
  intro hC hP hIMembership errInProof_16 L Ω F _ _ _ _ _ b hb _ ι _ _ v z hinj hg
  have hPK := hP L Ω b hb
  have fIdentity : ∀ i c, v i (algebraMap Ω F c) = b c := fun i c => (hg i c).1
  let S : FintFieldAlgRedData L :=
    { ι := ι
      K := fun i => IsLocalRingResidueFieldCarrier (v i)
      alg := fun i => isLocalRingResidue_2 b hb (v i) (fun c => (hg i c).1)
      aevalEqAlgebraMap := fun i => (letIInProof_66 (v i) hC hPK errInProof_16 hb (z i) (hg i)).1
      X := fun i => frameInProof_78 (v i) hC hPK errInProof_16 hb (z i) (hg i)
      topInProof := id
      pos := inferInstance
      hTopIdentity := fun _ => rfl
      fin := by simp
      other := fun β h => (h rfl).elim }
  refine ⟨S, ⟨v, fun i => isLocalRingResidue_3 (v i), z⟩, Equiv.refl ι, ?_, fun i => ⟨rfl, rfl⟩⟩
  exact
    { ext := fIdentity
      inj := hinj
      polynomialIdentityIdentity_2 := fun i f f' hf hf' => addIdentity_887 (v i) hf hf'
      polynomialIdentityIdentity := fun i f f' hf hf' => mulIdentity_1311 (v i) hf hf'
      polynomialIdentityEqAlgebraMap := fun i c => isLocalRingIdentity_14 (v i) (valuationSubringInProof_92 b hb (v i) (fIdentity i) c)
      polynomialIdentityEqZero := fun i f hf => iffDifPosIsLocalRing (v i) hf
      hRedEqY := fun i y => yIdentity_53 (v i) y
      frame := fun i => ⟨oneBound_482 (v i) (hg i), rfl⟩ }

end Arithmetic.FunctionFieldCurves.NodalReduction
