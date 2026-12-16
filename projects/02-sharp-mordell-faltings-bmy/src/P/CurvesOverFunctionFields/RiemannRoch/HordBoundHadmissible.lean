import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace FixNegEqNegOneMulTheory

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

private theorem pEqQ_2 {P P' : PlaceImpl k E} (h : P.R = P'.R) : P = P' := by
  cases P; cases P'; cases h; rfl

private noncomputable abbrev mulActionPlace : MulAction (E ≃ₐ[F] E) (PlaceImpl k E) where
  smul σ Q := Q.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ)
  one_smul Q := pEqQ_2 <| by
    ext x
    exact Iff.rfl
  mul_smul σ τ Q := pEqQ_2 <| by
    ext x
    exact Iff.rfl

attribute [local instance] mulActionPlace

private theorem belowInProof_2 [FiniteDimensional F E] (σ : E ≃ₐ[F] E) (Q : PlaceImpl k E) :
    (σ • Q).finitePlaceEqFinrank F = Q.finitePlaceEqFinrank F := pEqQ_2 <| by
  ext a
  change algebraMap F E a ∈ Q.R.comap _ ↔ algebraMap F E a ∈ Q.R
  simp [CommAlgebraMapNeTopData.toRingEquivRingEquiv]

private theorem valuationIdentityIdentity_51 (hTO : PlaceInjectiveIdentityCondition) [IrreducibleSubmoduleCondition k E] (σ : E ≃ₐ[F] E) (Q : PlaceImpl k E)
    (f : E) : (σ • Q).valuationIdentity (σ f) = Q.valuationIdentity f :=
  (hTO k E E (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ) Q f).1

private theorem unfoldPlaceEq_2 (hTO : PlaceInjectiveIdentityCondition) [IrreducibleSubmoduleCondition k E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (Q : PlaceImpl k E) : (σ • Q).hasDerivAtEqEta F = Q.hasDerivAtEqEta F := by
  unfold PlaceImpl.hasDerivAtEqEta
  rw [belowInProof_2]
  have h := valuationIdentityIdentity_51 hTO σ Q (algebraMap F E (Q.finitePlaceEqFinrank F).aevalIff_4)
  rw [AlgEquiv.commutes] at h
  rw [h]

private theorem cardIdentity_199 (hGT : FiniteDimensionalIsGaloisCondition) (hSR : FiniteDimensionalPlaceCondition_2) (hTO : PlaceInjectiveIdentityCondition)
    [FiniteDimensional F E] [IsGalois F E] [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k E] (Q : PlaceImpl k E) :
    Nat.card (MulAction.stabilizer (E ≃ₐ[F] E) Q) = Q.hasDerivAtEqEta F := by
  obtain ⟨S, hS, hsum⟩ := hSR k F E (Q.finitePlaceEqFinrank F)
  have isDedekindDomainHeightOneSpectrum_8 : ∀ Q' ∈ S, Q'.hasDerivAtEqEta F = Q.hasDerivAtEqEta F := by
    intro Q' hQ'
    obtain ⟨σ, rfl⟩ := hGT k F E Q Q' ((hS Q').2 hQ').symm
    exact unfoldPlaceEq_2 hTO σ Q
  rw [Finset.sum_congr rfl isDedekindDomainHeightOneSpectrum_8, Finset.sum_const, smul_eq_mul] at hsum
  have hColMembership : MulAction.orbit (E ≃ₐ[F] E) Q = (S : Set (PlaceImpl k E)) := by
    ext Q'
    simp only [MulAction.mem_orbit_iff, Finset.mem_coe, ← hS]
    constructor
    · rintro ⟨σ, rfl⟩
      exact belowInProof_2 σ Q
    · intro h
      exact hGT k F E Q Q' h.symm
  have hidx := MulAction.index_stabilizer (E ≃ₐ[F] E) Q
  rw [hColMembership, Set.ncard_coe_finset] at hidx
  have hmul := (MulAction.stabilizer (E ≃ₐ[F] E) Q).card_mul_index
  rw [hidx, IsGalois.card_aut_eq_finrank, ← hsum, mul_comm (S.card)] at hmul
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨Q, (hS Q).1 rfl⟩
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private theorem valuationEqWithZero (Q : PlaceImpl k E) : Q.valuationIdentity 0 = 0 := by
  have hsetImpl : {n : ℕ | ∃ h : (0 : E) ∈ Q.R, (⟨0, h⟩ : Q.R) ∈ (IsLocalRing.maximalIdeal Q.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨Q.R.zero_mem, Submodule.zero_mem _⟩
  unfold PlaceImpl.valuationIdentity PlaceImpl.sSupIsLocalRing
  split_ifs with h0
  · rw [hsetImpl, Nat.sSup_of_not_bddAbove not_bddAbove_univ, Nat.cast_zero]
  · exact absurd Q.R.zero_mem h0

section FiniteDimensionalSubalgebraCondition

variable (fixInProof_3 : PlaceValuationIdentityCondition_2) (placeCondition_9 : PlaceCondition) (hordBound_2 : PlaceValuationIdentityCondition_3) [IrreducibleSubmoduleCondition k E] (Q : PlaceImpl k E)
include fixInProof_3 hordBound_2

omit fixInProof_3 in
private theorem valuationIdentityIffExp : Q.valuationIdentity (1 : E) = 0 := by
  simpa using hordBound_2 k E Q 1 one_ne_zero

private theorem orderIdentity {a : E} (ha : a ≠ 0) : Q.valuationIdentity a⁻¹ = -Q.valuationIdentity a := by
  have h := fixInProof_3 k E Q a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valuationIdentityIffExp hordBound_2] at h
  omega

private theorem unfoldMapNeg {n : ℤ} {a : E} (h : Q.oneLeFinrank n a) : Q.oneLeFinrank n (-a) := by
  unfold PlaceImpl.oneLeFinrank at *
  by_cases ha : a = 0
  · left
    simp [ha]
  right
  have hm1 : Q.valuationIdentity (-1 : E) = 0 := by simpa using hordBound_2 k E Q (-1) (by norm_num)
  rw [neg_eq_neg_one_mul, fixInProof_3 k E Q _ _ (by norm_num) ha, hm1, zero_add]
  exact h.resolve_left ha

include placeCondition_9 in
private theorem subEqAddNeg {n : ℤ} {a b : E} (ha : Q.oneLeFinrank n a) (hb : Q.oneLeFinrank n b) : Q.oneLeFinrank n (a - b) := by
  rw [sub_eq_add_neg]
  exact placeCondition_9 k E Q n a (-b) ha (unfoldMapNeg fixInProof_3 hordBound_2 Q hb)

omit hordBound_2 in
private theorem algebraMapInProof_3 {m n : ℤ} {a b : E} (ha : Q.oneLeFinrank m a) (hb : Q.oneLeFinrank n b) :
    Q.oneLeFinrank (m + n) (a * b) := by
  unfold PlaceImpl.oneLeFinrank at *
  by_cases a0 : a = 0
  · left
    simp [a0]
  by_cases b0Impl : b = 0
  · left
    simp [b0Impl]
  right
  rw [fixInProof_3 k E Q a b a0 b0Impl]
  have := ha.resolve_left a0
  have := hb.resolve_left b0Impl
  omega

omit fixInProof_3 hordBound_2 [IrreducibleSubmoduleCondition k E] in
private theorem leTransInProof {m n : ℤ} {a : E} (hmn : m ≤ n) (h : Q.oneLeFinrank n a) : Q.oneLeFinrank m a := by
  unfold PlaceImpl.oneLeFinrank at *
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hmn.trans h)

omit fixInProof_3 hordBound_2 [IrreducibleSubmoduleCondition k E] in
private theorem dEqZero_32 {d : E} (h : ∀ j : ℕ, Q.oneLeFinrank j d) : d = 0 := by
  by_contra hd
  have h1 := (h ((Q.valuationIdentity d).toNat + 1)).resolve_left hd
  have h2 := Int.self_le_toNat (Q.valuationIdentity d)
  push_cast at h1
  omega

include placeCondition_9 in
private theorem addNeValuationIdentity_7 {a b : E} (ha : Q.valuationIdentity a = 1) (a0 : a ≠ 0) (hb : Q.oneLeFinrank 2 b) :
    a + b ≠ 0 ∧ Q.valuationIdentity (a + b) = 1 := by
  have hnot : ¬ Q.oneLeFinrank 2 (a + b) := by
    intro h
    have h' : Q.oneLeFinrank 2 a := by simpa using subEqAddNeg fixInProof_3 placeCondition_9 hordBound_2 Q h hb
    have := h'.resolve_left a0
    omega
  have hab : a + b ≠ 0 := fun h => hnot (Or.inl h)
  have h1 : Q.oneLeFinrank 1 (a + b) :=
    placeCondition_9 k E Q 1 a b (Or.inr ha.ge) (leTransInProof Q (by norm_num) hb)
  refine ⟨hab, ?_⟩
  have := h1.resolve_left hab
  have : ¬ 2 ≤ Q.valuationIdentity (a + b) := fun h => hnot (Or.inr h)
  omega

end FiniteDimensionalSubalgebraCondition

section Fix

variable (hTO : PlaceInjectiveIdentityCondition) (fixInProof_3 : PlaceValuationIdentityCondition_2) (placeCondition_9 : PlaceCondition) (hordBound_2 : PlaceValuationIdentityCondition_3) (hadmissible : PlaceAlgebraMapCondition)
  [IrreducibleSubmoduleCondition k E] (Q : PlaceImpl k E)

include hTO in
private theorem valuationIdentityIdentity_80 {σ : E ≃ₐ[F] E} (hσ : σ • Q = Q) (f : E) : Q.valuationIdentity (σ f) = Q.valuationIdentity f := by
  have h := valuationIdentityIdentity_51 hTO σ Q f
  rwa [hσ] at h

include hTO in
private theorem unfoldPlace_2 {σ : E ≃ₐ[F] E} (hσ : σ • Q = Q) {n : ℤ} {a : E} (h : Q.oneLeFinrank n a) :
    Q.oneLeFinrank n (σ a) := by
  unfold PlaceImpl.oneLeFinrank at *
  rcases h with h | h
  · left
    simp [h]
  · right
    rwa [valuationIdentityIdentity_80 hTO Q hσ]

include hTO fixInProof_3 placeCondition_9 hordBound_2 hadmissible in
private theorem oneIdentity_476 [FiniteDimensional F E] (z : E) (hz : Q.valuationIdentity z = 1)
    (ρ : E ≃ₐ[F] E) (hρ : ρ • Q = Q) (h2 : Q.oneLeFinrank 2 (ρ z - z)) : ρ = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [valuationEqWithZero] at hz
    exact zero_ne_one hz
  have hpowImpl : ∀ n : ℕ, (ρ ^ n) • Q = Q ∧ Q.oneLeFinrank 2 ((ρ ^ n) z - z) := by
    intro n
    induction n with
    | zero => exact ⟨one_smul _ Q, Or.inl (by simp)⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ', mul_smul, ih.1, hρ], ?_⟩
      have he : (ρ ^ (n + 1)) z - z = ρ ((ρ ^ n) z - z) + (ρ z - z) := by
        rw [pow_succ', AlgEquiv.mul_apply, map_sub]
        ring
      rw [he]
      exact placeCondition_9 k E Q 2 _ _ (unfoldPlace_2 hTO Q hρ ih.2) h2
  set m := orderOf ρ with hm
  have hm0 : 0 < m := orderOf_pos ρ
  set w := ∑ n ∈ Finset.range m, (ρ ^ n) z with hw
  have hAevalGt_3 : ρ w = w := by
    have h1 := Finset.sum_range_succ' (fun n => (ρ ^ n) z) m
    rw [Finset.sum_range_succ, pow_orderOf_eq_one, pow_zero] at h1
    rw [hw, map_sum]
    simp only [← AlgEquiv.mul_apply, ← pow_succ']
    exact (add_right_cancel h1).symm
  have hwz : w = algebraMap k E (m : k) * z + ∑ n ∈ Finset.range m, ((ρ ^ n) z - z) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, map_natCast, nsmul_eq_mul,
      hw]
    ring
  have hmkImpl : (m : k) ≠ 0 := by
    have := (inferInstance : IrreducibleSubmoduleCondition k E).charZeroInProof
    exact_mod_cast hm0.ne'
  have mulRightInProof : Q.valuationIdentity (algebraMap k E (m : k) * z) = 1 := by
    rw [fixInProof_3 k E Q _ _ ((map_ne_zero _).mpr hmkImpl) z0, hordBound_2 k E Q _ hmkImpl, hz, zero_add]
  have hsum : Q.oneLeFinrank 2 (∑ n ∈ Finset.range m, ((ρ ^ n) z - z)) :=
    Finset.sum_induction _ (Q.oneLeFinrank 2) (fun a b ha hb => placeCondition_9 k E Q 2 a b ha hb) (Or.inl rfl)
      (fun n _ => (hpowImpl n).2)
  obtain ⟨finsuppStrictBound, hw1⟩ := addNeValuationIdentity_7 fixInProof_3 placeCondition_9 hordBound_2 Q mulRightInProof
    (mul_ne_zero ((map_ne_zero _).mpr hmkImpl) z0) hsum
  rw [← hwz] at finsuppStrictBound hw1
  have hconst : ∀ c : k, ρ (algebraMap k E c) = algebraMap k E c := fun c => by
    rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]
  have hstepImpl : ∀ j : ℕ, ∀ f : E, Q.oneLeFinrank 0 f → Q.oneLeFinrank j (ρ f - f) := by
    intro j
    induction j with
    | zero =>
      intro f hf
      simpa using subEqAddNeg fixInProof_3 placeCondition_9 hordBound_2 Q (unfoldPlace_2 hTO Q hρ hf) hf
    | succ j ih =>
      intro f hf
      have hc := hadmissible k E Q f hf
      obtain ⟨f1, hf1⟩ : ∃ f1, f1 = (f - algebraMap k E (Q.val f)) / w := ⟨_, rfl⟩
      have hfe : f = algebraMap k E (Q.val f) + w * f1 := by
        rw [hf1, mul_div_cancel₀ _ finsuppStrictBound]
        ring
      have hByIdentity_625 : Q.oneLeFinrank 0 f1 := by
        have hwi : Q.oneLeFinrank (-1) w⁻¹ := Or.inr (by rw [orderIdentity fixInProof_3 hordBound_2 Q finsuppStrictBound, hw1])
        have := algebraMapInProof_3 fixInProof_3 Q hc hwi
        rw [hf1, div_eq_mul_inv]
        simpa using this
      have key : ρ f - f = w * (ρ f1 - f1) := by
        rw [hfe, map_add, map_mul, hAevalGt_3, hconst]
        ring
      rw [key]
      have := algebraMapInProof_3 fixInProof_3 Q (Or.inr hw1.ge : Q.oneLeFinrank 1 w) (ih f1 hByIdentity_625)
      push_cast
      rwa [add_comm]
  have hfix : ∀ f : E, Q.oneLeFinrank 0 f → ρ f = f := fun f hf =>
    sub_eq_zero.mp (dEqZero_32 Q fun j => hstepImpl j f hf)
  ext f
  rw [AlgEquiv.one_apply]
  by_cases hf : Q.oneLeFinrank 0 f
  · exact hfix f hf
  have pairIdentity : f ≠ 0 := fun h => hf (Or.inl h)
  have hfi : Q.oneLeFinrank 0 f⁻¹ := by
    right
    have : Q.valuationIdentity f < 0 := by
      by_contra h
      exact hf (Or.inr (not_lt.mp h))
    rw [orderIdentity fixInProof_3 hordBound_2 Q pairIdentity]
    omega
  have := hfix f⁻¹ hfi
  rwa [map_inv₀, inv_inj] at this

include hTO fixInProof_3 placeCondition_9 hordBound_2 hadmissible in
private theorem zeroNeOneInvSmulEqIffEq [FiniteDimensional F E] (z : E) (hz : Q.valuationIdentity z = 1)
    (σ τ : E ≃ₐ[F] E) (hσ : σ • Q = Q) (hτ : τ • Q = Q)
    (hvImpl : Q.val (σ z / z) = Q.val (τ z / z)) : σ = τ := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [valuationEqWithZero] at hz
    exact zero_ne_one hz
  have hτi : τ⁻¹ • Q = Q := by rw [inv_smul_eq_iff, hτ]
  have hρ : (τ⁻¹ * σ) • Q = Q := by rw [mul_smul, hσ, hτi]
  have hunit : ∀ {φ : E ≃ₐ[F] E}, φ • Q = Q → Q.oneLeFinrank 0 (φ z / z) := by
    intro φ hφ
    right
    have toOverBaseChange : φ z ≠ 0 := (map_ne_zero φ).mpr z0
    rw [div_eq_mul_inv, fixInProof_3 k E Q _ _ toOverBaseChange (inv_ne_zero z0), orderIdentity fixInProof_3 hordBound_2 Q z0,
      valuationIdentityIdentity_80 hTO Q hφ, hz]
    norm_num
  have hu := hadmissible k E Q _ (hunit hσ)
  have hv' := hadmissible k E Q _ (hunit hτ)
  rw [hvImpl] at hu
  have hd : Q.oneLeFinrank 1 (σ z / z - τ z / z) := by
    have := subEqAddNeg fixInProof_3 placeCondition_9 hordBound_2 Q hu hv'
    simpa using this
  have h2 : Q.oneLeFinrank 2 (σ z - τ z) := by
    have := algebraMapInProof_3 fixInProof_3 Q (Or.inr hz.ge : Q.oneLeFinrank 1 z) hd
    have he : z * (σ z / z - τ z / z) = σ z - τ z := by
      field_simp
    rw [he] at this
    simpa using this
  have h2' : Q.oneLeFinrank 2 ((τ⁻¹ * σ) z - z) := by
    have := unfoldPlace_2 hTO Q hτi h2
    rwa [map_sub, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply] at this
  have := oneIdentity_476 hTO fixInProof_3 placeCondition_9 hordBound_2 hadmissible Q z hz (τ⁻¹ * σ) hρ h2'
  exact (inv_mul_eq_one.mp this).symm

end Fix

end FixNegEqNegOneMulTheory

theorem hordBoundHadmissible : PlaceConditionCondition_36 := by
  intro hGT hSR _ hTO _ _ _ fixInProof_3 placeCondition_9 hordBound_2 _ hadmissible k F E _ _ _ _ _ _ _ _ _ _ _ Q z hz
  exact ⟨FixNegEqNegOneMulTheory.cardIdentity_199 hGT hSR hTO Q, fun σ τ hσ hτ hvImpl =>
    FixNegEqNegOneMulTheory.zeroNeOneInvSmulEqIffEq hTO fixInProof_3 placeCondition_9 hordBound_2 hadmissible Q z hz σ τ hσ hτ hvImpl⟩

end Arithmetic.FunctionFieldCurves
