import P.ArithmeticMiyaokaYau.SlopeInequalities.FormInfFinDimData

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

namespace finrankDimPowIff

variable {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]

omit [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] in
theorem mulIdentity_59 (n : ℤ) (D : EqnLocallyOpensToBaseData AlgebraicClosureCarrier K) : (n • D).asIdealEqP = n * D.asIdealEqP := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  rw [Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.mul_sum]
  rfl

omit [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] in
theorem valuationIdentityEqZero_15 (P : PlaceImpl AlgebraicClosureCarrier K) : P.valuationIdentity 0 = 0 := by
  have h : {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.sSupIsLocalRing 0 = 0 := by
    unfold PlaceImpl.sSupIsLocalRing
    rw [h]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [PlaceImpl.valuationIdentity, P.R.zero_mem, h0]

theorem valuationIdentityEqZero_7 (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl AlgebraicClosureCarrier K) : P.valuationIdentity 1 = 0 := by
  have := L.unfoldVAdd AlgebraicClosureCarrier K P 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  omega

theorem valuationIdentityIdentity_19 (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl AlgebraicClosureCarrier K) (a : K) (ha : a ≠ 0) (i : ℕ) :
    P.valuationIdentity (a ^ i) = i * P.valuationIdentity a := by
  induction i with
  | zero => simp [valuationIdentityEqZero_7 L P]
  | succ i ih =>
    rw [pow_succ, L.unfoldVAdd AlgebraicClosureCarrier K P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem derivWeierstrassPNeZero (L : CardInjectiveSupportMonomialPrimes) (X : Frame AlgebraicClosureCarrier K) (P : PlaceImpl AlgebraicClosureCarrier K) (z : K)
    (hz : P.valuationIdentity z = 1) : X.D z ≠ 0 := by
  intro h0
  have hc : ∀ c : AlgebraicClosureCarrier, z ≠ algebraMap AlgebraicClosureCarrier K c := by
    intro c hc
    by_cases h : c = 0
    · rw [hc, h, map_zero, valuationIdentityEqZero_15] at hz
      exact absurd hz (by norm_num)
    · rw [hc, L.ratFunc AlgebraicClosureCarrier K P c h] at hz
      exact absurd hz (by norm_num)
  obtain ⟨D, hD⟩ := L.frameCondition AlgebraicClosureCarrier K z hc
  have h1 := L.derivationCondition AlgebraicClosureCarrier K D X.D z hD
  rw [h0, zero_smul] at h1
  have h2 : X.D X.x = 0 := by rw [h1]; exact Derivation.zero_apply _
  exact one_ne_zero (X.hD.symm.trans h2)

theorem algebraMapIdentity_122 (L : CardInjectiveSupportMonomialPrimes) (X Y : Frame AlgebraicClosureCarrier K) (u : K) :
    Y.D u = Y.D X.x * X.D u := by
  have h := L.derivationCondition AlgebraicClosureCarrier K X.D Y.D X.x X.hD
  rw [DFunLike.congr_fun h u, Derivation.smul_apply, smul_eq_mul]

theorem cNeZero (L : CardInjectiveSupportMonomialPrimes) (X Y : Frame AlgebraicClosureCarrier K) : Y.D X.x ≠ 0 := by
  intro h0
  have h := algebraMapIdentity_122 L X Y Y.x
  rw [h0, zero_mul, Y.hD] at h
  exact one_ne_zero h

theorem valuationIdentityIdentity_5 (L : CardInjectiveSupportMonomialPrimes) (X Y : Frame AlgebraicClosureCarrier K) (P : PlaceImpl AlgebraicClosureCarrier K) :
    Y.K P = X.K P - P.valuationIdentity (Y.D X.x) := by
  obtain ⟨z, hz⟩ := L.ratFunc_3 AlgebraicClosureCarrier K P
  rw [L.ratFunc_9 AlgebraicClosureCarrier K Y P z hz, L.ratFunc_9 AlgebraicClosureCarrier K X P z hz, algebraMapIdentity_122 L X Y z,
    L.unfoldVAdd AlgebraicClosureCarrier K P _ _ (cNeZero L X Y) (derivWeierstrassPNeZero L X P z hz)]
  ring

theorem coeffIff_2 (L : CardInjectiveSupportMonomialPrimes) (X : Frame AlgebraicClosureCarrier K) (w : ℤ) (φ : K) :
    φ ∈ X.R w 0 ↔ ∀ P : PlaceImpl AlgebraicClosureCarrier K, φ = 0 ∨ -(w * X.K P) ≤ P.valuationIdentity φ := by
  show φ ∈ pImpl AlgebraicClosureCarrier (w • X.K + 0) ↔ _
  rw [L.placeCondition]
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, PlaceImpl.oneLeFinrank]

theorem comapLinearMap (L : CardInjectiveSupportMonomialPrimes) (X : Frame AlgebraicClosureCarrier K) (w i : ℕ) (φ : K) (h : φ ∈ X.R w 0) :
    φ ^ i ∈ X.R (w * i : ℕ) 0 := by
  rw [coeffIff_2 L] at h ⊢
  intro P
  rcases i.eq_zero_or_pos with rfl | hi
  · right
    simp [valuationIdentityEqZero_7 L P]
  by_cases hφ : φ = 0
  · left
    rw [hφ]
    exact zero_pow hi.ne'
  rcases h P with h0 | h1
  · exact absurd h0 hφ
  right
  rw [valuationIdentityIdentity_19 L P φ hφ]
  push_cast
  have hi' : (0 : ℤ) ≤ i := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hi']

theorem powIff_6 (L : CardInjectiveSupportMonomialPrimes) (X Y : Frame AlgebraicClosureCarrier K) (w : ℕ) (φ : K) :
    φ ∈ X.R w 0 ↔ φ * Y.D X.x ^ w ∈ Y.R w 0 := by
  rw [coeffIff_2 L, coeffIff_2 L]
  apply forall_congr'
  intro P
  have ht := cNeZero L X Y
  by_cases hφ : φ = 0
  · simp [hφ]
  have h1 : φ * Y.D X.x ^ w ≠ 0 := mul_ne_zero hφ (pow_ne_zero _ ht)
  rw [L.unfoldVAdd AlgebraicClosureCarrier K P _ _ hφ (pow_ne_zero _ ht), valuationIdentityIdentity_19 L P _ ht, valuationIdentityIdentity_5 L X Y P]
  simp only [hφ, h1, false_or]
  constructor <;> intro h <;> linarith

theorem frameInProof_90 (L : CardInjectiveSupportMonomialPrimes) (X Y : Frame AlgebraicClosureCarrier K) (w : ℕ) (A : Set K) (φ : K)
    (h : ArithmeticCondition_73 X A w φ) : ArithmeticCondition_73 Y A w (φ * Y.D X.x ^ w) := by
  obtain ⟨c, hc, u, rfl⟩ := h
  refine ⟨c, hc, u, ?_⟩
  rw [algebraMapIdentity_122 L X Y u]
  ring

theorem mulMemSubmodule_17 (L : CardInjectiveSupportMonomialPrimes) (X Y : Frame AlgebraicClosureCarrier K) (w r : ℕ) (e : Fin r → K)
    (h : Submodule.span AlgebraicClosureCarrier (.range e) = X.R w 0) :
    Submodule.span AlgebraicClosureCarrier (.range fun j => e j * Y.D X.x ^ w) = Y.R w 0 := by
  have hr : Set.range (fun j => e j * Y.D X.x ^ w) =
      (LinearMap.mulRight AlgebraicClosureCarrier (Y.D X.x ^ w)) '' Set.range e := by
    rw [← Set.range_comp]
    congr 1
  rw [hr, Submodule.span_image, h]
  ext ψ
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact (powIff_6 L X Y w φ).1 hφ
  · intro hψ
    have ht := pow_ne_zero w (cNeZero L X Y)
    refine ⟨ψ / Y.D X.x ^ w, (powIff_6 L X Y w _).2 ?_, ?_⟩
    · rwa [div_mul_cancel₀ _ ht]
    · rw [LinearMap.mulRight_apply, div_mul_cancel₀ _ ht]

theorem finrankDim_2 (L : CardInjectiveSupportMonomialPrimes) (X : Frame AlgebraicClosureCarrier K) (g w : ℕ) (hg : genusImpl AlgebraicClosureCarrier K = g)
    (g2 : 2 ≤ g) (w2Impl : 2 ≤ w) :
    finrank AlgebraicClosureCarrier (X.R w 0) = dim g w ∧ ∀ e : Fin (dim g w) → K,
      Submodule.span AlgebraicClosureCarrier (.range e) = X.R w 0 → LinearIndependent AlgebraicClosureCarrier e := by
  have hw : (2 : ℤ) ≤ w := by exact_mod_cast w2Impl
  have hg2 : (2 : ℤ) ≤ g := by exact_mod_cast g2
  have hdegImpl : ((w : ℤ) • X.K + 0).asIdealEqP = w * (2 * (g : ℤ) - 2) := by
    rw [add_zero, mulIdentity_59, L.ratFunc_7 AlgebraicClosureCarrier K X, hg]
  have hlt : 2 * (genusImpl AlgebraicClosureCarrier K : ℤ) - 2 < ((w : ℤ) • X.K + 0).asIdealEqP := by
    rw [hdegImpl, hg]
    nlinarith
  have hfr := L.ratFunc_10 AlgebraicClosureCarrier K _ hlt
  rw [hdegImpl, hg] at hfr
  have hfin : finrank AlgebraicClosureCarrier (X.R w 0) = dim g w := by
    have : (finrank AlgebraicClosureCarrier (X.R w 0) : ℤ) = ((dim g w : ℕ) : ℤ) := by
      rw [show X.R (w : ℤ) 0 = pImpl AlgebraicClosureCarrier ((w : ℤ) • X.K + 0) from rfl, hfr]
      simp only [dim]
      push_cast [Nat.cast_sub (show 1 ≤ 2 * w by omega), Nat.cast_sub (show 1 ≤ g by omega)]
      ring
    exact_mod_cast this
  refine ⟨hfin, fun e he => ?_⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, he, hfin]

end finrankDimPowIff

theorem finrankDimPowIff : ArithmeticHyperbolicCondition_2 := by
  intro L K _ _ _ X
  refine ⟨fun g w hg g2 w2Impl => finrankDimPowIff.finrankDim_2 L X g w hg g2 w2Impl,
    fun w i φ hφ => finrankDimPowIff.comapLinearMap L X w i φ hφ, fun Y => ?_⟩
  exact ⟨finrankDimPowIff.cNeZero L X Y, fun u => finrankDimPowIff.algebraMapIdentity_122 L X Y u,
    fun w => ⟨fun φ => finrankDimPowIff.powIff_6 L X Y w φ,
      fun A φ h => finrankDimPowIff.frameInProof_90 L X Y w A φ h,
      fun r e h => finrankDimPowIff.mulMemSubmodule_17 L X Y w r e h⟩⟩

end Arithmetic.Parshin.PluricanonicalDegree
