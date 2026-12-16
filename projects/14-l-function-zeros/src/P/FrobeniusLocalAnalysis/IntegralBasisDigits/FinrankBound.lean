module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.GaloisPrimeEstimates.ModulusChanges.ModModOfDvd

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MeasurableSetBiUnionOneAddMulLePowTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : LocalResolutionData L)

theorem wlogLtOfLeOfNe {t t' : ℕ} (h : t ≠ t') {μ : ℝ} (h1 : μ ∈ E.g.tendstoGtElimDistinct t) (h2 : μ ∈ E.g.tendstoGtElimDistinct t') :
    False := by
  wlog hlt : t < t' generalizing t t'
  · exact this (Ne.symm h) h2 h1 (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h))
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at h1 h2
  have hη := E.g.hValuePos_2
  have hβ := E.g.hValuePos
  have hc : (t : ℝ) + 1 ≤ t' := by exact_mod_cast Nat.succ_le_of_lt hlt
  have : E.g.β * Real.exp ((t + 1) * E.g.η) ≤ E.g.β * Real.exp (t' * E.g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc hη.le)) hβ.le
  linarith [h1.2, h2.1]

theorem jIdentity_15 {i j j' : ℕ} (h : i ∈ E.framePre j) (h' : i ∈ E.framePre j') : j = j' := by
  simp only [LocalResolutionData.framePre, Finset.mem_Ico] at h h'
  have key : ∀ a b : ℕ, i ∈ Finset.Ico (a * E.N₁) ((a + 1) * E.N₁ - 1) → b * E.N₁ ≤ i → ¬ a < b := by
    intro a b ha hb hab
    rw [Finset.mem_Ico] at ha
    have h3 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ hab
    exact lt_irrefl i (lt_of_lt_of_le (lt_of_lt_of_le ha.2 (Nat.sub_le _ _)) (h3.trans hb))
  rcases lt_trichotomy j j' with hl | he | hg
  · exact absurd hl (key j j' (Finset.mem_Ico.2 h) h'.1)
  · exact he
  · exact absurd hg (key j' j (Finset.mem_Ico.2 h') h.1)

theorem framePreIff_2 {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.tendstoGtElimDistinct i) : μ ∈ E.framePre_2 j ↔ i ∈ E.framePre j := by
  simp only [LocalResolutionData.framePre_2, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    by_cases hti : t = i
    · exact hti ▸ ht
    · exact (wlogLtOfLeOfNe E hti hμt hμ).elim
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem localResolutionDataMemIUnion {j j' : ℕ} (h : j ≠ j') {μ : ℝ} (h1 : μ ∈ E.framePre_2 j) (h2 : μ ∈ E.framePre_2 j') :
    False := by
  simp only [LocalResolutionData.framePre_2, Set.mem_iUnion, exists_prop] at h1
  obtain ⟨t, ht, hμ⟩ := h1
  exact h (jIdentity_15 E ht ((framePreIff_2 E hμ).1 h2))

theorem measurableSetInProof_15 (j : ℕ) : MeasurableSet (E.framePre_2 j) :=
  Finset.measurableSet_biUnion _ fun t _ => by unfold TendstoFinsetSumCondition.tendstoGtElimDistinct; exact measurableSet_Ioc

theorem tStrictBound_2 {t j : ℕ} (ht : t ∈ E.framePre j) (hj : j < E.intermediateFieldAlgebraicClosure) : t < E.g.K := by
  simp only [LocalResolutionData.framePre, Finset.mem_Ico] at ht
  have h3 : (j + 1) * E.N₁ ≤ E.intermediateFieldAlgebraicClosure * E.N₁ := Nat.mul_le_mul_right _ hj
  rw [E.valuationIdentityIdentity_5, mul_comm]
  exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (Nat.sub_le _ _)) h3

theorem valueEqZero_113 {j j0Impl : ℕ} {μ : ℝ} (h0 : μ ∈ E.framePre_2 j0Impl) (hj : j ≠ j0Impl) :
    (E.framePre_2 j).indicator (1 : ℝ → ℝ≥0) μ = 0 :=
  Set.indicator_of_notMem (fun h => localResolutionDataMemIUnion E hj h h0) _

theorem unfoldLocalResolutionDataEq (v : PrimesResLargeErrData L) {τ : L ≃ₐ[ℚ] L} {k j0Impl : ℕ} {μ : ℝ} (hj0 : j0Impl < E.intermediateFieldAlgebraicClosure)
    (h0 : μ ∈ E.framePre_2 j0Impl) : E.coneAckMembershipNe v τ k μ = v τ j0Impl k := by
  unfold LocalResolutionData.coneAckMembershipNe
  rw [Finset.sum_eq_single j0Impl]
  · rw [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
  · intro j _ hj
    rw [valueEqZero_113 E h0 hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hj0) h

theorem valueEqZero_368 (v : PrimesResLargeErrData L) {τ : L ≃ₐ[ℚ] L} {k : ℕ} {μ : ℝ} (h : ∀ j < E.intermediateFieldAlgebraicClosure, μ ∉ E.framePre_2 j) :
    E.coneAckMembershipNe v τ k μ = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [Set.indicator_of_notMem (h j (Finset.mem_range.1 hj)), mul_zero]

theorem idealInclusionIdentity_20 (f : MvPolynomialSubringCondition L) {τ : L ≃ₐ[ℚ] L} {k j0Impl : ℕ} {μ : ℝ} (hj0 : j0Impl < E.intermediateFieldAlgebraicClosure)
    (h0 : μ ∈ E.framePre_2 j0Impl) : E.idealInclusion f τ k μ = if k < f τ j0Impl then 1 else 0 := by
  unfold LocalResolutionData.idealInclusion
  rw [Finset.sum_eq_single j0Impl]
  · by_cases hk : k < f τ j0Impl
    · rw [if_pos hk, if_pos hk, Set.indicator_of_mem h0, Pi.one_apply]
    · rw [if_neg hk, if_neg hk]
  · intro j _ hj
    by_cases hk : k < f τ j
    · rw [if_pos hk, valueEqZero_113 E h0 hj]
    · rw [if_neg hk]
  · intro h
    exact absurd (Finset.mem_range.2 hj0) h

theorem idealInclusionEqZero_2 (f : MvPolynomialSubringCondition L) {τ : L ≃ₐ[ℚ] L} {k : ℕ} {μ : ℝ} (h : ∀ j < E.intermediateFieldAlgebraicClosure, μ ∉ E.framePre_2 j) :
    E.idealInclusion f τ k μ = 0 :=
  Finset.sum_eq_zero fun j hj => by
    by_cases hk : k < f τ j
    · rw [if_pos hk, Set.indicator_of_notMem (h j (Finset.mem_range.1 hj))]
    · rw [if_neg hk]

theorem logMembership (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.intermediateFieldAlgebraicClosure) : E.logInProof_8 (τ, j) ∈ E.kernelInProof := by
  classical
  unfold LocalResolutionData.kernelInProof
  exact Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩)

open Classical in
theorem disjointUnionIdentity_2 (f : MvPolynomialSubringCondition L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.intermediateFieldAlgebraicClosure) (x : ℕ) :
    E.disjointUnionImpl (Function.update f τ (Function.update (f τ) j x)) + f τ j = E.disjointUnionImpl f + x := by
  have h1 : ∀ g : MvPolynomialSubringCondition L, E.disjointUnionImpl g = (∑ j' ∈ Finset.range E.intermediateFieldAlgebraicClosure, g τ j') +
      ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.intermediateFieldAlgebraicClosure, g τ' j' :=
    fun g => (Finset.add_sum_erase _ _ (Finset.mem_univ τ)).symm
  have h2 : ∀ φ : ℕ → ℕ, ∑ j' ∈ Finset.range E.intermediateFieldAlgebraicClosure, φ j' = φ j + ∑ j' ∈ (Finset.range E.intermediateFieldAlgebraicClosure).erase j, φ j' :=
    fun φ => (Finset.add_sum_erase _ _ (Finset.mem_range.2 hj)).symm
  rw [h1 (Function.update f τ (Function.update (f τ) j x)), h1 f,
    h2 (Function.update f τ (Function.update (f τ) j x) τ), h2 (f τ)]
  have e1 : ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.intermediateFieldAlgebraicClosure,
      Function.update f τ (Function.update (f τ) j x) τ' j' =
      ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.intermediateFieldAlgebraicClosure, f τ' j' :=
    Finset.sum_congr rfl fun τ' hτ' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hτ')]
  have e2 : ∑ j' ∈ (Finset.range E.intermediateFieldAlgebraicClosure).erase j, Function.update f τ (Function.update (f τ) j x) τ j' =
      ∑ j' ∈ (Finset.range E.intermediateFieldAlgebraicClosure).erase j, f τ j' :=
    Finset.sum_congr rfl fun j' hj' => by
      rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj')]
  rw [e1, e2, Function.update_self, Function.update_self]
  ring

theorem cardBound_117 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z / 4 := by
  have hc : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card E.w.D := by
    rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis E.w.b]
  have h5 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.mBound
  have hP : (5 : ℝ) ^ Fintype.card E.w.D ≤ E.Z :=
    (pow_le_pow_left₀ (by norm_num) h5 _).trans E.pow_le
  have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 4) (Fintype.card E.w.D)
  norm_num at hb
  rw [hc]
  linarith

theorem mulLeMulRightLe : (E.intermediateFieldAlgebraicClosure : ℝ) ≤ E.Z / 2 := by
  have h1 : 2 * E.intermediateFieldAlgebraicClosure ≤ E.g.K := by
    rw [E.valuationIdentityIdentity_5]
    exact Nat.mul_le_mul_right _ E.hLe_11
  have h2 : (2 * E.intermediateFieldAlgebraicClosure : ℝ) ≤ E.g.K := by exact_mod_cast h1
  linarith [E.monotoneLe_2]

theorem addBound_318 : (E.υ : ℝ) ≤ 1 + 2 * E.Z := by
  have hZ0 : (0 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have ncardInProof_6 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.mBound
  have hPosOfMulPosRightIdentity : (0 : ℝ) < E.P := by linarith
  have hLogLeS : 1 ≤ Real.log E.P := by
    rw [Real.le_log_iff_exp_le hPosOfMulPosRightIdentity]
    have := Real.exp_one_lt_d9
    linarith
  have hpowImpl : (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.hPowBound_21
  have hpos : 0 < (E.P : ℝ) ^ E.υ := pow_pos hPosOfMulPosRightIdentity _
  have hlo : E.sc.lo ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpowImpl
    linarith
  have hl := Real.log_le_log hpos hpowImpl
  rw [Real.log_pow, Real.log_mul hPosOfMulPosRightIdentity.ne' hlo, Real.log_pow] at hl
  have hs : Real.sqrt E.Z ≤ E.Z := by
    nlinarith [Real.sq_sqrt hZ0, Real.sqrt_nonneg E.Z, mul_self_nonneg (Real.sqrt E.Z - 1), E.hZBound]
  have hScIdentity_5 : Real.log E.sc.lo ≤ E.Z := E.hLogLeSqrt_2.trans hs
  by_contra hc
  push_neg at hc
  have h3 := mul_lt_mul_of_pos_right hc (lt_of_lt_of_le one_pos hLogLeS)
  have h4 := mul_le_mul_of_nonneg_left hLogLeS hZ0
  push_cast at hl h3
  nlinarith

theorem rLePow_2 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  exact Nat.cast_le.1 ((hr.trans (pow_le_pow_right₀ hZ1 (by norm_num))).trans (Nat.le_ceil _))

theorem finrankBoundEqZMod (r : ℕ) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (o : MixedSampleSpace) (j : E.w.D) :
    E.finrankBound r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [LocalResolutionData.finrankBound, expIdentity_2, ZeroFreeHalfPlane.Field.reprIdentity, Int.cast_natCast]

theorem topEqSubmoduleSize {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : E.top = E.P ^ r * E.localResolutionData r := by
  unfold LocalResolutionData.top LocalResolutionData.localResolutionData
  rw [← pow_add, Nat.add_sub_cancel' (rLePow_2 E hr)]

theorem finrankBound_14 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : MixedSampleSpace → expIdentity E.w.D E.top)
    (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) (h : IsUniformLocal (fun o => (X o, H o))) : IsUniformLocal (pairVariables (E.finrankBound r X) H) := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have htop := topEqSubmoduleSize E hr
  have hres : E.finrankBound r X = fun o => zModQ (E.P ^ r) (X o) := by
    funext o j
    rw [finrankBoundEqZMod]
    rfl
  have hbij := ModModOfDvdValNatCastTheory.bijectiveGtAdjoinMembership E.w.D (E.P ^ r) (E.localResolutionData r) htop
  have hf : Function.Bijective (fun p : expIdentity E.w.D E.top × expIdentity E.w.D (E.localResolutionData r) =>
      ((zModQ (E.P ^ r) p.1, p.2), zMod_18 (E.P ^ r) (E.localResolutionData r) p.1)) := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨h1, h2⟩, h3⟩ := he
      have hx : x = x' := hbij.1 (Prod.ext h1 h3)
      rw [hx, h2]
    · rintro ⟨⟨a, y⟩, t⟩
      obtain ⟨x, hx⟩ := hbij.2 (a, t)
      simp only [Prod.mk.injEq] at hx
      exact ⟨(x, y), by simp [hx.1, hx.2]⟩
  have hU := ModModOfDvdValNatCastTheory.equivOfBijective_2 h hf
  rw [hres]
  exact ExportDependsOnTheory.submoduleSubmoduleHA (E := fun o => (zModQ (E.P ^ r) (X o), H o))
    (E' := fun o => zMod_18 (E.P ^ r) (E.localResolutionData r) (X o)) hU

end ArtinLSeries.LocalResolutionData.MeasurableSetBiUnionOneAddMulLePowTheory

end

