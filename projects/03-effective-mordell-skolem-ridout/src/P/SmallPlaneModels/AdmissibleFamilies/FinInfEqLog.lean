module
public import P.SmallPlaneModels.AdmissibleFamilies.OriginValueCondition
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsOfFiniteMvPolynomial
public import P.SmallPlaneModels.SectionLatticeNorms.OneBound

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} {ψ φ : Type}

namespace PairHeightOneSpectrumRangeLaData.OriginValueCondition

variable {C : PairHeightOneSpectrumRangeLaData la X e} {c : PivotSecondPowerLcInvData s ψ φ} {f : BranchCarrier s.σ.g → X.K} {lam : BranchCarrier s.σ.g → ℝ}
  {B Q : ℝ} {hT : LogConditionLeafData} (F : C.LamHeightOneSpectrumInfinitePlace c lam B) {t : BaseClassesPairLcInvData s ψ φ X.F} (h : C.OriginValueCondition c f F.U F.q t)
  (hc : ∀ i, c.lines i = inrInProof_6 (c.setInProof i))
  (hf : ∀ k : ValuationSubringNeZeroUnitGermData s.σ.g, SubmoduleInfinitePlaceLamNormLeData (X.bijectiveKer k.1) ((C.matrixCard hT).iffLinearIndependentSubmodule (X.bijectiveKer k.1) k.1)
    ((C.matrixCard hT).norm s.logInProof_14 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
include h

private theorem partBound {w : AbsoluteValue X.F ℝ} {g : φ} {u : X.F}
    (hu : t.small c g = u) (hs : RaiseCondition w u C.a (c.raise g) (c.lower g)) (i j : Fin s.β.r) :
    w (t.part g i j) ≤ 1 ∧ w (t.hPartEqSmall g i j) ≤ 1 := by
  rw [h.hSmallIdentity, h.unfoldGt, hu]
  by_cases hij : i = j
  · subst hij
    simp [raiseInProof]
  · exact hs i j hij

include hc hf in
theorem finitePlaceLeOne_2 (l : HeightOneSpectrum (𝓞 X.F)) :
    ∀ z ∈ t.cardLeN c (F.heightOneSpectrum_18 l), FinitePlace.mk l z ≤ 1 := by
  by_cases hl : l ∈ X.S
  swap
  · obtain ⟨p, hp, pairInProof_27⟩ := F.good l hl
    rw [hp]
    exact h.pair p l hl pairInProof_27
  obtain ⟨g, hg, hε, hq, hsplit⟩ := F.supportLeLog l hl
  rw [hg]
  have finsuppSingle_53 : t.small c g = (F.U : X.F) := by simp [BaseClassesPairLcInvData.small, hε, h.U_eq]
  have hpc := fun i j => partBound F h (w := (FinitePlace.mk l).1) finsuppSingle_53 hsplit i j
  intro z hz
  simp only [BaseClassesPairLcInvData.cardLeN, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range] at hz
  rcases hz with rfl | (((hz | ⟨q', hq', rfl⟩) | ⟨ijImpl, rfl⟩) | ⟨ijImpl, rfl⟩)
  · rw [finsuppSingle_53, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    exact HeightOneSpectrum.adicAbv_natCast_le_one (K := X.F) (v := l) _
  · simp only [PadicValNatData.cardLeN, Set.mem_insert_iff, Set.mem_iUnion] at hz
    rcases hz with rfl | ⟨η, hη, hz⟩
    · rw [hε, pow_zero, map_one]
    · have hLamEqLeMaxOfLeRight : η ∈ inrInProof_6 (C.finitePlace_5 l) := by rw [← hq, ← hc]; exact hη
      refine (h.canonical g η).finitePlaceLeOne (fun j => ?_) z hz
      rcases j with i | (_ | _)
      · have hmem : C.jumpInProof f η (.inl i) ∈ (C.fieldIdentity η).abc_and_logarithmicRadicalBound l := by
          have hb := FrameFrameHeightOneSpectrumTrivData.tailGtIff.1 ((hf i.1).mem  i.2) l
          exact hb.2 η (by simp only [PairHeightOneSpectrumRangeLaData.matrixCard, hl, ↓reduceIte]; exact hLamEqLeMaxOfLeRight)
        simp only [PivotSecondPowerLcInvData.evalIff, hε, mul_zero, pow_zero]
        split_ifs <;> rw [one_smul] <;> exact hmem
      · simp only [PivotSecondPowerLcInvData.evalIff, zero_smul]
        exact zero_mem _
      · simp only [PivotSecondPowerLcInvData.evalIff, one_smul, PairHeightOneSpectrumRangeLaData.jumpInProof]
        exact C.fieldIdentityMembership hLamEqLeMaxOfLeRight
  · have hq'' : q' ∈ C.finitePlace_5 l := hq ▸ hq'
    rw [h.projSpec_2.aevalIdentity_65 hq''.1]
    exact hq''.2
  · exact (hpc _ _).1
  · exact (hpc _ _).2

include hc hf in
theorem inrInProof_17 (v : InfinitePlace X.F) :
    ∀ z ∈ t.cardLeN c (.inr (F.infinitePlaceInProof_9 v)), v z ≤ s.rangeLagrangeLog := by
  obtain ⟨hε, hq, hsplit⟩ := F.infinite v
  set g := F.infinitePlaceInProof_9 v
  have finsuppSingle_53 : t.small c g = (F.U : X.F)⁻¹ := by simp [BaseClassesPairLcInvData.small, hε, h.hBaseIdentity_2]
  have hpc := fun i j => partBound F h (w := v.1) finsuppSingle_53 hsplit i j
  have hq0Impl : (0 : ℝ) < F.q := by have := F.powBoundInProof_21; positivity
  have polynomialAeval_26 : v (F.q : X.F) = F.q := InfinitePlace.map_natCast v F.q
  have hvU : v (F.U : X.F) = F.U := InfinitePlace.map_natCast v F.U
  have hr : (0 : ℝ) ≤ s.β.r + 2 := by positivity
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith)
  have hRangeLagrangeBound : (0 : ℝ) ≤ rangeLagrange s.logInProof_14 * 2 ^ (s.σ.irredInProof * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.irredInProof * s.β.d + Fintype.card (BranchCarrierCarrier s.σ.g) * s.branchInProof_2) :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (oneLeRangeLagrange _)) (by positivity)) (by positivity)
  have h1 : (1 : ℝ) ≤ s.rangeLagrangeLog := by
    unfold BasisBranchData.rangeLagrangeLog
    linarith
  have hr2Impl : (s.β.r : ℝ) + 2 ≤ s.rangeLagrangeLog := by
    unfold BasisBranchData.rangeLagrangeLog
    linarith
  intro z hz
  simp only [BaseClassesPairLcInvData.cardLeN, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range] at hz
  rcases hz with rfl | (((hz | ⟨q', hq', rfl⟩) | ⟨ijImpl, rfl⟩) | ⟨ijImpl, rfl⟩)
  · rw [finsuppSingle_53, map_inv₀, hvU]
    exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by have := F.hmarkedLe; omega : 1 ≤ F.U))).trans h1
  · simp only [PadicValNatData.cardLeN, Set.mem_insert_iff, Set.mem_iUnion] at hz
    rcases hz with rfl | ⟨η, hη, hz⟩
    · rw [hε, pow_one, h.hBaseIdentity_3, map_inv₀, polynomialAeval_26]
      exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by have := F.powBoundInProof_21; omega : 1 ≤ F.q))).trans h1
    · have hAckMembershipIdentity : η ∈ inrInProof_6 (C.cardInProof_35 v) := by rw [← hq, ← hc]; exact hη
      have hSupportMembership_2 : η ∈ (C.matrixCard hT).infinitePlaceInProof_4 v := hAckMembershipIdentity
      have hBijectiveKerEqMem : ∀ i, f i ∈ X.bijectiveKer i.1.1 := fun i => FrameFrameHeightOneSpectrumTrivData.sMemE ((hf i.1).mem i.2)
      have hcard : 1 ≤ Fintype.card (BranchCarrierCarrier s.σ.g) := Fintype.card_pos_iff.2 ⟨.inr true⟩
      refine ((h.canonical g η).rangeLagrangeBound (B := s.logInProof_14) (D := (8 * s.σ.irredInProof + 2) * s.irredInProof_3)
        (n := s.σ.irredInProof * s.β.d) (fun j => (C.fieldIdentity_4 hBijectiveKerEqMem η j).smul _) (C.fieldIdentityLeMul η) ?_
        le_rfl hM (fun j => ?_) z hz).trans (le_add_of_nonneg_right hr)
      · unfold BasisBranchData.logInProof_14
        exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hcard))
      · rw [Frame.univSupIdentity]
        rcases j with i | (_ | _)
        · have hn : (C.fieldIdentity η).univSup v s.logInProof_14 ((C.fieldIdentity η).triv i.1.1 (f i)) ≤ lam i :=
            (FrameFrameHeightOneSpectrumTrivData.frameLeNorm hSupportMembership_2 _).trans ((hf i.1).norm_le v i.2)
          have hn0Impl := Frame.univSupNonneg (η := C.fieldIdentity η) (v := v) (B := s.logInProof_14)
            ((C.fieldIdentity η).triv i.1.1 (f i))
          simp only [PivotSecondPowerLcInvData.evalIff, hε, mul_one, PairHeightOneSpectrumRangeLaData.jumpInProof]
          split_ifs with hi
          · subst hi
            rw [map_pow, polynomialAeval_26]
            calc _ ≤ Real.exp B * Real.exp (-B) :=
                  mul_le_mul F.pow_le (hn.trans F.hLamLeExp) hn0Impl (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              _ ≤ _ := hM
          · rw [map_pow, map_inv₀, polynomialAeval_26]
            calc _ ≤ ((F.q : ℝ)⁻¹) ^ c.A * (F.q : ℝ) ^ c.A :=
                  mul_le_mul_of_nonneg_left (hn.trans (F.lamLeExp i)) (by positivity)
              _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hq0Impl.ne', one_pow]
              _ ≤ _ := hM
        · simp only [PivotSecondPowerLcInvData.evalIff, map_zero, zero_mul]
          exact zero_le_one.trans hM
        · simp only [PivotSecondPowerLcInvData.evalIff, map_one, one_mul, PairHeightOneSpectrumRangeLaData.jumpInProof]
          exact C.fieldIdentityLePow hAckMembershipIdentity _
  · have hq'' : q' ∈ C.cardInProof_35 v := hq ▸ hq'
    rw [h.projSpec_2.aevalIdentity_65 hq''.1]
    refine hq''.2.trans (le_trans ?_ hr2Impl)
    simp
  · exact (hpc _ _).1.trans h1
  · exact (hpc _ _).2.trans h1

theorem finInfEqLog : infinitePlaceMult_2 (t.finInf c) (fun v => .inr (F.infinitePlaceInProof_9 v))
    (fun w => F.heightOneSpectrum_18 w.maximalIdeal) = d * (Real.log F.q - 2 * Real.log F.U) := by
  have hU : 0 < F.U := by have := F.hmarkedLe; omega
  have hq : (0 : ℝ) < F.q := by have := F.powBoundInProof_21; positivity
  have hfin : ∀ w : FinitePlace X.F, t.finInf c (F.heightOneSpectrum_18 w.maximalIdeal) = (F.U : X.F)⁻¹ := by
    intro w
    by_cases hl : w.maximalIdeal ∈ X.S
    · obtain ⟨g, hg, hε, -⟩ := F.supportLeLog _ hl
      rw [hg]
      simp [BaseClassesPairLcInvData.finInf, BaseClassesPairLcInvData.baseInProof_7, hε, h.hBaseIdentity_2]
    · obtain ⟨p, hp, -⟩ := F.good _ hl
      rw [hp]
      simp [BaseClassesPairLcInvData.finInf, h.hBaseIdentity_2]
  have hinf : ∀ v : InfinitePlace X.F, t.finInf c (.inr (F.infinitePlaceInProof_9 v)) = (((F.U : ℚ) / F.q : ℚ) : X.F) := by
    intro v
    simp [BaseClassesPairLcInvData.finInf, BaseClassesPairLcInvData.baseInProof_7, (F.infinite v).1, h.U_eq, h.hBaseIdentity_3, div_eq_mul_inv]
  have hq' : 0 < F.q := by have := F.powBoundInProof_21; omega
  rw [finrankIdentity_18 hU (div_pos (by exact_mod_cast hU) (by exact_mod_cast hq')) hfin hinf, X.finrank_eq]
  push_cast
  rw [Real.log_div (by positivity) hq.ne']
  ring

end PairHeightOneSpectrumRangeLaData.OriginValueCondition

end Arithmetic.CurveReduction
