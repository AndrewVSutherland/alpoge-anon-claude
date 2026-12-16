module
public import P.GaloisReductionEstimates.RationalPointHeights.UnionEqNumberField
public import P.GaloisReductionEstimates.RationalPointHeights.LogLeZMod
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.GaloisPrimeEstimates.TelescopingSums.Telescope
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AdjoinMembershipNeZeroScData

open Classical in
theorem expIdentityGt_7 (hC : CardBelowCondition L) :
    ∃ mvPolynomialBound : ℕ, ∀ {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {adjoinMembership : κ → ℕ}
      [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership] (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership), mvPolynomialBound ≤ c₁ → 20 * c₁ + 1 ≤ c →
    ∀ X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership, IsUniformLocal (fun o i => X i o) →
    let R₁ := (D.N * D.R * D.sc'.T) ^ mvPolynomialBound
    let m₁ := (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvPolynomialBound
    ∃ submoduleSubfield_4 ofApplyExtIffEq : w.W.M.F,
      w.IsRat submoduleSubfield_4 R₁ (D.N * D.DA + R₁) ∧
      dist submoduleSubfield_4 (w.spanUniv_2 (fun i : κ × Fin D.N => D.adjoinMembership_3 i.1) (fun i o => zModQ (adjoinMembership i.1) (X i o))) ≤
        4 * w.algebraMapInProof * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) ∧
      w.suppLog (D.ν X) submoduleSubfield_4 ≤ D.N * (D.DA - ∑ p ∈ D.Ps ∪ D.P₂, w.logCard p * ∑ α,
        ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)) + m₁ ∧
      w.IsRat ofApplyExtIffEq R₁ (D.N * D.basisDerivation_2 + R₁) ∧
      dist ofApplyExtIffEq (w.spanUniv_2 (fun i : κ × Fin D.N => D.JB i.1) X) ≤
        4 * w.algebraMapInProof * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) ∧
      w.suppLog (D.ν X) ofApplyExtIffEq ≤ D.N * (D.basisDerivation_2 - ∑ p ∈ D.Ps ∪ D.P₂, w.logCard p * ∑ α,
        (((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)) + m₁ := by

  obtain ⟨c0, hS⟩ := hC
  refine ⟨c0 + 1, ?_⟩
  intro w c c₁ k κ _ _ adjoinMembership _ powIdentityMembership _ D hcCImpl hc X hX R₁ m₁
  obtain ⟨hScIdentity_4, hn', hScIdentity_5, hY', hT', hτ', hMulEqBy_15, -, -, heImpl, hG', hBaseEqPowLePowRight, hMonoIdentity_3⟩ := D.inner'
  have hTBound_2 : (100 : ℝ) ≤ D.sc.T := D.sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ D.sc.T := by linarith only [hTBound_2]
  have hT0Impl : (0 : ℝ) < D.sc.T := by linarith only [hTBound_2]
  have hTT' : D.sc.T ≤ D.sc'.T := by rw [hT']; exact le_self_pow₀ coefficientNormInProof (by norm_num)
  have hScEqHT : (1 : ℝ) ≤ D.sc'.T := le_trans coefficientNormInProof hTT'
  have hValueNeZero_25 : (0 : ℝ) < D.sc'.T := by linarith only [hScEqHT]
  have hCStrictBound : D.sc.T ^ c ≤ D.g.β := D.logBound.1.2.2.2.1
  have hAddBound_15 : (1 : ℝ) ≤ D.g.β := le_trans (one_le_pow₀ coefficientNormInProof) hCStrictBound
  have filterInProof_54 : (0 : ℝ) < D.g.β := by linarith only [hAddBound_15]
  have logInProof_149 : (1 : ℝ) ≤ D.g.β * D.sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hc1 : 1 ≤ c₁ := by omega
  have hHahnSeriesIdentity : (1 : ℝ) ≤ D.sc.Y := by linarith only [D.sc.logLe]
  have hY0Impl : (0 : ℝ) ≤ D.sc.Y := by linarith only [hHahnSeriesIdentity]
  have hG0Impl : (0 : ℝ) ≤ D.sc.G := by linarith only [D.sc.maxBound, hTBound_2]
  have hee : D.sc.e ≤ D.sc'.e := le_trans (le_mul_of_one_le_left D.sc.valuePos.le (one_le_pow₀ hScEqHT)) heImpl
  have liftInProof_38 : D.sc.G ≤ D.sc'.G := le_trans (le_mul_of_one_le_left hG0Impl (one_le_pow₀ hScEqHT)) hG'
  have hCardEqFinrankPos : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.finrankPos
  have hAlgebraMapEqHundred : (100 : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.hundred
  have hdT : (Fintype.card w.D : ℝ) ≤ D.sc.T := by
    have h10Impl : w.algebraMapInProof ^ 10 ≤ D.sc.T := D.logBound.2.2.2
    have : w.algebraMapInProof ≤ w.algebraMapInProof ^ 10 := le_self_pow₀ (by linarith only [hAlgebraMapEqHundred]) (by norm_num)
    linarith only [hCardEqFinrankPos, this, h10Impl]
  have hd1Impl : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.oneLeCard
  have hProdNeZeroIffDistinct_3 : D.N₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ => Q.2.ne_zero
  have hAlgebraMapDistinct_4 : w.m0 ≠ 0 := w.algebraMapInProof_5.hM0Pos.ne'
  have hLeTransIdentity_91 : (1 : ℝ) ≤ D.v₁ := le_trans (one_le_pow₀ coefficientNormInProof) D.hPowBound_28
  have hValueNonneg_103 : D.v₁ ≠ 0 := by
    intro h; rw [h] at hLeTransIdentity_91; norm_num at hLeTransIdentity_91
  have hAdjoinMembershipEqMul_2 : ∀ α, adjoinMembership α = w.m0 * D.N₀ * D.u α * D.v₁ := D.hAdjoinMembershipEqProd
  have hu0 : ∀ α, D.u α ≠ 0 := fun α h => NeZero.ne (adjoinMembership α) (by rw [hAdjoinMembershipEqMul_2 α, h]; ring)
  have hNeZeroDistinct_2 : ∀ α, D.v' α ≠ 0 := fun α h => NeZero.ne powIdentityMembership (by rw [D.hAdjoinMembershipIdentity α, h, mul_zero])
  haveI : NeZero w.m0 := ⟨hAlgebraMapDistinct_4⟩
  haveI : NeZero D.v₁ := ⟨hValueNonneg_103⟩
  haveI cardInProof_128 : ∀ α, NeZero (D.M α) := fun α => ⟨mul_ne_zero hProdNeZeroIffDistinct_3 (hu0 α)⟩
  haveI haveINeZero_10 : ∀ α, NeZero (D.v' α) := fun α => ⟨hNeZeroDistinct_2 α⟩
  have hAdjoinMembershipEqMul : ∀ α, adjoinMembership α = D.Ω α * D.v₁ := fun α => by
    rw [hAdjoinMembershipEqMul_2 α]; simp only [AdjoinMembershipNeZeroScData.Ω, AdjoinMembershipNeZeroScData.M]; ring
  have hOneBound_33 : ∀ α, 1 ≤ D.Ω α := fun α => Nat.one_le_iff_ne_zero.mpr
    (mul_ne_zero hAlgebraMapDistinct_4 (mul_ne_zero hProdNeZeroIffDistinct_3 (hu0 α)))
  have hAdjoinMembershipIdentity_4 : ∀ α, (D.N₀ : ℝ) ≤ adjoinMembership α := fun α => by
    have : D.N₀ ≤ adjoinMembership α := by
      rw [hAdjoinMembershipEqMul_2 α]
      calc D.N₀ ≤ w.m0 * D.N₀ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hAlgebraMapDistinct_4)
        _ ≤ w.m0 * D.N₀ * D.u α := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hu0 α))
        _ ≤ w.m0 * D.N₀ * D.u α * D.v₁ := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hValueNonneg_103)
    exact_mod_cast this
  have hAdjoinMembershipIdentity_2 : ∀ α, (adjoinMembership α : ℝ) ≤ powIdentityMembership := fun α => by
    have : adjoinMembership α ≤ powIdentityMembership := by rw [D.hAdjoinMembershipIdentity α]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hNeZeroDistinct_2 α))
    exact_mod_cast this
  have hbig : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ c ≤ (D.N₀ : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ logInProof_149 ?_) (pow_nonneg hY0Impl _)) D.hPowLeProd
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hSqrtBound_2 : D.sc.Y ≤ D.sc.Y ^ D.sc.n := le_self_pow₀ hHahnSeriesIdentity (by have := D.sc.nBound; omega)
  have hIsClosedEqPreimage : (D.g.β * D.sc'.T) ^ c0 ≤ (D.g.β * D.sc.T) ^ c := by
    rw [hT']
    have hb20 : D.g.β * D.sc.T ^ 20 ≤ (D.g.β * D.sc.T) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15 (by norm_num)) (by positivity)
    exact le_trans (pow_le_pow_left₀ (by positivity) hb20 c0)
      (by rw [← pow_mul]; exact pow_le_pow_right₀ logInProof_149 (by omega))
  have hMaxEqPowLePowRight : D.sc'.T ^ c0 ≤ D.sc.T ^ c := by
    rw [hT', ← pow_mul]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have h10Impl : (10 : ℝ) * Fintype.card w.D * D.g.β ≤ (D.g.β * D.sc.T) ^ c := by
    have h2 : (D.g.β * D.sc.T) ^ 2 ≤ (D.g.β * D.sc.T) ^ c := pow_le_pow_right₀ logInProof_149 (by omega)
    have h3 : 10 * Fintype.card w.D * D.g.β ≤ (D.g.β * D.sc.T) ^ 2 := by
      have h4 : (10 : ℝ) * Fintype.card w.D * D.g.β ≤ 10 * D.sc.T * D.g.β := by gcongr
      have h5 : D.sc.T ≤ D.g.β * D.sc.T := le_mul_of_one_le_left hT0Impl.le hAddBound_15
      have h6Impl : 10 * (D.g.β * D.sc.T) ≤ (D.g.β * D.sc.T) * (D.g.β * D.sc.T) :=
        mul_le_mul_of_nonneg_right (by linarith only [h5, hTBound_2]) (by positivity)
      calc (10 : ℝ) * Fintype.card w.D * D.g.β ≤ 10 * D.sc.T * D.g.β := h4
        _ = 10 * (D.g.β * D.sc.T) := by ring
        _ ≤ (D.g.β * D.sc.T) ^ 2 := by rw [sq]; exact h6Impl
    linarith only [h2, h3]
  have hCardEqBy_12 : ∀ x : ℝ, (D.N₀ : ℝ) ≤ x → 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n ≤ D.sc'.τ * x := by
    intro x hx
    have hOneStrictBound_6 : 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β ≤ x := by
      refine le_trans ?_ (le_trans hbig hx)
      calc 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β = D.sc.Y ^ D.sc.n * (10 * Fintype.card w.D * D.g.β) := by
            ring
        _ ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ c := mul_le_mul_of_nonneg_left h10Impl (pow_nonneg hY0Impl D.sc.n)
    calc 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n
          = D.g.β⁻¹ * (10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β) := by field_simp
      _ ≤ D.sc'.τ * x := mul_le_mul hMulEqBy_15 hOneStrictBound_6 (by positivity) (le_trans (by positivity) hMulEqBy_15)
  have hA' : ∀ α, ∃ J' : w.AtTopMeasureCondition D.scInProof_3 1 (adjoinMembership α) (D.g.leRfl (D.iA α) (D.tA α)).of_applyInProof, J'.Y = (D.adjoinMembership_3 α).Y := by
    intro α
    obtain ⟨J₁, hJ₁⟩ := PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (D.adjoinMembership_3 α) (sc' := D.scInProof_3)
      (D.ω₁'.trans (hScIdentity_4.trans D.ω₁.symm)) (D.n₁'.trans D.n₁.symm) (D.hScIdentity_3.trans (hScIdentity_5.trans D.lo₁.symm))
      (D.Y₁'.trans (hY'.trans D.Y₁.symm)) (by rw [D.T₁, D.T₁']; exact hTT') (by rw [D.e₁, D.e₁']; exact hee)
      (by rw [D.G₁, D.hScIdentity]; exact liftInProof_38) (by rw [D.τ₁, D.τ₁']; exact hτ')
      (by
        rw [D.Y₁', D.n₁', D.τ₁', hY']
        have := hCardEqBy_12 (adjoinMembership α) (hAdjoinMembershipIdentity_4 α)
        have hCardEqOneLeMulOfOneLeOfOneLe_2 : 10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ 1 ≤ 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n := by
          rw [pow_one]; gcongr
        linarith only [this, hCardEqOneLeMulOfOneLeOfOneLe_2])
    obtain ⟨J₂, hEqInProof_41⟩ := PairMemDomUpperData.AtTopMeasureCondition.existsSc w J₁ (D.g.leRflEqIcoIndicator (D.tiles α).2.2).symm
    exact ⟨J₂, hEqInProof_41.trans hJ₁⟩
  choose hAInProof_17 hAInProof_16 using hA'
  have hB' : ∀ α, ∃ J' : w.AtTopMeasureCondition D.sc' D.σ powIdentityMembership ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).of_applyInProof, J'.Y = (D.JB α).Y := by
    intro α
    obtain ⟨J₁, hJ₁⟩ := PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (D.JB α) (sc' := D.sc') hScIdentity_4 hn' hScIdentity_5 hY' hTT' hee liftInProof_38 hτ'
      (by rw [hY', hn']; exact hCardEqBy_12 powIdentityMembership (le_trans (hAdjoinMembershipIdentity_4 α) (hAdjoinMembershipIdentity_2 α)))
    obtain ⟨J₂, hEqInProof_41⟩ := PairMemDomUpperData.AtTopMeasureCondition.existsSc w J₁
      ((D.finiteTypeEqSpec α).ofApplyIdentity (le_trans (D.tiles α).2.1 (D.tiles α).2.2)).symm
    exact ⟨J₂, hEqInProof_41.trans hJ₁⟩
  choose hBInProof_10 hBInProof_9 using hB'
  have hScInProof_13 : w.RpowNonnegCondition c0 D.scInProof_3 D.g :=
    PairMemDomUpperData.RpowNonnegCondition.mono w (by omega) (PairMemDomUpperData.RpowNonnegCondition.unfoldInProof w hMonoIdentity_3 D.ω₁' D.T₁' D.e₁' D.τ₁' D.hScIdentity_3 D.Y₁')
  have hScEqMono : w.RpowNonnegCondition c0 D.sc' D.g := PairMemDomUpperData.RpowNonnegCondition.mono w (by omega) hMonoIdentity_3
  have isOfFinAddOrderInProof_5 : D.R ≤ D.sc'.G := by
    calc D.R ≤ D.R ^ c := le_self_pow₀ D.hOneLeR_2 (by omega)
      _ ≤ D.g.β := D.hPowBound_26
      _ ≤ D.g.β * D.sc'.T := le_mul_of_one_le_right filterInProof_54.le hScEqHT
      _ ≤ (D.g.β * D.sc'.T) ^ c₁ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hAddBound_15 hScEqHT) (by omega)
      _ ≤ D.sc'.G := hBaseEqPowLePowRight
  have hZMembership_3 : D.z ≤ D.sc'.T := le_trans D.mulLeDim hTT'
  have hOneLeIffNeZeroIdentity_3 : (1 : ℝ) ≤ powIdentityMembership := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne powIdentityMembership)
  have hz0Impl : 0 ≤ D.z := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hOneLeIffNeZeroIdentity_3)) D.hCardLeZ_2
  have hcardImpl : (Fintype.card κ : ℝ) ≤ D.sc'.T := le_trans D.card_le hTT'
  have hScIdentity_12 : ∀ α, (D.Ω α : ℝ) * D.sc'.T ^ c0 ≤ adjoinMembership α := fun α => by
    rw [hAdjoinMembershipEqMul α]; push_cast
    exact mul_le_mul_of_nonneg_left (le_trans hMaxEqPowLePowRight D.hPowBound_28) (Nat.cast_nonneg _)
  have hScEqLeTrans_5 : ∀ α, (D.Ω α : ℝ) * D.sc'.T ^ c0 ≤ powIdentityMembership := fun α => le_trans (hScIdentity_12 α) (hAdjoinMembershipIdentity_2 α)
  have hPs : ∀ p ∈ D.Ps ∪ D.P₂, ((p.1.P : ℕ) : ℝ) ≤ D.sc'.T := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
      exact le_trans (le_self_pow₀ h1 w.cardPos.ne') (le_trans (D.hAlgebraMapStrictBound p hp).2.2.1 hTT')
    · exact le_trans ((D.hValuationConditionDistinct _ ((valuationSubringIff_2 D.Qs p).1 hp)).2.2.1) hTT'
  obtain ⟨π, hπ⟩ := D.unionEqNumberField hc
  have hπ' : ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.idealInProof_5 p ≠ ⊥ ∧ D.idealInProof_5 p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c0 * ((Ideal.absNorm (D.idealInProof_5 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7⟩ := hπ p hp
    refine ⟨h1, h2, h3, h4, h5, h6Impl, fun α => le_trans ?_ (h7 α)⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hScEqHT (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have insertInProof_7 : ∀ α p, D.toNNRealInProof α p = 0 ∨ D.g.β / D.sc'.T ≤ D.toNNRealInProof α p ∧ D.toNNRealInProof α p ≤ D.g.β * D.sc'.T := by
    intro α p
    have hdivImpl : D.g.β / D.sc'.T ≤ D.g.β / D.sc.T := div_le_div_of_nonneg_left filterInProof_54.le hT0Impl hTT'
    have hmul : D.g.β * D.sc.T ≤ D.g.β * D.sc'.T := mul_le_mul_of_nonneg_left hTT' filterInProof_54.le
    unfold AdjoinMembershipNeZeroScData.toNNRealInProof
    split_ifs
    · rcases D.hMulIdentity_4 α p with h | ⟨h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨le_trans hdivImpl h3, le_trans h4 hmul⟩
    · exact Or.inr ⟨le_trans hdivImpl D.hLe_25, le_trans D.hMulBound_11 hmul⟩
    · exact Or.inl rfl
  have hValuationSubringEqBy_2 : ∀ α p, D.toNNRealInProof α p ≤ D.valuationSubringInProof_19 p := by
    intro α p
    unfold AdjoinMembershipNeZeroScData.toNNRealInProof AdjoinMembershipNeZeroScData.valuationSubringInProof_19
    split_ifs
    · exact D.sLeCard α p
    · exact le_rfl
    · exact le_rfl
  have hValuationSubringIdentity_2 : ∀ p, 0 ≤ D.valuationSubringInProof_19 p := by
    intro p
    unfold AdjoinMembershipNeZeroScData.valuationSubringInProof_19
    split_ifs
    · exact D.hValuationSubringNonneg p
    · exact le_trans (div_nonneg filterInProof_54.le hT0Impl.le) D.hLe_25
    · exact le_rfl
  have cardInProof_125 : D.sc'.T ^ c0 ≤ D.N := le_trans (pow_le_pow_right₀ hScEqHT (by omega)) D.posCardLe
  have hMulMemO : (D.N : ℝ) ≤ D.g.β := by
    have h1 : D.sc'.T ^ c₁ + 1 ≤ D.sc.T ^ c := by
      rw [hT', ← pow_mul]
      have h2 : (1 : ℝ) ≤ D.sc.T ^ (20 * c₁) := one_le_pow₀ coefficientNormInProof
      have h3 : D.sc.T ^ (20 * c₁ + 1) ≤ D.sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
      have h4 : D.sc.T ^ (20 * c₁ + 1) = D.sc.T ^ (20 * c₁) * D.sc.T := pow_succ _ _
      nlinarith only [h2, h3, h4, hTBound_2]
    linarith only [D.expBound_3, h1, hCStrictBound]
  have hZModEqBy_4 : ∀ α, Real.log (Fintype.card (w.D → ZMod (D.v' α))) ≤ D.z := by
    intro α
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) D.hCardLeZ_2
    have hv1 : (1 : ℝ) ≤ D.v' α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hNeZeroDistinct_2 α)
    refine Real.log_le_log (by linarith only [hv1]) ?_
    have : D.v' α ≤ powIdentityMembership :=
      le_trans (Nat.le_mul_of_pos_left _ (NeZero.pos (adjoinMembership α))) (D.hAdjoinMembershipIdentity α).symm.le
    exact_mod_cast this
  have mvPolynomialInProof_1036 : ∀ _ : κ, Real.log (Fintype.card Unit) ≤ D.z := fun _ => by simp [hz0Impl]
  have hLogLeAdd_3 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (adjoinMembership α) ≤ D.z := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast NeZero.pos (adjoinMembership α)) (hAdjoinMembershipIdentity_2 α))
      (Nat.cast_nonneg _)) D.hCardLeZ_2
  have hLogBound_43 : ∀ _ : κ, (Fintype.card w.D : ℝ) * Real.log powIdentityMembership ≤ D.z := fun _ => D.hCardLeZ_2
  have hCardIdentity_26 : ∀ α, D.scInProof_3.Y ^ D.scInProof_3.n * (D.g.β * D.scInProof_3.T) ^ c0 ≤ adjoinMembership α := by
    intro α
    rw [D.Y₁', D.n₁', D.T₁', hY', pow_one]
    exact le_trans (mul_le_mul hSqrtBound_2 hIsClosedEqPreimage (by positivity) (pow_nonneg hY0Impl _)) (le_trans hbig (hAdjoinMembershipIdentity_4 α))
  have hScEqBy_5 : ∀ _ : κ, D.sc'.Y ^ D.sc'.n * (D.g.β * D.sc'.T) ^ c0 ≤ powIdentityMembership := by
    intro α
    rw [hY', hn']
    exact le_trans (mul_le_mul_of_nonneg_left hIsClosedEqPreimage (pow_nonneg hY0Impl _))
      (le_trans hbig (le_trans (hAdjoinMembershipIdentity_4 α) (hAdjoinMembershipIdentity_2 α)))
  have hfA : ∀ α i, (D.g.leRfl (D.iA α) (D.tA α)).f i ≤ D.scInProof_3.n := by
    intro α i; rw [D.n₁']; simp only [TendstoFinsetSumCondition.leRfl]; split_ifs <;> omega
  have hfB : ∀ α i, ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).f i ≤ D.sc'.n := by
    intro α i
    rw [hn']
    simp only [TowerConstantsImpl.cardBoundLeRfl, TowerConstantsImpl.cardBound_2]
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (le_trans ((D.finiteTypeEqSpec α).anti (Nat.zero_le i)) (D.hLe_23 α))
    · exact Nat.zero_le _
  have hLeRflEqBy : ∀ α, (D.g.leRfl (D.iA α) (D.tA α)).BelowInProof (D.g.β * Real.exp (D.tA α * D.g.η)) := by
    intro α i _ _ hf
    simp only [TendstoFinsetSumCondition.leRfl] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * D.g.η ≤ (D.tA α : ℝ) * D.g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi.2) D.g.hValuePos_2.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) filterInProof_54.le
    · exact absurd rfl hf
  have hBelowEqBy : ∀ α, ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).BelowInProof (D.g.β * Real.exp (D.iA α * D.g.η)) := by
    intro α i _ _ hf
    simp only [TowerConstantsImpl.cardBoundLeRfl] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * D.g.η ≤ (D.iA α : ℝ) * D.g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) D.g.hValuePos_2.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) filterInProof_54.le
    · exact absurd rfl hf
  have hSuppLogBound : IsUniformLocal fun o (k : κ × Fin D.N) =>
      ((fun k o => zModQ (adjoinMembership k.1) (X k o)) k o, (fun k o => zMod_18 (adjoinMembership k.1) (D.v' k.1) (X k o)) k o) :=
    adjoinMembershipZMod_2 (m0 := w.m0) (v₁ := D.v₁) (M := fun k : κ × Fin D.N => D.M k.1)
      (v' := fun k : κ × Fin D.N => D.v' k.1) (adjoinMembership := fun k : κ × Fin D.N => adjoinMembership k.1)
      (fun k => by rw [hAdjoinMembershipEqMul_2 k.1]; simp only [AdjoinMembershipNeZeroScData.M]; ring) (fun k => D.hAdjoinMembershipIdentity k.1) hX
  have hPolynomialIdentity_2 : IsUniformLocal fun o (k : κ × Fin D.N) => (X k o, (fun (_ : κ × Fin D.N) (_ : MixedSampleSpace) => ()) k o) :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hX
      (Equiv.piCongrRight fun _ : κ × Fin D.N => (Equiv.prodPUnit (expIdentity w.D powIdentityMembership)).symm)
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := suppEqPs _ _
  have hnA : ∀ p ∈ D.Ps ∪ D.P₂, (D.ν X).n p = (w.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ fun k : κ × Fin D.N =>
      (D.toNNRealInProof k.1 p).toNNReal • entropyFiltration w.W (fun o => (Ideal.Quotient.mk (D.idealInProof_5 p)
        (w.submoduleInProof_5 1 (fun o => zModQ (adjoinMembership k.1) (X k o)) o), elimInProof_10 (D.Ω k.1) (zModQ (adjoinMembership k.1) (X k o)),
          zMod_18 (adjoinMembership k.1) (D.v' k.1) (X k o)))) := by
    intro p hp
    rw [AdjoinMembershipNeZeroScData.ν, quantitativeEq _ hp]
    exact congrArg _ (D.spanIdentity_78 hX hp).symm
  have hnB : ∀ p ∈ D.Ps ∪ D.P₂, (D.ν X).n p = (w.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ fun k : κ × Fin D.N =>
      (D.toNNRealInProof k.1 p).toNNReal • entropyFiltration w.W (fun o => (Ideal.Quotient.mk (D.idealInProof_5 p) (w.submoduleInProof_5 D.σ (X k) o),
        elimInProof_10 (D.Ω k.1) (X k o), ()))) := by
    intro p hp
    rw [AdjoinMembershipNeZeroScData.ν, quantitativeEq _ hp]
    exact congrArg _ (D.spanIdentity_77 hX hp).symm
  obtain ⟨submoduleSubfield_4, hSubmoduleSubfieldHcard_2, distSubmoduleSubfield, hSubmoduleSubfieldHcard⟩ := hS w D.scInProof_3 D.g hScInProof_13 1 κ (by rw [D.T₁']; exact hcardImpl)
    (fun α => D.g.leRfl (D.iA α) (D.tA α)) hfA (fun α => D.g.β * Real.exp (D.tA α * D.g.η)) hLeRflEqBy
    adjoinMembership D.z hCardIdentity_26 hLogLeAdd_3 (by rw [D.T₁']; exact hZMembership_3) hAInProof_17 D.R D.DA D.ε (GenusTailGtCondition.spanUniv_17 w hAInProof_16 D.adjoinMembership_5)
    D.hOneLeR_2 (by rw [D.hScIdentity]; exact isOfFinAddOrderInProof_5) (by rw [D.hScIdentity]; exact le_trans D.hLe_38 liftInProof_38) D.hValueNonneg_6 D.cardDepLe
    D.Ω hOneBound_33 (by rw [D.T₁']; exact hScIdentity_12) (D.Ps ∪ D.P₂) (by rw [D.T₁']; exact hPs) π D.idealInProof_5
    (by rw [D.T₁']; exact hπ') D.toNNRealInProof D.valuationSubringInProof_19 (by rw [D.T₁']; exact insertInProof_7) hValuationSubringEqBy_2 hValuationSubringIdentity_2 D.N
    (by rw [D.T₁']; exact cardInProof_125) hMulMemO (fun α => w.D → ZMod (D.v' α)) hZModEqBy_4
    (fun k o => zModQ (adjoinMembership k.1) (X k o)) (fun k o => zMod_18 (adjoinMembership k.1) (D.v' k.1) (X k o)) hSuppLogBound (D.ν X) hsupp hnA
  obtain ⟨ofApplyExtIffEq, hScHcard_2, hScHcard, hScHcard_3⟩ := hS w D.sc' D.g hScEqMono D.σ κ hcardImpl
    (fun α => (D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)) hfB (fun α => D.g.β * Real.exp (D.iA α * D.g.η)) hBelowEqBy
    (fun _ => powIdentityMembership) D.z hScEqBy_5 hLogBound_43 hZMembership_3 hBInProof_10 D.R D.basisDerivation_2 D.ε (GenusTailGtCondition.spanUniv_17 w hBInProof_9 D.basisDerivation_3)
    D.hOneLeR_2 isOfFinAddOrderInProof_5 (le_trans D.hBasisDerivationBound liftInProof_38) D.hValueNonneg_6 D.cardDepLe
    D.Ω hOneBound_33 hScEqLeTrans_5 (D.Ps ∪ D.P₂) hPs π D.idealInProof_5 hπ' D.toNNRealInProof D.valuationSubringInProof_19 insertInProof_7 hValuationSubringEqBy_2 hValuationSubringIdentity_2 D.N cardInProof_125 hMulMemO
    (fun _ => Unit) mvPolynomialInProof_1036 X (fun _ _ => ()) hPolynomialIdentity_2 (D.ν X) hsupp hnB
  have hScEqBy_7 : (1 : ℝ) ≤ D.N * D.R * D.sc'.T := by
    have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.valuePos_7
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 D.hOneLeR_2) hScEqHT
  have hR₁ : (D.N * D.R * D.sc'.T) ^ c0 ≤ R₁ := pow_le_pow_right₀ hScEqBy_7 (Nat.le_succ _)
  have logInProof_152 : (1 : ℝ) ≤ Real.log (D.g.β * D.sc'.G) := by
    have hScEqLeTrans : (100 : ℝ) ≤ D.sc'.G := le_trans (le_trans hTBound_2 hTT') D.sc'.maxBound
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith only [this, hScEqLeTrans, hAddBound_15]
  have hm₁ : (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ c0 ≤ m₁ :=
    pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hScEqBy_7 logInProof_152) (Nat.le_succ _)
  have hSpanUnivIdentity : w.spanUniv_2 (fun k : κ × Fin D.N => hAInProof_17 k.1) (fun k o => zModQ (adjoinMembership k.1) (X k o)) =
      w.spanUniv_2 (fun i : κ × Fin D.N => D.adjoinMembership_3 i.1) (fun i o => zModQ (adjoinMembership i.1) (X i o)) := by
    simp only [PairMemDomUpperData.spanUniv_2, hAInProof_16]
  have hSpanUnivIdentity_7 : w.spanUniv_2 (fun k : κ × Fin D.N => hBInProof_10 k.1) X = w.spanUniv_2 (fun i : κ × Fin D.N => D.JB i.1) X := by
    simp only [PairMemDomUpperData.spanUniv_2, hBInProof_9]
  rw [D.T₁'] at hSubmoduleSubfieldHcard_2 distSubmoduleSubfield hSubmoduleSubfieldHcard
  rw [D.hScIdentity] at hSubmoduleSubfieldHcard
  rw [hSpanUnivIdentity] at distSubmoduleSubfield
  rw [hSpanUnivIdentity_7] at hScHcard
  exact ⟨submoduleSubfield_4, ofApplyExtIffEq, Ext.IsRat.mono hSubmoduleSubfieldHcard_2 hR₁ (add_le_add le_rfl hR₁), distSubmoduleSubfield, le_trans hSubmoduleSubfieldHcard (add_le_add le_rfl hm₁),
    Ext.IsRat.mono hScHcard_2 hR₁ (add_le_add le_rfl hR₁), hScHcard, le_trans hScHcard_3 (add_le_add le_rfl hm₁)⟩

theorem expLeLeRfl {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {adjoinMembership : κ → ℕ}
    [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership] (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership) {p : valuationSubringInProof L} (hp : p ∈ D.P₂) (α : κ) :
    (1 - D.g.η) * (D.g.β * Real.exp (D.tA α * D.g.η) - D.g.β * Real.exp (D.iA α * D.g.η)) ≤
        (D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) ∧
      0 ≤ ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) := by
  have hnot : p ∉ D.Ps := fun h => Finset.disjoint_left.mp D.disjointInProof_5 h hp
  have insertInProof_7 : D.toNNRealInProof α p = D.a₂ := by simp only [toNNRealInProof, if_neg hnot, if_pos hp]
  have hQ : p.1.P ∈ D.Qs := (valuationSubringIff_2 D.Qs p).1 hp
  have hT0Impl : (0 : ℝ) < D.sc.T := by linarith only [D.sc.tEqLeSelfPowLe]
  have ha : 0 ≤ D.a₂ := le_trans (div_nonneg D.g.hValuePos.le hT0Impl.le) D.hLe_25
  rw [insertInProof_7]
  refine ⟨(expLeMvPolynomial D.g (D.tiles α).2.2 ((D.hValuationConditionDistinct _ hQ).2.2.2 α) (D.hExpBound_5 α)).1, ?_⟩
  unfold DepTauCardDepData.mvPolynomialInProof_4
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (mul_nonneg D.g.hValuePos_2.le (NNReal.coe_nonneg _))
    (le_min (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg D.g.hValuePos.le (Real.exp_pos _).le)) ha)

end AdjoinMembershipNeZeroScData
end ZeroFreeHalfPlane.Field.QuantitativeImpl
