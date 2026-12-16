module
public import P.GaloisPrimeEstimates.TelescopingSums.AlgebraMapCardCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {adjoinMembership : κ → ℕ} [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership]

namespace IloLtSelfPowTheory

theorem cardBound_224 (hH : NeZeroMeasurableConditionCondition L) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : PairMemDomUpperData L) (β : L ≃ₐ[ℚ] L) (s : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.AlgebraMapCondition_4 cF s g s.T →
      (g.β * s.T) ^ cF ≤ s.G → s.e = (s.T ^ a)⁻¹ → s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ → g.β⁻¹ ≤ s.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], MeasurableCondition s.n b → g.LamCondition b → (∀ m μ, b m μ ≤ 1) →
        s.Y ^ s.n * (g.β * s.T) ^ cF ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ s.T →
        Nonempty (w.AtTopMeasureCondition s β q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 40, ?_⟩
  intro w β s g hW hG he hτ hArithmeticActionMemSubmodule b q _ hb hdiscInProof_2 hle prodMulDistribHprod hq
  have hTBound_2 : 100 ≤ s.T := s.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ s.T := by linarith
  have hT0Impl : 0 < s.T := by linarith
  obtain ⟨⟨-, expInProof_150, hCStrictBound, hlo, -, -, -, -⟩, hPowIdentity_14, hAlgebraMapLeT⟩ := id hW
  have hAddBound_15 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < s.T) (by omega)).trans_le hCStrictBound
  have filterInProof_54 : 0 < g.β := by linarith
  have logInProof_149 : 1 < g.β * s.T := by nlinarith
  have hPowEqPowPos_3 : 0 < g.β * s.T := by linarith
  have powerSeriesCoeff_14 : (g.β * s.T) ^ cH ≤ (g.β * s.T) ^ (cH + 40) := pow_le_pow_right₀ logInProof_149.le (by omega)
  have idealMvPolynomial_4 : s.T ^ cH ≤ s.T ^ (cH + 40) := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hMulEqLeMulOfOneLeLeft_2 : s.T ^ (cH + 40) ≤ (g.β * s.T) ^ (cH + 40) :=
    pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hAddBound_15.le) _
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by
    have h : 0 < Fintype.card w.D := by
      rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
    exact_mod_cast h
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.finrankPos
  have hc1 : 1 ≤ w.algebraMapInProof := hd1Impl.trans hdc
  have hdT : (Fintype.card w.D : ℝ) ≤ s.T := hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans hAlgebraMapLeT)
  have hq0Impl : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hLogEqLogNonneg_4 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have logInProof_150 : Real.log q ≤ s.T := le_trans (le_mul_of_one_le_left hLogEqLogNonneg_4 hd1Impl) hq
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := s.ω.S) (f := s.ω.w) (by rw [s.ω.expLeAdd]; norm_num)
  have hY : 0 ≤ s.Y := le_trans (by positivity) (s.existsComputableEffectiveCase P hP).2
  have hW' : w.AlgebraMapCondition_4 cH s g s.T := PairMemDomUpperData.AlgebraMapCondition_4.oneLePowOneLeMulOfOneLeOfOneLe w hW coefficientNormInProof (by omega)
  have hCardEqHY : s.Y ^ s.n * (g.β * s.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left powerSeriesCoeff_14 (pow_nonneg hY _)).trans prodMulDistribHprod
  have hq' : (q : ℝ) ≤ Real.exp s.T := (Real.log_le_iff_le_exp hq0Impl).1 logInProof_150
  obtain ⟨J⟩ := hS w β s g hW' b q hb hdiscInProof_2 hle hCardEqHY hq'
  have hR : s.T ^ cH ≤ s.G := idealMvPolynomial_4.trans (hMulEqLeMulOfOneLeLeft_2.trans hG)
  have hB : g.β * s.T ^ cH ≤ s.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ hAddBound_15.le (by omega)) idealMvPolynomial_4 (by positivity) (by positivity)
  have heImpl : (s.T ^ a)⁻¹ ≤ s.e := he.ge
  obtain ⟨J', -⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w J hR hB heImpl hτ heImpl
  have midInProof_2 : w.subalgebraInProof s.ω := PairMemDomUpperData.SubalgebraIdealCondition.subalgebraInProof_10 w hPowIdentity_14
  have hsupp : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < s.lo := by
    intro m μ hμ
    obtain ⟨i, hi, hValuePos_29⟩ : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i := by
      by_contra hNeInProof
      push Not at hNeInProof
      exact hμ (hdiscInProof_2.2 m μ hNeInProof)
    obtain ⟨hEraseLeadNatDegreeLe, hMulLeD⟩ := hValuePos_29
    have hη := g.hValuePos_2
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := hMulLeD
      _ ≤ g.β * s.T := by gcongr; exact e2.trans expInProof_150
      _ < (g.β * s.T) ^ (cH + 40) := lt_self_pow₀ logInProof_149 (by omega)
      _ ≤ s.lo := hlo
  have submoduleZMod_124 : 10 * (Fintype.card w.D : ℝ) * s.Y ^ s.n ≤ s.τ * q := by
    have h2 : (g.β * s.T) ^ 2 ≤ (g.β * s.T) ^ (cH + 40) := pow_le_pow_right₀ logInProof_149.le (by omega)
    have hPowEqBy_4 : 10 ≤ g.β * s.T := by nlinarith
    have h10Impl : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * s.T) ^ (cH + 40) := by
      refine le_trans ?_ h2
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * s.T * g.β :=
            mul_le_mul_of_nonneg_right (by linarith) filterInProof_54.le
        _ = 10 * (g.β * s.T) := by ring
        _ ≤ (g.β * s.T) * (g.β * s.T) := mul_le_mul_of_nonneg_right hPowEqBy_4 hPowEqPowPos_3.le
        _ = (g.β * s.T) ^ 2 := by ring
    calc 10 * (Fintype.card w.D : ℝ) * s.Y ^ s.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * s.Y ^ s.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * s.T) ^ (cH + 40) * s.Y ^ s.n := by gcongr
      _ = g.β⁻¹ * (s.Y ^ s.n * (g.β * s.T) ^ (cH + 40)) := by ring
      _ ≤ s.τ * q := mul_le_mul hArithmeticActionMemSubmodule prodMulDistribHprod (by positivity) s.valuePos_2.le
  exact ⟨{ toNeZeroSubmoduleZModDigitsData := J', subalgebraInProof_10 := midInProof_2, of_applyInProof := hb, le_one := hle, supp := hsupp, «hat» := submoduleZMod_124,
            hCardBound := hq }⟩

end IloLtSelfPowTheory

namespace TilesIsGaloisTheory

open Classical in
theorem zModEqComb (hH : NeZeroMeasurableConditionCondition L) (a : ℕ) :
    ∃ subringInProof_20 : ℕ, ∀ {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {adjoinMembership : κ → ℕ}
      [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership] (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership), subringInProof_20 ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s s₁ : UltrafilterTendstoAtTopRepData, InvNonnegCondition_2 D a s → InvNonnegCondition s s₁ →
    ∃ (adjoinMembership_3 : ∀ α, w.AtTopMeasureCondition s₁ 1 (adjoinMembership α) (D.g.icoIndicator (D.iA α) (D.tA α)))
      (JB : ∀ α, w.AtTopMeasureCondition s D.σ powIdentityMembership ((D.finiteTypeEqSpec α).rangeCardBound (D.iA α)))
      (adjoinMembership_35 : ∀ α, w.AtTopMeasureCondition s D.σ (adjoinMembership α) ((D.finiteTypeEqSpec α).rangeCardBound (D.iA α)))
      (_ : ∀ α, w.MulSemiringActionCarrier s (D.M α) (fun τ' => (leRfl_2 D.σ (D.g.leRfl (D.iA α) (D.tA α)) ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)) τ').of_applyInProof)),
      (∀ α, (adjoinMembership_3 α).Y = (D.adjoinMembership_3 α).Y) ∧ ∀ α, (JB α).Y = (D.JB α).Y := by
  obtain ⟨cF, hF⟩ := IloLtSelfPowTheory.cardBound_224 hH a
  refine ⟨cF + 4 * a + 4, ?_⟩
  intro w c c₁ k κ _ _ adjoinMembership _ powIdentityMembership _ D hcJ hk hc s s₁ isPushoutInProof_4 hOne
  obtain ⟨hω, hn, hlo, hY, hT, hτ, hG, he, -⟩ := isPushoutInProof_4
  obtain ⟨hn₁, hω₁, hT₁, he₁, hτ₁, hG₁, hClog, hCoeffMemExpBound_2⟩ := hOne
  obtain ⟨hInjectiveEqSubtype, hIloSubIdentity_5, ilo, iY, hOneMulVecIdentity, hIloSubIdentity_2, hIloSubIdentity_7, hIloSubIdentity_4, subIdentity_4, hIloSubIdentity_8, hIloSubIdentity, hIloSubIdentity_3, hIloSubIdentity_6⟩ := D.dualCondition_2
  have hc1 : 1 ≤ c := le_trans (Nat.le_add_left 1 _) hc
  have hcF : cF ≤ c₁ := by omega
  have ha4 : 4 * a + 4 ≤ c₁ := by omega
  have matrixIdentity_56 : a ≤ c₁ := by omega
  have hk0Impl : k ≠ 0 := by omega
  have hn0Impl : D.sc.n ≠ 0 := by have := D.sc.nBound; omega
  have hTBound_2 : (100 : ℝ) ≤ D.sc.T := D.sc.tEqLeSelfPowLe
  have hT0Impl : 0 < D.sc.T := by linarith
  obtain ⟨⟨-, -, -, hCStrictBound, hLoNonneg_2, -, -, -, -⟩, -, -, hAlgebraMapNonneg⟩ := D.logBound
  have hAddBound_15 : 1 < D.g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < D.sc.T) (by omega)).trans_le hCStrictBound
  have filterInProof_54 : 0 < D.g.β := by linarith
  have hNeDistinct : D.g.β ≠ 0 := filterInProof_54.ne'
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by
    have h : 0 < Fintype.card w.D := by
      rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
    exact_mod_cast h
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.finrankPos
  have hdT : (Fintype.card w.D : ℝ) ≤ D.sc.T :=
    hdc.trans ((le_self_pow₀ (hd1Impl.trans hdc) (by norm_num)).trans hAlgebraMapNonneg)
  have logInProof_149 : 1 ≤ D.g.β * D.sc.T := by nlinarith
  have hPowEqPowPos_3 : 0 < D.g.β * D.sc.T := by linarith
  have hPowEqBy_4 : 10 ≤ D.g.β * D.sc.T := by nlinarith
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := D.sc.ω.S) (f := D.sc.ω.w)
    (by rw [D.sc.ω.expLeAdd]; norm_num)
  have hHahnSeriesIdentity : 1 ≤ D.sc.Y :=
    ((one_le_pow₀ logInProof_149).trans hLoNonneg_2).trans ((D.sc.existsComputableEffectiveCase P hP).1.trans (D.sc.existsComputableEffectiveCase P hP).2)
  have hValueNonneg_58 : 0 ≤ D.sc.Y ^ D.sc.n := pow_nonneg (by linarith) _
  have hIlo : 1 ≤ D.scInProof.T := by linarith [D.scInProof.tEqLeSelfPowLe]
  have hScInProof_5 : 0 < D.scInProof.T := by linarith
  have hLeSelfPowIdentity_9 : D.sc.T ≤ D.scInProof.T := by rw [hOneMulVecIdentity]; exact le_self_pow₀ (by linarith) hk0Impl
  have hMulEqOneLeMulOfOneLeOfOneLe_13 : 1 ≤ D.g.β * D.scInProof.T := one_le_mul_of_one_le_of_one_le hAddBound_15.le hIlo
  have hPowEqBy_5 : D.sc.e ≤ (D.scInProof.T ^ a)⁻¹ := by
    have h1 : 1 ≤ D.scInProof.T ^ c₁ := one_le_pow₀ hIlo
    calc D.sc.e ≤ D.scInProof.T ^ c₁ * D.sc.e := le_mul_of_one_le_left D.sc.valuePos.le h1
      _ ≤ D.scInProof.e := hIloSubIdentity_8
      _ = (D.scInProof.T ^ c₁)⁻¹ := subIdentity_4
      _ ≤ (D.scInProof.T ^ a)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hIlo matrixIdentity_56)
  have hMvPolynomialIdentity_26 : D.sc.G ≤ D.scInProof.G := by
    have h1 : 1 ≤ D.scInProof.T ^ c₁ := one_le_pow₀ hIlo
    have hG0Impl : 0 ≤ D.sc.G := by linarith [D.sc.maxBound]
    exact (le_mul_of_one_le_left hG0Impl h1).trans hIloSubIdentity
  have hNeZeroIdentity : ∀ α, D.N₀ ≤ D.M α ∧ D.M α ≤ adjoinMembership α ∧ adjoinMembership α ≤ powIdentityMembership := by
    intro α
    have hqA := NeZero.ne (adjoinMembership α)
    have coeffInProof_55 := NeZero.ne powIdentityMembership
    have hu : 0 < D.u α := Nat.pos_of_ne_zero fun h => hqA (by rw [D.hAdjoinMembershipEqProd α, h]; simp)
    have hm0 : 0 < w.m0 := Nat.pos_of_ne_zero fun h => hqA (by rw [D.hAdjoinMembershipEqProd α, h]; simp)
    have hv₁ : 0 < D.v₁ := Nat.pos_of_ne_zero fun h => hqA (by rw [D.hAdjoinMembershipEqProd α, h]; simp)
    have hv' : 0 < D.v' α := Nat.pos_of_ne_zero fun h => coeffInProof_55 (by rw [D.hAdjoinMembershipIdentity α, h]; simp)
    refine ⟨Nat.le_mul_of_pos_right _ hu, ?_, ?_⟩
    · calc D.M α ≤ w.m0 * D.M α := Nat.le_mul_of_pos_left _ hm0
        _ ≤ w.m0 * D.M α * D.v₁ := Nat.le_mul_of_pos_right _ hv₁
        _ = adjoinMembership α := by rw [D.hAdjoinMembershipEqProd α]; simp only [AdjoinMembershipNeZeroScData.M, AdjoinMembershipNeZeroScData.N₀]; ring
    · rw [D.hAdjoinMembershipIdentity α]; exact Nat.le_mul_of_pos_right _ hv'
  have hLogBound_43 : (Fintype.card w.D : ℝ) * Real.log powIdentityMembership ≤ D.scInProof.T := D.hCardLeZ_2.trans (D.mulLeDim.trans hLeSelfPowIdentity_9)
  have hexpImpl : k * cF ≤ c * (D.sc.n + 2) :=
    (Nat.mul_le_mul_left k hcF).trans
      ((le_trans (Nat.le_succ _) hc).trans (Nat.le_mul_of_pos_right c (by omega)))
  have hWithZeroIdentity_2 : 2 ≤ c * (D.sc.n + 2) :=
    le_trans (by omega : 2 ≤ 1 * (D.sc.n + 2)) (Nat.mul_le_mul_right _ hc1)
  have hIntermediateFieldEqBy_2 : D.g.β * D.scInProof.T ≤ (D.g.β * D.sc.T) ^ k := by
    rw [hOneMulVecIdentity, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15.le hk0Impl) (pow_nonneg hT0Impl.le _)
  have hPowEqPowLePowRight_81 : (D.g.β * D.scInProof.T) ^ cF ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
    calc (D.g.β * D.scInProof.T) ^ cF ≤ ((D.g.β * D.sc.T) ^ k) ^ cF :=
          pow_le_pow_left₀ (by linarith) hIntermediateFieldEqBy_2 _
      _ = (D.g.β * D.sc.T) ^ (k * cF) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ logInProof_149 hexpImpl
  have h10Impl : 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
    calc 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ 10 * D.sc.T * D.g.β :=
          mul_le_mul_of_nonneg_right (by linarith) filterInProof_54.le
      _ = 10 * (D.g.β * D.sc.T) := by ring
      _ ≤ (D.g.β * D.sc.T) * (D.g.β * D.sc.T) := mul_le_mul_of_nonneg_right hPowEqBy_4 hPowEqPowPos_3.le
      _ = (D.g.β * D.sc.T) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ logInProof_149 hWithZeroIdentity_2
  have hN₀ : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) ≤ (D.N₀ : ℝ) := D.hPowLeProd
  have hbig : ∀ q : ℕ, D.N₀ ≤ q → q ≤ powIdentityMembership →
      D.sc.Y ^ D.sc.n * (D.g.β * D.scInProof.T) ^ cF ≤ q ∧
      10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ D.sc.n ≤ D.scInProof.τ * q ∧
      (Fintype.card w.D : ℝ) * Real.log q ≤ D.scInProof.T := by
    intro q h1 h2
    have hq1Impl : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) ≤ (q : ℝ) :=
      hN₀.trans (by exact_mod_cast h1)
    have hpos : (1 : ℝ) ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hHahnSeriesIdentity) (one_le_pow₀ logInProof_149)
    have hq0Impl : (0 : ℝ) < q := by linarith
    refine ⟨(mul_le_mul_of_nonneg_left hPowEqPowLePowRight_81 hValueNonneg_58).trans hq1Impl, ?_, ?_⟩
    · calc 10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ D.sc.n
          = D.g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * D.g.β) * D.sc.Y ^ D.sc.n := by field_simp
        _ ≤ D.g.β⁻¹ * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) * D.sc.Y ^ D.sc.n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h10Impl (inv_nonneg.2 filterInProof_54.le)) hValueNonneg_58
        _ = D.g.β⁻¹ * (D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2))) := by ring
        _ ≤ D.scInProof.τ * q := mul_le_mul hIloSubIdentity_7 hq1Impl (by linarith) D.scInProof.valuePos_2.le
    · have coeffInProof_55 : (q : ℝ) ≤ powIdentityMembership := by exact_mod_cast h2
      exact (mul_le_mul_of_nonneg_left        (Real.log_le_log hq0Impl coeffInProof_55) (by linarith)).trans hLogBound_43
  have hAdjoinMembershipIdentity_3 := fun α : κ => hbig (adjoinMembership α) ((hNeZeroIdentity α).1.trans (hNeZeroIdentity α).2.1) (hNeZeroIdentity α).2.2
  have hIlo_2 := fun α : κ => hbig (D.M α) (hNeZeroIdentity α).1 ((hNeZeroIdentity α).2.1.trans (hNeZeroIdentity α).2.2)
  have hLeRflIdentity_23 := fun α : κ => hbig powIdentityMembership ((hNeZeroIdentity α).1.trans ((hNeZeroIdentity α).2.1.trans (hNeZeroIdentity α).2.2)) le_rfl
  have hJA : ∀ α, ∃ J' : w.AtTopMeasureCondition s₁ 1 (adjoinMembership α) (D.g.icoIndicator (D.iA α) (D.tA α)), J'.Y = (D.adjoinMembership_3 α).Y := by
    intro α
    refine PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (D.adjoinMembership_3 α) (by rw [hω₁, hω, hInjectiveEqSubtype, D.ω₁]) (by rw [hn₁, D.n₁])
      (by rw [hClog, hlo, ilo, D.lo₁]) (by rw [hCoeffMemExpBound_2, hY, iY, D.Y₁]) (by rw [D.T₁, hT₁, hT]; exact hLeSelfPowIdentity_9)
      (by rw [D.e₁, he₁, he]; exact hPowEqBy_5) (by rw [D.G₁, hG₁, hG]; exact hMvPolynomialIdentity_26)
      (by rw [hτ₁, hτ, D.τ₁]; exact hIloSubIdentity_2) ?_
    rw [hCoeffMemExpBound_2, hY, iY, hn₁, hτ₁, hτ, pow_one]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hHahnSeriesIdentity hn0Impl) (by positivity)).trans (hAdjoinMembershipIdentity_3 α).2.1
  have hJB : ∀ α, ∃ J' : w.AtTopMeasureCondition s D.σ powIdentityMembership ((D.finiteTypeEqSpec α).rangeCardBound (D.iA α)), J'.Y = (D.JB α).Y := by
    intro α
    refine PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (D.JB α) (by rw [hω, hInjectiveEqSubtype]) (by rw [hn, hIloSubIdentity_5]) (by rw [hlo, ilo])
      (by rw [hY, iY]) (by rw [hT]; exact hLeSelfPowIdentity_9) (by rw [he]; exact hPowEqBy_5) (by rw [hG]; exact hMvPolynomialIdentity_26)
      (by rw [hτ]; exact hIloSubIdentity_2) ?_
    rw [hY, iY, hn, hIloSubIdentity_5, hτ]
    exact (hLeRflIdentity_23 α).2.1
  choose adjoinMembership_3 hJA using hJA
  choose JB hJB using hJB
  have hWs : w.AlgebraMapCondition_4 cF s D.g s.T := by
    obtain ⟨-, hIlo_4⟩ := hIloSubIdentity_6
    have h := PairMemDomUpperData.AlgebraMapCondition_4.oneLePowOneLeMulOfOneLeOfOneLe w hIlo_4 hIlo hcF
    simpa only [PairMemDomUpperData.AlgebraMapCondition_4, SubringOrderExponentTestData, hω, hlo, hY, hT] using h
  have hMvPolynomialEqZero : (D.g.β * s.T) ^ cF ≤ s.G := by
    rw [hT, hG]; exact (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe_13 hcF).trans hIloSubIdentity_3
  have uniformPoints : s.e = (s.T ^ a)⁻¹ := by rw [hT]; exact he
  have tendstoAtTop_25 : s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ := by
    rw [hτ, hT]; exact hIloSubIdentity_4.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hIlo ha4))
  have hIlo_3 : D.g.β⁻¹ ≤ s.τ := by rw [hτ]; exact hIloSubIdentity_7
  have hILeK : ∀ α, D.iA α ≤ D.g.K := fun α => (D.tiles α).2.1.trans (D.tiles α).2.2
  have hAdjoinMembershipEqBy_2 : ∀ α, Nonempty (w.AtTopMeasureCondition s D.σ (adjoinMembership α) ((D.finiteTypeEqSpec α).rangeCardBound (D.iA α))) := by
    intro α
    refine hF w D.σ s D.g hWs hMvPolynomialEqZero uniformPoints tendstoAtTop_25 hIlo_3 _ (adjoinMembership α) (by rw [hn, hIloSubIdentity_5]; exact (D.JB α).of_applyInProof) ?_
      (D.JB α).le_one (by rw [hY, iY, hn, hIloSubIdentity_5, hT]; exact (hAdjoinMembershipIdentity_3 α).1) (by rw [hT]; exact (hAdjoinMembershipIdentity_3 α).2.2)
    rw [← ZeroFreeHalfPlane.TowerConstantsImpl.ofApplyIdentity (D.finiteTypeEqSpec α) (hILeK α)]
    exact ZeroFreeHalfPlane.DepTauCardDepData.ofApply_2 _
  have hAnalyticOrderAtIdentity : ∀ α τ', Nonempty (w.AtTopMeasureCondition s τ' (D.M α)
      ((leRfl_2 D.σ (D.g.leRfl (D.iA α) (D.tA α)) ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)) τ').of_applyInProof)) := by
    intro α τ'
    have complexInProof_14 : ∀ i, (D.finiteTypeEqSpec α).cardBound_2 i ≤ D.sc.n := fun i =>
      (Nat.sub_le _ _).trans (((D.finiteTypeEqSpec α).anti (Nat.zero_le i)).trans (D.hLe_23 α))
    have hf : ∀ i, (leRfl_2 D.σ (D.g.leRfl (D.iA α) (D.tA α)) ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)) τ').f i ≤
        s.n := by
      intro i
      rw [hn, hIloSubIdentity_5]
      have := complexInProof_14 i
      simp only [leRfl_2, TendstoFinsetSumCondition.leRfl, TowerConstantsImpl.cardBoundLeRfl]
      split_ifs <;> omega
    refine hF w τ' s D.g hWs hMvPolynomialEqZero uniformPoints tendstoAtTop_25 hIlo_3 _ (D.M α) (ZeroFreeHalfPlane.DepTauCardDepData.measurableConditionOfApply _ hf)
      (ZeroFreeHalfPlane.DepTauCardDepData.ofApply_2 _) (ZeroFreeHalfPlane.DepTauCardDepData.ofApplyLeOne _)
      (by rw [hY, iY, hn, hIloSubIdentity_5, hT]; exact (hIlo_2 α).1) (by rw [hT]; exact (hIlo_2 α).2.2)
  exact ⟨adjoinMembership_3, JB, fun α => (hAdjoinMembershipEqBy_2 α).some, fun α τ' => (hAnalyticOrderAtIdentity α τ').some, hJA, hJB⟩

end TilesIsGaloisTheory
end ZeroFreeHalfPlane.Field.QuantitativeImpl
