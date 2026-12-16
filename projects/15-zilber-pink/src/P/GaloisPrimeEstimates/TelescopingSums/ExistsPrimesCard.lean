module
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
public import P.GaloisPrimeEstimates.ScaleParameters.CardBoundLeRfl
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono
public import P.GaloisPrimeEstimates.WitnessPrimePowers.ScIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.UnionEqNumberField
public import P.GaloisPrimeEstimates.TelescopingSums.ScLog
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.TendstoIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.FoldrLeSuppLog
public import P.GaloisReductionEstimates.RationalPointHeights.MonoSubsetUnionLeft

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field


theorem InnerScTheory.logBound_352 {s₀ : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c₁ : ℕ} (hc₁ : 100 ≤ c₁) (hr : ParWidthFactorialBoundTestData c₁ s₀ g) :
    Real.log (g.β * s₀.G) ≤ s₀.T := by
  have hT : (100 : ℝ) ≤ s₀.T := s₀.tEqLeSelfPowLe
  have hG0Impl : 0 < s₀.G := by linarith [s₀.maxBound]
  have filterInProof_54 : 0 < g.β := g.hValuePos
  have hΛ : (g.β * s₀.T) ^ c₁ ≤ s₀.Y ^ 2 := hr.2.2.2.2.2.1.trans s₀.powBoundInProof_91
  have hY0Impl : 0 < s₀.Y := by linarith [s₀.logLe]
  have h1 := Real.log_le_log (pow_pos (mul_pos filterInProof_54 (by linarith)) c₁) hΛ
  rw [Real.log_pow, Real.log_pow, Real.log_mul filterInProof_54.ne' (by linarith)] at h1
  push_cast at h1
  have hLogBound_37 : 0 ≤ Real.log s₀.T := Real.log_nonneg (by linarith)
  have hY := s₀.logBound_47
  have hc : (100 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
  have logSc := s₀.logLeMul_9
  rw [Real.log_div hG0Impl.ne' s₀.valuePos.ne'] at logSc
  have he1 : s₀.e ≤ 1 := le_trans s₀.addLeLog (by rw [div_le_one (by linarith)]; linarith)
  have he : Real.log s₀.e ≤ 0 := Real.log_nonpos s₀.valuePos.le he1
  rw [Real.log_mul filterInProof_54.ne' hG0Impl.ne']
  have hcTImpl : 0 ≤ (c₁ : ℝ) * Real.log s₀.T := mul_nonneg (by positivity) hLogBound_37
  have hLogBound_52 : 100 * Real.log g.β ≤ 2 * s₀.T := by
    rcases le_or_gt 0 (Real.log g.β) with hb | hb
    · nlinarith [mul_le_mul_of_nonneg_right hc hb]
    · linarith
  linarith

theorem existsPrimesCard (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : NeZeroMeasurableConditionCondition L)
    (hC : CardBelowCondition L) (hR : PrimesCardCondition L) (cardCondition_63 : CardCondition_12 L) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (sc sc₁ : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → w.RpowNonnegCondition c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (q₀ : Nat.Primes) (p₀ : valuationSubringInProof L), p₀.1.P = q₀ → (q₀ : ℕ) ∈ identityFrobeniusPrimes L →
      (q₀ : ℝ) ≤ sc.T →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (Lp : ℕ) (finiteTypeEqSpec : κ → TowerConstantsImpl g Lp) (iA tA : κ → ℕ), g.K ≤ 2 * Lp →
      Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, Lp ≤ iA α ∧ iA α ≤ tA α ∧ tA α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < tA α → (finiteTypeEqSpec α).finiteTypeEqSpec i = 1) → (∀ α i, tA α ≤ i → (finiteTypeEqSpec α).finiteTypeEqSpec i = 0) →
      (∀ α, (finiteTypeEqSpec α).n ≤ sc.n) →
    let d : ℝ := Fintype.card w.D
    let hi : κ → ℝ := fun α => g.β * Real.exp (iA α * g.η)
    let top : κ → ℝ := fun α => g.β * Real.exp (tA α * g.η)
    ∀ (Qs : Finset Nat.Primes),
      (∀ Q ∈ Qs, ValuationCondition L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧ ∀ α, 3 * top α ≤ Q * hi α) →
    let N₀ : ℕ := ∏ Q ∈ Qs, (Q : ℕ)
    ∀ (u v' : κ → ℕ) (v₁ : ℕ) (adjoinMembership : κ → ℕ) [∀ α, NeZero (adjoinMembership α)] (powIdentityMembership : ℕ) [NeZero powIdentityMembership] (z : ℝ),
      (∀ α, adjoinMembership α = w.m0 * N₀ * u α * v₁) → (∀ α, powIdentityMembership = adjoinMembership α * v' α) →
      (∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((finiteTypeEqSpec α).n : ℝ) + 1) / d) ≤ u α) → sc.T ^ c ≤ (v₁ : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ N₀ →
      d * Real.log powIdentityMembership ≤ z → z ≤ sc.T →
    ∀ (adjoinMembership_3 : ∀ α, w.AtTopMeasureCondition sc₁ 1 (adjoinMembership α) (g.icoIndicator (iA α) (tA α)))
      (JB : ∀ α, w.AtTopMeasureCondition sc σ powIdentityMembership ((finiteTypeEqSpec α).rangeCardBound (iA α))) (R DA basisDerivation_2 ε : ℝ),
      w.GenusTailGtCondition adjoinMembership_3 R DA ε → w.GenusTailGtCondition JB R basisDerivation_2 ε → 1 ≤ R → R ^ c ≤ g.β → DA ≤ sc.G → basisDerivation_2 ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset (valuationSubringInProof L)),
      (∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.algebraMapInProof < (p.1.P : ℕ) ∧
        ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧ (∀ α, 16 * top α ≤ (p.1.P : ℕ) * hi α) ∧
        p.1.P ∉ Qs) →
    ∀ (s : κ → valuationSubringInProof L → ℝ) (valuationSubringInProof_6 : valuationSubringInProof L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ valuationSubringInProof_6 p) →
      (∀ p, 0 ≤ valuationSubringInProof_6 p) →
    ∀ a₂ : ℝ, g.β / sc.T ≤ a₂ → a₂ ≤ g.β * sc.T → (∀ α, top α ≤ a₂) →
      ∑ p ∈ Ps, w.logCard p * ∑ α,
          ((g.leRfl (iA α) (tA α)).mvPolynomialInProof_4 (top α) (s α p) p.1.P +
            ((finiteTypeEqSpec α).cardBoundLeRfl (iA α)).mvPolynomialInProof_4 (hi α) (s α p) p.1.P - s α p * Real.log (p.1.P : ℕ)) ≤
        DA + basisDerivation_2 - (1 - g.η) * Real.log N₀ * ∑ α, (top α - hi α) +
          ∑ p ∈ Ps, w.logCard p * ∑ α, (3 * g.β / sc.T + 10 ^ 4 * w.algebraMapInProof ^ 2 * ε * valuationSubringInProof_6 p * Real.sqrt z +
            3 * g.η * s α p + c * sc.n * Real.log (g.β * sc.T) * hi α / (p.1.P : ℕ)) +
          Fintype.card κ * (10 ^ 4 * w.algebraMapInProof ^ 2 * ε * a₂ * Real.sqrt z * Real.log N₀ + a₂ + 10 * g.β) := by
  classical
  obtain ⟨mvPolynomialBound, hOneIdentity_19⟩ := AdjoinMembershipNeZeroScData.expIdentityGt_7 hC
  obtain ⟨cG, isPushoutInProof_4⟩ := AdjoinMembershipNeZeroScData.matrixConditionEqSubmoduleMatrix_2 hH hR cardCondition_63
  obtain ⟨c₁, hScInProof_37, hScInProof_36, hc₁⟩ : ∃ c₁ : ℕ, mvPolynomialBound ≤ c₁ ∧ cG ≤ c₁ ∧ 100 ≤ c₁ :=
    ⟨mvPolynomialBound + cG + 100, by omega, by omega, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 20 * c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨c', hI'⟩ := scIdentity L c₁ 20 (by omega) (by norm_num)
  obtain ⟨c'', hLhs⟩ := scIdentity L c₁ k (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 1000 * (mvPolynomialBound + 2) * (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = k * c₁ := ⟨_, rfl⟩
  refine ⟨c' + c'' + A + B + 20 * c₁ + 2, ?_⟩
  intro w sc sc₁ g h1 hω hT he hτ hG hlo hY invLeInv hη σ q₀ p₀ hp₀ hBaseInProof_5 hq₀ κ _ _ hκ Lp finiteTypeEqSpec iA tA hK expInProof_155 hIABound
    hft1Impl hValueEqZero_30 hLe_91 d hi top Qs hQs N₀ u v' v₁ adjoinMembership _ powIdentityMembership _ z hqA coeffInProof_55 hu hv₁ hN₀ hz hzT adjoinMembership_3 JB R DA basisDerivation_2 ε absoluteValueInProof_13 logHeightInProof_8
    hR1 hPowBound_112 hDA hbal hε0 hSubMemPow Ps hPs s valuationSubringInProof_6 hs hValuationSubringBound_2 hValuationSubringNonneg_2 a₂ ha₂ hStepStrictBound htop
  have hCNotMemAdjoin : 1000 * (mvPolynomialBound + 2) * (k + 2) * (c₁ + 2) ≤ c' + c'' + A + B + 20 * c₁ + 2 := by rw [← hA]; omega
  have hCBound_2 : k * c₁ + 1 ≤ c' + c'' + A + B + 20 * c₁ + 2 := by rw [← hB]; omega
  obtain ⟨sc', hin'⟩ := hI' w sc g (PairMemDomUpperData.RpowNonnegCondition.mono w (by omega) invLeInv)
  obtain ⟨scInProof, hYIdentity_4⟩ := hLhs w sc g (PairMemDomUpperData.RpowNonnegCondition.mono w (by omega) invLeInv)
  have honeImpl : ∀ s₀ : UltrafilterTendstoAtTopRepData, Real.log s₀.Y ≤ s₀.T := fun s₀ => by
    have h0 := s₀.hLogLeT
    have hn : (1 : ℝ) ≤ s₀.n := by exact_mod_cast s₀.nBound
    have hY0Impl : 0 ≤ Real.log s₀.Y := Real.log_nonneg (by linarith [s₀.logLe])
    have h2 := mul_le_mul_of_nonneg_right hn hY0Impl
    linarith
  let scInProof_3 : UltrafilterTendstoAtTopRepData := { sc' with n := 1, nBound := le_rfl, hLogLeT := by simpa using honeImpl sc' }
  let scInProof_5 : UltrafilterTendstoAtTopRepData := { scInProof with n := 1, nBound := le_rfl, hLogLeT := by simpa using honeImpl scInProof }
  have hScEqHT : (1 : ℝ) ≤ sc'.T := by linarith [sc'.tEqLeSelfPowLe]
  have hN1 : (1 : ℝ) ≤ sc'.T ^ c₁ := one_le_pow₀ hScEqHT
  let D : AdjoinMembershipNeZeroScData w (c' + c'' + A + B + 20 * c₁ + 2) c₁ k κ adjoinMembership powIdentityMembership :=
    { sc := sc, sc₁ := sc₁, g := g, n₁ := h1, ω₁ := hω, T₁ := hT, e₁ := he, τ₁ := hτ, G₁ := hG, lo₁ := hlo,
      Y₁ := hY, logBound := invLeInv, hPowBound_8 := hη, σ := σ, q₀ := q₀, p₀ := p₀, hEqInProof_12 := hp₀, hPrimeDiscrEqOne := hBaseInProof_5,
      hSubalgebraBound := hq₀, card_le := hκ, Lp := Lp, finiteTypeEqSpec := finiteTypeEqSpec, iA := iA, tA := tA, monotoneLe_2 := hK, hExpLeMul := expInProof_155,
      tiles := hIABound, hOneIdentity_8 := hft1Impl, hValueEqZero_6 := hValueEqZero_30, hLe_23 := hLe_91, Qs := Qs, hValuationConditionDistinct := hQs, u := u, v' := v',
      v₁ := v₁, z := z, hAdjoinMembershipEqProd := hqA, hAdjoinMembershipIdentity := coeffInProof_55, hCardBound_2 := hu, hPowBound_28 := hv₁, hPowLeProd := hN₀, hCardLeZ_2 := hz,
      mulLeDim := hzT, adjoinMembership_3 := adjoinMembership_3, JB := JB, R := R, DA := DA, basisDerivation_2 := basisDerivation_2, ε := ε, adjoinMembership_5 := absoluteValueInProof_13, basisDerivation_3 := logHeightInProof_8,
      hOneLeR_2 := hR1, hPowBound_26 := hPowBound_112, hLe_38 := hDA, hBasisDerivationBound := hbal, hValueNonneg_6 := hε0, cardDepLe := hSubMemPow, Ps := Ps,
      hAlgebraMapStrictBound := hPs, s := s, valuationSubringInProof_6 := valuationSubringInProof_6, hMulIdentity_4 := hs, sLeCard := hValuationSubringBound_2, hValuationSubringNonneg := hValuationSubringNonneg_2, a₂ := a₂,
      hLe_25 := ha₂, hMulBound_11 := hStepStrictBound, hExpBound_5 := htop, sc' := sc', scInProof_3 := scInProof_3, scInProof := scInProof, scInProof_5 := scInProof_5,
      inner' := hin', dualCondition_2 := hYIdentity_4, n₁' := rfl, ω₁' := rfl, T₁' := rfl, e₁' := rfl, τ₁' := rfl,
      hScIdentity := rfl, hScIdentity_3 := rfl, Y₁' := rfl, hOneIdentity_9 := rfl, hEqInProof_18 := rfl, hEqInProof_20 := rfl, hEqInProof_23 := rfl, hEqInProof_21 := rfl,
      hEqInProof_22 := rfl, hEqInProof_17 := rfl, hEqInProof_15 := rfl, N := ⌈sc'.T ^ c₁⌉₊,
      valuePos_7 := Nat.ceil_pos.mpr (by linarith), posCardLe := Nat.le_ceil _,
      expBound_3 := (Nat.ceil_lt_add_one (by linarith)).le }
  obtain ⟨E, -, -, hE, -⟩ := ArithmeticProofFramework.ResidueGeometry.finsuppIdentity (κ × Fin D.N → expIdentity w.D powIdentityMembership) ∅
  let X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership := fun i o => E o i
  have hX : IsUniformLocal fun o i => X i o := hE
  obtain ⟨submoduleSubfield_4, ofApplyExtIffEq, hyA, hdA, hSuppLogBound, hyBImpl, hdB, hPolynomialIdentity_2⟩ := hOneIdentity_19 D hScInProof_37 (by omega) X hX
  obtain ⟨ŷ, subringMvPolynomial, carrierInProof, _, Z, hZImpl, hCarrierFrame, hCarrierFrame_2, hCarrierFrame_3, distInProof_12, hS1, hS2, frameInProof_2, hIsRatBound, hcap, hip, sqrtLog_7⟩ :=
    isPushoutInProof_4 D hScInProof_36 (by omega) hCBound_2 X hX
  obtain ⟨B₁, B₂, hValueNonneg_78, hB₁, hValueNonneg_86, hB₂, hΦ₁, hΦ₂, hIdealIdentity_2⟩ := InnerScTheory.tendstoIdentity D hc₁ (by omega) hX
  have hIlo : (1 : ℝ) ≤ D.scInProof.T := by linarith [D.scInProof.tEqLeSelfPowLe]
  have hOneLeC_2 : 1 ≤ w.algebraMapInProof := by
    obtain ⟨-, -, m₀, -, -, hm0, hmcImpl, -⟩ := invLeInv.2.2.1
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm0
    linarith
  have hScIdentity_15 : (1 : ℝ) ≤ D.sc'.T := hScEqHT
  have hLogBound : (1 : ℝ) ≤ D.N := by exact_mod_cast D.valuePos_7
  set R₁ : ℝ := (D.N * D.R * D.sc'.T) ^ mvPolynomialBound with hR₁
  have hOneLeIffNeZeroIdentity_4 : 1 ≤ R₁ :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hLogBound D.hOneLeR_2) hScIdentity_15)
  set ValuationSubringOverCondition : ℝ := max R₁ (D.scInProof.T ^ (c₁ + 110)) with hRs
  set BsImpl : ℝ := max (max (D.N * D.DA + R₁) (D.N * D.basisDerivation_2 + R₁)) (D.g.β * D.scInProof.T ^ c₁) with maxBasisDerivation
  have hSymbol_2 : 0 ≤ D.DA := GenusTailGtCondition.valueNonneg_3 w D.adjoinMembership_5
  have hBasisDerivationEqValueNonneg : 0 ≤ D.basisDerivation_2 := GenusTailGtCondition.valueNonneg_3 w D.basisDerivation_3
  have hOneBound_56 : 1 ≤ ValuationSubringOverCondition := le_max_of_le_left hOneLeIffNeZeroIdentity_4
  have hMaxIdentity : ∀ j : ℕ, 0 ≤ D.scInProof.T ^ j := fun j => pow_nonneg (by linarith) j
  have filterInProof_54 : 0 ≤ D.g.β := D.g.hValuePos.le
  have hPowIdentity_141 : ValuationSubringOverCondition ≤ R₁ + D.scInProof.T ^ (c₁ + 110) :=
    max_le (le_add_of_nonneg_right (hMaxIdentity _)) (le_add_of_nonneg_left (by linarith))
  have hValueNonneg_72 : 0 ≤ BsImpl := le_max_of_le_right (mul_nonneg filterInProof_54 (hMaxIdentity _))
  have hPowEqBy_218 : BsImpl ≤ D.N * D.sc.G + R₁ + D.g.β * D.scInProof.T ^ c₁ := by
    have hA' := mul_le_mul_of_nonneg_left D.hLe_38 (Nat.cast_nonneg D.N)
    have hB' := mul_le_mul_of_nonneg_left D.hBasisDerivationBound (Nat.cast_nonneg D.N)
    have logInProof_149 := mul_nonneg filterInProof_54 (hMaxIdentity c₁)
    have hG0Impl : 0 ≤ (D.N : ℝ) * D.sc.G := mul_nonneg (Nat.cast_nonneg _) (by linarith [D.sc.tEqLeSelfPowLe, D.sc.maxBound])
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have hScInProof_6 : ∀ {x : w.W.M.F} {R₀ B₀ e R₂ B₃ : ℝ}, w.IsHomogeneousSubalgebraCondition x R₀ B₀ e → R₀ ≤ R₂ → B₀ ≤ B₃ →
      w.IsHomogeneousSubalgebraCondition x R₂ B₃ e := fun ⟨y, hy, hd⟩ hR hB => ⟨y, hy.mono hR hB, hd⟩
  have hδ : (0 : ℝ) < (D.scInProof.T ^ 20)⁻¹ := inv_pos.mpr (pow_pos (by linarith) _)
  have hδ1 : (D.scInProof.T ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hIlo)
  have hρ : (0 : ℝ) < (⌈D.scInProof.T ^ 10⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (pow_pos (by linarith) _))
  have hLogNonneg : 0 ≤ Real.log (100 * ValuationSubringOverCondition / (D.scInProof.T ^ 20)⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hIlo)
  have hPowEqBy_265 : D.scInProof.T ^ (c₁ + 110) ≤ 22 * ValuationSubringOverCondition + 56 := by
    have := le_max_right R₁ (D.scInProof.T ^ (c₁ + 110)); linarith
  have hPowEqPowLePowRight_57 : D.scInProof.T ^ cG ≤ D.scInProof.T ^ (c₁ + 110) := pow_le_pow_right₀ hIlo (by omega)
  have hIsRatEqBy_2 : ∃ S₁ : w.W.M.F, w.IsRat S₁ (22 * ValuationSubringOverCondition + 56)
      (2 * BsImpl + 2 * B₁ + 100 * w.algebraMapInProof * ValuationSubringOverCondition * Real.log (100 * ValuationSubringOverCondition / (D.scInProof.T ^ 20)⁻¹)) ∧
      SubmoduleMatrixSubmoduleSize_2 S₁ ∧ dist S₁ subringMvPolynomial ≤ (D.scInProof.T ^ 20)⁻¹ := by
    obtain ⟨S₁, hS₁, hdSImpl⟩ := hIsRatBound
    refine ⟨S₁, hS₁.mono (by linarith) ?_, Ext.RangeStepCondition.monoSubsetUnionLeft hS₁.fin, hdSImpl⟩
    have h1 : D.g.β * D.scInProof.T ^ cG ≤ BsImpl :=
      le_max_of_le_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hIlo hScInProof_36) filterInProof_54)
    have h2 : 0 ≤ 100 * (w.algebraMapInProof : ℝ) * ValuationSubringOverCondition * Real.log (100 * ValuationSubringOverCondition / (D.scInProof.T ^ 20)⁻¹) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hLogNonneg
    linarith
  have hFa : ∃ f : w.W.M.F, w.IsRat f (22 * ValuationSubringOverCondition + 56) B₂ ∧ SubmoduleMatrixSubmoduleSize_2 f ∧
      dist f ((⌈D.scInProof.T ^ 10⌉₊ : ℝ).toNNReal • D.IsAlgebraicCoeffCondition X) ≤ (D.scInProof.T ^ 20)⁻¹ := by
    obtain ⟨f, hf, hdfImpl⟩ := hIdealIdentity_2
    exact ⟨f, hf.mono hPowEqBy_265 le_rfl, Ext.RangeStepCondition.monoSubsetUnionLeft hf.fin, hdfImpl⟩
  have hSuppLogLeLogCard : w.suppLog (D.ν X) submoduleSubfield_4 ≤ D.N * (D.DA - ∑ p ∈ D.Ps ∪ D.P₂, w.logCard p * ∑ α,
      ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) -
        (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z))) +
      (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvPolynomialBound := by simpa only [sub_sub] using hSuppLogBound
  have hStarRingEndIdentity_2 : w.suppLog (D.ν X) ofApplyExtIffEq ≤ D.N * (D.basisDerivation_2 - ∑ p ∈ D.Ps ∪ D.P₂, w.logCard p * ∑ α,
      (((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) -
        (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z))) +
      (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvPolynomialBound := by simpa only [sub_sub] using hPolynomialIdentity_2
  have hAlgebraMapIdentity_83 : 0 ≤ 4 * (w.algebraMapInProof : ℝ) * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg D.hValueNonneg_6 (one_div_nonneg.mpr (by linarith))))
      (Real.sqrt_nonneg _)
  have hValueNonneg_69 : 0 ≤ (D.scInProof.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N) :=
    mul_nonneg (inv_nonneg.mpr (hMaxIdentity 5)) (Real.sqrt_nonneg _)
  have hMonoIdentity_16 := D.algebraMapLog_2 hX (hyA.mono (le_max_left _ _) (le_max_of_le_left (le_max_left _ _)))
    (hyBImpl.mono (le_max_left _ _) (le_max_of_le_left (le_max_right _ _))) hSuppLogLeLogCard hStarRingEndIdentity_2 hdA hdB
    (hScInProof_6 hΦ₁ (le_max_right _ _) le_rfl) (hScInProof_6 hΦ₂ (le_max_right _ _) le_rfl) hZImpl ⟨hCarrierFrame, hCarrierFrame_2, hCarrierFrame_3⟩ distInProof_12
    ⟨hS1, hS2, frameInProof_2⟩ hIsRatEqBy_2 hFa hcap hip sqrtLog_7 hOneBound_56 hValueNonneg_72 hValueNonneg_78 hValueNonneg_86 hδ hδ1 hδ hδ1 hρ hAlgebraMapIdentity_83 hValueNonneg_69
  have hG' : Real.log (D.g.β * D.sc'.G) ≤ D.sc'.T := InnerScTheory.logBound_352 hc₁ hin'.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact D.scLog (mapDomainEqDegree := w.suppLog_2 (D.ν X)) hScInProof_37 (by omega) hCNotMemAdjoin rfl rfl (Nat.le_ceil _) hValueNonneg_78 hB₁ hValueNonneg_86 hB₂
    hValueNonneg_69 le_rfl (ZeroFreeHalfPlane.Field.QuantitativeImpl.valueNonneg_25 _) (D.suppLogLeMin hX) hG' (fun p hp α => D.expLeLeRfl hp α)
    D.sumEqLog_2 D.disjointInProof_5 hc₁ hOneBound_56 hPowIdentity_141 hValueNonneg_72 hPowEqBy_218 hMonoIdentity_16

end ZeroFreeHalfPlane.Field.QuantitativeImpl
