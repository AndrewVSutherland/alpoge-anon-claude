module
public import P.GaloisReductionEstimates.RationalPointHeights.AlgebraMapLog
public import P.GaloisPrimeEstimates.TelescopingSums.ExpLeLeRfl
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono
public import P.GaloisPrimeEstimates.TelescopingSums.LogLeMul
public import P.GaloisPrimeEstimates.TelescopingSums.AlgebraMapBound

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

theorem mulBoundInProof_189 {β T X : ℝ} (hβ : 0 ≤ β) (hT : 0 < T) (hX : 4 * T ≤ X) :
    β / X ≤ 3 * β / T / 4 := by
  have hClosedBallMembership : 0 < X := by linarith
  rw [div_div, div_le_div_iff₀ hClosedBallMembership (by positivity)]
  nlinarith

theorem mulLePow_74 {T : ℝ} (hT : 2 ≤ T) {m : ℕ} (hm : 3 ≤ m) : 4 * T ≤ T ^ m := by
  have h3 : T ^ 3 ≤ T ^ m := pow_le_pow_right₀ (by linarith) hm
  have h4 : 4 ≤ T * T := by nlinarith
  have : 4 * T ≤ T ^ 3 := by
    calc 4 * T ≤ (T * T) * T := by nlinarith
      _ = T ^ 3 := by ring
  linarith

theorem powBoundInProof_923 {T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 4 ≤ k) : 2 * T ^ 2 ≤ T ^ k := by
  have h4 : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  have h2 : 4 ≤ T ^ 2 := by nlinarith
  have e : T ^ 4 = T ^ 2 * T ^ 2 := by ring
  nlinarith

theorem mulLeC_2 {c mvPolynomialBound k c₁ : ℕ} (hc : 1000 * (mvPolynomialBound + 2) * (k + 2) * (c₁ + 2) ≤ c) : 200 * k ≤ c := by
  have h1 : 1 ≤ (mvPolynomialBound + 2) * (c₁ + 2) := by nlinarith
  nlinarith

theorem logLePow_50 {Qs : Finset Nat.Primes} {T : ℝ} (hT : 1 ≤ T)
    (hQ : ∀ Q ∈ Qs, ((Q : ℕ) : ℝ) ≤ T) : Real.log ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ≤ T ^ 2 := by
  have hcard : (Qs.card : ℝ) ≤ T := by
    have h1 : Qs.card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
      apply Finset.card_le_card_of_injOn (fun Q : Nat.Primes => (Q : ℕ))
      · intro Q hQs
        simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc, Finset.mem_coe]
        exact ⟨Q.2.one_lt.le, Nat.le_floor (hQ Q hQs)⟩
      · intro a _ b _ h
        exact Subtype.ext h
    rw [Nat.card_Icc] at h1
    have h2 : (Qs.card : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast (by omega : Qs.card ≤ ⌊T⌋₊)
    exact h2.trans (Nat.floor_le (by linarith))
  rw [Nat.cast_prod, Real.log_prod (fun Q _ => by exact_mod_cast Q.2.ne_zero)]
  calc ∑ Q ∈ Qs, Real.log ((Q : ℕ) : ℝ) ≤ ∑ _Q ∈ Qs, T := by
        refine Finset.sum_le_sum fun Q hQs => ?_
        have hpos : (0 : ℝ) < ((Q : ℕ) : ℝ) := by exact_mod_cast Q.2.pos
        linarith [Real.log_le_sub_one_of_pos hpos, hQ Q hQs]
    _ = Qs.card * T := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ T * T := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = T ^ 2 := by ring

namespace AdjoinMembershipNeZeroScData
variable (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership)

set_option maxHeartbeats 800000 in
open Classical in
theorem scLog {mvPolynomialBound : ℕ} (hcCImpl : mvPolynomialBound ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (mvPolynomialBound + 2) * (k + 2) * (c₁ + 2) ≤ c)
    {mapDomainEqDegree B₁ B₂ δ κ' ρ E₀ : ℝ} (hδ : δ = (D.scInProof.T ^ 20)⁻¹) (hκ' : κ' = (D.scInProof.T ^ 20)⁻¹)
    (hρ : D.scInProof.T ^ 10 ≤ ρ) (hValueNonneg_78 : 0 ≤ B₁) (hB₁ : B₁ ≤ (D.N * D.scInProof.T) ^ (c₁ + 2)) (hValueNonneg_86 : 0 ≤ B₂)
    (hB₂ : B₂ ≤ (D.N * D.scInProof.T) ^ (c₁ + 2)) (hValueNonneg_69 : 0 ≤ E₀)
    (distInProof_12 : E₀ ≤ (D.scInProof.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N)) (hValueNonneg_99 : 0 ≤ mapDomainEqDegree)
    (htwImpl : mapDomainEqDegree ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.logCard p * (min (D.valuationSubringInProof_19 p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)))
    (hG' : Real.log (D.g.β * D.sc'.G) ≤ D.sc'.T)
    (hMem_58 : ∀ p ∈ D.P₂, ∀ α, (1 - D.g.η) * (D.g.β * Real.exp (D.tA α * D.g.η) - D.g.β * Real.exp (D.iA α * D.g.η)) ≤
        (D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) ∧
      0 ≤ ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ))
    (hP₂ : ∑ p ∈ D.P₂, w.logCard p = Real.log D.N₀) (hdisj : Disjoint D.Ps D.P₂) (hc₁ : 100 ≤ c₁) {ValuationSubringOverCondition BsImpl : ℝ}
    (hOneBound_56 : 1 ≤ ValuationSubringOverCondition) (hRs : ValuationSubringOverCondition ≤ (D.N * D.R * D.sc'.T) ^ mvPolynomialBound + D.scInProof.T ^ (c₁ + 110)) (hValueNonneg_72 : 0 ≤ BsImpl)
    (hBs : BsImpl ≤ D.N * D.sc.G + (D.N * D.R * D.sc'.T) ^ mvPolynomialBound + D.g.β * D.scInProof.T ^ c₁) :
    let m₁ := (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvPolynomialBound
    let E := 4 * w.algebraMapInProof * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N)
    let R' := 22 * ValuationSubringOverCondition + 56
    let B' := 2 * BsImpl + 2 * B₁ + 100 * w.algebraMapInProof * ValuationSubringOverCondition * Real.log (100 * ValuationSubringOverCondition / δ)
    let hi : κ → ℝ := fun α => D.g.β * Real.exp (D.iA α * D.g.η)
    let top : κ → ℝ := fun α => D.g.β * Real.exp (D.tA α * D.g.η)
    let valuationSubringSc : valuationSubringInProof L → ℝ := fun p => D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z
    0 ≤ (D.N * (D.DA - ∑ p ∈ D.Ps ∪ D.P₂, w.logCard p * ∑ α,
          ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (top α) (D.toNNRealInProof α p) (p.1.P : ℕ) - valuationSubringSc p)) + m₁) +
        (D.N * (D.basisDerivation_2 - ∑ p ∈ D.Ps ∪ D.P₂, w.logCard p * ∑ α,
          (((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (hi α) (D.toNNRealInProof α p) (p.1.P : ℕ) - valuationSubringSc p)) + m₁) +
        2 * B₁ + B₂ + 100 * w.algebraMapInProof * ValuationSubringOverCondition * Real.log (100 * ValuationSubringOverCondition / δ) + 30 * δ * mapDomainEqDegree +
        ∑ p ∈ D.Ps, w.logCard p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * hi i.1 / (p.1.P : ℕ)) + D.g.β / D.scInProof.T) +
        ∑ p ∈ D.P₂, w.logCard p * (D.a₂ * (Fintype.card κ * D.N / D.scInProof.T + D.scInProof.T ^ 9 / (2 * ρ))) +
        100 * w.algebraMapInProof ^ 3 * R' * Real.log (100 * w.algebraMapInProof * R' * (B' + B₂ + 3) / κ') ^ 2 +
        10 * w.algebraMapInProof * (2 * E + 30 * δ + E₀ + κ') * mapDomainEqDegree →
    ∑ p ∈ D.Ps, w.logCard p * ∑ α,
        ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (top α) (D.s α p) p.1.P +
          ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (hi α) (D.s α p) p.1.P - D.s α p * Real.log (p.1.P : ℕ)) ≤
      D.DA + D.basisDerivation_2 - (1 - D.g.η) * Real.log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) * ∑ α, (top α - hi α) +
        ∑ p ∈ D.Ps, w.logCard p * ∑ α, (3 * D.g.β / D.sc.T +
          10 ^ 4 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_6 p * Real.sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * hi α / (p.1.P : ℕ)) +
        Fintype.card κ * (10 ^ 4 * w.algebraMapInProof ^ 2 * D.ε * D.a₂ * Real.sqrt D.z *
          Real.log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) + D.a₂ + 10 * D.g.β) := by
  dsimp only
  subst hδ hκ'
  obtain ⟨-, -, -, -, hT', -, -, -, -, -, liftInProof_38, hExpLeMul_5, -⟩ := D.inner'
  obtain ⟨-, -, -, -, hT'', -, -, -, -, -, -, -, -⟩ := D.dualCondition_2
  obtain ⟨⟨-, ⟨-, -, logInProof_149, -⟩⟩, ⟨-, ⟨-, -, m₀, -, -, h0, hm, -⟩, hcLT⟩⟩ := D.logBound
  have hq₀ : (2 : ℝ) ≤ ((D.q₀ : ℕ) : ℝ) := by exact_mod_cast D.q₀.2.two_le
  have hT2Impl : (2 : ℝ) ≤ D.sc.T := hq₀.trans D.hSubalgebraBound
  have coefficientNormInProof : (1 : ℝ) ≤ D.sc.T := by linarith
  have hT0Impl : (0 : ℝ) < D.sc.T := by linarith
  have hOneLeC_2 : (1 : ℝ) ≤ w.algebraMapInProof := by
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast h0
    linarith
  have hAlgebraMapIdentity_105 : w.algebraMapInProof ≤ w.algebraMapInProof ^ 2 := by nlinarith only [hOneLeC_2]
  have hAddBound_15 : (1 : ℝ) ≤ D.g.β := (one_le_pow₀ coefficientNormInProof).trans logInProof_149
  have filterInProof_54 : (0 : ℝ) < D.g.β := by linarith
  have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast D.valuePos_7
  have inlInr : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hPowLeT_2 : 4 ≤ k := by omega
  have hScEqHT : (1 : ℝ) ≤ D.sc'.T := by rw [hT']; exact one_le_pow₀ coefficientNormInProof
  have hScEqHT_4 : 4 * D.sc.T ≤ D.sc'.T := by rw [hT']; exact mulLePow_74 hT2Impl (by norm_num)
  have hMulEqHT : 4 * D.sc.T ≤ D.scInProof.T := by rw [hT'']; exact mulLePow_74 hT2Impl (by omega)
  have hPowIdentity_279 : 4 * D.sc.T ≤ D.sc.T ^ 3 := mulLePow_74 hT2Impl (by norm_num)
  have hScInProof_5 : 0 < D.scInProof.T := by linarith
  have hValueNeZero_25 : 0 < D.sc'.T := by linarith
  have hScEqHT_3 : D.sc.T ^ 2 ≤ D.sc'.T := by rw [hT']; exact pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hPowEqHT : 2 * D.sc.T ^ 2 ≤ D.scInProof.T := by rw [hT'']; exact powBoundInProof_923 hT2Impl hPowLeT_2
  have hz0Impl : 0 ≤ D.z := by
    have h1 : (1 : ℝ) ≤ (powIdentityMembership : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne powIdentityMembership)
    have := D.hCardLeZ_2
    have : 0 ≤ (Fintype.card w.D : ℝ) * Real.log powIdentityMembership := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)
    linarith
  have hwt : ∀ p, 0 ≤ w.logCard p := fun p => by
    unfold Ext.logCard
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (p.1.P).2.one_lt.le)) (Nat.cast_nonneg _)
  have hLeTransIdentity_85 : 0 ≤ D.a₂ := le_trans (div_nonneg filterInProof_54.le hT0Impl.le) D.hLe_25
  have hValuationSubringIdentity_2 : ∀ p, 0 ≤ D.valuationSubringInProof_19 p := fun p => by
    unfold AdjoinMembershipNeZeroScData.valuationSubringInProof_19
    split_ifs
    · exact D.hValuationSubringNonneg p
    · exact hLeTransIdentity_85
    · exact le_rfl
  have hGLeLamIdentity : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) ≤ D.sc.T ^ 2 := logLePow_50 coefficientNormInProof fun Q hQ => (D.hValuationConditionDistinct Q hQ).2.2.1
  have hLamIdentityNonneg : 0 ≤ Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun (Q : Nat.Primes) _ => Q.2.ne_zero)
  have hToBlocksIdentity_2 : ∑ p ∈ D.P₂, w.logCard p = Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := hP₂
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with hValueNonneg_22 | hLtOfLtOfLeIdentity_5
  · intro _
    haveI : IsEmpty κ := Fintype.card_eq_zero_iff.mp hValueNonneg_22
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, hValueNonneg_22, Nat.cast_zero, zero_mul,
      sub_zero, add_zero, Finset.sum_const_zero, le_refl]
    linarith [GenusTailGtCondition.valueNonneg_3 w D.adjoinMembership_5, GenusTailGtCondition.valueNonneg_3 w D.basisDerivation_3]
  have hCardIdentity_70 : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hLtOfLtOfLeIdentity_5
  have hCardIdentity_83 : (0 : ℝ) ≤ (Fintype.card κ : ℝ) := by linarith
  have hOneBound_40 : 1 ≤ D.sc'.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hAddBound_15 hScEqHT)).trans hExpLeMul_5
  have hDetEqBy : D.sc.G ≤ D.sc'.G := by
    rcases le_or_gt D.sc.G 0 with h | h
    · linarith
    · have h1 : 1 ≤ D.sc'.T ^ c₁ := one_le_pow₀ hScEqHT
      nlinarith only [h, h1, liftInProof_38]
  have hNle : (D.N : ℝ) ≤ (D.sc.T ^ 20) ^ c₁ + 1 := by rw [← hT']; exact D.expBound_3
  have hLogEqHT : Real.log (D.g.β * D.sc'.G) ≤ D.sc.T ^ 20 := by rw [← hT']; exact hG'
  have hPowEqPowMul_9 : B₁ ≤ ((D.N : ℝ) * D.sc.T ^ k) ^ (c₁ + 2) := by rw [← hT'']; exact hB₁
  have hPowEqPowMul_8 : B₂ ≤ ((D.N : ℝ) * D.sc.T ^ k) ^ (c₁ + 2) := by rw [← hT'']; exact hB₂
  have hPowEqBy_134 : ValuationSubringOverCondition ≤ ((D.N : ℝ) * D.R * D.sc.T ^ 20) ^ mvPolynomialBound + (D.sc.T ^ k) ^ (c₁ + 110) := by
    rw [← hT', ← hT'']; exact hRs
  have hValueNonneg_70 : BsImpl ≤ (D.N : ℝ) * D.sc'.G + ((D.N : ℝ) * D.R * D.sc.T ^ 20) ^ mvPolynomialBound + D.g.β * (D.sc.T ^ k) ^ c₁ := by
    have := mul_le_mul_of_nonneg_left hDetEqBy inlInr.le
    rw [← hT', ← hT'']
    linarith
  have hM := OneAddMulLePowRepeatTheory.logLeMul_2 hT2Impl hOneLeC_2 hcLT logInProof_149 D.hOneLeR_2 D.hPowBound_26 hN1 hNle hOneBound_40 hLogEqHT hcCImpl hk hc
    hc₁ hValueNonneg_78 hPowEqPowMul_9 hValueNonneg_86 hPowEqPowMul_8 hOneBound_56 hPowEqBy_134 hValueNonneg_72 hValueNonneg_70
  rw [← hT'', ← hT'] at hM
  rw [hT''] at distInProof_12
  have hPointSubmoduleBound := SqrtOneLeMinTheory.algebraMapBound_7 (D.Ps ∪ D.P₂) w.logCard D.valuationSubringInProof_19 hT2Impl hOneLeC_2 hcLT filterInProof_54.le hPowLeT_2 hN1 hCardIdentity_70 hz0Impl
    D.mulLeDim D.hValueNonneg_6 (fun p _ => hwt p) (fun p _ => hValuationSubringIdentity_2 p) hValueNonneg_69 distInProof_12 hValueNonneg_99 htwImpl
  rw [← hT'', ← hT', Finset.sum_union hdisj] at hPointSubmoduleBound
  have hValuationSubringIdentity_4 : ∀ p ∈ D.P₂, D.valuationSubringInProof_19 p = D.a₂ := fun p hp => by
    simp [AdjoinMembershipNeZeroScData.valuationSubringInProof_19, hp, Finset.disjoint_right.mp hdisj hp]
  have hToNNRealIdentity_9 : ∀ p ∈ D.P₂, ∀ α, D.toNNRealInProof α p = D.a₂ := fun p hp α => by
    simp [AdjoinMembershipNeZeroScData.toNNRealInProof, hp, Finset.disjoint_right.mp hdisj hp]
  have hCardEqLog : (∑ p ∈ D.P₂, w.logCard p * ((Fintype.card κ : ℝ) * (80 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) = Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.algebraMapInProof ^ 2 * D.ε * D.a₂ * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) := by
    rw [← hToBlocksIdentity_2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [hValuationSubringIdentity_4 p hp]
  have hOneLeMul_3 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.tA α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.a₂ * Real.sqrt D.z)) ≤ (∑ p ∈ D.P₂, w.logCard p * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))) := by
    rw [← hToBlocksIdentity_2, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p)
    rw [hValuationSubringIdentity_4 p hp]
    calc (1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.tA α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.a₂ * Real.sqrt D.z)
        = ∑ α, ((1 - D.g.η) * ((D.g.β * Real.exp (D.tA α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.a₂ * Real.sqrt D.z)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] <;> ring
      _ ≤ ∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.a₂ * Real.sqrt D.z)) := Finset.sum_le_sum fun α _ => by
          linarith [(hMem_58 p hp α).1]
  have hQLeB : -(Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.a₂ * Real.sqrt D.z))) ≤ (∑ p ∈ D.P₂, w.logCard p * (∑ α, (((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))) := by
    rw [← hToBlocksIdentity_2, neg_mul_eq_mul_neg, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p)
    rw [hValuationSubringIdentity_4 p hp]
    calc -((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.a₂ * Real.sqrt D.z)) = ∑ α, (0 - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.a₂ * Real.sqrt D.z)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul] <;> ring
      _ ≤ ∑ α, (((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.a₂ * Real.sqrt D.z)) := Finset.sum_le_sum fun α _ => by
          linarith [(hMem_58 p hp α).2]
  have hMulLeMulOfNonnegLeftIdentity_35 := mul_le_mul_of_nonneg_left hOneLeMul_3 inlInr.le
  have hMulLeMulOfNonnegLeftIdentity_36 := mul_le_mul_of_nonneg_left hQLeB inlInr.le
  have hCardBound_17 : (∑ p ∈ D.P₂, w.logCard p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.scInProof.T + D.scInProof.T ^ 9 / (2 * ρ)))) ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * D.a₂) := by
    rw [← Finset.sum_mul, hToBlocksIdentity_2]
    have kInProof : 0 < ρ := lt_of_lt_of_le (pow_pos hScInProof_5 10) hρ
    have hX1 : (Fintype.card κ : ℝ) * (D.N : ℝ) / D.scInProof.T ≤ (Fintype.card κ : ℝ) * (D.N : ℝ) / (2 * D.sc.T ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hPowEqHT
    have hX2 : D.scInProof.T ^ 9 / (2 * ρ) ≤ 1 / (2 * D.sc.T ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hPowEqSqNonneg_2 : D.sc.T ^ 2 ≤ D.scInProof.T := by linarith only [hPowEqHT, sq_nonneg D.sc.T]
      have h9Impl := mul_le_mul_of_nonneg_left hPowEqSqNonneg_2 (pow_pos hScInProof_5 9).le
      have e : D.scInProof.T ^ 9 * D.scInProof.T = D.scInProof.T ^ 10 := by ring
      linarith only [h9Impl, e, hρ]
    have hY : (Fintype.card κ : ℝ) * (D.N : ℝ) / D.scInProof.T + D.scInProof.T ^ 9 / (2 * ρ) ≤ ((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / (2 * D.sc.T ^ 2) := by
      rw [add_div]; linarith
    have hnN : 1 ≤ (Fintype.card κ : ℝ) * (D.N : ℝ) := one_le_mul_of_one_le_of_one_le hCardIdentity_70 hN1
    calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.scInProof.T + D.scInProof.T ^ 9 / (2 * ρ)))
        ≤ D.sc.T ^ 2 * (D.a₂ * (((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / (2 * D.sc.T ^ 2))) :=
          mul_le_mul hGLeLamIdentity (mul_le_mul_of_nonneg_left hY hLeTransIdentity_85) (mul_nonneg hLeTransIdentity_85 (by positivity)) (by positivity)
      _ = D.a₂ * (((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / 2) := by field_simp
      _ ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * D.a₂) := by nlinarith only [hnN, hLeTransIdentity_85]
  have onePointData : 2 * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.a₂ * Real.sqrt D.z))) + D.g.β +
      Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.algebraMapInProof ^ 2 * D.ε * D.a₂ * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) + (Fintype.card κ : ℝ) * D.a₂ ≤
      (Fintype.card κ : ℝ) * (10 ^ 4 * w.algebraMapInProof ^ 2 * D.ε * D.a₂ * Real.sqrt D.z * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) + D.a₂ + 10 * D.g.β) := by
    have f1 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc'.T) ≤ D.g.β := by
      calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc'.T) ≤ D.sc'.T * (D.g.β / D.sc'.T) :=
            mul_le_mul_of_nonneg_right (hGLeLamIdentity.trans hScEqHT_3) (div_nonneg filterInProof_54.le hValueNeZero_25.le)
        _ = D.g.β := by field_simp
    have f2 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc.T ^ 3) ≤ D.g.β := by
      have : D.sc.T ^ 2 ≤ D.sc.T ^ 3 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc.T ^ 3) ≤ D.sc.T ^ 3 * (D.g.β / D.sc.T ^ 3) :=
            mul_le_mul_of_nonneg_right (hGLeLamIdentity.trans this) (div_nonneg filterInProof_54.le (by positivity))
        _ = D.g.β := by field_simp
    have hQ : 0 ≤ Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * D.ε * D.a₂ * Real.sqrt D.z := by
      have := D.hValueNonneg_6
      positivity
    have f3Impl := mul_le_mul_of_nonneg_right hAlgebraMapIdentity_105 hQ
    have f4 := mul_le_mul_of_nonneg_left f1 hCardIdentity_83
    have f5 := mul_le_mul_of_nonneg_left f2 hCardIdentity_83
    have pairIdentity_2 : D.g.β ≤ (Fintype.card κ : ℝ) * D.g.β := by
      have := mul_le_mul_of_nonneg_right hCardIdentity_70 filterInProof_54.le
      linarith only [this]
    have valueEqZero_24 : 0 ≤ (Fintype.card κ : ℝ) * D.g.β := mul_nonneg hCardIdentity_83 filterInProof_54.le
    have subgroupRelFderivIdentity : 0 ≤ w.algebraMapInProof ^ 2 * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * D.ε * D.a₂ * Real.sqrt D.z) := mul_nonneg (by positivity) hQ
    linarith only [f3Impl, f4, f5, pairIdentity_2, valueEqZero_24, subgroupRelFderivIdentity]
  have hMulLeMulOfNonnegLeftIdentity_27 := mul_le_mul_of_nonneg_left onePointData inlInr.le
  have hper : ∀ p ∈ D.Ps, (D.N : ℝ) * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ))) + (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scInProof.T) + (D.N : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) ≤
      (D.N : ℝ) * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_6 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ))) := by
    intro p hp
    have insertInProof_7 : ∀ α, D.toNNRealInProof α p = D.s α p := fun α => by simp [AdjoinMembershipNeZeroScData.toNNRealInProof, hp]
    have hOneLeSM : D.valuationSubringInProof_19 p = D.valuationSubringInProof_6 p := by simp [AdjoinMembershipNeZeroScData.valuationSubringInProof_19, hp]
    simp only [insertInProof_7, hOneLeSM]
    have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
    have aevalInProof_94 : 2 * (D.g.β / D.sc'.T) + D.g.β / D.sc.T ^ 3 + D.g.β / D.scInProof.T ≤ 3 * D.g.β / D.sc.T := by
      have a1 := mulBoundInProof_189 filterInProof_54.le hT0Impl hScEqHT_4
      have a2 := mulBoundInProof_189 filterInProof_54.le hT0Impl hPowIdentity_279
      have a3 := mulBoundInProof_189 filterInProof_54.le hT0Impl hMulEqHT
      linarith
    have hAlgebraMapBound_10 : 2 * (400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_6 p * Real.sqrt D.z) + 80 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_6 p * Real.sqrt D.z ≤
        10 ^ 4 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_6 p * Real.sqrt D.z := by
      have hQ : 0 ≤ D.ε * D.valuationSubringInProof_6 p * Real.sqrt D.z :=
        mul_nonneg (mul_nonneg D.hValueNonneg_6 (D.hValuationSubringNonneg p)) (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_right hAlgebraMapIdentity_105 hQ
      have h2 : 0 ≤ w.algebraMapInProof ^ 2 * (D.ε * D.valuationSubringInProof_6 p * Real.sqrt D.z) := mul_nonneg (by positivity) hQ
      linarith only [this, h2]
    have hL : 200 * Real.log (D.g.β * D.scInProof.T) ≤ (c : ℝ) * Real.log (D.g.β * D.sc.T) := by
      have hPowEqLeTrans_8 : 200 * k ≤ c := mulLeC_2 hc
      have hMulIdentity_160 : (200 : ℝ) * k ≤ c := by exact_mod_cast hPowEqLeTrans_8
      have hlb : 0 ≤ Real.log D.g.β := Real.log_nonneg hAddBound_15
      have hLogBound_42 : 0 ≤ Real.log D.sc.T := Real.log_nonneg coefficientNormInProof
      have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rw [hT'', Real.log_mul filterInProof_54.ne' (by positivity), Real.log_pow, Real.log_mul filterInProof_54.ne' hT0Impl.ne']
      nlinarith only [hMulIdentity_160, hlb, hLogBound_42, hk1Impl]
    have hα : ∀ α ∈ (Finset.univ : Finset κ),
        2 * (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_6 p * Real.sqrt D.z) + (80 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_6 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3) +
          D.g.β / D.scInProof.T + 3 * D.g.η * D.s α p +
          200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) ≤
        3 * D.g.β / D.sc.T + 10 ^ 4 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_6 p * Real.sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by
      intro α _
      have hHBound : 0 ≤ (D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg filterInProof_54.le (Real.exp_pos _).le)) hP0.le
      have h2 : 200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) ≤
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by
        calc 200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)
            = (200 * Real.log (D.g.β * D.scInProof.T)) * ((D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ)) := by ring
          _ ≤ ((c : ℝ) * Real.log (D.g.β * D.sc.T)) * ((D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hL hHBound
          _ = c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by ring
      linarith
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hα) inlInr.le
    have hNBound_10 : D.g.β / D.scInProof.T ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.scInProof.T)) := by
      have h0Impl : 0 ≤ D.g.β / D.scInProof.T := div_nonneg filterInProof_54.le hScInProof_5.le
      have : 1 ≤ (D.N : ℝ) * (Fintype.card κ : ℝ) := one_le_mul_of_one_le_of_one_le hN1 hCardIdentity_70
      nlinarith only [this, h0Impl]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_add, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div] at hsum ⊢
    linarith only [hsum, hNBound_10]
  have hW := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hper p hp) (hwt p)
  have e1 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCard p * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) + (∑ p ∈ D.Ps, w.logCard p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scInProof.T)) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCard p * ((Fintype.card κ : ℝ) * (80 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) =
      ∑ p ∈ D.Ps, w.logCard p * ((D.N : ℝ) * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ))) + (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scInProof.T) + (D.N : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e2 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCard p * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCard p * (∑ α, (((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCard p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_6 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) =
      ∑ p ∈ D.Ps, w.logCard p * ((D.N : ℝ) * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_6 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  intro hMonoIdentity_16
  simp only [Finset.sum_union hdisj, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hMonoIdentity_16
  have hLeRflNonneg : 0 ≤ ((D.N : ℝ) * (D.DA - ((∑ p ∈ D.Ps, w.logCard p * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))) + (∑ p ∈ D.P₂, w.logCard p * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))))) + ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvPolynomialBound) +
        ((D.N : ℝ) * (D.basisDerivation_2 - ((∑ p ∈ D.Ps, w.logCard p * (∑ α, (((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))) + (∑ p ∈ D.P₂, w.logCard p * (∑ α, (((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))))) + ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvPolynomialBound) +
        2 * B₁ + B₂ + 100 * w.algebraMapInProof * ValuationSubringOverCondition * Real.log (100 * ValuationSubringOverCondition / (D.scInProof.T ^ 20)⁻¹) + 30 * (D.scInProof.T ^ 20)⁻¹ * mapDomainEqDegree +
        (∑ p ∈ D.Ps, w.logCard p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scInProof.T)) + (∑ p ∈ D.P₂, w.logCard p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.scInProof.T + D.scInProof.T ^ 9 / (2 * ρ)))) +
        100 * w.algebraMapInProof ^ 3 * (22 * ValuationSubringOverCondition + 56) * Real.log (100 * w.algebraMapInProof * (22 * ValuationSubringOverCondition + 56) * (2 * BsImpl + 2 * B₁ +
          100 * w.algebraMapInProof * ValuationSubringOverCondition * Real.log (100 * ValuationSubringOverCondition / (D.scInProof.T ^ 20)⁻¹) + B₂ + 3) / (D.scInProof.T ^ 20)⁻¹) ^ 2 +
        10 * w.algebraMapInProof * (2 * (4 * w.algebraMapInProof * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) + 30 * (D.scInProof.T ^ 20)⁻¹ + E₀ + (D.scInProof.T ^ 20)⁻¹) * mapDomainEqDegree := hMonoIdentity_16
  have hM' : 2 * ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvPolynomialBound + 2 * B₁ + B₂ + 100 * w.algebraMapInProof * ValuationSubringOverCondition * Real.log (100 * ValuationSubringOverCondition / (D.scInProof.T ^ 20)⁻¹) +
      100 * w.algebraMapInProof ^ 3 * (22 * ValuationSubringOverCondition + 56) * Real.log (100 * w.algebraMapInProof * (22 * ValuationSubringOverCondition + 56) * (2 * BsImpl + 2 * B₁ +
          100 * w.algebraMapInProof * ValuationSubringOverCondition * Real.log (100 * ValuationSubringOverCondition / (D.scInProof.T ^ 20)⁻¹) + B₂ + 3) / (D.scInProof.T ^ 20)⁻¹) ^ 2 ≤ (D.N : ℝ) * D.g.β := hM
  have hAlgebraMapSc : 30 * (D.scInProof.T ^ 20)⁻¹ * mapDomainEqDegree + 10 * w.algebraMapInProof * (2 * (4 * w.algebraMapInProof * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) +
      30 * (D.scInProof.T ^ 20)⁻¹ + E₀ + (D.scInProof.T ^ 20)⁻¹) * mapDomainEqDegree ≤ (D.N : ℝ) * ((∑ p ∈ D.Ps, w.logCard p * ((Fintype.card κ : ℝ) * (80 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) + (∑ p ∈ D.P₂, w.logCard p * ((Fintype.card κ : ℝ) * (80 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)))) := hPointSubmoduleBound
  have step1Impl : (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCard p * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) ≤ (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCard p * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCard p * (∑ α, (((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCard p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_6 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) -
      (∑ p ∈ D.Ps, w.logCard p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scInProof.T)) - (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCard p * ((Fintype.card κ : ℝ) * (80 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) := by linarith only [hW, e1, e2]
  have step2Impl : (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCard p * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCard p * (∑ α, (((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))) ≤ (D.N : ℝ) * D.DA + (D.N : ℝ) * D.basisDerivation_2 -
      (D.N : ℝ) * (∑ p ∈ D.P₂, w.logCard p * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))) - (D.N : ℝ) * (∑ p ∈ D.P₂, w.logCard p * (∑ α, (((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))) + (2 * ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ mvPolynomialBound + 2 * B₁ + B₂ + 100 * w.algebraMapInProof * ValuationSubringOverCondition * Real.log (100 * ValuationSubringOverCondition / (D.scInProof.T ^ 20)⁻¹) +
      100 * w.algebraMapInProof ^ 3 * (22 * ValuationSubringOverCondition + 56) * Real.log (100 * w.algebraMapInProof * (22 * ValuationSubringOverCondition + 56) * (2 * BsImpl + 2 * B₁ +
          100 * w.algebraMapInProof * ValuationSubringOverCondition * Real.log (100 * ValuationSubringOverCondition / (D.scInProof.T ^ 20)⁻¹) + B₂ + 3) / (D.scInProof.T ^ 20)⁻¹) ^ 2) + (30 * (D.scInProof.T ^ 20)⁻¹ * mapDomainEqDegree + 10 * w.algebraMapInProof * (2 * (4 * w.algebraMapInProof * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) +
      30 * (D.scInProof.T ^ 20)⁻¹ + E₀ + (D.scInProof.T ^ 20)⁻¹) * mapDomainEqDegree) + (∑ p ∈ D.Ps, w.logCard p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scInProof.T)) + (∑ p ∈ D.P₂, w.logCard p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.scInProof.T + D.scInProof.T ^ 9 / (2 * ρ)))) := by
    linarith only [hLeRflNonneg]
  have step3 : -((D.N : ℝ) * (∑ p ∈ D.P₂, w.logCard p * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z))))) - (D.N : ℝ) * (∑ p ∈ D.P₂, w.logCard p * (∑ α, (((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.toNNRealInProof α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.valuationSubringInProof_19 p * Real.sqrt D.z)))) ≤
      -((D.N : ℝ) * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.tA α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η)))))) + 2 * ((D.N : ℝ) * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.algebraMapInProof * D.ε * D.a₂ * Real.sqrt D.z)))) := by
    linarith only [hMulLeMulOfNonnegLeftIdentity_35, hMulLeMulOfNonnegLeftIdentity_36]
  refine le_of_mul_le_mul_left ?_ inlInr
  show (D.N : ℝ) * (∑ p ∈ D.Ps, w.logCard p * (∑ α, ((D.g.leRfl (D.iA α) (D.tA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.tA α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.finiteTypeEqSpec α).cardBoundLeRfl (D.iA α)).mvPolynomialInProof_4 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) ≤ (D.N : ℝ) * (D.DA + D.basisDerivation_2 - (1 - D.g.η) * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ∑ α, ((D.g.β * Real.exp (D.tA α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) + (∑ p ∈ D.Ps, w.logCard p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.algebraMapInProof ^ 2 * D.ε * D.valuationSubringInProof_6 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) +
    (Fintype.card κ : ℝ) * (10 ^ 4 * w.algebraMapInProof ^ 2 * D.ε * D.a₂ * Real.sqrt D.z * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) + D.a₂ + 10 * D.g.β))
  rw [hCardEqLog] at hAlgebraMapSc
  linarith only [step2Impl, step3, hM', hAlgebraMapSc, hCardBound_17, hMulLeMulOfNonnegLeftIdentity_27, step1Impl]

end AdjoinMembershipNeZeroScData
end ZeroFreeHalfPlane.Field.QuantitativeImpl
