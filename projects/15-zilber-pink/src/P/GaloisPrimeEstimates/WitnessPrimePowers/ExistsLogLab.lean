module
public import P.GaloisPrimeEstimates.WitnessPrimePowers.NeZeroLeRflOfApplyPhiData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem disjointSpanExp {g : TendstoFinsetSumCondition} {T : ℝ} {a : ℕ → ℝ → ℝ≥0} (h : g.LamCondition a) : (logLeFloor g T).LamCondition a := by
  obtain ⟨h1, h2⟩ := h
  have disjointSpan : ∀ {i j : ℕ} {μ : ℝ}, j < i → μ ∈ g.tendstoGtElimDistinct i → μ ∉ g.tendstoGtElimDistinct j := by
    intro i j μ hji hi hj
    obtain ⟨hi1, -⟩ := hi
    obtain ⟨-, hj2⟩ := hj
    have hle : g.β * Real.exp (((j : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hji) g.hValuePos_2.le)) g.hValuePos.le
    linarith
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i (lt_of_lt_of_le hi (Nat.le_add_right _ _))⟩
  by_cases hILeK : i < g.K
  · exact h1 m i hILeK μ hμ μ' hμ'
  · have z : ∀ ν ∈ g.tendstoGtElimDistinct i, a m ν = 0 := fun ν hν => h2 m ν fun j hj => disjointSpan (by omega) hν
    rw [z μ hμ, z μ' hμ']

set_option maxHeartbeats 800000 in
theorem existsLogLab (hH : NeZeroMeasurableConditionCondition L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) :
    ∃ cH : ℕ, c₂ ≤ cH ∧ ∀ cF : ℕ, cH + 10 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
      ∀ (w : PairMemDomUpperData L) (sc sc₂ : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c sc g → sc.T⁻¹ ≤ g.η →
        QuantitativeCondition_2 w sc sc₂ g c₂ cF →
        ∃ sc₁ : UltrafilterTendstoAtTopRepData, (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) ∧ sc₁.T = sc₂.T ∧
          sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧ sc.e ≤ sc₁.e ∧ sc.G ≤ sc₁.G ∧
          sc₂.T ^ 3 * sc₁.G ≤ sc₂.G ∧ Real.log (sc₁.G / sc₁.e) ≤ sc₂.T ∧
          ∀ (lab : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], MeasurableCondition sc.n a →
            (logLeFloor g sc.T).LamCondition a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ q →
            (Fintype.card w.D : ℝ) * Real.log q ≤ sc₂.T →
            ∃ J : w.AtTopMeasureCondition sc₁ lab q a, ∀ X, IsUniformLocal X → w.IsHomogeneousSubalgebraCondition (J.Y X) (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := by
  obtain ⟨c, hc⟩ := hH (c₂ + 10)
  refine ⟨c + c₂, by omega, fun cF hcF => ⟨600 * (c + 2 * c₂ + 10) + 700, fun c' hc' w sc sc₂ g hR hη hI => ?_⟩⟩
  obtain ⟨⟨hω, hn, hlo, hY, hT2Impl⟩, -, ⟨-, hLeMaxOfLeRight_7, hLeMaxOfLeRight_5⟩, hLeMaxOfLeRight_8, hGamIdentity, hR2Impl⟩ := hI
  obtain ⟨⟨⟨heR, -⟩, -, -, hPowBound_72, hLoBound_3, hLatticeEqBy_2, hHint_3, consValFinOne, hLeMaxOfLeRight_6⟩, -, hScInProof_33, hAlgebraMapLeT⟩ := hR
  obtain ⟨⟨-, hK2, hLeMaxOfLeRight_4, -, hLogEqBy_2, -⟩, -⟩ := hR2Impl
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hPowEqLeSelfPow_14 : sc.T ≤ sc₂.T := by rw [hT2Impl]; exact le_self_pow₀ coefficientNormInProof (by norm_num)
  have hLeMaxOfLeRight_2 : (100 : ℝ) ≤ sc₂.T := sc₂.tEqLeSelfPowLe
  have hLeMaxOfLeRight : (1 : ℝ) ≤ sc₂.T := by linarith
  have hLeMaxOfLeRight_3 : (0 : ℝ) < sc₂.T := by linarith
  have hPowEqPowMul_13 : ∀ k : ℕ, sc₂.T ^ k = sc.T ^ (30 * k) := fun k => by rw [hT2Impl, ← pow_mul]
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have hOneLtPowIdentity : (1 : ℝ) < g.β := (one_lt_pow₀ (by linarith) (by omega)).trans_le hPowBound_72
  have filterInProof_54 : (0 : ℝ) < g.β := g.hValuePos
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hMulEqOneLeMulOfOneLeOfOneLe_14 : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le hAddBound_15 hLeMaxOfLeRight
  have hMulEqTransLe : (1 : ℝ) < g.β * sc₂.T := hOneLtPowIdentity.trans_le (le_mul_of_one_le_right filterInProof_54.le hLeMaxOfLeRight)
  have hPowIdentity_226 : ∀ k : ℕ, (g.β * sc₂.T) ^ k ≤ (g.β * sc.T) ^ (30 * k) := fun k => by
    rw [pow_mul, hT2Impl]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15 (by norm_num)) (by positivity)
  have hG0Impl : 0 ≤ sc.G := by linarith [sc.maxBound]
  have he1 : sc.e ≤ (sc₂.T ^ (c₂ + 10))⁻¹ :=
    heR.trans (inv_anti₀ (by positivity) (by rw [hPowEqPowMul_13]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)))
  have hMaxIdentity_29 : sc₂.T ≤ max sc.G (g.β * sc₂.T ^ (c + c₂)) :=
    le_max_of_le_right ((le_self_pow₀ hLeMaxOfLeRight (by omega)).trans (le_mul_of_one_le_left (by positivity) hAddBound_15))
  have hHouseEqBy_3 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 / sc₂.T := by
    rw [one_div]; exact inv_anti₀ hLeMaxOfLeRight_3 (le_self_pow₀ hLeMaxOfLeRight (by omega))
  have hτ_le : sc₂.τ ≤ ((sc₂.T ^ (c₂ + 10))⁻¹ / sc₂.T) ^ 4 := by
    have h4 : ((sc₂.T ^ (c₂ + 10))⁻¹ / sc₂.T) ^ 4 = (sc₂.T ^ (4 * c₂ + 44))⁻¹ := by
      field_simp; ring
    rw [h4]; exact hLeMaxOfLeRight_5
  have hMaxEqBy_14 : (max sc.G (g.β * sc₂.T ^ (c + c₂)) / (sc₂.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G (g.β * sc₂.T ^ (c + c₂)) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have hb : g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10) ≤ (g.β * sc₂.T) ^ (c + 2 * c₂ + 10) := by
        have : g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10) = g.β * sc₂.T ^ (c + 2 * c₂ + 10) := by ring
        rw [this, mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15 (by omega)) (by positivity)
      calc (g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10)) ^ 20 ≤ ((g.β * sc₂.T) ^ (c + 2 * c₂ + 10)) ^ 20 :=
            pow_le_pow_left₀ (by positivity) hb 20
        _ ≤ ((g.β * sc.T) ^ (30 * (c + 2 * c₂ + 10))) ^ 20 := pow_le_pow_left₀ (by positivity) (hPowIdentity_226 _) 20
        _ = (g.β * sc.T) ^ (600 * (c + 2 * c₂ + 10)) := by rw [← pow_mul]; ring_nf
        _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hBaseIdentity_4 (by omega)
        _ ≤ sc.ω.Λ := hLatticeEqBy_2
    · rw [max_eq_left h]
      calc (sc.G / (sc₂.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ (sc.G / sc.e) ^ 20 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hG0Impl sc.valuePos he1) 20
        _ ≤ sc.ω.Λ := sc.hPowBound
  obtain ⟨sc₁, hSubNeSubNeZero_2, hH1NeZero, depthLe_4, hByIdentity_4, hEncardEqLtOfLeOfLt, hFderivLeP, lamInProof_79, hLeTransIdentity_5⟩ : ∃ sc₁ : UltrafilterTendstoAtTopRepData, sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧
      sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧
      sc₁.G = max sc.G (g.β * sc₂.T ^ (c + c₂)) :=
    ⟨{ ω := sc.ω, n := sc.n, T := sc₂.T, e := (sc₂.T ^ (c₂ + 10))⁻¹, τ := sc₂.τ,
       G := max sc.G (g.β * sc₂.T ^ (c + c₂)), lo := sc.lo, Y := sc.Y, existsComputableEffectiveCase := sc.existsComputableEffectiveCase,
       nBound := sc.nBound, hLogLeT := sc.hLogLeT.trans hPowEqLeSelfPow_14, tEqLeSelfPowLe := hLeMaxOfLeRight_2, maxBound := hMaxIdentity_29,
       valuePos := by positivity, addLeLog := hHouseEqBy_3, valuePos_2 := sc₂.valuePos_2, hPowBound_2 := hτ_le, hPowBound := hMaxEqBy_14 },
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨sc₁, ⟨hSubNeSubNeZero_2, hH1NeZero, depthLe_4, hByIdentity_4⟩, hEncardEqLtOfLeOfLt, hFderivLeP, lamInProof_79, by rw [lamInProof_79]; exact he1, by rw [hLeTransIdentity_5]; exact le_max_left _ _,
    ?_, ?_, ?_⟩
  · rw [hLeTransIdentity_5, mul_max_of_nonneg _ _ (by positivity)]
    refine max_le ?_ ?_
    · calc sc₂.T ^ 3 * sc.G ≤ sc₂.T ^ 10 * sc.G :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hLeMaxOfLeRight (by norm_num)) hG0Impl
        _ ≤ sc₂.G := hLeMaxOfLeRight_8
    · calc sc₂.T ^ 3 * (g.β * sc₂.T ^ (c + c₂)) = g.β * sc₂.T ^ (c + c₂ + 3) := by ring
        _ ≤ g.β ^ cF * sc₂.T ^ cF :=
            mul_le_mul (le_self_pow₀ hAddBound_15 (by omega)) (pow_le_pow_right₀ hLeMaxOfLeRight (by omega)) (by positivity)
              (by positivity)
        _ = (g.β * sc₂.T) ^ cF := (mul_pow _ _ _).symm
        _ ≤ sc₂.G := hGamIdentity
  · have := UltrafilterTendstoAtTopRepData.logBound_69 sc₁
    rwa [hEncardEqLtOfLeOfLt] at this
  intro lab a q _ ha hdiscInProof_2 hle prodMulDistribHprod hq
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hc1 : 1 ≤ w.algebraMapInProof := hd1Impl.trans hdc
  have hdT : (Fintype.card w.D : ℝ) ≤ sc₂.T :=
    hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans (hAlgebraMapLeT.trans hPowEqLeSelfPow_14))
  have hq0Impl : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hLogEqLogNonneg_4 : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have logInProof_150 : Real.log q ≤ sc₂.T := le_trans (le_mul_of_one_le_left hLogEqLogNonneg_4 hd1Impl) hq
  have hY0Impl : 0 ≤ sc.Y := by linarith [UltrafilterTendstoAtTopRepData.logLe sc]
  have hq' : (q : ℝ) ≤ Real.exp sc₁.T := by rw [hEncardEqLtOfLeOfLt]; exact (Real.log_le_iff_le_exp hq0Impl).1 logInProof_150
  have hCardEqHY : sc₁.Y ^ sc₁.n * ((logLeFloor g sc.T).β * sc₁.T) ^ c ≤ q := by
    rw [hByIdentity_4, hH1NeZero, hEncardEqLtOfLeOfLt]
    show sc.Y ^ sc.n * (g.β * sc₂.T) ^ c ≤ q
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe_14 (by omega)) (pow_nonneg hY0Impl _)) prodMulDistribHprod
  have hPowEqPowLePowRight_61 : sc₂.T ^ c ≤ sc.T ^ c' := by rw [hPowEqPowMul_13]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hζ : (sc.T ^ c')⁻¹ ≤ (sc₂.T ^ c)⁻¹ := inv_anti₀ (by positivity) hPowEqPowLePowRight_61
  have hW : w.AlgebraMapCondition_4 c sc₁ (logLeFloor g sc.T) sc₁.T := by
    simp only [PairMemDomUpperData.AlgebraMapCondition_4, SubringOrderExponentTestData, hEncardEqLtOfLeOfLt, depthLe_4, hSubNeSubNeZero_2, hByIdentity_4]
    refine ⟨⟨hK2, hLeMaxOfLeRight_4, hPowEqPowLePowRight_61.trans hPowBound_72, (hPowIdentity_226 c).trans ((pow_le_pow_right₀ hBaseIdentity_4 (by omega)).trans hLoBound_3),
      (hPowIdentity_226 c).trans ((pow_le_pow_right₀ hBaseIdentity_4 (by omega)).trans hLatticeEqBy_2), hHint_3, ?_, hLeMaxOfLeRight_6⟩,
      PairMemDomUpperData.SubalgebraIdealCondition.mono w hζ hScInProof_33, hAlgebraMapLeT.trans hPowEqLeSelfPow_14⟩
    intro P hP
    obtain ⟨h1, h2⟩ := consValFinOne P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  obtain ⟨ζ⟩ := hc w lab sc₁ (logLeFloor g sc.T) hW a q (by rw [hH1NeZero]; exact ha) hdiscInProof_2 hle hCardEqHY hq'
  have he : (sc₁.T ^ (c₂ + 10))⁻¹ ≤ sc₁.e := le_of_eq (by rw [hEncardEqLtOfLeOfLt, lamInProof_79])
  have hτ : sc₁.τ ≤ (sc₁.T ^ (4 * (c₂ + 10) + 4))⁻¹ := by
    rw [hFderivLeP, hEncardEqLtOfLeOfLt, show 4 * (c₂ + 10) + 4 = 4 * c₂ + 44 by ring]; exact hLeMaxOfLeRight_5
  have isPreconnectedInProof_12 : sc₂.T ^ c ≤ g.β * sc₂.T ^ (c + c₂) :=
    (pow_le_pow_right₀ hLeMaxOfLeRight (by omega)).trans (le_mul_of_one_le_left (by positivity) hAddBound_15)
  obtain ⟨subfieldUnits, hFMembership⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w ζ (R' := sc₁.G) (B' := sc₁.G) (e' := sc₁.e) (τ' := sc₁.τ)
    (ε' := sc₁.e) (by rw [hEncardEqLtOfLeOfLt, hLeTransIdentity_5]; exact le_max_of_le_right isPreconnectedInProof_12)
    (by rw [hEncardEqLtOfLeOfLt, hLeTransIdentity_5]; exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hLeMaxOfLeRight (by omega)) filterInProof_54.le)) he hτ he
  obtain ⟨minInProof_24, hAlgebraMapEqBy_6⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w ζ (R' := sc₂.T ^ (c + c₂)) (B' := g.β * sc₂.T ^ (c + c₂))
    (e' := sc₁.e) (τ' := (sc₁.T ^ (4 * (c₂ + 10) + 4))⁻¹) (ε' := sc₁.e)
    (by rw [hEncardEqLtOfLeOfLt]; exact pow_le_pow_right₀ hLeMaxOfLeRight (by omega))
    (by rw [hEncardEqLtOfLeOfLt]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLeMaxOfLeRight (by omega)) filterInProof_54.le) he le_rfl he
  have hPowIdentity_216 : (g.β * sc₂.T) ^ c₂ ≤ sc.lo := by rw [← hlo]; exact hLogEqBy_2
  have hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc₁.lo := by
    intro m μ hμ
    obtain ⟨i, hi, hValuePos_29⟩ : ∃ i < (logLeFloor g sc.T).K, μ ∈ (logLeFloor g sc.T).tendstoGtElimDistinct i := by
      by_contra hNeInProof
      push_neg at hNeInProof
      exact hμ (hdiscInProof_2.2 m μ hNeInProof)
    obtain ⟨hEraseLeadNatDegreeLe, hMulLeD⟩ := hValuePos_29
    rw [depthLe_4]
    refine ⟨?_, ?_⟩
    · have e1 : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp (by have := g.hValuePos_2; positivity)
      calc (1 : ℝ) < g.β := hOneLtPowIdentity
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right filterInProof_54.le e1
        _ < μ := hEraseLeadNatDegreeLe
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := hMulLeD
        _ ≤ g.β * sc₂.T := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_of_lt hi) g.hValuePos_2.le)).trans hLeMaxOfLeRight_4) filterInProof_54.le
        _ < (g.β * sc₂.T) ^ c₂ := lt_self_pow₀ hMulEqTransLe (by omega)
        _ ≤ sc.lo := hPowIdentity_216
  have submoduleZMod_124 : 10 * (Fintype.card w.D : ℝ) * sc₁.Y ^ sc₁.n ≤ sc₁.τ * q := by
    rw [hByIdentity_4, hH1NeZero, hFderivLeP]
    have h10Impl : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * sc₂.T) ^ (c + c₂) := by
      have hPowEqBy_4 : 10 ≤ g.β * sc₂.T := by
        have := le_mul_of_one_le_left hLeMaxOfLeRight_3.le hAddBound_15
        linarith
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * sc₂.T * g.β := by gcongr
        _ = 10 * (g.β * sc₂.T) := by ring
        _ ≤ (g.β * sc₂.T) * (g.β * sc₂.T) := mul_le_mul_of_nonneg_right hPowEqBy_4 (by positivity)
        _ = (g.β * sc₂.T) ^ 2 := by ring
        _ ≤ (g.β * sc₂.T) ^ (c + c₂) := pow_le_pow_right₀ hMulEqOneLeMulOfOneLeOfOneLe_14 (by omega)
    calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * sc₂.T) ^ (c + c₂) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc₂.T) ^ (c + c₂)) := by ring
      _ ≤ sc₂.τ * q := mul_le_mul hLeMaxOfLeRight_7 prodMulDistribHprod (by positivity) sc₂.valuePos_2.le
  refine ⟨{ toNeZeroSubmoduleZModDigitsData := subfieldUnits, subalgebraInProof_10 := by rw [hSubNeSubNeZero_2]; exact ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubalgebraIdealCondition.subalgebraInProof_10 w hScInProof_33,
            of_applyInProof := by rw [hH1NeZero]; exact ha, le_one := hle, supp := hsupp, «hat» := submoduleZMod_124,
            hCardBound := by rw [hEncardEqLtOfLeOfLt]; exact hq }, fun X hX => ?_⟩
  show w.IsHomogeneousSubalgebraCondition (subfieldUnits.Y X) (sc₂.T ^ (c + c₂)) (g.β * sc₂.T ^ (c + c₂)) sc₁.e
  rw [hFMembership, ← hAlgebraMapEqBy_6]
  exact minInProof_24.approx X hX

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
