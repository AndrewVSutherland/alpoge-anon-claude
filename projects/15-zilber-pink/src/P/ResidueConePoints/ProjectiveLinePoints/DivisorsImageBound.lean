module
public import P.GaloisReductionEstimates.FiltrationReduction.ErrToF
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZMod
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound
public import P.ResidueConePoints.ProjectiveLinePoints.ZModGtElim
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixNonneg

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.CeilLtAddOneHcTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
  {N : ℕ} [NeZero N] {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

namespace OneLtMulOfLeOfLtLtSelfPowTheory

theorem expBound_4 {c c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) : (62 + (c' + 7)) * 90 ≤ c := by
  have h1 : 62 + (c' + 7) ≤ c' + 100 := by
    rw [Nat.add_comm 62 (c' + 7), Nat.add_assoc]; exact Nat.add_le_add_left (by norm_num) c'
  have h2 : (62 + (c' + 7)) * 90 ≤ (c' + 100) * 2000 := Nat.mul_le_mul h1 (by norm_num)
  exact h2.trans (by rw [Nat.mul_comm]; exact hc)

theorem rangeLeAdd {T β R₀ kkImpl : ℝ} {c c' : ℕ} (hT : 100 ≤ T) (hAddBound_15 : 1 ≤ β) (hAddLePow_4 : kkImpl + 2 ≤ T ^ 62)
    (hk0Impl : 0 ≤ kkImpl) (hR0Impl : 0 ≤ R₀) (hPowBound_89 : R₀ ≤ 3 * β * T ^ 6) (hc : 2000 * (c' + 100) ≤ c) :
    ((kkImpl + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 90 ≤ (β * T) ^ c := by
  have hexpImpl : (62 + (c' + 7)) * 90 ≤ c := expBound_4 hc
  have h6Impl : 6 ≤ c' + 6 := Nat.le_add_left 6 c'
  have hMulLeOne_2 : c' ≤ c' + 6 := Nat.le_add_right c' 6
  have hT0Impl : (0 : ℝ) < T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hBaseIdentity_4 : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have isometryInProof_8 : T ≤ β * T := le_mul_of_one_le_left hT0Impl.le hAddBound_15
  have hPowEqPowMul : β ^ 6 * T ^ 6 = (β * T) ^ 6 := by ring
  have hPowEqLeSelfPow_8 : β ≤ β ^ 6 := le_self_pow₀ hAddBound_15 (by norm_num)
  have hPowEqPowLePowRight_37 : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ hAddBound_15 (by norm_num)
  have subgroupInProof_18 : 0 < T ^ 6 := by positivity
  have hA : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    rw [← hPowEqPowMul]
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hPowEqPowLePowRight_37 subgroupInProof_18.le
  have hR : R₀ ≤ 3 * (β * T) ^ 6 := by
    have : 3 * β * T ^ 6 ≤ 3 * (β * T) ^ 6 := by
      rw [← hPowEqPowMul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPowEqLeSelfPow_8 subgroupInProof_18.le) (by norm_num)
    exact hPowBound_89.trans this
  have hAddNeZero_4 : (1 : ℝ) ≤ (β * T) ^ 6 := one_le_pow₀ hBaseIdentity_4
  have hPowEqLeSelfPow_40 : β * T ≤ (β * T) ^ 6 := le_self_pow₀ hBaseIdentity_4 (by norm_num)
  have hMulDivisibility : (β * T) ^ 6 ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ hBaseIdentity_4 h6Impl
  have hpc : (β * T) ^ c' ≤ (β * T) ^ (c' + 6) := pow_le_pow_right₀ hBaseIdentity_4 hMulLeOne_2
  have hValueNonneg_41 : (β * T) ^ (c' + 7) = (β * T) ^ (c' + 6) * (β * T) := pow_succ _ _
  have hS : ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 ≤ (β * T) ^ (c' + 7) := by
    have h8Impl : 8 * (β * T) ^ (c' + 6) ≤ (β * T) ^ (c' + 6) * (β * T) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hValueNonneg_41]; linarith
  have hS0 : 0 ≤ ((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100 := by positivity
  have hPowEqPowLePowLeft_28 : kkImpl + 2 ≤ (β * T) ^ 62 := hAddLePow_4.trans (pow_le_pow_left₀ hT0Impl.le isometryInProof_8 62)
  have hprodImpl : (kkImpl + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
      (β * T) ^ (62 + (c' + 7)) := by
    rw [pow_add]; exact mul_le_mul hPowEqPowLePowLeft_28 hS hS0 (by positivity)
  calc _ ≤ ((β * T) ^ (62 + (c' + 7))) ^ 90 := pow_le_pow_left₀ (by positivity) hprodImpl 90
    _ = (β * T) ^ ((62 + (c' + 7)) * 90) := (pow_mul _ _ _).symm
    _ ≤ (β * T) ^ c := pow_le_pow_right₀ hBaseIdentity_4 hexpImpl

theorem cardLePow_2 {T e τ : ℝ} {c : ℕ} (hT : 100 ≤ T) (he0 : 0 < e) (hEBound : e ≤ 1 / T) (he : e ≤ (T ^ c)⁻¹)
    (hτ : τ ≤ (e / T) ^ 4) (hc : 900 ≤ c) : τ / 4 ≤ (T ^ 900)⁻¹ := by
  have hT0Impl : (0 : ℝ) < T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hEncardEqLtOfLeOfLt : 1 / T ≤ 1 := by rw [div_le_one hT0Impl]; exact coefficientNormInProof
  have hMulLeOne_5 : e / T ≤ 1 := (div_le_self he0.le coefficientNormInProof).trans (hEBound.trans hEncardEqLtOfLeOfLt)
  have h1 : (e / T) ^ 4 ≤ e / T := pow_le_of_le_one (by positivity) hMulLeOne_5 (by norm_num)
  have h2 : e / T ≤ e := div_le_self he0.le coefficientNormInProof
  have h3 : (T ^ c)⁻¹ ≤ (T ^ 900)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hc)
  linarith

theorem powBoundInProof_766 {T x : ℝ} (hT : 100 ≤ T) (hx : x ≤ T) : 8 * x * (T ^ 900)⁻¹ ≤ 1 / 2 := by
  have hT0Impl : (0 : ℝ) < T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hPowIdentity_323 : 16 * T ≤ T ^ 900 :=
    calc 16 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) hT0Impl.le
      _ = T ^ 2 := (_root_.sq T).symm
      _ ≤ T ^ 900 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hp0 : 0 < T ^ 900 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem addLePow_58 {T kkImpl : ℝ} (hT : 100 ≤ T) (realInProof_83 : kkImpl ≤ T ^ 61) : kkImpl + 2 ≤ T ^ 62 := by
  have hT0Impl : (0 : ℝ) < T := by linarith
  have h1 : 100 * T ^ 61 ≤ T ^ 62 := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
  have h2 : (1 : ℝ) ≤ T ^ 61 := one_le_pow₀ (by linarith)
  linarith

theorem expLePow {T kkImpl : ℝ} (hT : 100 ≤ T) (hAddLePow_4 : kkImpl + 2 ≤ T ^ 62) : (kkImpl + 2) * (T ^ 190)⁻¹ ≤ 1 / 2 := by
  have hT0Impl : (0 : ℝ) < T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hp0 : 0 < T ^ 190 := by positivity
  have hLogEqLogLeLog_8 : 100 ≤ T ^ 128 := hT.trans (le_self_pow₀ coefficientNormInProof (by norm_num))
  have hsplit : T ^ 190 = T ^ 62 * T ^ 128 := by rw [← pow_add]
  have hLogIdentity_14 : 2 * T ^ 62 ≤ T ^ 190 := by
    rw [hsplit]
    calc 2 * T ^ 62 ≤ T ^ 128 * T ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 62 * T ^ 128 := mul_comm _ _
  rw [← div_eq_mul_inv, div_le_iff₀ hp0]
  linarith

theorem logLePow_82 {T x : ℝ} (hT : 100 ≤ T) (hx : 1 + |x| ≤ T ^ 62) : Real.log (1 + |x|) ≤ T ^ 2 := by
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hpos : 0 < 1 + |x| := by positivity
  calc Real.log (1 + |x|) ≤ Real.log (T ^ 62) := Real.log_le_log hpos hx
    _ = 62 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 62 * T := by have := Real.log_le_sub_one_of_pos hT0Impl; linarith
    _ ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) hT0Impl.le
    _ = T ^ 2 := (_root_.sq T).symm

end OneLtMulOfLeOfLtLtSelfPowTheory

open Classical in
theorem divisorsImageBound_4 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hAddLeFoldl : w.RpowNonnegCondition c sc g)
    (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (cN : Fin k → ℤ)
    (hinj : Function.Injective cN) (hrange : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1) (D : BinaryForms.Data w.W.M k)
    (hg : ∀ v, D.g v = toF (matrixInProof_31 ((cN v : ℤ) : 𝓞 L))) (hR : ∀ v, D.R v = divisorsImage.R₀) (hfin : ∀ v, w.RangeStepCondition (D.z v))
    (hD : ∀ v, w.heightImpl (D.z v) ≤ (g.β * sc.T) ^ c')
    (hlab : ∀ v, sc.ω.EvalGtNcardCondition (sc.T ^ 190)⁻¹ fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.ScCondition P sc.n (sc.τ / 4) E divisorsImage.V →
        dist (w.polynomialIdentity P (D.z v)) (w.derivationInProof.lNeCard P sc.n divisorsImage.b
          (submoduleZMod_3 E (none, divisorsImage.τ) (some (.inr divisorsImage.j), divisorsImage.τ) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹) :
    MatrixLabSubmoduleSomeData w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) ((g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + divisorsImage.R₀) ((g.β * sc.T) ^ c') divisorsImage.j divisorsImage.τ divisorsImage.b k divisorsImage.V cN D ∧
      (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, -⟩, -, expInProof_150, hPowBound_72, hLoBound_3, hLatticeEqBy_2, -, -, -⟩ := hAddLeFoldl.1
  have hω : w.subalgebraInProof sc.ω := hAddLeFoldl.2.2.1.subalgebraInProof_10
  have hAlgebraMapEqLogBound : w.algebraMapInProof ^ 10 ≤ sc.T := hAddLeFoldl.2.2.2
  have hc2Impl : 2 ≤ c := by omega
  have hHrange : 62 ≤ c := by omega
  have hPowIdentity_34 : 200 ≤ c := by omega
  have hHrange_4 : 900 ≤ c := by omega
  have hc1 : 1 < c := by omega
  have filterInProof_54 : 0 < g.β := g.hValuePos
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hMatrixNonneg_3 : 0 < divisorsImage.matrixInProof_19 := lt_of_lt_of_le filterInProof_54 divisorsImage.hMatrixBound_3
  have hPowEqLeCeil_2 : sc.T ^ 60 ≤ k := hk ▸ Nat.le_ceil _
  have realInProof_83 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ coefficientNormInProof
    rw [hk]; linarith only [h1, h2, h3]
  have hk3 : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, hPowEqLeCeil_2, hT]
    exact_mod_cast this
  have hk0Impl : 0 < k := by omega
  have hAddLePow_4 : (k : ℝ) + 2 ≤ sc.T ^ 62 := OneLtMulOfLeOfLtLtSelfPowTheory.addLePow_58 hT realInProof_83
  have hPowIdentity_214 : sc.T ^ 62 ≤ (g.β * sc.T) ^ c :=
    (pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hAddBound_15) 62).trans (pow_le_pow_right₀ hBaseIdentity_4 hHrange)
  have hhi : 2 * g.β * sc.T ≤ g.β * sc.T ^ 2 := by
    have : 2 * sc.T ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) hT0Impl.le
    have h := mul_le_mul_of_nonneg_left this filterInProof_54.le
    rw [_root_.sq]; linarith
  obtain ⟨-, -, -, -, -, hPowBound_89, hk2Impl, -, -⟩ := ZeroFreeHalfPlane.LeOfPowLePowLeftInvAntiTheory.matrixNonneg_3 (c := c) (k := k) (hi := 2 * g.β * sc.T)
    hPowIdentity_34 hT hPowBound_72 hMatrixNonneg_3.le divisorsImage.hMatrixLePow sc.valuePos he hhi hPowEqLeCeil_2
  have hExpEqBy_24 : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt hAddBound_15 (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left expInProof_150 filterInProof_54.le
      _ < (g.β * sc.T) ^ c := lt_self_pow₀ h1 hc1
      _ ≤ sc.lo := hLoBound_3
  have hscImpl := ZeroFreeHalfPlane.oneStrictBound_6 divisorsImage.of_applyInProof divisorsImage.lamCondition divisorsImage.le_one (isLocalHomInProof_8 := sc.lo) hMatrixNonneg_3.le hAddBound_15 hExpEqBy_24
  have hValueIdentity := ZeroFreeHalfPlane.oneStrictBound_6 divisorsImage.of_applyInProof divisorsImage.lamCondition divisorsImage.le_one (isLocalHomInProof_8 := g.β * sc.T + 1) (matrixInProof_19 := 1) zero_le_one hAddBound_15
    (by have := mul_le_mul_of_nonneg_left expInProof_150 filterInProof_54.le; linarith)
  have hSupportIdentity_9 : ∀ α m μ, divisorsImage.a α m μ ≠ 0 → μ < g.β * sc.T + 1 := by
    intro α m μ hNeInProof
    refine (hValueIdentity.2.2 α m μ ?_).2
    show (1 : ℝ).toNNReal * divisorsImage.a α m μ ≠ 0
    simpa using hNeInProof
  have hDivisorsImageDistinct_4 : ∀ m μ, (divisorsImage.a (none, divisorsImage.τ) m μ : ℝ) - divisorsImage.a (some (.inr divisorsImage.j), divisorsImage.τ) m μ ≠ 0 →
      (0 ≤ μ ∧ μ ≤ 2 * g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ divisorsImage.matrixInProof_19 * ((divisorsImage.a (none, divisorsImage.τ) m μ : ℝ) - divisorsImage.a (some (.inr divisorsImage.j), divisorsImage.τ) m μ) ∧
        divisorsImage.matrixInProof_19 * ((divisorsImage.a (none, divisorsImage.τ) m μ : ℝ) - divisorsImage.a (some (.inr divisorsImage.j), divisorsImage.τ) m μ) ≤ μ := by
    intro m μ hNeInProof
    obtain ⟨h1, h2⟩ := divisorsImage.completionIdentity m μ hNeInProof
    have hμ : μ < g.β * sc.T + 1 := by
      by_cases ha : divisorsImage.a (none, divisorsImage.τ) m μ = 0
      · have hb : divisorsImage.a (some (.inr divisorsImage.j), divisorsImage.τ) m μ ≠ 0 := by
          intro hb; apply hNeInProof; rw [ha, hb]; simp
        exact hSupportIdentity_9 _ m μ hb
      · exact hSupportIdentity_9 _ m μ ha
    have : 0 < g.β / sc.T ^ 2 := by positivity
    exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  have hsg := ZeroFreeHalfPlane.matrixDistinct_3 (n := sc.n) (i := ((none : Option (σ₀ ⊕ σ₁)), divisorsImage.τ))
    (j := (some (Sum.inr divisorsImage.j), divisorsImage.τ)) (matrixInProof_20 := g.β * sc.T ^ 2) (lo := 0) (hi := 2 * g.β * sc.T) hMatrixNonneg_3 hhi
    hk0Impl hk2Impl divisorsImage.int hDivisorsImageDistinct_4
  have hcardTImpl : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    have hd : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by
      exact_mod_cast (Module.finrank_eq_card_basis w.b).symm
    have hg' : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [Fintype.card_eq_nat_card]; exact IsGalois.card_aut_eq_finrank ℚ L
    rw [Fintype.card_prod, Nat.cast_mul, hg', ← hd, mul_comm]
    exact divisorsImage.card
  have hMatrixBound_4 : (100 : ℝ) ≤ g.β * sc.T ^ 2 := by
    have h1 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
    have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hAddBound_15
    linarith
  have hInjectiveGt : sc.ω.EvalGtNcardCondition (sc.T ^ 190)⁻¹ fun P => Function.Injective fun v => (cN v : ZMod P) := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (TotalDegreeRegularCondition.arithmeticInProof_4 _ fun P hP => ?_) (by positivity) fun _ _ h => h
    intro v v' hvv
    have hScInProof : sc.lo ≤ (P : ℝ) := (sc.existsComputableEffectiveCase P hP).1
    have coreInProof : (k : ℝ) + 2 < ((P : ℕ) : ℝ) := by
      have h1 : sc.T ^ 62 < (g.β * sc.T) ^ c + 1 := by linarith
      have : (k : ℝ) + 2 < sc.lo + 1 := by linarith
      have hLogIdentity_14 : (k : ℝ) + 2 < sc.T ^ 62 + 1 := by linarith
      have hlo : sc.T ^ 62 ≤ sc.lo := hPowIdentity_214.trans hLoBound_3
      have hPowEqPowLePowLeft_10 : (k : ℝ) + 2 ≤ sc.lo := hAddLePow_4.trans hlo
      have hMapMulIdentity_2 : (k : ℝ) + 2 < (k : ℝ) + 3 := by linarith
      have hAddEqHk : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
        have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
          rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
        have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ coefficientNormInProof
        linarith
      linarith
    have hAddEqCore : (k : ℤ) + 2 < ((P : ℕ) : ℤ) := by exact_mod_cast coreInProof
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hvv
    have h0 : cN v' - cN v = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hd ?_
      obtain ⟨a1, a2⟩ := hrange v
      obtain ⟨b1Impl, b2Impl⟩ := hrange v'
      rw [abs_lt]; constructor <;> omega
    exact hinj (by omega)
  have differentiableOnEqExp : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2 := by
    intro v
    obtain ⟨h1, h2⟩ := hrange v
    have h1Impl : -((k : ℝ) + 2) ≤ (cN v : ℝ) := by exact_mod_cast h1
    have h2' : (cN v : ℝ) ≤ -1 := by exact_mod_cast h2
    have habs : |(cN v : ℝ)| ≤ k + 2 := by rw [abs_le]; constructor <;> linarith
    have hAddEqHk : (k : ℝ) + 3 ≤ sc.T ^ 62 := by
      have h1 : 100 * sc.T ^ 61 ≤ sc.T ^ 62 := by
        rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hT (by positivity)
      have h2 : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ coefficientNormInProof
      linarith
    exact OneLtMulOfLeOfLtLtSelfPowTheory.logLePow_82 hT (by linarith)
  have hAlgebraMapLeT : w.algebraMapInProof ≤ sc.T := by
    by_cases h : 1 ≤ w.algebraMapInProof
    · exact (le_self_pow₀ h (by norm_num)).trans hAlgebraMapEqLogBound
    · push Not at h; linarith
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.existsComputableEffectiveCase P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.hLogLeT
  have hV : ∀ α, Loc (divisorsImage.V α) := by
    intro α
    cases α with
    | none => exact w.locInProof_17 1 (X := divisorsImage.X) (divisorsImage.valuationIdentity_2.1.comp Prod.fst)
    | some γ => exact w.locInProof_17 1 (divisorsImage.noneInProof γ).1
  have heq : ∀ τ', τ' ≠ divisorsImage.τ → divisorsImage.b (none, τ') = divisorsImage.b (some (.inr divisorsImage.j), τ') := by
    intro τ' h
    show (fun m μ => divisorsImage.matrixInProof_19.toNNReal * divisorsImage.a (none, τ') m μ) =
      fun m μ => divisorsImage.matrixInProof_19.toNNReal * divisorsImage.a (some (.inr divisorsImage.j), τ') m μ
    rw [divisorsImage.eq τ' h]
  have hValueEqZero_16 : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + divisorsImage.R₀ := by
    intro v
    rw [hR v]; have : 0 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 := by positivity
    linarith
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 :=
    mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)).trans (one_le_pow₀ coefficientNormInProof)) filterInProof_54.le
  have hMatrixLeR : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + divisorsImage.R₀ := by
    have := Nat.cast_nonneg (α := ℝ) divisorsImage.R₀; linarith
  have hτ : 0 ≤ sc.τ / 4 := by have := sc.valuePos_2; linarith
  have hLe_10 := OneLtMulOfLeOfLtLtSelfPowTheory.cardLePow_2 hT sc.valuePos sc.addLeLog he sc.hPowBound_2 hHrange_4
  exact ⟨{
    hT := hT
    hn := hn
    hcard := divisorsImage.card
    hb := hscImpl.1
    hMatrixBound_4 := hMatrixBound_4
    hMatrixBound_2 := fun i m μ => (hscImpl.2.1 i m μ).trans divisorsImage.hMatrixLePow
    he₁ := he₁
    hMatrixLeR := hMatrixLeR
    hsupp := hscImpl.2.2
    realInProof_4 := fun P hP => (sc.existsComputableEffectiveCase P hP).1
    hint := hsg.1
    hk := hk3
    hMatrixBound := hsg.2.2
    heq := heq
    hV := hV
    hω := hω
    hAlgebraMapLeT := hAlgebraMapLeT
    submoduleZMod_7 := PairMemDomUpperData.submoduleZMod_66 hc2Impl hAddLeFoldl hω divisorsImage
    hτ := hτ
    hLe_10 := hLe_10
    hCardBound_5 := OneLtMulOfLeOfLtLtSelfPowTheory.powBoundInProof_766 hT hcardTImpl
    hc := hinj
    hneg := hrange
    differentiableOnEqExp := differentiableOnEqExp
    hInjectiveGt := hInjectiveGt
    hg := hg
    hR := hValueEqZero_16
    hfin := hfin
    hD := hD
    hlab := hlab
    hε := OneLtMulOfLeOfLtLtSelfPowTheory.expLePow hT hAddLePow_4
    hΛ := (OneLtMulOfLeOfLtLtSelfPowTheory.rangeLeAdd hT hAddBound_15 hAddLePow_4 (Nat.cast_nonneg k) (Nat.cast_nonneg divisorsImage.R₀) hPowBound_89 hc).trans hLatticeEqBy_2 }, hcardTImpl⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.CeilLtAddOneHcTheory
