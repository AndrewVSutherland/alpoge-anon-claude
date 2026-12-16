module
public import P.GaloisReductionEstimates.RationalPointHeights.ToNNRealIdeal
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.WitnessUpdates.SubEqSubmoduleSystem

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {adjoinMembership : κ → ℕ} [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership]

private theorem numberFieldLeR {x : L} {r : ℝ} (h : ∀ φ : L →+* ℂ, ‖φ x‖ ≤ r) :
    NumberField.house x ≤ r :=
  (NumberField.canonicalEmbedding.norm_le_iff x r).2 h

private theorem powLeA {N a : ℝ} {d : ℕ} (hd : 0 < d) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (h : N ≤ a ^ d) : N ^ ((1 : ℝ) / d) ≤ a := by
  calc N ^ ((1 : ℝ) / d) ≤ (a ^ d) ^ ((1 : ℝ) / d) := Real.rpow_le_rpow hN h (by positivity)
    _ = a := by rw [one_div, Real.pow_rpow_inv_natCast ha hd.ne']

private theorem botDistinct (p : valuationSubringInProof L) : p.1.isPrimeIffEval ≠ ⊥ := by
  intro h
  have hm : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.isPrimeIffEval := ringHomMembership p.1.ι
  rw [h, Ideal.mem_bot] at hm
  exact (Nat.cast_ne_zero.2 p.1.P.2.ne_zero) hm

namespace AdjoinMembershipNeZeroScData
variable (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership)

theorem disjointInProof_5 : Disjoint D.Ps D.P₂ := by
  rw [Finset.disjoint_left]
  intro p hp hp2
  exact (D.hAlgebraMapStrictBound p hp).2.2.2.2 ((valuationSubringIff_2 D.Qs p).1 hp2)

theorem sumEqLog_2 : ∑ p ∈ D.P₂, w.logCard p = Real.log D.N₀ := by
  classical
  have h := sumMemValuationSubring (L := L) D.Qs (fun _ => (1 : ℝ))
  rw [Finset.filter_true_of_mem fun Q hQ => (D.hValuationConditionDistinct Q hQ).1] at h
  simp only [mul_one] at h
  have hw : ∀ p : valuationSubringInProof L, w.logCard p = Real.log (p.1.P : ℕ) / Module.finrank ℚ L := by
    intro p
    simp only [Ext.logCard]
    rw [w.cardEqFinrank]
  simp only [hw]
  rw [show D.P₂ = valuationSubringInProof_25 D.Qs from rfl, h, AdjoinMembershipNeZeroScData.N₀, Nat.cast_prod,
    Real.log_prod (fun Q _ => by exact_mod_cast Q.2.ne_zero)]

open Classical in
theorem unionEqNumberField (hc : 20 * c₁ + 1 ≤ c) :
    ∃ π : valuationSubringInProof L → 𝓞 L, ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.idealInProof_5 p ≠ ⊥ ∧ D.idealInProof_5 p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c₁ * ((Ideal.absNorm (D.idealInProof_5 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
  have coefficientNormInProof : (1 : ℝ) ≤ D.sc.T := by linarith [D.sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) ≤ D.sc.T := by linarith
  have hT' : D.sc'.T = D.sc.T ^ 20 := D.inner'.2.2.2.2.1
  have hPowEqLeTrans_4 : D.sc.T ≤ D.sc.T ^ 20 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hScEqHT_2 : D.sc'.T ^ c₁ = D.sc.T ^ (20 * c₁) := by rw [hT', ← pow_mul]
  have hd : 0 < Fintype.card w.D := w.cardPos
  have hdr : Fintype.card w.D = Module.finrank ℤ (𝓞 L) := by
    rw [w.cardEqFinrank, NumberField.RingOfIntegers.rank]
  have hm0 : 0 < w.m0 := w.algebraMapInProof_5.hM0Pos
  have hAlgebraMapLeT : (100 : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.hundred
  have hMulPosIdentity_2 : 0 < D.N₀ := Finset.prod_pos fun Q _ => Q.2.pos
  have hN₀ : (1 : ℝ) ≤ D.N₀ := by exact_mod_cast hMulPosIdentity_2
  have hu : ∀ α, D.sc.T ^ c ≤ (D.u α : ℝ) := by
    intro α
    have hq : (1 : ℝ) ≤ (D.q₀ : ℝ) ^ ((((D.finiteTypeEqSpec α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast D.q₀.2.one_lt.le) (by positivity)
    exact le_trans (le_mul_of_one_le_right (pow_nonneg hT0Impl _) hq) (D.hCardBound_2 α)
  have hpowImpl : D.sc.T ^ (20 * c₁) * D.sc.T ≤ D.sc.T ^ c := by
    rw [← pow_succ]; exact pow_le_pow_right₀ coefficientNormInProof hc
  have hPrimeFactorsIdentity : D.sc.T ^ (20 * c₁) ≤ D.sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have mvPowerSeriesPderiv : ∀ α, (D.Ω α : ℝ) = w.m0 * (D.N₀ * D.u α) := by
    intro α; simp only [AdjoinMembershipNeZeroScData.Ω, AdjoinMembershipNeZeroScData.M]; push_cast; ring
  have hIdealEqBot : Ideal.span {((w.m0 : ℕ) : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hm0.ne'
  have hEqInProof_42 := fun p : valuationSubringInProof L => w.algebraMapInProof_5.short p.1.isPrimeIffEval (botDistinct p)
  choose πs hAlgebraicNumbersEqIntermediate 𝔪 scInProof_13 scInProof_14 hφ using hEqInProof_42
  refine ⟨fun p => if p ∈ D.Ps then πs p else ((p.1.P : ℕ) : 𝓞 L), ?_⟩
  intro p hp
  by_cases hPs : p ∈ D.Ps
  · have hn : D.idealInProof_5 p = p.1.isPrimeIffEval * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      rw [AdjoinMembershipNeZeroScData.idealInProof_5, if_pos hPs]; rfl
    obtain ⟨-, hcP, hPdimT, -, -⟩ := D.hAlgebraMapStrictBound p hPs
    obtain ⟨wittVector_115, -, hf⟩ := FrobeniusPrimeWitnesses.idealEqLogIdeal p
    simp only [if_pos hPs]
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have hPle : ((p.1.P : ℕ) : ℝ) ≤ D.sc.T := le_trans (le_self_pow₀ hP1 hd.ne') hPdimT
    have hcTImpl : w.algebraMapInProof ≤ D.sc.T ^ 20 := le_trans (by linarith) hPowEqLeTrans_4
    have hNa : (Ideal.absNorm p.1.isPrimeIffEval : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := by
      rw [wittVector_115]; push_cast
      exact pow_le_pow_right₀ hP1 (by rw [w.cardEqFinrank]; exact hf)
    have hIdealEqBy_20 : (1 : ℝ) ≤ (Ideal.absNorm p.1.isPrimeIffEval : ℝ) := by
      rw [wittVector_115]; push_cast; exact one_le_pow₀ hP1
    have oneLeExpExp : (Ideal.absNorm p.1.isPrimeIffEval : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ ((p.1.P : ℕ) : ℝ) :=
      powLeA hd (by positivity) (by linarith) hNa
    have hIdealIdentity_36 : (1 : ℝ) ≤ (Ideal.absNorm p.1.isPrimeIffEval : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) :=
      Real.one_le_rpow hIdealEqBy_20 (by positivity)
    have hAlgebraMapEqBy_25 : w.algebraMapInProof * ((p.1.P : ℕ) : ℝ) ≤ D.sc.T ^ 20 := by
      calc w.algebraMapInProof * ((p.1.P : ℕ) : ℝ) ≤ D.sc.T * D.sc.T := mul_le_mul (by linarith) hPle (by linarith) hT0Impl
        _ = D.sc.T ^ 2 := by ring
        _ ≤ D.sc.T ^ 20 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    refine ⟨RingHom.mem_ker.1 (hAlgebraicNumbersEqIntermediate p), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have h2 : p.1.isPrimeIffEval * 𝔪 p = ⊥ := by
        rw [← scInProof_13 p, h0]; exact Ideal.span_singleton_eq_bot.2 rfl
      rcases Ideal.mul_eq_bot.1 h2 with h | h
      · exact botDistinct p h
      · have h3 := scInProof_14 p
        rw [h] at h3
        exact hIdealEqBot (le_bot_iff.1 h3)
    · rw [hT']
      refine numberFieldLeR fun φ => ?_
      calc ‖φ (πs p : L)‖
          ≤ w.algebraMapInProof * (Ideal.absNorm p.1.isPrimeIffEval : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) := (hφ p φ).1
        _ ≤ w.algebraMapInProof * ((p.1.P : ℕ) : ℝ) := mul_le_mul_of_nonneg_left oneLeExpExp (by linarith)
        _ ≤ D.sc.T ^ 20 := hAlgebraMapEqBy_25
    · rw [hT']
      refine numberFieldLeR fun φ => ?_
      have h1 : 1 ≤ w.algebraMapInProof * ‖φ (πs p : L)‖ := le_trans hIdealIdentity_36 (hφ p φ).2
      have hpos : 0 < ‖φ (πs p : L)‖ := by
        rcases (norm_nonneg (φ (πs p : L))).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at h1; linarith
      rw [map_inv₀, norm_inv, ← one_div, div_le_iff₀ hpos]
      calc (1 : ℝ) ≤ w.algebraMapInProof * ‖φ (πs p : L)‖ := h1
        _ ≤ D.sc.T ^ 20 * ‖φ (πs p : L)‖ := mul_le_mul_of_nonneg_right hcTImpl (norm_nonneg _)
    · rw [hn, Ne, Ideal.mul_eq_bot, not_or]; exact ⟨botDistinct p, hIdealEqBot⟩
    · rw [hn, scInProof_13 p]; exact Ideal.mul_mono_right (scInProof_14 p)
    · intro α
      have hN : (Ideal.absNorm (D.idealInProof_5 p) : ℝ) ≤ (((p.1.P : ℕ) : ℝ) * w.m0) ^ Fintype.card w.D := by
        rw [hn, map_mul, Ideal.absNorm_span_natCast, ← hdr]; push_cast
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hNa (by positivity)
      have hr := powLeA hd (by positivity) (by positivity) hN
      rw [hScEqHT_2, mvPowerSeriesPderiv α]
      calc D.sc.T ^ (20 * c₁) * (Ideal.absNorm (D.idealInProof_5 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
          ≤ D.sc.T ^ (20 * c₁) * (((p.1.P : ℕ) : ℝ) * w.m0) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = (D.sc.T ^ (20 * c₁) * ((p.1.P : ℕ) : ℝ)) * w.m0 := by ring
        _ ≤ (D.sc.T ^ (20 * c₁) * D.sc.T) * w.m0 := by gcongr
        _ ≤ D.u α * w.m0 := by gcongr; exact le_trans hpowImpl (hu α)
        _ ≤ (D.N₀ * D.u α) * w.m0 := by gcongr; exact le_mul_of_one_le_left (by positivity) hN₀
        _ = w.m0 * (D.N₀ * D.u α) := by ring
  · have hP2 : p ∈ D.P₂ := (Finset.mem_union.1 hp).resolve_left hPs
    have hQ : p.1.P ∈ D.Qs := (valuationSubringIff_2 D.Qs p).1 hP2
    obtain ⟨-, -, hLogLePow_11, -⟩ := D.hValuationConditionDistinct _ hQ
    have hn : D.idealInProof_5 p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
      rw [AdjoinMembershipNeZeroScData.idealInProof_5, if_neg hPs]
    simp only [if_neg hPs]
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have hcast : ((((p.1.P : ℕ) : 𝓞 L)) : L) = ((p.1.P : ℕ) : L) := by simp
    have hmN : w.m0 * D.N₀ ≠ 0 := Nat.mul_ne_zero hm0.ne' hMulPosIdentity_2.ne'
    refine ⟨RingHom.mem_ker.1 (ringHomMembership p.1.ι), Nat.cast_ne_zero.2 p.1.P.2.ne_zero, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hT']
      refine numberFieldLeR fun φ => ?_
      rw [hcast, map_natCast, Complex.norm_natCast]
      exact le_trans hLogLePow_11 hPowEqLeTrans_4
    · rw [hT']
      refine numberFieldLeR fun φ => ?_
      rw [hcast, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
      exact le_trans (inv_le_one_of_one_le₀ hP1) (le_trans coefficientNormInProof hPowEqLeTrans_4)
    · rw [hn, Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hmN
    · rw [hn, Ideal.span_singleton_le_span_singleton]
      exact Nat.cast_dvd_cast (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun Q : Nat.Primes => (Q : ℕ)) hQ) _)
    · intro α
      have hN : (Ideal.absNorm (D.idealInProof_5 p) : ℝ) ≤ ((w.m0 * D.N₀ : ℕ) : ℝ) ^ Fintype.card w.D := by
        rw [hn, Ideal.absNorm_span_natCast, ← hdr, Nat.cast_pow]
      have hr := powLeA hd (by positivity) (by positivity) hN
      rw [hScEqHT_2, mvPowerSeriesPderiv α]
      calc D.sc.T ^ (20 * c₁) * (Ideal.absNorm (D.idealInProof_5 p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
          ≤ D.sc.T ^ (20 * c₁) * ((w.m0 * D.N₀ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = D.sc.T ^ (20 * c₁) * ((w.m0 : ℝ) * D.N₀) := by push_cast; ring
        _ ≤ D.u α * ((w.m0 : ℝ) * D.N₀) := by gcongr; exact le_trans hPrimeFactorsIdentity (hu α)
        _ = w.m0 * (D.N₀ * D.u α) := by ring

end AdjoinMembershipNeZeroScData
end ZeroFreeHalfPlane.Field.QuantitativeImpl
