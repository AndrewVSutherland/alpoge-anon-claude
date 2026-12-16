module
public import P.GaloisReductionEstimates.RationalPointHeights.LogLeZMod
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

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

namespace TilesIsGaloisTheory

variable (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership)

theorem neZeroInProof_2 (dataInProof_11 : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership) : NeZero w.m0 := ⟨Nat.pos_iff_ne_zero.mp w.algebraMapInProof_5.hM0Pos⟩

instance instNeZero_5 : NeZero D.N₀ :=
  ⟨Finset.prod_ne_zero_iff.mpr fun Q _ => Q.2.ne_zero⟩

instance instNeZero (α : κ) : NeZero (D.M α) := by
  have h := NeZero.ne (adjoinMembership α)
  rw [D.hAdjoinMembershipEqProd α] at h
  exact ⟨mul_ne_zero (NeZero.ne D.N₀) (right_ne_zero_of_mul (left_ne_zero_of_mul h))⟩

instance instNeZero_3 : NeZero D.v₁ := by
  refine ⟨fun h => ?_⟩
  have h1 := D.hPowBound_28
  rw [h, Nat.cast_zero] at h1
  have h2 : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.tEqLeSelfPowLe]) c
  linarith

instance instNeZero_2 (α : κ) : NeZero (D.v' α) := by
  have h := NeZero.ne powIdentityMembership
  rw [D.hAdjoinMembershipIdentity α] at h
  exact ⟨right_ne_zero_of_mul h⟩

def submoduleExpIdentity_11 (X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership) (i : κ × Fin D.N) : MixedSampleSpace → expIdentity w.D (D.M i.1) :=
  fun o => expIdentity_13 w.m0 (D.M i.1) (X i o)

def InvNonnegCondition_2 (a : ℕ) (s : UltrafilterTendstoAtTopRepData) : Prop :=
  s.ω = D.scInProof.ω ∧ s.n = D.scInProof.n ∧ s.lo = D.scInProof.lo ∧ s.Y = D.scInProof.Y ∧ s.T = D.scInProof.T ∧ s.τ = D.scInProof.τ ∧
    s.G = D.scInProof.G ∧ s.e = (D.scInProof.T ^ a)⁻¹ ∧ w.RpowNonnegCondition a s D.g

def InvNonnegCondition (s s₁ : UltrafilterTendstoAtTopRepData) : Prop :=
  s₁.n = 1 ∧ s₁.ω = s.ω ∧ s₁.T = s.T ∧ s₁.e = s.e ∧ s₁.τ = s.τ ∧ s₁.G = s.G ∧ s₁.lo = s.lo ∧ s₁.Y = s.Y

def AlgebraMapCardCondition (w : PairMemDomUpperData L) (s sU : UltrafilterTendstoAtTopRepData) : Prop :=
  sU.ω = s.ω ∧ sU.n = s.n ∧ sU.lo = s.lo ∧ sU.Y = s.Y ∧ sU.T = s.T ∧ sU.τ = s.τ ∧
    sU.e = s.T ^ 2 * s.e ∧ sU.G = 50 * w.algebraMapInProof * ((Fintype.card w.D : ℝ) + 2) ^ 2 * s.T * s.G ∧
    60 * (Fintype.card w.D : ℝ) * s.e ≤ sU.e ∧ (Fintype.card w.D : ℝ) * s.e + sU.e / 2 ≤ 1 / 10 ∧
    Real.log (s.G / s.e) ≤ sU.T

theorem existsDualConditionCoefficientNorm (a : ℕ) (ha : 20 ≤ a) (hc₁ : 4 * a + 4 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) :
    ∃ s s₁ sU : UltrafilterTendstoAtTopRepData, InvNonnegCondition_2 D a s ∧ InvNonnegCondition s s₁ ∧ AlgebraMapCardCondition w s sU := by
  obtain ⟨-, -, -, -, -, -, hArithmeticActionMemSubmodule, hτ, he, -, -, -, hAddLeFoldl⟩ := D.dualCondition_2
  set sc := D.scInProof with hscImpl
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hac : a ≤ c₁ := by omega
  have hEqInProof_37 : 0 < sc.T ^ a := pow_pos hT0Impl a
  have hG : sc.T ≤ sc.G := sc.maxBound
  have hG0Impl : 0 ≤ sc.G := by linarith
  have hAlgebraMapLeT : (100 : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.hundred
  have hd : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.finrankPos
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hcLT : w.algebraMapInProof ^ 10 ≤ sc.T := hAddLeFoldl.2.2.2
  have hWa : w.AlgebraMapCondition_4 a sc D.g sc.T := PairMemDomUpperData.AlgebraMapCondition_4.oneLePowOneLeMulOfOneLeOfOneLe w hAddLeFoldl.2 coefficientNormInProof hac
  have hsplit : sc.T ^ a = sc.T ^ (a - 2) * sc.T ^ 2 := by rw [← pow_add]; congr 1; omega
  have hUe : sc.T ^ 2 * (sc.T ^ a)⁻¹ = (sc.T ^ (a - 2))⁻¹ := by
    rw [hsplit]; field_simp
  have hUle : sc.T ^ 2 * (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [hUe, one_div]
    exact inv_anti₀ hT0Impl (le_self_pow₀ coefficientNormInProof (by omega))
  have hSingleIdentityDivisibility : (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.mpr hEqInProof_37.le) (one_le_pow₀ coefficientNormInProof)
  have valuationInProof_89 : sc.τ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h1 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      field_simp; ring
    rw [h1]
    exact hτ.trans (inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hc₁))
  have qIdentity : sc.e ≤ (sc.T ^ a)⁻¹ := by
    rw [he]; exact inv_anti₀ hEqInProof_37 (pow_le_pow_right₀ coefficientNormInProof hac)
  have hAnalyticAtEqBy : (sc.G / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.hPowBound
    have h2 : sc.G / (sc.T ^ a)⁻¹ ≤ sc.G / sc.e := div_le_div_of_nonneg_left hG0Impl sc.valuePos qIdentity
    exact pow_le_pow_left₀ (div_nonneg hG0Impl (inv_nonneg.mpr hEqInProof_37.le)) h2 20
  have hK1 : (1 : ℝ) ≤ 50 * w.algebraMapInProof * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have hOneLeMul_2 : 50 * w.algebraMapInProof * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ sc.T := by
    have h1 : ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ (2 * w.algebraMapInProof) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : 50 * w.algebraMapInProof * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ 200 * w.algebraMapInProof ^ 3 := by nlinarith
    have h3 : 200 * w.algebraMapInProof ^ 3 ≤ w.algebraMapInProof ^ 5 := by
      have : (200 : ℝ) ≤ w.algebraMapInProof ^ 2 := by nlinarith
      have h4 : 0 ≤ w.algebraMapInProof ^ 3 := pow_nonneg (by linarith) 3
      nlinarith
    have h5 : w.algebraMapInProof ^ 5 ≤ w.algebraMapInProof ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  let s : UltrafilterTendstoAtTopRepData :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := (sc.T ^ a)⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo, Y := sc.Y
      existsComputableEffectiveCase := sc.existsComputableEffectiveCase, nBound := sc.nBound, hLogLeT := sc.hLogLeT, tEqLeSelfPowLe := sc.tEqLeSelfPowLe, maxBound := sc.maxBound
      valuePos := inv_pos.mpr hEqInProof_37, addLeLog := hSingleIdentityDivisibility.trans hUle, valuePos_2 := sc.valuePos_2, hPowBound_2 := valuationInProof_89, hPowBound := hAnalyticAtEqBy }
  let s₁ : UltrafilterTendstoAtTopRepData :=
    { s with n := 1, nBound := le_rfl
             hLogLeT := by rw [Nat.cast_one, one_mul]; exact sc.logBound_47 }
  have hK0 : (0 : ℝ) ≤ 50 * w.algebraMapInProof * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by linarith
  have hInfinitePlaceIdentity_2 : 0 < sc.T ^ 2 * (sc.T ^ a)⁻¹ := mul_pos (pow_pos hT0Impl 2) (inv_pos.mpr hEqInProof_37)
  have hGT : 0 ≤ sc.T * sc.G * (sc.T ^ a)⁻¹ := mul_nonneg (mul_nonneg hT0Impl.le hG0Impl) (inv_nonneg.mpr hEqInProof_37.le)
  have hAlgebraMapCard : (50 * w.algebraMapInProof * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G / (sc.T ^ 2 * (sc.T ^ a)⁻¹)) ^ 20
      ≤ sc.ω.Λ := by
    refine le_trans ?_ hAnalyticAtEqBy
    refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (mul_nonneg hK0 hT0Impl.le) hG0Impl) hInfinitePlaceIdentity_2.le) ?_ 20
    rw [div_le_div_iff₀ hInfinitePlaceIdentity_2 (inv_pos.mpr hEqInProof_37)]
    nlinarith [mul_le_mul_of_nonneg_left hOneLeMul_2 hGT]
  let sU : UltrafilterTendstoAtTopRepData :=
    { s with e := sc.T ^ 2 * (sc.T ^ a)⁻¹, G := 50 * w.algebraMapInProof * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G
             valuePos := hInfinitePlaceIdentity_2, addLeLog := hUle
             maxBound := by
               have : sc.T ≤ sc.T * sc.G := le_mul_of_one_le_right hT0Impl.le (by linarith)
               nlinarith
             hPowBound_2 := by
               refine valuationInProof_89.trans (pow_le_pow_left₀ (div_nonneg (inv_nonneg.mpr hEqInProof_37.le) hT0Impl.le) ?_ 4)
               exact div_le_div_of_nonneg_right hSingleIdentityDivisibility hT0Impl.le
             hPowBound := hAlgebraMapCard }
  have hdT : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have : w.algebraMapInProof ≤ w.algebraMapInProof ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have he0 : 0 ≤ (sc.T ^ a)⁻¹ := inv_nonneg.mpr hEqInProof_37.le
  have relIndexInProof_2 : 60 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hT0Impl.le
  refine ⟨s, s₁, sU, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨⟨le_rfl, hArithmeticActionMemSubmodule⟩, hWa.1⟩, hWa⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, s.logBound_69⟩⟩
  · show 60 * (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹
    have : 60 * (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right this he0
  · show (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ + sc.T ^ 2 * (sc.T ^ a)⁻¹ / 2 ≤ 1 / 10
    have h1 : (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ := by
      have : (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right this he0
    have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
    linarith

end TilesIsGaloisTheory
end ZeroFreeHalfPlane.Field.QuantitativeImpl
