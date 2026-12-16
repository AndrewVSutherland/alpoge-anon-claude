module
public import P.Framework.DyadicCycleBound.ParameterChoices.Restrict
public import P.Framework.DyadicCycleBound.SortingByKeys.ColInl
import P.Framework.DyadicCycleBound.ParameterChoices.SubgroupIffMatrix
import P.Framework.DyadicCycleBound.ParameterChoices.PowBound

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def cInProof_2 (C K L v u : ℕ) : AddBoxData :=
  ⟨3 * L, C * K * L * v * logLeNatAbs u, C * K * L * v * logLeNatAbs u, 0, C * L * v⟩

def SecNilIsNilpotentSecData (x C C' : ℕ) : Prop := ∀ (V : Val) (frameInProof : Frame) (T h i₀ i₁ v₀ K n : ℕ), FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n →
  ∀ (i W N k τ w L v : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 k + 1 → N ≤ 2 ^ k → C' * (τ + k + T) ^ 5 ≤ w →
    n ∣ w → W * 2 ^ k * (x ^ L * w) ≤ v → 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) ≤ v → C' * v₀ ≤ v →
    C' * v ≤ 2 ^ T → HFCondition frameInProof T h i (cInProof_2 C' K L v (x ^ L * w)) W N τ (x ^ L * w)

theorem maximalIdealIdentity {x c c₂ C : ℕ} (h1 : 2 ≤ c) (h2 : c ^ 8 ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C) (h5 : 2 ≤ c₂)
    (H : ValFrameCondition_2 x c c₂ C) :
    ∃ C', SecNilIsNilpotentSecData x C C' := by
  have hc0 : 0 < c := by omega
  have hx : 64 * c ≤ x := by
    have hMDivisibility : 64 ≤ c ^ 7 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 7)
    calc 64 * c ≤ c ^ 7 * c := Nat.mul_le_mul_right _ hMDivisibility
      _ = c ^ 8 := by ring
      _ ≤ x := h2
  have hC : c₂ ≤ 2 ^ C := le_trans (Nat.le_self_pow (by norm_num) _) h3
  obtain ⟨A, hA⟩ : ∃ A, A = C + 5 * 10 ^ 15 + 2004 * (2 * C + 7) ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (8 * C + 28) ^ 5 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C * (2 * C + 12) := ⟨_, rfl⟩
  refine ⟨P + Q + 2 * A + 3 * C + 48, ?_⟩
  generalize hC' : P + Q + 2 * A + 3 * C + 48 = C'
  intro V frameInProof T h i₀ i₁ v₀ K n E i W N k τ w L v hi hi' hL hN hw hn hW hvImpl hv₀ hT
  have hderivPowAt : 10 ^ 8 ≤ T := E.2.2.1
  have hK : 0 < K := E.2.2.2.2.2.1
  have hL1Impl : 1 ≤ L := by omega
  obtain ⟨S, hS⟩ : ∃ S, S = τ + k + T := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := by omega
  have hw' : C' * S ^ 5 ≤ w := by rw [hS]; exact hw
  have hSEqRange : C' * S ≤ w := le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) S)) hw'
  have hxC : x ≤ C' := by omega
  have hMulEqLeTrans_12 : x * v₀ ≤ v := le_trans (Nat.mul_le_mul_right _ hxC) hv₀
  have hT' : C * v ≤ 2 ^ T := le_trans (Nat.mul_le_mul_right _ (by omega)) hT
  have hIsWeightedHomogeneousGtOne : (τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4) ^ 5 ≤ w := by
    have e1 : τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4 ≤ (8 * C + 28) * S := by
      have a1 : 8 * C ≤ 8 * C * S := Nat.le_mul_of_pos_right _ hS1
      have a2 : (8 * C + 28) * S = 8 * C * S + 28 * S := by ring
      omega
    calc _ ≤ ((8 * C + 28) * S) ^ 5 := Nat.pow_le_pow_left e1 5
      _ = P * S ^ 5 := by rw [hP, mul_pow]
      _ ≤ C' * S ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hw'
  have hLogBound_49 : C * (k + 2 * C + 5 + 6) ≤ w := by
    have e1 : k + 2 * C + 11 ≤ (2 * C + 12) * S := by
      have a1 : 2 * C ≤ 2 * C * S := Nat.le_mul_of_pos_right _ hS1
      have a2 : (2 * C + 12) * S = 2 * C * S + 12 * S := by ring
      omega
    calc C * (k + 2 * C + 5 + 6) ≤ C * ((2 * C + 12) * S) := Nat.mul_le_mul_left _ (by omega)
      _ = Q * S := by rw [hQ, mul_assoc]
      _ ≤ C' * S := Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hSEqRange
  have hMulIdentity_287 : 48 * T ≤ w :=
    le_trans (Nat.mul_le_mul (by omega : 48 ≤ C') (by omega : T ≤ S)) hSEqRange
  have integralClosureAdjoin : 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) ≤ v := by
    calc 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) = 2 ^ (T / 2 + (3 * C + 5)) * 2 ^ k * (x ^ L * w) := by
          rw [← pow_add, ← pow_add]; congr 2; omega
      _ ≤ 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) := by gcongr; omega
      _ ≤ v := hvImpl
  have hy : v ≤ K * v * logLeNatAbs (x ^ L * w) := by
    rw [mul_comm K, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hK (ClogLePowClogTheory.valuePos_49 _))
  have hM : (C + 5 * 10 ^ 15) * (K * v * logLeNatAbs (x ^ L * w)) ≤ A * (K * v * logLeNatAbs (x ^ L * w)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hM' : 2004 * (2 * C + 7) ^ 2 * v ≤ A * (K * v * logLeNatAbs (x ^ L * w)) :=
    Nat.mul_le_mul (by omega) hy
  have hk : k < 2 ^ L := hL ▸ Nat.lt_pow_succ_log_self (by norm_num) k
  have colIdentityMemValuationSubring := ClogLePowClogTheory.subgroupIffMatrix H E hx hc0 (by omega) hC hMulEqLeTrans_12 hT' (B := k + 2 * C + 5) (R := τ + 2 * (k + 2 * C + 5))
    (by omega) (by omega) hIsWeightedHomogeneousGtOne hLogBound_49 hn hMulIdentity_287 integralClosureAdjoin hM hM' L i W N k τ hi hi' hN (by omega) (by omega) (by omega) le_rfl hW
  have hcmImpl : (L + 1) * (A * (K * v * logLeNatAbs (x ^ L * w))) ≤ C' * K * L * v * logLeNatAbs (x ^ L * w) := by
    calc (L + 1) * (A * (K * v * logLeNatAbs (x ^ L * w))) ≤ (2 * L) * (A * (K * v * logLeNatAbs (x ^ L * w))) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (L * (2 * A)) * (K * v * logLeNatAbs (x ^ L * w)) := by ring
      _ ≤ (L * C') * (K * v * logLeNatAbs (x ^ L * w)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = C' * K * L * v * logLeNatAbs (x ^ L * w) := by ring
  refine ClogLePowClogTheory.frameInProof_40 colIdentityMemValuationSubring ⟨le_rfl, hcmImpl, hcmImpl, le_rfl, ?_⟩ (E.1.intermediateFieldGt hi (by omega) hi')
  show 12 * L * v ≤ C' * L * v
  gcongr; omega

def ValFrameCondition_3 (x C C' : ℕ) : Prop := ∀ (V : Val) (frameInProof : Frame) (T h i₀ i₁ v₀ K n : ℕ), FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n →
  ∀ (i N τ u v L : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 T + 1 → (τ + T) ^ C' ≤ u → N * u ≤ v →
    2 ^ (3 * T / 4 + C') * u ≤ v → C' * v₀ ≤ v → C' * v ≤ 2 ^ T →
    XB frameInProof T h i (cInProof_2 C' K L v u + ⟨0, 0, 0, v / u * (τ + T) ^ 11, 0⟩) N τ u

theorem existsC {x C C' : ℕ} (h1 : 2 ≤ x) (H : SecNilIsNilpotentSecData x C C') : ∃ C'', ValFrameCondition_3 x C C'' := by
  refine ⟨10 ^ 6 * C' + 10 ^ 19 + 2 * x, ?_⟩
  generalize hD : 10 ^ 6 * C' + 10 ^ 19 + 2 * x = D
  intro V frameInProof T h i₀ i₁ v₀ K n E i N τ u v L hi hi' hL hu hNu hvImpl hv₀ hT
  have hderivPowAt : 10 ^ 8 ≤ T := E.2.2.1
  have n0 : 0 < n := E.2.2.2.1
  have hLogBound_39 : n ≤ T := E.2.2.2.2.1
  have hK : 0 < K := E.2.2.2.2.2.1
  have hL1Impl : 1 ≤ L := by omega
  have coefficientNormInProof : 1 ≤ τ + T := by omega
  have pu : ∀ e, e ≤ D → (τ + T) ^ e ≤ u := fun e he => le_trans (Nat.pow_le_pow_right coefficientNormInProof he) hu
  have idealSpan : ∀ a, a ≤ D → a * v ≤ 2 ^ T := fun a ha => le_trans (Nat.mul_le_mul_right _ ha) hT
  have p2 : ∀ e, e ≤ 3 * T / 4 + D → 2 ^ e * u ≤ v := fun e he =>
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) he)) hvImpl
  have hu0 : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < τ + T) 0) (pu 0 (Nat.zero_le _))
  have hMulEqDivMulLeSelf : v / u * u ≤ v := Nat.div_mul_le_self v u
  have hNN' : N ≤ v / u := (Nat.le_div_iff_mul_le hu0).2 hNu
  have hPowEqLeDivIffMulLe : 2 ^ (T / 2 + 1) ≤ v / u := (Nat.le_div_iff_mul_le hu0).2 (p2 _ (by omega))
  have expInProof_148 : 16 * (v / u) ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)) (idealSpan 16 (by omega))
  have hv2Impl : v ≤ 2 ^ T := by simpa using idealSpan 1 (by omega)
  obtain ⟨W, k, hk, hSubmoduleEqValuationSubring, hX⟩ := ClogLePowClogTheory.existsFrameFlat hderivPowAt hNN' hPowEqLeDivIffMulLe expInProof_148 (pu 12 (by omega)) hMulEqDivMulLeSelf hv2Impl
  have hkT : k ≤ T := by omega
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 k + 1 := ⟨_, rfl⟩
  have hAlgebraMapEqLL : l ≤ L := by rw [hl, hL]; exact Nat.succ_le_succ (Nat.log_mono_right hkT)
  have hl1Impl : 1 ≤ l := by omega
  have hTuImpl : T ^ (2 * x + C' + 10) ≤ u :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (pu _ (by omega))
  obtain ⟨w, hn, huw, hwu, hw⟩ := ClogLePowClogTheory.powBoundInProof_320 (T := T) (by omega) (by omega) n0 hLogBound_39 (hl ▸ hL ▸ hAlgebraMapEqLL) hTuImpl
  rw [← hl] at huw hwu
  have hPowEqLeSelfPow_20 : C' * (k + k + T) ^ 5 ≤ w :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)) hw
  have hAlgebraMapCoeff : W * 2 ^ k * (x ^ l * w) ≤ 49152 * v :=
    calc W * 2 ^ k * (x ^ l * w) ≤ 24576 * (v / u) * (2 * u) := Nat.mul_le_mul hSubmoduleEqValuationSubring hwu
      _ = 49152 * (v / u * u) := by ring
      _ ≤ 49152 * v := Nat.mul_le_mul_left _ hMulEqDivMulLeSelf
  have hvv : 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 49152 * v :=
    calc 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 2 ^ (T / 2 + C') * 2 ^ (T / 4 + 4) * (2 * u) := by
          gcongr
      _ = 2 ^ (T / 2 + C' + (T / 4 + 4) + 1) * u := by simp only [pow_succ, pow_add]; ring
      _ ≤ v := p2 _ (by omega)
      _ ≤ 49152 * v := Nat.le_mul_of_pos_left _ (by norm_num)
  have hMulEqLeTrans_12 : C' * v₀ ≤ 49152 * v :=
    le_trans (le_trans (Nat.mul_le_mul_right _ (by omega : C' ≤ D)) hv₀) (Nat.le_mul_of_pos_left _ (by norm_num))
  have hTvImpl : C' * (49152 * v) ≤ 2 ^ T := by rw [← mul_assoc]; exact idealSpan _ (by omega)
  have colIdentityMemValuationSubring := H V frameInProof T h i₀ i₁ v₀ K n E i W (2 ^ k) k k w l (49152 * v) hi (by omega) hl le_rfl hPowEqLeSelfPow_20 hn hAlgebraMapCoeff hvv hMulEqLeTrans_12 hTvImpl
  have injectiveNeSubmatrix := hX _ (E.1.intermediateFieldGt hi (by omega) (by omega : i + 3 * l ≤ i₁)) (ClogLePowClogTheory.frameInProof_27 colIdentityMemValuationSubring le_rfl le_rfl le_rfl huw)
  refine ClogLePowClogTheory.frameInProof_33 injectiveNeSubmatrix ⟨?_, ?_, ?_, ?_, ?_⟩ (E.1.intermediateFieldGt hi (by omega) (by omega : i + 3 * L ≤ i₁))
  · show 3 * l + 0 ≤ 3 * L + 0
    omega
  rotate_left 2
  · show 0 + v / u * (τ + T) ^ 11 ≤ 0 + v / u * (τ + T) ^ 11
    exact le_rfl
  · show C' * l * (49152 * v) + 0 ≤ D * L * v + 0
    calc C' * l * (49152 * v) + 0 = (49152 * C' * v) * l := by ring
      _ ≤ (49152 * C' * v) * L := Nat.mul_le_mul_left _ hAlgebraMapEqLL
      _ = (49152 * C') * L * v := by ring
      _ ≤ D * L * v + 0 := by rw [add_zero]; gcongr; omega
  all_goals
    show C' * K * l * (49152 * v) * logLeNatAbs (x ^ l * w) + 10 ^ 19 * v ≤ D * K * L * v * logLeNatAbs u + 0
    have hg : logLeNatAbs (x ^ l * w) ≤ 8 * logLeNatAbs u :=
      le_trans (ClogLePowClogTheory.powLePowLeftSuccLeSuccLe hwu) (ClogLePowClogTheory.mulBoundInProof_92 u)
    have hpos : 0 < K * L * logLeNatAbs u := Nat.mul_pos (Nat.mul_pos hK hL1Impl) (ClogLePowClogTheory.valuePos_49 u)
    calc C' * K * l * (49152 * v) * logLeNatAbs (x ^ l * w) + 10 ^ 19 * v
        ≤ C' * K * L * (49152 * v) * (8 * logLeNatAbs u) + 10 ^ 19 * v * (K * L * logLeNatAbs u) :=
          add_le_add (by gcongr) (Nat.le_mul_of_pos_right _ hpos)
      _ = (393216 * C' + 10 ^ 19) * K * L * v * logLeNatAbs u := by ring
      _ ≤ D * K * L * v * logLeNatAbs u + 0 := by rw [add_zero]; gcongr; omega

end
end ArithmeticProofFramework.DyadicCycleBound
