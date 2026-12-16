module
public import P.GaloisPrimeEstimates.WitnessContexts.NeZeroLeRflOfApplyCtxData
public import P.GaloisPrimeEstimates.WitnessPrimePowers.FinrankLePow
public import P.GaloisPrimeEstimates.WitnessContexts.SpanUniv
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisLetITheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem addLePow_94 {T x N : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ T) (inlInr : 0 ≤ N)
    (hN : N ≤ T ^ 4 / 2) : N * (2 * x * T + 1) ≤ T ^ 6 := by
  have hxTImpl : x ≤ T / 10 := by nlinarith
  have h1 : 0 ≤ 2 * x * T + 1 := by positivity
  have hcoordEach_2 : 0 ≤ T ^ 4 := by positivity
  calc N * (2 * x * T + 1) ≤ T ^ 4 / 2 * (2 * x * T + 1) := mul_le_mul_of_nonneg_right hN h1
    _ ≤ T ^ 4 / 2 * (2 * (T / 10) * T + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    _ ≤ T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2]

open Classical in
theorem oneIdentity_78 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s → σ = 1 →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.letIInProof_74;
      radius (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, fun c _ w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp _ U => ?_⟩
  letI := U.lv.letIInProof_74
  have hU : IsUniformLocal (fun o γ => U.lv.hExpIdentityIdentity γ o) :=
    IsUniformLocal.computableGt (E := fun o γ => U.lv.hExpIdentityIdentity γ o) (E' := fun o α => V α o) U.lv.hGt_3
  obtain ⟨hIsOpenImmersionEqHU, hI⟩ := iffCardSubmoduleIndep.mp hU
  have hSecondIdentity : ∀ γ, IsPolarToInvariants (U.lv.Λ.part γ (U.lv.hExpIdentityIdentity γ)) ∧ IsFixedByStabilizer (U.lv.hExpIdentityIdentity γ) (U.lv.Λ.part γ (U.lv.hExpIdentityIdentity γ)) :=
    fun γ => ⟨U.lv.Λ.topInProof_2 γ _ (hIsOpenImmersionEqHU γ), U.lv.Λ.fix γ _ (hIsOpenImmersionEqHU γ)⟩
  have hsum : radius (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) ^ 2 = ∑ γ, radius (U.lv.Λ.part γ (U.lv.hExpIdentityIdentity γ)) ^ 2 :=
    (ZeroFreeHalfPlane.Field.QuantitativeImpl.zMod_8 (h := w.toSubmoduleMaskElimMaskData) hI hSecondIdentity hSecondIdentity).2.1
  have hLeTransIdentity_9 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hAlgebraMapLeT : w.algebraMapInProof ^ 10 ≤ sc.T := hyp.logBound.2.2.2
  have hLeTransIdentity_13 : (100 : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.hundred
  have hCardEqFinrankPos : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.finrankPos
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hOneLeC_2 : (1 : ℝ) ≤ w.algebraMapInProof := by linarith
  have distInProof_14 : ((Fintype.card w.D : ℝ) ^ 2) ^ 2 ≤ sc.T := by
    calc ((Fintype.card w.D : ℝ) ^ 2) ^ 2 = (Fintype.card w.D : ℝ) ^ 4 := by ring
      _ ≤ w.algebraMapInProof ^ 4 := pow_le_pow_left₀ hd0Impl hCardEqFinrankPos 4
      _ ≤ w.algebraMapInProof ^ 10 := pow_le_pow_right₀ hOneLeC_2 (by norm_num)
      _ ≤ sc.T := hAlgebraMapLeT
  have hPowEqLeTrans_4 : (10 : ℝ) ^ 20 ≤ sc.T := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ w.algebraMapInProof ^ 10 := pow_le_pow_left₀ (by norm_num) hLeTransIdentity_13 10
      _ ≤ sc.T := hAlgebraMapLeT
  have hdT : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    have hAlgebraMapNonneg : (0 : ℝ) ≤ w.algebraMapInProof := by linarith
    have h1 : w.algebraMapInProof = (w.algebraMapInProof ^ 10) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hAlgebraMapNonneg]; norm_num
    have hD : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by exact_mod_cast w.cardEqFinrank
    rw [← hD]
    calc (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := hCardEqFinrankPos
      _ = (w.algebraMapInProof ^ 10) ^ ((1 : ℝ) / 10) := h1
      _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) hAlgebraMapLeT (by norm_num)
  have hcard := hyp.cardLePow_9 hPowEqLeTrans_4 hdT (UltrafilterTendstoAtTopRepData.logLe_3 sc)
  have hn : U.sc₂.n = sc.n := U.inner.1.2.1
  have hY : U.sc₂.Y = sc.Y := U.inner.1.2.2.2.1
  have nonnegativeLeMax : ∀ γ, radius (U.lv.Λ.part γ (U.lv.hExpIdentityIdentity γ)) ^ 2 ≤
      2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
    intro γ
    have h := U.lv.Λ.powEqFinrank γ _ (hIsOpenImmersionEqHU γ)
    rw [hn, hY] at h
    have hnl : (sc.n : ℝ) * Real.log sc.Y ≤ sc.T := sc.hLogLeT
    have hd2Impl : (0 : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 := by positivity
    calc _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := h
      _ = 2 * (Fintype.card w.D : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) + 1 := by ring
      _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
        gcongr
  rw [hsum]
  calc ∑ γ, radius (U.lv.Λ.part γ (U.lv.hExpIdentityIdentity γ)) ^ 2
      ≤ ∑ antidiagonalTupleInProof_6 : QuantitativeCarrier κ Ps sc.n, (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1) :=
        Finset.sum_le_sum fun γ _ => nonnegativeLeMax γ
    _ = (Fintype.card (QuantitativeCarrier κ Ps sc.n) : ℝ) * (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 6 := addLePow_94 hLeTransIdentity_9 (by positivity) distInProof_14 (Nat.cast_nonneg _) hcard

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisLetITheory
