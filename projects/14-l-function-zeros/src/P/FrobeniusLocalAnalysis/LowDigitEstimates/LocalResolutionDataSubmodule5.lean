module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLePow3
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentityBound2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.CoeffIdentityDvd
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.CoeffIdentityGt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.ValLeValNegOfNeZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sumIdentity_506 {D O : Type} [Fintype D] [CommRing O] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (x : D → ZMod q) (hx : ∀ j, x j ≠ 0) :
    lieLeNorm b (-x) = -lieLeNorm b x + ∑ j, (q : ℤ) • b j := by
  simp only [ZeroFreeHalfPlane.Field.lieLeNorm]
  have h : ∀ j, (((-x) j).val : ℤ) = (q : ℤ) - ((x j).val : ℤ) := by
    intro j
    have hvImpl : ((-x) j).val = q - (x j).val := by
      rw [Pi.neg_apply]
      haveI : NeZero (x j) := ⟨hx j⟩
      exact ZMod.val_neg_of_ne_zero (x j)
    rw [hvImpl, Nat.cast_sub (ZMod.val_le (x j))]
  simp only [h, sub_smul, Finset.sum_sub_distrib]
  abel

set_option maxHeartbeats 800000 in
theorem distLePow_65 {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ} (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)
    {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q)
    {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (hz : eventProbability (fun o => ∃ j, X o j = 0) ≤ sc.τ / 8) :
    dist (R.fractionRingAlgebraMap a q (fun o => -X o)) (R.fractionRingAlgebraMap a q X) ≤ sc.e * sc.T ^ 2 := by
  have hXZ : IsUniformLocal (pairVariables X (fun _ : MixedSampleSpace => ())) :=
    ExportDependsOnTheory.submoduleIndep hX (Equiv.prodPUnit (expIdentity w.D q)).symm
  have hX' : IsUniformLocal (fun o => -X o) := ExportDependsOnTheory.submoduleIndep hX (Equiv.neg (expIdentity w.D q))
  have hU : IsUniformLocal (fun _ : MixedSampleSpace => ()) := ExportDependsOnTheory.submoduleHASubmodule hXZ
  have hH : H (fun _ : MixedSampleSpace => ()) ≤ sc.T ^ 2 := by
    rw [IsUniformLocal.H hU]; simp only [Fintype.card_unit, Nat.cast_one, Real.log_one]; positivity
  have hpr : eventProbability (fun o => w.submoduleInProof_5 1 (fun o => -X o) o ≠ (-1 : 𝓞 L) * w.submoduleInProof_5 1 X o +
      ∑ j, (q : ℤ) • w.linearIndependentMemSubmodule 1 j) ≤ sc.τ / 8 := by
    refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe ?_) hz
    intro o ho
    by_contra hNeInProof
    push Not at hNeInProof
    apply ho
    change ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (-X o) = -1 * ZeroFreeHalfPlane.Field.lieLeNorm (w.linearIndependentMemSubmodule 1) (X o) + ∑ j, (q : ℤ) • w.linearIndependentMemSubmodule 1 j
    rw [sumIdentity_506 (w.linearIndependentMemSubmodule 1) (X o) hNeInProof, neg_one_mul]
  have h := R.distLeMul_9 hc ha hq hq hXZ hX' hH (-1) (Or.inr (Or.inl rfl))
    (fun _ : Unit => ∑ j, (q : ℤ) • w.linearIndependentMemSubmodule 1 j) hpr
  simpa only [valueEqZero_20, boxEqTop] using h

theorem existsLocalResolutionDataSubmodule : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ (e : ℕ) (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)),
    IsUniformLocal X → eventProbability (fun o => ∃ j, X o j = 0) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE e X hX => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have hOneLeIffNeZeroIdentity : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.logBound.1
  obtain ⟨-, -, hPowBound_72, hLoBound_3, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by norm_num) hcR
  have hbT : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) hPowBound_72
  have hb0Impl : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hLoBound_3
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hPowBound_9
    simp only [LocalResolutionData.Υ, Nat.cast_pow]
    exact this
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.mBound
    have hpowImpl := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have hZImpl : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have hToM : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have hOneIdentity_12 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans hY
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hInjectiveEqRingHom : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ hb0Impl.le
    rwa [inv_mul_cancel₀ hb0Impl.ne'] at this
  have hPe : 1 ≤ E.P ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
  have hTopIdentity_3 : (E.Υ : ℝ) ^ 2 ≤ ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    have : E.Υ ^ 2 ≤ E.P ^ e * E.Υ ^ 2 := Nat.le_mul_of_pos_left _ hPe
    exact_mod_cast this
  have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
  have hq2Impl : 2 ≤ E.P ^ e * E.Υ ^ 2 := by
    have h4 : (100 : ℝ) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 4]
    have : (2 : ℝ) ≤ ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have honeImpl : (1 : ZMod (E.P ^ e * E.Υ ^ 2)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  haveI : NeZero (1 : ZMod (E.P ^ e * E.Υ ^ 2)) := ⟨fun h => by rw [h, ZMod.val_zero] at honeImpl; exact absurd honeImpl (by norm_num)⟩
  have hneg1 : (-1 : ZMod (E.P ^ e * E.Υ ^ 2)).val = E.P ^ e * E.Υ ^ 2 - 1 := by
    rw [ZMod.val_neg_of_ne_zero, honeImpl]
  have himp : ∀ o, (∃ j, X o j = 0) →
      ∃ j ∈ (Finset.univ : Finset E.w.D), E.P ^ e * E.Υ ^ 2 - 1 ≤ (X o j - 1).val := by
    rintro o ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [hj, zero_sub, hneg1]
  refine (ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory.unfoldMeasureRealMonoLe_4 himp).trans ?_
  refine (ZeroFreeHalfPlane.Field.ENatCastValTheory.sumBound_4 _ _).trans ?_
  have hj : ∀ j, eventProbability (fun o => E.P ^ e * E.Υ ^ 2 - 1 ≤ (X o j - 1).val) ≤
      1 / ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    intro j
    have hEvalAddMonoidHomIdentity : IsUniformLocal (fun o => X o j - 1) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (E.P ^ e * E.Υ ^ 2)) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have h1 := IsUniformLocal.comp hX (cardEqFintypeCardCardSubtype _ hs)
      have h2 := ExportDependsOnTheory.submoduleIndep h1 (Equiv.subRight (1 : ZMod (E.P ^ e * E.Υ ^ 2)))
      convert h2 using 1
      funext o
      rfl
    have := ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory.subBound_8 hEvalAddMonoidHomIdentity (E.P ^ e * E.Υ ^ 2 - 1)
    rwa [Nat.sub_sub_self (by omega), Nat.cast_one] at this
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hPowEqPowPos : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast hOneLeIffNeZeroIdentity
  calc (Fintype.card E.w.D : ℝ) * (1 / ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ))
        ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 4) := by
        apply mul_le_mul hd _ (by positivity) (by linarith)
        exact one_div_le_one_div_of_le (by positivity) (hOneIdentity_12.trans hTopIdentity_3)
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h3 : 8 * (E.g.β * E.sc.T) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 3]
        have h4 : 0 < E.sc.T := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hInjectiveEqRingHom (by positivity : (0:ℝ) ≤ (E.g.β * E.sc.T) ^ 4 / E.g.β)]

theorem coeffIdentityExpIdentity (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] {r e : ℕ} (hreImpl : r ≤ e)
    (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
    (H H' : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
    (hU : IsUniformLocal (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    E.LocalResolutionDataCondition (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e) (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X)
      (fun ω j => -X ω j) T) := by
  have h0 : IsUniformLocal (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E := fun ω => (X ω, Y ω, H ω, fun z => T z ω)) (E' := H') hU
  have hp := RingHomSurjectiveAddMulDivLeftTheory.coeffIdentityGt E r e X Y H T hreImpl h0
  let f : expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × (expIdentity E.w.D (E.P ^ e * E.Υ ^ 4) × (ι → expIdentity E.w.D (E.P ^ e))) ≃
      expIdentity E.w.D (E.P ^ e * E.Υ ^ 4) × expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × (ι → expIdentity E.w.D (E.P ^ e)) :=
    { toFun := fun p => (p.2.1, -p.1, p.2.2)
      invFun := fun p => (-p.2.1, p.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact AndTruePowDvdPowTheory.expIdentityMatrix E _ _ T (ExportDependsOnTheory.submoduleIndep hp f)

theorem finrankBoundIdentity_62 (E : LocalResolutionData L) {r e : ℕ} (hreImpl : r ≤ e) (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2))
    (H' : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (o : MixedSampleSpace) :
    E.finrankBound r (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) o = E.finrankBound r (fun ω j => -X ω j) o := by
  have distInProof_14 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 4 := Dvd.dvd.mul_right (pow_dvd_pow _ hreImpl) _
  funext j
  conv_lhs => rw [ReduceCtorEqCastEqValTheory.finrankBoundEqZMod]
  simp only [LocalResolutionData.submoduleExpIdentity_3]
  rw [AndTruePowDvdPowTheory.zModIdentity_39 distInProof_14, map_natCast]
  push_cast
  rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]

end ArtinLSeries.LocalResolutionData.ValLeValNegOfNeZeroTheory

namespace ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem localResolutionDataSubmodule_4 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : MeasurableBddAboveCarrier L) (b : ι → MeasurableBddAboveCarrier L)
      (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
      (H H' : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.MatrixPosCardBitsData m s₀ (E.P ^ e) → E.MatrixPosCardBitsData m s₀ (E.P ^ e * E.Υ ^ 2) → E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.MatrixPosCardBitsData m (b z) (E.P ^ e)) →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₀ → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (b z)) →
      E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 4) →
      IsUniformLocal (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T))
          (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, primeCondition_23⟩ := LocalResolutionData.finrankBoundBound (L := L) (κ + 1) (k + 1)
  obtain ⟨c₂, hz⟩ := ValLeValNegOfNeZeroTheory.existsLocalResolutionDataSubmodule (L := L)
  obtain ⟨c₃, he⟩ := MeasurableSetNNRealTheory.powBoundInProof_97 (L := L) (k + 1)
  refine ⟨k', max (max c₁ c₂) (max c₃ 1), fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hcard _ hreImpl _ hF0 maxHcard_2 _ maxHcard
    modelInProof_49 hR0Impl hR1 hRb hS mvPolynomialInProof_11 hU => ?_⟩
  have hc : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have hPowIdentity_386 : E.MatrixPosCardBitsData m s₀ (E.P ^ e * E.Υ ^ 4) := ⟨hF0.1, hF0.2.1, hF0.2.2.1, hF0.2.2.2.1, maxHcard.2.2.2.2⟩
  have hS2 : E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 2) := AndTruePowDvdPowTheory.oneLeIffNeZeroNeZero_2 E hS mvPolynomialInProof_11
  have hJ1 := AndTruePowDvdPowTheory.coeffIdentityDvd E hreImpl X Y H H' T hU
  have hJ2 := ValLeValNegOfNeZeroTheory.coeffIdentityExpIdentity E hreImpl X Y H H' T hU
  have hLeRflIdentity_7 : ∀ i, E.MatrixPosCardBitsData m (AndTruePowDvdPowTheory.afImpl s₁ s₀ b i)
      (AndTruePowDvdPowTheory.matrixInProof_17 (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact maxHcard
    · exact hPowIdentity_386
    · exact modelInProof_49 z
  have hHS : ∀ i, E.MatrixPosCardBitsData m (AndTruePowDvdPowTheory.afImpl s₁ s₀ b i)
      (AndTruePowDvdPowTheory.matrixInProof_17 (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 2) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact maxHcard
    · exact maxHcard_2
    · exact modelInProof_49 z
  have h1 : dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.fractionRingAlgebraMap s₀ _ (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T))
      (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.fractionRingAlgebraMap s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T)) ≤
      (E.Z ^ (k + 1))⁻¹ := by
    rw [AndTruePowDvdPowTheory.matrixIdentity_402 E m s₁ s₀ b _ _ _ _ _ T hLeRflIdentity_7 hJ1, AndTruePowDvdPowTheory.matrixIdentity_402 E m s₁ s₀ b _ _ _ _ _ T hHS hJ2]
    refine primeCondition_23 E (hE.mono (by omega)) m r _ _ _ _ _ (AndTruePowDvdPowTheory.finrankLeNcard E hcard) hLeRflIdentity_7 hHS ?_ ?_ ?_ hJ1 hJ2 ?_
    · rintro (_ | _ | z)
      · exact hR1
      · exact hR0Impl
      · exact hRb z
    · rintro (_ | _ | z)
      · exact mvPolynomialInProof_11
      · exact mvPolynomialInProof_11
      · exact hS
    · rintro (_ | _ | z)
      · exact mvPolynomialInProof_11
      · exact hS2
      · exact hS
    · intro i
      have hτ : 0 < E.sc.τ := E.sc.valuePos_2
      have h0 : ∀ o, E.finrankBound r (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e)
          (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o =
          E.finrankBound r (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e) (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (fun ω j => -X ω j) T i) o := by
        intro o
        rcases i with _ | _ | z
        · rfl
        · exact ValLeValNegOfNeZeroTheory.finrankBoundIdentity_62 E hreImpl X H' o
        · rfl
      have h0Impl : (fun o => E.finrankBound r (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e)
          (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o ≠
          E.finrankBound r (AndTruePowDvdPowTheory.submoduleExpIdentity_4 (q := fun _ => E.P ^ e) (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X)
          (fun ω j => -X ω j) T i) o) = fun _ => False := by
        funext o
        simp only [h0 o, ne_eq, not_true_eq_false]
      rw [h0Impl]
      simp only [eventProbability, Set.ofPred_false, measureReal_empty]
      linarith
  have hX : IsUniformLocal X := ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleSubmoduleHA
    (E := fun ω => (X ω, Y ω, H ω, fun z => T z ω)) (E' := H') hU)
  have hn := ValLeValNegOfNeZeroTheory.distLePow_65 E.ℛ hc (AndTruePowDvdPowTheory.lamMatrix E maxHcard_2) maxHcard_2.2.2.2.2 hX
    (hz E (hE.mono (by omega)) e X hX)
  have h2 : dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.fractionRingAlgebraMap s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T))
      (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T)) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 E.S _ _).trans ?_
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact hn
  have h3 := he E (hE.mono (by omega))
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hfin : (E.Z ^ (k + 1))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have hu : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
    have hzi : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      linarith
    nlinarith
  linarith [dist_triangle
    (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.fractionRingAlgebraMap s₀ _ (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T))
    (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.fractionRingAlgebraMap s₀ (E.P ^ e * E.Υ ^ 2) (fun ω j => -X ω j) ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T))
    (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂
        E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T))]

end ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory

end
