module
public import P.GaloisPrimeEstimates.WitnessUpdates.LoUpdate
public import P.GaloisPrimeEstimates.WitnessUpdates.AlgebraicNumbersIdentity
public import P.GaloisPrimeEstimates.WitnessUpdates.UnfoldIcoIndicatorEq
public import P.GaloisPrimeEstimates.WitnessUpdates.RangeIoiBound
public import P.GaloisPrimeEstimates.WitnessUpdates.SubmoduleZModDivisorsImageEq
public import P.GaloisReductionEstimates.LiftingModels.MatrixLePow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace quantitativeInProof_30

theorem extendPosEqExtend (sc : UltrafilterTendstoAtTopRepData) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : PairMemDomUpperData.rangeIoi_11 sc (PairMemDomUpperData.extendPos pos σ SubmoduleMemPtsCondition) γ = rangeIoi_2 sc.n (Function.extend pos SubmoduleMemPtsCondition 0 γ) := by
  unfold PairMemDomUpperData.rangeIoi_11
  rw [Finset.sum_eq_single σ]
  · simp [PairMemDomUpperData.extendPos]
  · intro τ' _ h
    simp [PairMemDomUpperData.extendPos, h, rangeIoi_2]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem valueEqZero_295 (n : ℕ) : rangeIoi_2 n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  simp [rangeIoi_2]

theorem extendPosEqSum (sc : UltrafilterTendstoAtTopRepData) {κ ν : Type} [Fintype κ] [Fintype ν] [DecidableEq ν] {pos : κ → ν}
    (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L) (SubmoduleMemPtsCondition : κ → ℕ → ℝ → ℝ≥0) :
    ∑ γ, PairMemDomUpperData.rangeIoi_11 sc (PairMemDomUpperData.extendPos pos σ SubmoduleMemPtsCondition) γ = ∑ α, rangeIoi_2 sc.n (SubmoduleMemPtsCondition α) := by
  simp only [extendPosEqExtend]
  have hz : ∀ γ ∈ (Finset.univ : Finset ν), γ ∉ Finset.univ.image pos →
      rangeIoi_2 sc.n (Function.extend pos SubmoduleMemPtsCondition 0 γ) = 0 := by
    intro γ _ hγ
    have h : ¬ ∃ α, pos α = γ := by simpa using hγ
    rw [Function.extend_apply' _ _ _ h]
    exact valueEqZero_295 sc.n
  rw [← Finset.sum_subset (Finset.subset_univ _) hz, Finset.sum_image fun a _ b _ h => hpos h]
  simp [hpos.extend_apply]

theorem extendPosIdentity_2 {κ ν : Type} {pos : κ → ν} (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L)
    (g : TendstoFinsetSumCondition) (iA : κ → ℕ) (Q : ℝ) (i : ν × (L ≃ₐ[ℚ] L)) (m : ℕ) (μ : ℝ) :
    PairMemDomUpperData.extendPos pos σ (fun α => icoIndicatorLog g (iA α) Q) i m μ = 0 ∨
      PairMemDomUpperData.extendPos pos σ (fun α => icoIndicatorLog g (iA α) Q) i m μ = 1 := by
  unfold PairMemDomUpperData.extendPos
  split_ifs
  · by_cases h : ∃ α, pos α = i.1
    · obtain ⟨α, hα⟩ := h
      rw [← hα, hpos.extend_apply]
      exact unfoldIcoIndicatorEq g (iA α) Q m μ
    · rw [Function.extend_apply' _ _ _ h]
      left
      rfl
  · left
    rfl

theorem injectiveUpdate_2 {κ ν : Type} [DecidableEq κ] {pos : κ → ν} (hpos : Function.Injective pos) (α₀ : κ)
    {y : ν} (hy : y ∉ Set.range pos) : Function.Injective (Function.update pos α₀ y) := by
  intro a b h
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨b, h.symm⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨a, h⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact hpos h

theorem logLeMax {realInProof T N : ℝ} (hT : T = realInProof ^ 30) (isOpenInProof_32 : 100 ≤ realInProof) (hN : N ≤ realInProof ^ 4) :
    N * (T ^ 5)⁻¹ ≤ realInProof ^ (-146 : ℤ) := by
  have h0 : 0 < realInProof := by linarith
  subst hT
  have e : realInProof ^ (-146 : ℤ) = realInProof ^ 4 * ((realInProof ^ 30) ^ 5)⁻¹ := by
    rw [zpow_neg, show (146 : ℤ) = ((146 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hN (by positivity)

theorem small {realInProof : ℝ} (isOpenInProof_32 : 100 ≤ realInProof) :
    0 ≤ realInProof ^ (-146 : ℤ) ∧ 2 * realInProof ^ (-146 : ℤ) ≤ realInProof ^ (-145 : ℤ) ∧ realInProof ^ (-146 : ℤ) ≤ 1 := by
  have h0 : 0 < realInProof := by linarith
  have hp : 0 < realInProof ^ (-146 : ℤ) := zpow_pos h0 _
  have e : realInProof ^ (-145 : ℤ) = realInProof * realInProof ^ (-146 : ℤ) := by
    rw [← zpow_one_add₀ h0.ne']
    norm_num
  refine ⟨hp.le, by rw [e]; nlinarith, ?_⟩
  exact zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)

theorem realBound_7 {realInProof : ℝ} (isOpenInProof_32 : 100 ≤ realInProof) : realInProof ^ 2 + 1 ≤ realInProof ^ 6 := by
  have a2 : 1 ≤ realInProof ^ 2 := by nlinarith
  have a3 : realInProof ^ 6 = realInProof ^ 2 * realInProof ^ 4 := by ring
  have a4Impl : 2 ≤ realInProof ^ 4 := by nlinarith
  nlinarith

variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ} {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof}
  {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi'} {hLEquiv : L ≃ₐ[ℚ] L} (Bd : ValuationSubringAlgebraicNumbersNe_2 I hLEquiv)

theorem sumLePow_18 : ∑ α, rangeIoi_2 sc.n (quantitativeInProof_7 K α) ≤ realInProof ^ 2 := by
  calc ∑ α, rangeIoi_2 sc.n (quantitativeInProof_7 K α) ≤ ∑ _α : κ, realInProof := Finset.sum_le_sum fun α _ => rangeIoiBound K α
    _ = Fintype.card κ * realInProof := by simp
    _ ≤ realInProof * realInProof := mul_le_mul_of_nonneg_right K.card (by linarith [K.hRealBound])
    _ = realInProof ^ 2 := by ring

theorem extendPosTEq {pos' : κ → ν} (Λ' : w.FamImpl sc ν AlgebraicNumbersImpl (PairMemDomUpperData.extendPos pos' σ (quantitativeInProof_7 K)) (sc.T ^ 5)⁻¹)
    (injectivePos_2 : Function.Injective pos') (hX : IsUniformLocal fun t γ => X γ t) (hc : (Fintype.card ν : ℝ) ≤ realInProof ^ 4) :
    |radius (Λ'.mvPolynomialEqAeval X) ^ 2 - ∑ α, rangeIoi_2 sc.n (quantitativeInProof_7 K α)| ≤ realInProof ^ (-146 : ℤ) := by
  have h := Λ'.rangeIoiCard σ (fun γ τ' h => by simp [PairMemDomUpperData.extendPos, h])
    (fun γ m μ => extendPosIdentity_2 injectivePos_2 σ g K.iA (quantitativeInProof_2 p) (γ, σ) m μ) hX
  rw [extendPosEqSum sc injectivePos_2] at h
  exact h.trans (logLeMax K.T_eq K.hRealBound hc)

theorem addEqSum_12 : Bd.E.gMemIdeal + Bd.E.divisorsImageInr = ∑ α, rangeIoi_2 sc.n (quantitativeInProof_7 K α) ∧ Bd.E.divisorsImageInr = 0 ∧
    Bd.E.rangeIoiDivisorsImage = rangeIoi_2 sc.n (quantitativeInProof_7 K α₀) := by
  have hx := IsGaloisNeZeroTheory.rangeIoiIdentity_2 Bd.hE
  have hy := IsGaloisNeZeroTheory.rangeIoiIdentity_4 Bd.hE
  have hr := IsGaloisNeZeroTheory.rangeIoiEqUniv Bd.hE
  have hy0 : PairMemDomUpperData.rangeIoi_11 sc (PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K)) y = 0 := by
    rw [extendPosEqExtend, Function.extend_apply' _ _ _ fun h => I.hYNotMemRange h]
    exact valueEqZero_295 sc.n
  have hx0 : PairMemDomUpperData.rangeIoi_11 sc (PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K)) x = rangeIoi_2 sc.n (quantitativeInProof_7 K α₀) := by
    rw [extendPosEqExtend, ← I.hPosEqX, I.aEqB_7.extend_apply]
  have hsum := extendPosEqSum sc I.aEqB_7 σ (quantitativeInProof_7 K)
  have h1 := Finset.add_sum_erase Finset.univ (PairMemDomUpperData.rangeIoi_11 sc (PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K)))
    (Finset.mem_univ x)
  have h2 := Finset.add_sum_erase (Finset.univ.erase x) (PairMemDomUpperData.rangeIoi_11 sc (PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K)))
    (Finset.mem_erase.mpr ⟨I.hxy.symm, Finset.mem_univ y⟩)
  have hMBound_7 : Bd.E.divisorsImageInr = 0 := by
    simp only [NeZeroAlgebraicNumbersCurData.divisorsImageInr]
    rw [hy, hy0]
  have hRangeIoiIdentity_3 : Bd.E.rangeIoiDivisorsImage = rangeIoi_2 sc.n (quantitativeInProof_7 K α₀) := by
    simp only [NeZeroAlgebraicNumbersCurData.rangeIoiDivisorsImage]
    rw [hx, hx0]
  refine ⟨?_, hMBound_7, hRangeIoiIdentity_3⟩
  simp only [NeZeroAlgebraicNumbersCurData.gMemIdeal, NeZeroAlgebraicNumbersCurData.rangeIoiDivisorsImage, NeZeroAlgebraicNumbersCurData.divisorsImageInr]
  rw [hx, hr, hy, ← hsum]
  linarith

end quantitativeInProof_30

namespace ValuationSubringAlgebraicNumbersNe_2

variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ} {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof}
  {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi'} {hLEquiv : L ≃ₐ[ℚ] L} (Bd : ValuationSubringAlgebraicNumbersNe_2 I hLEquiv)

theorem resLePow : radius (w.resInProof p (Bd.singleInProof Bd.D.c₀)) ^ 2 ≤ realInProof ^ 6 := by
  rw [(SubmoduleMaskElimMaskData.resIdentity_2 w.toSubmoduleMaskElimMaskData p _).2, Bd.singleIdentity_19]
  exact I.iioLePow

theorem resLePow_3 : radius (w.resInProof p (Bd.unitsEqMul_2 Bd.D.c₀)) ^ 2 ≤ realInProof ^ 6 := by
  rw [(SubmoduleMaskElimMaskData.resIdentity_2 w.toSubmoduleMaskElimMaskData p _).2, quantitativeInProof_30.submoduleZModDivisorsImageEq Bd]
  have h := (abs_le.mp (quantitativeInProof_30.extendPosTEq Bd.famAlgebraicNumbers_2 I.aEqB_7 I.valuationIdentity_2 I.card)).2
  have hS := quantitativeInProof_30.sumLePow_18 (K := K)
  have hs := quantitativeInProof_30.small K.hRealBound
  linarith [quantitativeInProof_30.realBound_7 K.hRealBound]

theorem resLePow_2 : radius (w.resInProof p Bd.u') ^ 2 ≤ realInProof ^ 6 := by
  rw [(SubmoduleMaskElimMaskData.resIdentity_2 w.toSubmoduleMaskElimMaskData p _).2]
  have h := (abs_le.mp (quantitativeInProof_30.extendPosTEq Bd.famAlgebraicNumbers
    (quantitativeInProof_30.injectiveUpdate_2 I.aEqB_7 α₀ I.hYNotMemRange) I.valuationIdentity_2 I.card)).2
  have hS := quantitativeInProof_30.sumLePow_18 (K := K)
  have hs := quantitativeInProof_30.small K.hRealBound
  have e : Bd.u' = Bd.famAlgebraicNumbers.mvPolynomialEqAeval X := rfl
  rw [e]
  linarith [quantitativeInProof_30.realBound_7 K.hRealBound]

theorem resResIdentity :
    |radius (w.resInProof p Bd.u') ^ 2 - radius (w.resInProof p (Bd.unitsEqMul_2 Bd.D.c₀)) ^ 2| ≤ realInProof ^ (-145 : ℤ) := by
  rw [(SubmoduleMaskElimMaskData.resIdentity_2 w.toSubmoduleMaskElimMaskData p _).2, (SubmoduleMaskElimMaskData.resIdentity_2 w.toSubmoduleMaskElimMaskData p _).2, quantitativeInProof_30.submoduleZModDivisorsImageEq Bd]
  have h1 := abs_le.mp (quantitativeInProof_30.extendPosTEq Bd.famAlgebraicNumbers
    (quantitativeInProof_30.injectiveUpdate_2 I.aEqB_7 α₀ I.hYNotMemRange) I.valuationIdentity_2 I.card)
  have h2 := abs_le.mp (quantitativeInProof_30.extendPosTEq Bd.famAlgebraicNumbers_2 I.aEqB_7 I.valuationIdentity_2 I.card)
  have hs := quantitativeInProof_30.small K.hRealBound
  have e : Bd.u' = Bd.famAlgebraicNumbers.mvPolynomialEqAeval X := rfl
  rw [e, abs_le]
  constructor <;> linarith

theorem rangeLeAdd : radius (w.resInProof p (Bd.unitsEqMul_2 Bd.D.c₀)) ^ 2 ≤ Bd.E.gMemIdeal + realInProof ^ (-145 : ℤ) := by
  rw [(SubmoduleMaskElimMaskData.resIdentity_2 w.toSubmoduleMaskElimMaskData p _).2, quantitativeInProof_30.submoduleZModDivisorsImageEq Bd]
  have h := (abs_le.mp (quantitativeInProof_30.extendPosTEq Bd.famAlgebraicNumbers_2 I.aEqB_7 I.valuationIdentity_2 I.card)).2
  have hm := quantitativeInProof_30.addEqSum_12 Bd
  have hs := quantitativeInProof_30.small K.hRealBound
  linarith [hm.1, hm.2.1]

theorem addLeRes : Bd.E.gMemIdeal + Bd.E.divisorsImageInr ≤ radius (w.resInProof p (Bd.unitsEqMul_2 Bd.D.c₀)) ^ 2 + realInProof ^ (-145 : ℤ) := by
  rw [(SubmoduleMaskElimMaskData.resIdentity_2 w.toSubmoduleMaskElimMaskData p _).2, quantitativeInProof_30.submoduleZModDivisorsImageEq Bd]
  have h := (abs_le.mp (quantitativeInProof_30.extendPosTEq Bd.famAlgebraicNumbers_2 I.aEqB_7 I.valuationIdentity_2 I.card)).1
  have hm := quantitativeInProof_30.addEqSum_12 Bd
  have hs := quantitativeInProof_30.small K.hRealBound
  linarith [hm.1]

theorem matrixLePow_3 : conePairing (w.resInProof p (Bd.singleInProof Bd.D.c₀)) (Bd.D.repEqZero Bd.D.divisorsImage.X) ≤ Bd.D.rangeIoiDivisorsImage + realInProof ^ (-145 : ℤ) :=
  quantitativeInProof_30.matrixLePow_12 Bd

theorem matrixLePow_2 : conePairing (w.resInProof p Bd.u') (Bd.D.repEqZero Bd.D.Y) ≤ Bd.E.rangeIoiDivisorsImage + realInProof ^ (-145 : ℤ) :=
  quantitativeInProof_30.matrixLePow_13 Bd

theorem realBound_4 : Bd.E.rangeIoiDivisorsImage ≤ realInProof := by
  rw [(quantitativeInProof_30.addEqSum_12 Bd).2.2]
  exact quantitativeInProof_30.rangeIoiBound K α₀

theorem divisorsImageBound : radius (Bd.D.repEqZero Bd.D.divisorsImage.X) ^ 2 ≤ realInProof := by
  have hX : IsUniformLocal (X x) := (iffCardSubmoduleIndep.mp I.valuationIdentity_2).1 x
  show radius (entropyFiltration (w.A.res p.1.P) Bd.D.divisorsImage.X) ^ 2 ≤ realInProof
  rw [Bd.hD.2.2.1, radius_sq_entropyFiltration_eq_entropy hX.1, hX.H]
  simp only [expIdentity, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.algebraicNumbers_4.2.2.2

theorem powBoundInProof_118 : radius (Bd.D.repEqZero Bd.D.Y) ^ 2 ≤ realInProof := by
  have hY : IsUniformLocal (X y) := (iffCardSubmoduleIndep.mp I.valuationIdentity_2).1 y
  show radius (entropyFiltration (w.A.res p.1.P) (Bd.D.divisorsImage.U (.inr ()))) ^ 2 ≤ realInProof
  rw [Bd.hD.2.2.2.2.2.1]
  show radius (entropyFiltration (w.A.res p.1.P) (X y)) ^ 2 ≤ realInProof
  rw [radius_sq_entropyFiltration_eq_entropy hY.1, hY.H]
  simp only [expIdentity, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.algebraicNumbers.2.2.2

end ValuationSubringAlgebraicNumbersNe_2

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
