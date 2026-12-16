module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FoundationsLemmas
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataStar
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FrameIdentity
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ZMODLtPow
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.CardEqPow
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ChainLengthLeFinrank

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MulSemiringActionHFTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem subgroupIffMatrix (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r₁ F → E.SubmoduleLenCondition m r₂ F' → E.LogCondition_4 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) Q →
      E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IntegralIdentityLogCondition E.w E.sc m (q z)) → E.LocalResolutionDataCondition X → j₁ < E.intermediateFieldAlgebraicClosure → j₂ < E.intermediateFieldAlgebraicClosure →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ b b' : ℕ,
      (∀ a : 𝓞 L, ∃ s : AlgebraicClosureZMod E.p.1.P,
        s ^ ((E.p.1.P : ℕ) ^ b) = E.p.1.ι (τ • a) ∧ s ^ ((E.p.1.P : ℕ) ^ b') = E.p.1.ι (τ' • a)) ∧
      max (((E.p.1.P : ℕ) : ℝ) ^ b * (E.expInProof_12 j₁ * Real.exp E.localResolutionData_2)) (((E.p.1.P : ℕ) : ℝ) ^ b' * (E.expInProof_12 j₂ * Real.exp E.localResolutionData_2)) ≤
        (Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) : ℝ) / 2 * min (((E.p.1.P : ℕ) : ℝ) ^ b * E.expInProof_12 j₁) (((E.p.1.P : ℕ) : ℝ) ^ b' * E.expInProof_12 j₂) ∧
      (((E.p.1.P : ℕ) : ℝ) ^ b * (E.expInProof_12 j₁ * Real.exp E.localResolutionData_2) ≤ Real.exp (-E.g.η) * (((E.p.1.P : ℕ) : ℝ) ^ b' * E.expInProof_12 j₂) ∨
        ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.expInProof_12 j₂ * Real.exp E.localResolutionData_2) ≤ Real.exp (-E.g.η) * (((E.p.1.P : ℕ) : ℝ) ^ b * E.expInProof_12 j₁)) ∧
      ((E.p.1.P : ℕ) : ℝ) ^ b ≤ E.Z ^ 3 ∧ ((E.p.1.P : ℕ) : ℝ) ^ b' ≤ E.Z ^ 3 ∧
      E.expInProof_12 j₁ * Real.exp E.localResolutionData_2 ≤ E.g.β * E.Z ^ 2 ∧ E.expInProof_12 j₂ * Real.exp E.localResolutionData_2 ≤ E.g.β * E.Z ^ 2 ∧
      0 ≤ E.g.β ∧ 0 < E.g.η ∧ E.g.η⁻¹ ≤ E.Z ∧ E.g.η ≤ 1 := by
  intro κ
  refine ⟨0, ?_⟩
  intro E _ ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _ _ _ _ _ hC hC' interInProof_7 _ htx _ ht _ _ _ _ _ _ _ _
    hj₁ hj₂ hF hF' hkerImpl
  obtain ⟨f, hf1, hCardIdentity_30⟩ := cardEqPow_15 E.p.1
  have hnorm : Ideal.absNorm E.p.1.isPrimeIffEval = E.P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hCardIdentity_30
  obtain ⟨hLinearIndependentGt, hfDImpl⟩ := LocalResolutionData.frameEqCard_2 E f hnorm
  obtain ⟨c', hc'⟩ := LocalResolutionData.frameIdentity_7 E τ τ' hkerImpl
  have hi : i + 1 ≤ r₁ := by have := (ht x).1; rw [htx] at this; exact this
  have hj : j + 1 ≤ r₂ := by have := (ht x).2; rw [htx] at this; exact this
  have hpos₁ : F r₁ τ j₁ ≠ 0 := by
    have h1 : F (i + 1) τ j₁ = F i τ j₁ + 1 := by rw [hF, Function.update_self, Function.update_self]
    have := chainLengthLeFinrank E hC τ j₁ (i + 1) r₁ hi le_rfl
    omega
  have hpos₂ : F' r₂ τ' j₂ ≠ 0 := by
    have h1 : F' (j + 1) τ' j₂ = F' j τ' j₂ + 1 := by rw [hF', Function.update_self, Function.update_self]
    have := chainLengthLeFinrank E hC' τ' j₂ (j + 1) r₂ hj le_rfl
    omega
  have hNeInProof : ¬ ((f * E.m₁ : ℕ) : ℤ) ∣ (j₁ : ℤ) - j₂ - c' * E.m₁ := by
    intro hd
    exact interInProof_7 (τ, j₁) (τ', j₂) hj₁ hj₂ hpos₁ hpos₂ (by rw [hc']; exact logEqK E hLinearIndependentGt τ c' j₁ j₂ hj₁ hj₂ hd)
  have ncardInProof_6 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.mBound
  have hPosOfMulPosRightIdentity : (0 : ℝ) < ((E.p.1.P : ℕ) : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by linarith
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have hη := E.g.hValuePos_2
  have hβ := E.g.hValuePos
  have hN₁ : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hLe_11
  have hm₁ : (1 : ℝ) ≤ E.m₁ := by exact_mod_cast E.hOneBound_2
  have hLogLeS : Real.log ((E.p.1.P : ℕ) : ℝ) = E.N₁ * E.m₁ * E.g.η := E.cellInProof.symm
  have hPowEqExp_6 : ∀ n : ℕ, ((E.p.1.P : ℕ) : ℝ) ^ n = Real.exp (n * (E.N₁ * E.m₁ * E.g.η)) := by
    intro n; rw [← hLogLeS, Real.exp_nat_mul, Real.exp_log hPosOfMulPosRightIdentity]
  have hMulDistinct_2 : (E.g.K : ℝ) = E.N₁ * E.intermediateFieldAlgebraicClosure := by exact_mod_cast E.valuationIdentityIdentity_5
  have hK : Real.exp (E.N₁ * E.intermediateFieldAlgebraicClosure * E.g.η) ≤ E.Z := by have := E.expBound_4; rwa [hMulDistinct_2] at this
  have hPf : ((E.p.1.P : ℕ) : ℝ) ^ f ≤ E.Z := le_trans (pow_le_pow_right₀ hP1 hfDImpl) E.pow_le
  have hPK : ((E.p.1.P : ℕ) : ℝ) ^ (E.intermediateFieldAlgebraicClosure / E.m₁) ≤ E.Z := by
    rw [hPowEqExp_6]
    refine le_trans (Real.exp_le_exp.2 ?_) hK
    have h0 : ((E.intermediateFieldAlgebraicClosure / E.m₁ : ℕ) : ℝ) * E.m₁ ≤ E.intermediateFieldAlgebraicClosure := by exact_mod_cast Nat.div_mul_le_self _ _
    have h := mul_le_mul_of_nonneg_right h0 (le_of_lt (mul_pos (by linarith : (0 : ℝ) < E.N₁) hη))
    calc ((E.intermediateFieldAlgebraicClosure / E.m₁ : ℕ) : ℝ) * (E.N₁ * E.m₁ * E.g.η) = ((E.intermediateFieldAlgebraicClosure / E.m₁ : ℕ) : ℝ) * E.m₁ * (E.N₁ * E.g.η) := by ring
      _ ≤ E.intermediateFieldAlgebraicClosure * (E.N₁ * E.g.η) := h
      _ = E.N₁ * E.intermediateFieldAlgebraicClosure * E.g.η := by ring
  obtain ⟨b, b', hbbImpl, hD0, hD2Impl, hb, hb'⟩ := DvdOfEmodEqZeroToNatSubToNatNegTheory.zMODLtPow (E.p.1.P : ℕ) E.m₁ f E.intermediateFieldAlgebraicClosure c' j₁ j₂ E.Z
    (by have := E.mBound; omega) hf1 E.hOneBound_2 hj₁ hj₂ hPf hPK hNeInProof
  have hLogEqBy_241 : Real.log 4 + 1 / 25 ≤ Real.log 5 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    norm_num at h
    linarith
  have hLogEqBy_4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hLogIdentity_3 := Real.log_two_gt_d9
  have hLogEqLogLeLog_32 : Real.log 5 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_le_log (by norm_num) ncardInProof_6
  have hfR : (1 : ℝ) ≤ f := by exact_mod_cast hf1
  have hmapPow : Real.log 5 ≤ f * (E.N₁ * E.m₁ * E.g.η) := by
    rw [← hLogLeS]
    have := mul_le_mul_of_nonneg_right hfR (le_trans (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)) hLogEqLogLeLog_32)
    linarith
  have hMulNonnegIdentity_5 : E.localResolutionData_2 + E.g.η = E.N₁ * E.g.η := by unfold LocalResolutionData.localResolutionData_2; ring
  have hHjj_4 : E.localResolutionData_2 ≤ 1 / 50 := by linarith [E.hMulBound_4]
  have hUnivEqHcard : (Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) : ℝ) = Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) := by
    rw [hCardIdentity_30]; push_cast; rw [hPowEqExp_6]
  have hlowImpl : ∀ n jjImpl : ℕ, ((E.p.1.P : ℕ) : ℝ) ^ n * E.expInProof_12 jjImpl =
      E.g.β * Real.exp (E.N₁ * E.g.η * ((jjImpl + n * E.m₁ : ℕ) : ℝ)) := by
    intro n jjImpl
    rw [hPowEqExp_6, LocalResolutionData.expInProof_12, mul_left_comm, ← Real.exp_add]
    congr 2
    push_cast; ring
  have key : ∀ X Y : ℝ, X - Y ≤ f * (E.N₁ * E.m₁ * E.g.η) / 2 →
      E.g.β * Real.exp X * Real.exp E.localResolutionData_2 ≤
        Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * (E.g.β * Real.exp Y) := by
    intro X Y hXY
    have h2 : Real.exp X * Real.exp E.localResolutionData_2 * 2 ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) * Real.exp Y := by
      rw [← Real.exp_add, ← Real.exp_add]
      calc Real.exp (X + E.localResolutionData_2) * 2 = Real.exp (X + E.localResolutionData_2 + Real.log 2) := by
            rw [Real.exp_add (X + E.localResolutionData_2), Real.exp_log (by norm_num)]
        _ ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η) + Y) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp X * Real.exp E.localResolutionData_2 ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * Real.exp Y := by
      linarith
    calc E.g.β * Real.exp X * Real.exp E.localResolutionData_2 = E.g.β * (Real.exp X * Real.exp E.localResolutionData_2) := by ring
      _ ≤ E.g.β * (Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * Real.exp Y) :=
          mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring
  have key2Impl : ∀ X Y : ℝ, X + E.localResolutionData_2 ≤ -E.g.η + Y →
      E.g.β * Real.exp X * Real.exp E.localResolutionData_2 ≤ Real.exp (-E.g.η) * (E.g.β * Real.exp Y) := by
    intro X Y hXY
    have h3 : Real.exp X * Real.exp E.localResolutionData_2 ≤ Real.exp (-E.g.η) * Real.exp Y := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 hXY
    calc E.g.β * Real.exp X * Real.exp E.localResolutionData_2 = E.g.β * (Real.exp X * Real.exp E.localResolutionData_2) := by ring
      _ ≤ E.g.β * (Real.exp (-E.g.η) * Real.exp Y) := mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring
  have hRMembership : 2 * |((j₁ + b * E.m₁ : ℕ) : ℝ) - ((j₂ + b' * E.m₁ : ℕ) : ℝ)| ≤ (f : ℝ) * E.m₁ := by
    have := hD2Impl; push_cast at this ⊢; exact_mod_cast this
  obtain ⟨hlo, hhi⟩ := abs_le.1 (show |((j₁ + b * E.m₁ : ℕ) : ℝ) - ((j₂ + b' * E.m₁ : ℕ) : ℝ)| ≤ f * E.m₁ / 2 by
    linarith)
  have ha : 0 ≤ (E.N₁ : ℝ) * E.g.η := by positivity
  have hd1Impl : E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ) - E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ) ≤
      f * (E.N₁ * E.m₁ * E.g.η) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hhi ha]
  have hd2Impl : E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ) - E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ) ≤
      f * (E.N₁ * E.m₁ * E.g.η) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hlo ha]
  have hF0 : 0 ≤ f * (E.N₁ * E.m₁ * E.g.η) / 2 := by positivity
  have hJLeK : ∀ jjImpl : ℕ, jjImpl < E.intermediateFieldAlgebraicClosure → E.expInProof_12 jjImpl * Real.exp E.localResolutionData_2 ≤ E.g.β * E.Z ^ 2 := by
    intro jjImpl hjj
    have hjj' : (jjImpl : ℝ) + 1 ≤ E.intermediateFieldAlgebraicClosure := by exact_mod_cast hjj
    unfold LocalResolutionData.expInProof_12
    rw [mul_assoc, ← Real.exp_add]
    have hle : Real.exp (jjImpl * E.N₁ * E.g.η + E.localResolutionData_2) ≤ E.Z := by
      refine le_trans (Real.exp_le_exp.2 ?_) hK
      have := mul_le_mul_of_nonneg_right hjj' ha
      unfold LocalResolutionData.localResolutionData_2
      linarith
    have hZZ : E.Z ≤ E.Z ^ 2 := le_self_pow₀ hZ1 (by norm_num)
    exact mul_le_mul_of_nonneg_left (le_trans hle hZZ) hβ.le
  refine ⟨b, b', ?_, ?_, ?_, hb, hb', hJLeK j₁ hj₁, hJLeK j₂ hj₂, hβ.le, hη, ?_, by linarith [E.g.hLe_3]⟩
  · intro a
    have hle : b ≤ f * (b + 1) := le_trans (Nat.le_succ b) (Nat.le_mul_of_pos_left (b + 1) hf1)
    refine ⟨E.p.1.ι (τ • a) ^ ((E.p.1.P : ℕ) ^ (f * (b + 1) - b)), ?_, ?_⟩
    · rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
      rw [powIdentity_300 E hLinearIndependentGt hf1 (τ • a) (e₁ := f * (b + 1)) (e₂ := 0) ⟨-((b : ℤ) + 1), by push_cast; ring⟩,
        pow_zero, pow_one]
    · rw [← pow_mul, ← pow_add, hc', mul_smul, frameEqPow]
      refine powIdentity_300 E hLinearIndependentGt hf1 (τ • a) ?_
      have h := (Int.ModEq.dvd hbbImpl).sub (dvd_mul_right (f : ℤ) ((b : ℤ) + 1))
      convert h using 1
      push_cast [Nat.cast_sub hle]
      ring
  · rw [← mul_assoc, ← mul_assoc, hlowImpl, hlowImpl, hUnivEqHcard, mul_min_of_nonneg _ _ (by positivity)]
    refine max_le (le_min (key _ _ (by linarith)) (key _ _ hd1Impl)) (le_min (key _ _ hd2Impl) (key _ _ (by linarith)))
  · have e1 : ((E.p.1.P : ℕ) : ℝ) ^ b * (E.expInProof_12 j₁ * Real.exp E.localResolutionData_2) =
        E.g.β * Real.exp (E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ)) * Real.exp E.localResolutionData_2 := by
      rw [← mul_assoc, hlowImpl]
    have e2 : ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.expInProof_12 j₂ * Real.exp E.localResolutionData_2) =
        E.g.β * Real.exp (E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ)) * Real.exp E.localResolutionData_2 := by
      rw [← mul_assoc, hlowImpl]
    rw [e1, e2, hlowImpl b j₁, hlowImpl b' j₂]
    have hne' : ((j₁ + b * E.m₁ : ℕ) : ℝ) ≠ ((j₂ + b' * E.m₁ : ℕ) : ℝ) := by
      intro h
      have h' : ((j₁ + b * E.m₁ : ℕ) : ℤ) = ((j₂ + b' * E.m₁ : ℕ) : ℤ) := by exact_mod_cast h
      rw [h', sub_self, abs_zero] at hD0
      exact lt_irrefl _ hD0
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · left
      apply key2Impl
      have h1 : ((j₁ + b * E.m₁ : ℕ) : ℝ) + 1 ≤ ((j₂ + b' * E.m₁ : ℕ) : ℝ) := by
        have : j₁ + b * E.m₁ < j₂ + b' * E.m₁ := by exact_mod_cast hlt
        exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_left h1 ha]
    · right
      apply key2Impl
      have h1 : ((j₂ + b' * E.m₁ : ℕ) : ℝ) + 1 ≤ ((j₁ + b * E.m₁ : ℕ) : ℝ) := by
        have : j₂ + b' * E.m₁ < j₁ + b * E.m₁ := by exact_mod_cast hlt
        exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_left h1 ha]
  · have logInProof_152 : 1 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := by linarith
    have hMinpolyIdentity : (E.m₁ : ℝ) ≤ E.intermediateFieldAlgebraicClosure := by exact_mod_cast E.hLe_27
    have h1 : 1 ≤ E.N₁ * E.intermediateFieldAlgebraicClosure * E.g.η := by
      rw [hLogLeS] at logInProof_152
      linarith [mul_le_mul_of_nonneg_right hMinpolyIdentity ha]
    calc E.g.η⁻¹ ≤ E.g.η⁻¹ * (E.N₁ * E.intermediateFieldAlgebraicClosure * E.g.η) := le_mul_of_one_le_right (inv_nonneg.2 hη.le) h1
      _ = E.N₁ * E.intermediateFieldAlgebraicClosure := by field_simp
      _ ≤ E.Z := by rw [← hMulDistinct_2]; exact E.monotoneLe_2

end ArtinLSeries.LocalResolutionData.MulSemiringActionHFTheory

end
