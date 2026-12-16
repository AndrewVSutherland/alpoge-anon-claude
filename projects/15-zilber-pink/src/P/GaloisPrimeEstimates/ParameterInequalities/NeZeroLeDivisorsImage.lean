module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.ModulusChanges.PropDecidableHcomm
public import P.RationalPointApproximation.StepIntegrals.PowLeDist
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZMod
public import P.RationalPointApproximation.RationalPointSteps.SupportMonomialLeDist
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.ExpIdentity
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.SubmoduleZModGtSubmodule
public import P.ResidueConePoints.CoordinateUpdates.DerivationIdentity
public import P.GaloisPrimeEstimates.ParameterInequalities.MatrixLePow
public import P.GaloisPrimeEstimates.ParameterInequalities.MatrixLePow2
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

open Classical in
theorem neZeroLeDivisorsImage_2 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.RpowNonnegCondition c' sc g → w.subalgebraInProof sc.ω →
      w.algebraMapInProof ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
      (N : ℕ) [NeZero N] (AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c' σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl),
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, |v| ≤ (k : ℤ) + 2 →
    ∃ z : w.W.M.F, w.RangeStepCondition z ∧ IsIntegerStepWithin z (⌈2 * divisorsImage.matrixInProof_19 * sc.T ^ 4⌉₊ + 4) ∧ w.heightImpl z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.EvalGtNcardCondition (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
          w.ScCondition P sc.n (sc.τ / 4) E divisorsImage.V →
          dist (w.polynomialIdentity P z) (w.derivationInProof.lNeCard P sc.n divisorsImage.b
            (submoduleZMod_3 E (none, divisorsImage.τ) (some (.inr divisorsImage.j), divisorsImage.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤
            g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, hCLeH⟩ := hH 200
  refine ⟨3 * cH + 1001, by omega, ?_⟩
  intro w sc g finProdFinEquivInProof_8 hIn hcLT σ₀ σ₁ _ _ _ _ carrierInProof_13 carrierInProof_14 _ _ _ _ N _ AlgebraicNumbersImpl _ divisorsImage k hk v hvImpl
  have hMonoIdentity_15 : w.AlgebraMapCondition_4 cH sc g sc.T := (PairMemDomUpperData.RpowNonnegCondition.mono w (by omega) finProdFinEquivInProof_8).2
  obtain ⟨⟨he, -⟩, -, -, hPowBound_72, hlo, hΛ, -, -, -⟩ := finProdFinEquivInProof_8.1
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have htsInProof_2 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) hPowBound_72
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) htsInProof_2
  have logInProof_149 : 100 ≤ g.β * sc.T := by nlinarith
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := by linarith
  have hMatrixNeNe := divisorsImage.hMatrixBound_3
  have hDivisorsImageIdentity_4 := divisorsImage.hMatrixLePow
  have hMatrixNonneg_3 : 0 ≤ divisorsImage.matrixInProof_19 := by linarith
  have hDivisorsImageIdentity_6 : ((divisorsImage.matrixInProof_19.toNNReal : ℝ)) = divisorsImage.matrixInProof_19 := Real.coe_toNNReal _ hMatrixNonneg_3
  have hG1Impl : 1 ≤ (g.β * sc.T) ^ (3 * cH + 1001) := one_le_pow₀ hBaseIdentity_4
  have hLeTransIdentity_18 : 1000 ≤ 3 * cH + 1000 := by omega
  have hD1 : 1 ≤ Fintype.card w.D := w.oneLeCard
  have hCardIdentity_75 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hD1
  have schemeInProof_20 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.cardEqFinrank, ← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L
  have hNBound_4 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, schemeInProof_20]; push_cast; linarith [divisorsImage.card]
  have hSubmoduleEqOneLeIffNeZero : 1 ≤ Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) := Fintype.card_pos
  have hCardIdentity_80 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) := by exact_mod_cast hSubmoduleEqOneLeIffNeZero
  have hbalanced : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) divisorsImage.card
  have hAlgebraMapNonneg : 0 ≤ w.algebraMapInProof := le_trans (by positivity) w.cardLeAlgebraMap
  have hinv : (sc.T ^ 1000)⁻¹ ≤ (sc.T ^ (4 * 200 + 4))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have hPowEqValuePos : sc.τ ≤ (sc.T ^ 1000)⁻¹ := powBoundInProof_243 hT (by omega : 1000 ≤ 3 * cH + 1001) sc.valuePos he sc.hPowBound_2
  have naturalInProof_35 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := (sc.existsComputableEffectiveCase P hP).1
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ (3 * cH + 1001) := by
      calc g.β * sc.T = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hBaseIdentity_4 (by omega)
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith
    exact_mod_cast this
  have hZu : ∀ α, IsUniformLocal (IsGaloisNeZeroTheory_6.submoduleZMod_13 divisorsImage v α) := fun α => by
    cases α with
    | none => exact IsGaloisNeZeroTheory_6.submoduleZMod_18 divisorsImage v
    | some γ => exact divisorsImage.noneInProof γ
  have hLogEqBy_5 : ∀ x : ℕ, 0 < x → (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T → (x : ℝ) ≤ Real.exp sc.T := by
    intro x hx h
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have hAlgebraMapNeZero : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
    have : Real.log x ≤ sc.T := le_trans (le_mul_of_one_le_left hAlgebraMapNeZero hCardIdentity_75) h
    exact (Real.log_le_iff_le_exp hx').1 this
  have hMonotoneIdentity : ∀ x : ℝ, sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1001) ≤ x → 0 ≤ x →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ x := by
    intro x hx hx0
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBaseIdentity_4 (by omega : cH ≤ 3 * cH + 1001)) h.le
      linarith
  have hAlgebraicNumbersEqBy : (AlgebraicNumbersImpl (.inr divisorsImage.j) : ℝ) ≤ N := by
    have : (AlgebraicNumbersImpl (.inr divisorsImage.j) : ℝ) ≤ AlgebraicNumbersImpl (.inr divisorsImage.j) * sc.T ^ (3 * cH + 1001) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ coefficientNormInProof)
    linarith [divisorsImage.hAlgebraicNumbersLeCard.1]
  have hAlgebraicNumbersIdentity_2 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (IsGaloisNeZeroTheory_6.submoduleMatrixProjectiveVarieties N AlgebraicNumbersImpl α : ℝ) := fun α => by
    cases α with
    | none => exact hMonotoneIdentity _ (((divisorsImage.hPowLeAlgebraicNumbers _).1).trans hAlgebraicNumbersEqBy) (by positivity)
    | some γ => exact hMonotoneIdentity _ (divisorsImage.hPowLeAlgebraicNumbers γ).1 (by positivity)
  have hAlgebraicNumbersIdentity : ∀ α, (IsGaloisNeZeroTheory_6.submoduleMatrixProjectiveVarieties N AlgebraicNumbersImpl α : ℝ) ≤ Real.exp sc.T := fun α => by
    cases α with
    | none => exact hLogEqBy_5 N (NeZero.pos N) divisorsImage.hAlgebraicNumbersLeCard.2
    | some γ => exact hLogEqBy_5 _ (NeZero.pos _) (divisorsImage.hPowLeAlgebraicNumbers γ).2
  have J : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω i.2 (IsGaloisNeZeroTheory_6.submoduleMatrixProjectiveVarieties N AlgebraicNumbersImpl i.1) sc.n (divisorsImage.a i)
      (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ 200)⁻¹ (sc.T ^ (4 * 200 + 4))⁻¹ (sc.T ^ 200)⁻¹ := fun i =>
    Classical.choice (hCLeH w i.2 sc g hMonoIdentity_15 (divisorsImage.a i) (IsGaloisNeZeroTheory_6.submoduleMatrixProjectiveVarieties N AlgebraicNumbersImpl i.1) (divisorsImage.of_applyInProof i) (divisorsImage.lamCondition i)
      (divisorsImage.le_one i) (hAlgebraicNumbersIdentity_2 i.1) (hAlgebraicNumbersIdentity i.1))
  have filterInProof_54 := g.hValuePos
  have hValueNonneg_27 : (g.β * sc.T) ^ (3 * cH + 1000) ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ hBaseIdentity_4 (by omega)) hΛ
  obtain ⟨-, ⟨y, hyR, -, hTranscendentalEqIsAlgebraic⟩, -⟩ := w.spanEqIsRat (δ := (sc.T ^ 200)⁻¹) J divisorsImage.of_applyInProof
    (IsGaloisNeZeroTheory_6.submoduleZMod_13 divisorsImage v) hZu (fun _ => 1) (fun _ => le_rfl)
    (N := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) le_rfl hSubmoduleEqOneLeIffNeZero (one_le_pow₀ coefficientNormInProof) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)) (by positivity) (by positivity) hIn
    (IsGaloisNeZeroTheory_6.derivationBound hT hAddBound_15 hCardIdentity_80 hNBound_4 (Nat.cast_nonneg _) hbalanced hAlgebraMapNonneg hcLT hValueNonneg_27)
  simp only [one_mul] at hTranscendentalEqIsAlgebraic
  have hTrdegIdentity := PairMemDomUpperData.subringInProof_7.smul w divisorsImage.of_applyInProof hTranscendentalEqIsAlgebraic divisorsImage.matrixInProof_19.toNNReal
  have hy1 := IsRat.isRatInProof hyR divisorsImage.matrixInProof_19.toNNReal
  have hb : ∀ i, MeasurableCondition sc.n (divisorsImage.b i) := fun i => MeasurableCondition.smul (divisorsImage.of_applyInProof i) divisorsImage.matrixInProof_19.toNNReal
  have hInrGt_2 : (Fintype.card w.D : ℝ) * ((((k + 2) * AlgebraicNumbersImpl (.inr divisorsImage.j) : ℕ)) : ℝ) / N ≤ 3 * (sc.T ^ 939)⁻¹ := by
    have hAevalGtElim : (0 : ℝ) < AlgebraicNumbersImpl (.inr divisorsImage.j) := by exact_mod_cast NeZero.pos _
    have hD0 : (0 : ℝ) < Fintype.card w.D := by linarith
    have inlInr : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have polynomialCondition_12 : (AlgebraicNumbersImpl (.inr divisorsImage.j) : ℝ) * sc.T ^ (3 * cH + 1000) ≤ N / Fintype.card w.D := by
      rw [le_div_iff₀ hD0]
      have h1 := divisorsImage.hAlgebraicNumbersLeCard.1
      have e1 : sc.T ^ (3 * cH + 1001) = sc.T ^ (3 * cH + 1000) * sc.T := pow_succ _ _
      rw [e1] at h1
      have hp : 0 ≤ (AlgebraicNumbersImpl (.inr divisorsImage.j) : ℝ) * sc.T ^ (3 * cH + 1000) := by positivity
      calc (AlgebraicNumbersImpl (.inr divisorsImage.j) : ℝ) * sc.T ^ (3 * cH + 1000) * Fintype.card w.D
          ≤ (AlgebraicNumbersImpl (.inr divisorsImage.j) : ℝ) * sc.T ^ (3 * cH + 1000) * sc.T := mul_le_mul_of_nonneg_left hbalanced hp
        _ = (AlgebraicNumbersImpl (.inr divisorsImage.j) : ℝ) * (sc.T ^ (3 * cH + 1000) * sc.T) := by ring
        _ ≤ N := h1
    have h2 := algebraicNumbersLePow hT hLeTransIdentity_18 hk hAevalGtElim polynomialCondition_12
    have e : (Fintype.card w.D : ℝ) * ((((k + 2) * AlgebraicNumbersImpl (.inr divisorsImage.j) : ℕ)) : ℝ) / N
        = ((k : ℝ) + 2) * AlgebraicNumbersImpl (.inr divisorsImage.j) / (N / Fintype.card w.D) := by
      push_cast
      field_simp
    rw [e]
    exact h2
  have hsum : 2 * (sc.τ / 4) + Fintype.card w.D * ((((k + 2) * AlgebraicNumbersImpl (.inr divisorsImage.j) : ℕ)) : ℝ) / N ≤
      (sc.T ^ (4 * 200 + 4))⁻¹ := by
    have := addLePow_14 hT sc.valuePos_2.le hPowEqValuePos hInrGt_2
    linarith
  have hmono : ∀ (P : Nat.Primes) {ε ε' : ℝ}
      (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n)) (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → 𝓞 L),
      w.ScCondition P sc.n ε E V → ε ≤ ε' → w.ScCondition P sc.n ε' E V :=
    fun P _ _ E V h hle => ⟨h.1, fun α τ' => (h.2 α τ').trans hle⟩
  have redInProof_15 := IsGaloisNeZeroTheory_6.submoduleLeCard divisorsImage v hvImpl
  have hNormLeMul : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.ScCondition P sc.n (sc.T ^ (4 * 200 + 4))⁻¹ E (fun α => w.submoduleInProof_5 1 (IsGaloisNeZeroTheory_6.submoduleZMod_13 divisorsImage v α)) := by
    intro P hP
    obtain ⟨E, hE⟩ := PairMemDomUpperData.submoduleZMod_66 (by omega) finProdFinEquivInProof_8 hIn divisorsImage P hP
    exact ⟨_, hmono P _ _ (IsGaloisNeZeroTheory_6.submoduleZModGtSubmodule divisorsImage P sc.n v E hE redInProof_15) hsum⟩
  have sqrtLog_7 : ∀ P ∈ sc.ω.S, ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      IsUniformLocal (fun o i => E i o) → radius (w.derivationInProof.lNeCard P sc.n divisorsImage.b E) ≤ divisorsImage.matrixInProof_19 * sc.T := by
    intro P hP E hE
    refine (w.derivationInProof.sqrtBound_2 P (naturalInProof_35 P hP) hb (ϱ := divisorsImage.matrixInProof_19.toNNReal) (fun i μ _ => ?_) hE).trans ?_
    · show divisorsImage.matrixInProof_19.toNNReal * divisorsImage.a i 0 μ ≤ divisorsImage.matrixInProof_19.toNNReal
      exact mul_le_of_le_one_right (by positivity) (divisorsImage.le_one i 0 μ)
    · rw [hDivisorsImageIdentity_6]
      apply mul_le_mul_of_nonneg_left _ hMatrixNonneg_3
      have hP1 : (1 : ℝ) ≤ (P : ℕ) := by
        have := naturalInProof_35 P hP
        exact_mod_cast (by omega : 1 ≤ (P : ℕ))
      have hPY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
      have hLogLeS : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) hPY
      have hAlgebraMapNeZero : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hnl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T :=
        le_trans (mul_le_mul_of_nonneg_left hLogLeS (Nat.cast_nonneg _)) sc.hLogLeT
      have key := mul_le_mul hNBound_4 hnl (mul_nonneg (Nat.cast_nonneg _) hAlgebraMapNeZero) hT0Impl.le
      calc Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * sc.n * Real.log ((P : ℕ) : ℝ))
          ≤ Real.sqrt (sc.T * sc.T) := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact key)
        _ = sc.T := Real.sqrt_mul_self hT0Impl.le
  obtain ⟨hsh, hHP⟩ := submoduleLePow_2 hT hNBound_4
  obtain ⟨he1, hfin⟩ := submoduleLeMatrix hT (Nat.cast_nonneg _) hNBound_4 htsInProof_2 hDivisorsImageIdentity_4
  obtain ⟨z, hzintInProof, hSupportMonomialIdentity_3, hzDImpl, -, hzy⟩ := w.powLeDist_4 (ζ := sc.T) hb hy1 hTrdegIdentity hIn
    (lt_of_le_of_lt hsh hHP) hNormLeMul (fun P hP E hE => sqrtLog_7 P hP E (by convert hE)) (le_trans hAddBound_15 hMatrixNeNe) hT hT0Impl.le le_rfl (by positivity)
    (by rw [hDivisorsImageIdentity_6]; exact mul_le_of_le_one_right hMatrixNonneg_3 he1)
  refine ⟨z, hzintInProof, hSupportMonomialIdentity_3, ?_, ?_⟩
  · refine hzDImpl.trans (hy1.ht.trans ?_)
    rw [hDivisorsImageIdentity_6]
    refine le_trans (IsGaloisNeZeroTheory_6.matrixLePow_17 hT hAddBound_15 hCardIdentity_80 hNBound_4 hAlgebraMapNonneg hcLT hMatrixNonneg_3 hDivisorsImageIdentity_4) ?_
    exact pow_le_pow_right₀ hBaseIdentity_4 (by omega)
  ·
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hTrdegIdentity hsh (fun P hP hQ E hE => ?_)
    have hEImpl := hmono P _ _ (IsGaloisNeZeroTheory_6.submoduleZModGtSubmodule divisorsImage P sc.n v E hE redInProof_15) hsum
    have hd := hQ _ hEImpl
    change dist _ (w.derivationInProof.lNeCard P sc.n divisorsImage.b _) ≤ _ at hd
    rw [IsGaloisNeZeroTheory_6.derivationIdentity_26 divisorsImage P (naturalInProof_35 P hP) E (by convert hE.1), hDivisorsImageIdentity_6] at hd
    have hz' := hzy
    rw [hDivisorsImageIdentity_6] at hz'
    calc dist (w.polynomialIdentity P z) (w.derivationInProof.lNeCard P sc.n divisorsImage.b
          (submoduleZMod_3 E (none, divisorsImage.τ) (some (.inr divisorsImage.j), divisorsImage.τ) (v : ZMod ((P : ℕ) ^ sc.n))))
        ≤ dist (w.polynomialIdentity P z) (w.polynomialIdentity P (divisorsImage.matrixInProof_19.toNNReal • y)) + dist (w.polynomialIdentity P (divisorsImage.matrixInProof_19.toNNReal • y))
          (w.derivationInProof.lNeCard P sc.n divisorsImage.b
            (submoduleZMod_3 E (none, divisorsImage.τ) (some (.inr divisorsImage.j), divisorsImage.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) :=
          dist_triangle _ _ _
      _ ≤ dist z (divisorsImage.matrixInProof_19.toNNReal • y) +
          divisorsImage.matrixInProof_19 * (41 * (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * (sc.T ^ 200)⁻¹ +
            (sc.T ^ 200)⁻¹) := add_le_add (w.distBound_52 P z _) hd
      _ ≤ g.β * (sc.T ^ 190)⁻¹ := by linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
