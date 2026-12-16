module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.RationalPointApproximation.FamilyResidueBounds.OnePointLeMax
public import P.IntegralSubmoduleSystems.IntegralModelReduction.DistLeOnePoint2
public import P.ResidueConePoints.ProjectiveLinePoints.ExistsCardMeasurableCondition
public import P.ResidueConePoints.ProjectiveLinePoints.InjectiveNeZMod
public import P.GaloisPrimeEstimates.ParameterInequalities.ErrLePow
public import P.GaloisPrimeEstimates.ParameterInequalities.DistLeMatrix
public import P.RationalPointApproximation.StepIntegrals.LastCases
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.ResidueConePoints.ProjectiveLinePoints.ZModGtElim
public import P.GaloisReductionEstimates.PrimeDigitCones.ValueEqZero
public import P.ResidueConePoints.ProjectiveLinePoints.HintSome
public import P.ResidueConePoints.ProjectiveLinePoints.LogLePow
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog2
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixNonneg

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms LeOfPowLePowLeftInvAntiTheory

theorem mvPolynomialDvdAeval (h : NeZeroMeasurableConditionCondition) : PrimesCardCondition_3 := by
  obtain ⟨c', hOneBound_45, hL⟩ := existsCardMeasurableCondition h
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g hAddLeFoldl q₀ hq₀ σ₀ σ₁ _ _ _ _ j hcard a hst hti hle matrixInProof_19 lo hi hMatrixBound_12 hMatrixLePow_3 hLoBound_3 hlh hLogLeT_2 infinitePlaceInProof_41 hint hMatrixBound
    N _ carrierInProof_13 carrierInProof_14 _ _ _ _ X T₀ T₁ cardInProof_129 cardInProof_131 hNormLeT AlgebraicNumbersImpl _ U hU hU₀ hU₁ hQb hE polynomialCondition_12 hN u u' hIdealGtElim hu hu' V₀ V₀' locInl algebraicNumbersHN
    hInrDistinct hxInProof x x' hx hx'
  have hMonoIdentity_3 : ParWidthFactorialBoundTestData c' sc g := ParWidthFactorialBoundTestData.mono (by omega) hAddLeFoldl
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have : NeZero (q₀ : ℕ) := ⟨q₀.prop.ne_zero⟩
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans hAddLeFoldl.2.2.2.1
  obtain ⟨k, hLogHeight_12⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have hPowEqLeCeil_2 : sc.T ^ 60 ≤ k := hLogHeight_12 ▸ Nat.le_ceil _
  have realInProof_83 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos hT0Impl 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ (by linarith)
    rw [hLogHeight_12]; linarith only [h1, h2, h3]
  have hk3 : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ (by linarith) (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, hPowEqLeCeil_2, hT]
    exact_mod_cast this
  have hDepConditionIdentity := DepCondition_4.logLePow_22 hT (Nat.cast_nonneg k) realInProof_83 (Nat.cast_nonneg ((q₀ : ℕ))) hq₀
  obtain ⟨cN, ul, hcinj, hcb, hHcinj, logInProof_162, logInProof_172, hHcinj_2⟩ :=
    injectiveNeZMod sc.ω (T := sc.T ^ 2) (by nlinarith) k (q₀ : ℕ) (u := u) (u' := u')
      (by rw [← Int.cast_abs]; nlinarith only [hu, hT]) (by rw [← Int.cast_abs]; nlinarith only [hu', hT]) hDepConditionIdentity
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 (by linarith)
  have hY0Impl : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := TotalDegreeRegularCondition.sumEqOne sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.existsComputableEffectiveCase P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  have hAlgebraicNumbersIdentity_9 : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ AlgebraicNumbersImpl β ∧ (AlgebraicNumbersImpl β : ℝ) ≤ Real.exp sc.T := fun β =>
    ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBaseIdentity_4 (by omega)) (by positivity)) (hQb β).1,
      (hQb β).2⟩
  have hAlgebraicNumbersEqBy : (AlgebraicNumbersImpl (.inr j) : ℝ) * sc.T ^ c' ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (Nat.cast_nonneg _)) polynomialCondition_12
  have hlab := fun v : Fin k => hL w sc g hMonoIdentity_3 σ₀ σ₁ j hcard a hst hti hle matrixInProof_19 hMatrixBound_12 hMatrixLePow_3 N carrierInProof_13 carrierInProof_14 X T₀ T₁ hNormLeT AlgebraicNumbersImpl U
    hU hU₀ hU₁ hAlgebraicNumbersIdentity_9 hE hAlgebraicNumbersEqBy hN k realInProof_83 (cN v) (by linarith [(hcb v).1]) (hcb v).2.1
  choose z hzintInProof hzint hzDImpl hzintInProof_8 using hlab
  let D : BinaryForms.Data w.A.M k :=
    { g := fun v => zMod_9 (cN v)
      det := fun v => by simp [zMod_9, Matrix.det_fin_two]
      pairwise_point_ne := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply hcinj
        simp [zMod_9] at hc
        exact_mod_cast hc.symm
      z := z
      R := fun _ => ⌈2 * matrixInProof_19 * sc.T ^ 4⌉₊ + 4
      int := hzint }

  set V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ := fun α => α.elim (lieLeNorm X) fun β => lieLeNorm (U β) with hVdef
  set b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0 := fun α m μ => matrixInProof_19.toNNReal * a α m μ with hBEqMatrix
  set matrixInProof_20 : ℝ := g.β * sc.T ^ 2 with matrixSpace
  set R₀ : ℕ := ⌈2 * matrixInProof_19 * sc.T ^ 4⌉₊ + 4 with hMatrixIdentity_8
  have hMatrixNonneg_3 : 0 ≤ matrixInProof_19 := g.hValuePos.le.trans hMatrixBound_12
  obtain ⟨hMatrixNonneg_2, hMatrixNonneg, hMatrixLePow_4, he₁, hTMemRange_2, hPowBound_89, hk2Impl, hPowEqBy_4, hMatrixNonneg_8⟩ := matrixNonneg_3 (c := 2000 * (c' + 100)) (by omega) hT
    hAddLeFoldl.2.2.2.1 hMatrixNonneg_3 hMatrixLePow_3 sc.valuePos hAddLeFoldl.1.1 hLogLeT_2 hPowEqLeCeil_2
  have hAddBound_15 : 1 ≤ g.β := by
    obtain ⟨-, -, -, hPowBound_72, -⟩ := hAddLeFoldl
    exact (one_le_pow₀ (by linarith)).trans hPowBound_72
  have hExpEqBy_24 : g.β * Real.exp (g.K * g.η) < sc.lo := by
    obtain ⟨-, -, expInProof_150, -, hHint_2, -⟩ := hAddLeFoldl
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt hAddBound_15 (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left expInProof_150 g.hValuePos.le
      _ < (g.β * sc.T) ^ (2000 * (c' + 100)) := lt_self_pow₀ h1 (by omega)
      _ ≤ sc.lo := hHint_2
  have hscImpl := oneStrictBound_6 hst hti hle (isLocalHomInProof_8 := sc.lo) hMatrixNonneg_3 hAddBound_15 hExpEqBy_24
  have hb : ∀ α, MeasurableCondition sc.n (b α) := by
    exact hscImpl.1
  have realInProof_117 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20 := by
    exact fun α m μ => (hscImpl.2.1 α m μ).trans hMatrixLePow_3
  have hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    exact hscImpl.2.2
  have realInProof_4 : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ) := by
    exact fun P hP => (sc.existsComputableEffectiveCase P hP).1
  have hLogBound_39 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.existsComputableEffectiveCase P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.hLogLeT
  have hsg := matrixDistinct_3 (n := sc.n) (i := (none : Option (σ₀ ⊕ σ₁))) (j := some (Sum.inr j)) (matrixInProof_20 := matrixInProof_20) (lo := lo) (hi := hi)
    (lt_of_lt_of_le g.hValuePos hMatrixBound_12) hLogLeT_2 (by omega) hk2Impl hint hMatrixBound
  have inrInProof_42 : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ := by
    exact hsg.1
  have realInProof_123 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    exact hsg.2.1
  have hPowBound_117 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ matrixInProof_20 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    exact hsg.2.2
  have locInProof_65 : ∀ α, Loc (V α) := by
    intro α
    cases α with
    | none => exact hNormLeT.1.comp (fun t => ((t.1).val : ℤ))
    | some β => exact (hU β).1.comp (fun t => (t.val : ℤ))
  have submoduleZMod_7 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), SubmoduleCondition_2 (sc.τ / 4) E V := by
    exact zModGtElim (by omega) hAddLeFoldl j hNormLeT hU₀ hU₁ hQb hE polynomialCondition_12
  have htsInProof_2 : sc.T ^ (100 * c' + 10000) ≤ g.β :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hAddLeFoldl.2.2.2.1
  have htsInProof_3 : (g.β * sc.T) ^ (100 * c' + 10000) ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ hBaseIdentity_4 (by omega)) hAddLeFoldl.2.2.2.2.2.1
  have he : sc.e ≤ (sc.T ^ (100 * c' + 10000))⁻¹ :=
    hAddLeFoldl.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)))
  have hLe_54 : sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
  have hPowEqPowLePowRight : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.hPowBound
  have hSLeUniv : ∀ (u₁ : ℤ) (V₁ : MixedSampleSpace → ℤ) (y : w.A.M.F), Real.log (1 + |(u₁ : ℝ)|) ≤ sc.T → (∀ v, cN v ≠ u₁) →
      sc.ω.EvalGtNcardCondition (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
        (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u₁) →
      Loc V₁ → eventProbability (fun ω => V₁ ω ≠ lieLeNorm X ω + u₁ * lieLeNorm (U (.inr j)) ω) ≤ sc.τ / 4 →
      w.SubmoduleZModCondition sc a (fun α => α.elim V₁ fun β => lieLeNorm (U β)) y →
      dist ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u₁ : ℚ), 1)).shiftByNegFirstMoment) (matrixInProof_19.toNNReal • y) ≤
        3 * (g.β * (sc.T ^ 190)⁻¹ + matrixInProof_19 * sc.e) + 2 * matrixInProof_20 * sc.T ^ 2 / k + 10 := by
    intro u₁ V₁ y hu₁ hNeInProof_12 hInjectiveGt hV₁ hInrDistinct_2 hy
    exact htsInProof w sc g j hst hT htsInProof_2 htsInProof_3 hMatrixBound_12 hMatrixLePow_3 hLogLeT_2 hcard realInProof_83 hk3 (by funext α m μ; rfl) hb realInProof_117 hsupp
      realInProof_4 hLogBound_39 inrInProof_42 realInProof_123 rfl (fun β => rfl) locInProof_65 submoduleZMod_7 hcinj logInProof_162 D hMatrixIdentity_8 (fun v => rfl) (fun v => rfl) hzintInProof
      hzDImpl hzintInProof_8 u₁ V₁ y hu₁ hNeInProof_12 hInjectiveGt hV₁ hInrDistinct_2 hy
  have hPowGt : sc.ω.EvalGtNcardCondition (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
      (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u) :=
    TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hHcinj_2 le_rfl fun P _ hP => ⟨hP.1, fun v => (hP.2 v).1⟩
  have hPowGt_3 : sc.ω.EvalGtNcardCondition (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
      (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u') :=
    TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hHcinj_2 le_rfl fun P _ hP => ⟨hP.1, fun v => (hP.2 v).2⟩
  have hd1Impl := hSLeUniv u V₀ x (by rw [← Int.cast_abs]; exact hu) (fun v => (hcb v).2.2.1) hPowGt locInl hInrDistinct hx
  have hd2Impl := hSLeUniv u' V₀' x' (by rw [← Int.cast_abs]; exact hu') (fun v => (hcb v).2.2.2) hPowGt_3 algebraicNumbersHN hxInProof hx'
  obtain ⟨fderivGt, hFderivGt⟩ : ∃ fderivGt : ℕ, fderivGt = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have hFderivGtEqLeCeil : g.β / sc.T ^ 10 ≤ fderivGt := hFderivGt ▸ Nat.le_ceil _
  have hFderivGtEqCeilLtAddOne : (fderivGt : ℝ) ≤ g.β / sc.T ^ 10 + 1 := hFderivGt ▸ (Nat.ceil_lt_add_one (by linarith only [hPowEqBy_4])).le
  have hNatDegreeStrictBound : 1 ≤ fderivGt := by
    have : (1 : ℝ) ≤ fderivGt := by linarith only [hFderivGtEqLeCeil, hPowEqBy_4]
    exact_mod_cast this
  have hPowEqDivNonneg_4 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := div_nonneg (by positivity) sc.ω.hValuePos_5.le
  have hPowIdentity_32 : sc.ω.EvalGtNcardCondition ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective fun v => (cN v : ZMod (P : ℕ)) :=
    TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hHcinj_2 (le_add_of_nonneg_left (inv_nonneg.2 (pow_nonneg hT0Impl.le _))) fun P _ hP => hP.1
  have hPowGt_2 : ∀ v, sc.ω.EvalGtNcardCondition ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
        SubmoduleCondition_2 (sc.τ / 4) E (fun α => α.elim (lieLeNorm X) fun β => lieLeNorm (U β)) →
        dist (w.A.reduceFiltration P (D.z v)) (w.lNeCard P sc.n (matrixInProof_19.toNNReal • a)
          (submoduleZMod_3 E none (some (.inr j)) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹ :=
    fun v => TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (hzintInProof_8 v) (le_add_of_nonneg_right hPowEqDivNonneg_4) fun P _ hP => hP
  have hOrdNonneg : ValuationLamCondition q₀ D.saturatedFiltration (u : ZMod (q₀ : ℕ)) fderivGt ≤ g.β ^ 2 * sc.T ^ 40 :=
    hintInProof_2 w sc g hOneBound_45 hAddLeFoldl q₀ hq₀ j hcard a hst hti hle hMatrixBound_12 hMatrixLePow_3 hLoBound_3 hlh hLogLeT_2 infinitePlaceInProof_41 hint hMatrixBound X T₀ T₁
      cardInProof_129 cardInProof_131 hNormLeT U hU hU₀ hU₁ hQb hE polynomialCondition_12 hN hLogHeight_12 cN hcinj (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) ul hHcinj logInProof_162
      logInProof_172 rfl hPowIdentity_32 D (fun v => rfl) (fun v => rfl) hzintInProof hzDImpl hPowGt_2 hFderivGt _
  have onePointInfty_2 : ∀ u₁ : ℤ, (∀ v, cN v ≠ u₁) → D.subalgebraMvPolynomial ((u₁ : ℚ), 1) := by
    intro u₁ hu₁
    refine ⟨by simp [Prod.ext_iff], fun v hvImpl => hu₁ v ?_⟩
    simp [BinaryForms.Data.natDegreeNeEval, D, zMod_9] at hvImpl
    exact_mod_cast (by linarith : (cN v : ℚ) = u₁)
  have hfsImpl := distLeOnePoint q₀ D (by omega) (R₀ := R₀) (fun v => le_rfl) hNatDegreeStrictBound (hIdealGtElim.symm.dvd)
    (onePointInfty_2 u fun v => (hcb v).2.2.1) (onePointInfty_2 u' fun v => (hcb v).2.2.2)
  have hnum := matrixBound_103 (β := g.β) (T := sc.T) (matrixInProof_19 := matrixInProof_19) (matrixInProof_20 := matrixInProof_20) (e := sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹)
    (R₀ := R₀) (Ord := ValuationLamCondition q₀ D.saturatedFiltration (u : ZMod (q₀ : ℕ)) fderivGt) (k := k) (q := fderivGt) hT hMatrixNonneg_8 le_rfl hMatrixNonneg_2 hMatrixNonneg hMatrixLePow_4
    he₁ hTMemRange_2 hPowEqLeCeil_2 hFderivGtEqLeCeil hFderivGtEqCeilLtAddOne (Nat.cast_nonneg _) hPowBound_89 (valueNonneg_38 _ _ _ _) hOrdNonneg
  have hmid : dist ((w.A.pl q₀).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u : ℚ), 1)).shiftByNegFirstMoment))
      ((w.A.pl q₀).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u' : ℚ), 1)).shiftByNegFirstMoment)) ≤
      √(4 * (8 * fderivGt * R₀ + 4 * (R₀ + 1) * ValuationLamCondition q₀ D.saturatedFiltration (u : ZMod (q₀ : ℕ)) fderivGt / (fderivGt * k) + 20 * (R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by exact_mod_cast hfsImpl))
  calc dist ((w.A.pl q₀).isUnitIffEval (matrixInProof_19.toNNReal • x)) ((w.A.pl q₀).isUnitIffEval (matrixInProof_19.toNNReal • x'))
      ≤ dist ((w.A.pl q₀).isUnitIffEval (matrixInProof_19.toNNReal • x)) ((w.A.pl q₀).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u : ℚ), 1)).shiftByNegFirstMoment)) +
        dist ((w.A.pl q₀).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u : ℚ), 1)).shiftByNegFirstMoment))
          ((w.A.pl q₀).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u' : ℚ), 1)).shiftByNegFirstMoment)) +
        dist ((w.A.pl q₀).isUnitIffEval ((k : ℝ≥0)⁻¹ • (D.saturatedFiltration.fiber ((u' : ℚ), 1)).shiftByNegFirstMoment)) ((w.A.pl q₀).isUnitIffEval (matrixInProof_19.toNNReal • x')) :=
        dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by
        have e1 := (ArithmeticProofFramework.GeometryPlace.distBound_26 (w.A.pl q₀) _ _).trans ((dist_comm _ _).le.trans hd1Impl)
        have e2 := (ArithmeticProofFramework.GeometryPlace.distBound_26 (w.A.pl q₀) _ _).trans hd2Impl
        linarith

end ZeroFreeHalfPlane
