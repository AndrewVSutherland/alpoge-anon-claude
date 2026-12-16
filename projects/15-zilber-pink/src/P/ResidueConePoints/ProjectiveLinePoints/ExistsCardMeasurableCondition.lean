module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.ResidueConePoints.ProjectiveLinePoints.ZModBound
public import P.ResidueConePoints.ProjectiveLinePoints.HPHcomm
public import P.RationalPointApproximation.StepIntegrals.PowLeDist2
public import P.GaloisPrimeEstimates.ParameterInequalities.MatrixLePow2
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.GaloisPrimeEstimates.ScaleParameters.MeasurableConditionSmul
public import P.GaloisPrimeEstimates.ParameterInequalities.ExistsLift
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Box
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

theorem existsCardMeasurableCondition (hH : NeZeroMeasurableConditionCondition) : ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c' sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, MeasurableCondition sc.n (a α)) → (∀ α, g.LamCondition (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (matrixInProof_19 : ℝ), g.β ≤ matrixInProof_19 → matrixInProof_19 ≤ g.β * sc.T ^ 2 →
    ∀ (N : ℕ) [NeZero N] (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
      (X : MixedSampleSpace → ZMod N) (T₀ : MixedSampleSpace → carrierInProof_13) (T₁ : MixedSampleSpace → carrierInProof_14), IsUniformLocal (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (AlgebraicNumbersImpl β)] (U : ∀ β, MixedSampleSpace → ZMod (AlgebraicNumbersImpl β)),
      (∀ β, IsUniformLocal (U β)) → (∀ a, IsDeterminedBy (U (.inl a)) T₀) → (∀ b, IsDeterminedBy (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ AlgebraicNumbersImpl β ∧ (AlgebraicNumbersImpl β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun ω β => E β ω) ∧
        ∀ β, eventProbability (fun ω => E β ω ≠ submoduleInProof_2 _ (lieLeNorm (U β)) ω) ≤ sc.τ / 4) →
      (AlgebraicNumbersImpl (.inr j) : ℝ) * sc.T ^ c' ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, 0 ≤ v → v ≤ k + 2 →
    ∃ z : w.A.M.F, w.A.IsFiniteStepGenerated z ∧ IsIntegerStepWithin z (⌈2 * matrixInProof_19 * sc.T ^ 4⌉₊ + 4) ∧ w.d.D z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.EvalGtNcardCondition (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
          SubmoduleCondition_2 (sc.τ / 4) E (fun α => α.elim (lieLeNorm X) fun β => lieLeNorm (U β)) →
          dist (w.A.reduceFiltration P z) (w.lNeCard P sc.n (fun α m μ => matrixInProof_19.toNNReal * a α m μ)
            (submoduleZMod_3 E none (some (.inr j)) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, hCLeH⟩ := hH 200
  refine ⟨3 * cH + 1000, by omega, ?_⟩
  intro w sc g invLeInv σ₀ σ₁ _ _ _ _ j hcard a hst topInProof_65 hle matrixInProof_19 hMatrixNeNe hDivisorsImageIdentity_4 N _ carrierInProof_13 carrierInProof_14 _ _ _ _ X T₀ T₁ hNormLeT
    AlgebraicNumbersImpl _ U hU hU0Impl extInProof hQb hEx polynomialCondition_12 hExpEqLtOfLtOfLe k hk v hv0Impl zMod_270
  have hMonoIdentity_15 : SubringOrderExponentTestData cH sc g sc.T := (ParWidthFactorialBoundTestData.mono (by omega) invLeInv).2
  obtain ⟨⟨he, -⟩, -, -, hPowBound_72, hlo, hΛ, -, -, -⟩ := invLeInv
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have htsInProof_2 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) hPowBound_72
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) htsInProof_2
  have logInProof_149 : 100 ≤ g.β * sc.T := by nlinarith
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := by linarith
  have hMatrixNonneg_3 : 0 ≤ matrixInProof_19 := by linarith
  have hDivisorsImageIdentity_6 : ((matrixInProof_19.toNNReal : ℝ)) = matrixInProof_19 := Real.coe_toNNReal _ hMatrixNonneg_3
  have hG1Impl : 1 ≤ (g.β * sc.T) ^ (3 * cH + 1000) := one_le_pow₀ hBaseIdentity_4
  have hLeTransIdentity_18 : 1000 ≤ 3 * cH + 1000 := by omega
  have hN1 : 1 ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
  have hLeTransIdentity_12 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast hN1
  have hinv : (sc.T ^ 1000)⁻¹ ≤ (sc.T ^ (4 * 200 + 4))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have hPowEqValuePos : sc.τ ≤ (sc.T ^ 1000)⁻¹ := powBoundInProof_243 hT hLeTransIdentity_18 sc.valuePos he sc.hPowBound_2
  have hLe_55 : sc.τ / 4 ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
    have := sc.valuePos_2
    linarith
  have hPY : ∀ P ∈ sc.ω.S, (P : ℝ) ≤ sc.Y := fun P hP => (sc.existsComputableEffectiveCase P hP).2
  have naturalInProof_35 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := (sc.existsComputableEffectiveCase P hP).1
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ (3 * cH + 1000) := by
      calc g.β * sc.T = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hBaseIdentity_4 (by omega)
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith
    exact_mod_cast this
  have hMonotoneIdentity : ∀ x : ℝ, sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1000) ≤ x → 0 ≤ x →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ x := by
    intro x hx hx0
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hBaseIdentity_4 (by omega : cH ≤ 3 * cH + 1000)) h.le
      linarith
  let V : MixedSampleSpace → ℤ := fun ω => v * lieLeNorm (U (.inr j)) ω
  let X' : MixedSampleSpace → ZMod N := mvPolynomialPolynomial_2 X V
  let q : Option (σ₀ ⊕ σ₁) → ℕ := fun α => α.elim N AlgebraicNumbersImpl
  have hq : ∀ α, NeZero (q α) := fun α => by
    cases α with
    | none => exact (inferInstance : NeZero N)
    | some β => exact (inferInstance : NeZero (AlgebraicNumbersImpl β))
  let Z : ∀ α, MixedSampleSpace → ZMod (q α) := fun α =>
    Option.rec (motive := fun α => MixedSampleSpace → ZMod (q α)) X' (fun β => U β) α
  obtain ⟨hXLeExp, hTT, hIndepEqIndepIff_2⟩ := (indepIff (E := X) (E' := pairVariables T₀ T₁)).mp hNormLeT
  have hHcone_2 : IsDeterminedBy V (pairVariables T₀ T₁) := fun ω ω' h => by
    have := extInProof j ω ω' (congrArg Prod.snd h)
    simp only [V, lieLeNorm, this]
  have indepInProof_41 : Indep X V := Indep.mono hIndepEqIndepIff_2 (fun _ _ h => h) hHcone_2
  have hX' : IsUniformLocal X' ∧ Indep X' (pairVariables T₀ T₁) := by
    have hZp : IsDeterminedBy (pairVariables (pairVariables T₀ T₁) (U (.inr j))) (pairVariables T₀ T₁) :=
      fun ω ω' h => Prod.ext h (extInProof j ω ω' (congrArg Prod.snd h))
    have h1 : Indep X (pairVariables (pairVariables T₀ T₁) (U (.inr j))) := Indep.mono hIndepEqIndepIff_2 (fun _ _ h => h) hZp
    have h2 := Indep.mvPolynomialDvdAeval hXLeExp h1 (fun z => Equiv.addRight (((v * ((z.2).val : ℤ) : ℤ)) : ZMod N))
    exact ⟨h2.1, Indep.mono h2.2 (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)⟩
  have hZu : ∀ α, IsUniformLocal (Z α) := fun α => by
    cases α with
    | none => exact hX'.1
    | some β => exact hU β
  have hAlgebraicNumbersEqBy : (AlgebraicNumbersImpl (.inr j) : ℝ) ≤ N := by
    have : (AlgebraicNumbersImpl (.inr j) : ℝ) ≤ AlgebraicNumbersImpl (.inr j) * sc.T ^ (3 * cH + 1000) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ coefficientNormInProof)
    linarith
  have hAlgebraicNumbersIdentity_2 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (q α : ℝ) := fun α => by
    cases α with
    | none => exact hMonotoneIdentity _ (((hQb _).1).trans hAlgebraicNumbersEqBy) (by positivity)
    | some β => exact hMonotoneIdentity _ (hQb β).1 (by positivity)
  have hAlgebraicNumbersIdentity : ∀ α, (q α : ℝ) ≤ Real.exp sc.T := fun α => by
    cases α with
    | none => exact hExpEqLtOfLtOfLe
    | some β => exact (hQb β).2
  have J : ∀ α, w.NeZeroSubmoduleZModDigitsData sc.ω (q α) sc.n (a α) (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ 200)⁻¹
      (sc.T ^ (4 * 200 + 4))⁻¹ (sc.T ^ 200)⁻¹ := fun α =>
    Classical.choice (hCLeH w sc g hMonoIdentity_15 (a α) (q α) (hst α) (topInProof_65 α) (hle α) (hAlgebraicNumbersIdentity_2 α) (hAlgebraicNumbersIdentity α))
  have filterInProof_54 := g.hValuePos
  obtain ⟨-, ⟨y, hyR, -, hTranscendentalEqIsAlgebraic⟩, -⟩ := w.spanEqIsRat (δ := (sc.T ^ 200)⁻¹) J hst Z hZu (fun _ => 1)
    (fun _ => le_rfl) (N := Fintype.card (Option (σ₀ ⊕ σ₁))) le_rfl hN1 (one_le_pow₀ coefficientNormInProof) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)) (by positivity) (by positivity)
    (ordBound_2 hT hAddBound_15 hLeTransIdentity_12 hcard (one_le_pow₀ coefficientNormInProof) (powBoundInProof_389 hT hAddBound_15 hΛ))
  simp only [one_mul] at hTranscendentalEqIsAlgebraic
  have hTrdegIdentity := PairMemDomUpperData.subringInProof_7.smul w hst hTranscendentalEqIsAlgebraic matrixInProof_19.toNNReal
  have hy1 := IsRat.smul w.bGt hyR matrixInProof_19.toNNReal
  have hb : ∀ α, MeasurableCondition sc.n (fun m μ => matrixInProof_19.toNNReal * a α m μ) := fun α => MeasurableCondition.smul (hst α) matrixInProof_19.toNNReal
  have hByIdentity_49 : ∀ β, IsDeterminedBy (lieLeNorm (U β)) (pairVariables T₀ T₁) := fun β ω ω' h => by
    cases β with
    | inl b =>
      have := hU0Impl b ω ω' (congrArg Prod.fst h)
      simp only [lieLeNorm, this]
    | inr b =>
      have := extInProof b ω ω' (congrArg Prod.snd h)
      simp only [lieLeNorm, this]
  have hNormLeMul : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun o α => E α o) ∧
      ∀ α, eventProbability (fun o => E α o ≠ submoduleInProof_2 _ (lieLeNorm (Z α)) o) ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
    intro P hP
    obtain ⟨E, squarefreeInProof_10, hOneLeMul_5⟩ := hEx P hP
    have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    have hSumMemRange : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 (hPY P hP) _
    have hY0Impl : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hSumMemRange
    have hm : (P : ℕ) ^ sc.n ≤ N := by
      have h1 : sc.Y ^ sc.n ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1000) := le_mul_of_one_le_right hY0Impl hG1Impl
      have : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ N := by linarith [(hQb (.inr j)).1]
      exact_mod_cast this
    obtain ⟨E', hInfinitePlaceIdentity, hEvalDistinct_4, hExpEqBy_41⟩ := zModBound_7 (Z := pairVariables T₀ T₁) hTT.1 hm hX'.1 hX'.2
      (V := fun β => lieLeNorm (U β)) hByIdentity_49 squarefreeInProof_10
    refine ⟨E', hInfinitePlaceIdentity, fun α => ?_⟩
    cases α with
    | none =>
      exact hExpEqBy_41.trans ((subringLePow hT hLeTransIdentity_18 (by positivity) hSumMemRange hG1Impl (hQb (.inr j)).1 polynomialCondition_12).trans hinv)
    | some β => exact (hEvalDistinct_4 β).trans ((hOneLeMul_5 β).trans hLe_55)
  have sqrtLog_7 : ∀ P ∈ sc.ω.S, ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun o α => E α o) →
      radius (w.lNeCard P sc.n (fun α m μ => matrixInProof_19.toNNReal * a α m μ) E) ≤ matrixInProof_19 * sc.T := by
    intro P hP E hE
    refine (w.sqrtBound_2 P (naturalInProof_35 P hP) hb (ϱ := matrixInProof_19.toNNReal) (fun α μ _ => ?_) hE).trans ?_
    · exact mul_le_of_le_one_right (by positivity) (hle α 0 μ)
    · rw [hDivisorsImageIdentity_6]
      apply mul_le_mul_of_nonneg_left _ hMatrixNonneg_3
      have hP1 : (1 : ℝ) ≤ (P : ℕ) := by
        have := naturalInProof_35 P hP
        exact_mod_cast (by omega : 1 ≤ (P : ℕ))
      have hLogLeS : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (hPY P hP)
      have hAlgebraMapNeZero : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hnl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T :=
        le_trans (mul_le_mul_of_nonneg_left hLogLeS (Nat.cast_nonneg _)) sc.hLogLeT
      have key := mul_le_mul hcard hnl (mul_nonneg (Nat.cast_nonneg _) hAlgebraMapNeZero) hT0Impl.le
      calc Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁)) * sc.n * Real.log ((P : ℕ) : ℝ))
          ≤ Real.sqrt (sc.T * sc.T) := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact key)
        _ = sc.T := Real.sqrt_mul_self hT0Impl.le
  obtain ⟨hsh, hHP⟩ := submoduleLePow_2 hT hcard
  obtain ⟨he1, hfin⟩ := submoduleLeMatrix hT (Nat.cast_nonneg _) hcard htsInProof_2 hDivisorsImageIdentity_4
  obtain ⟨z, hzintInProof, hSupportMonomialIdentity_3, hzDImpl, -, hzy⟩ := w.powLeDist_4 (ζ := sc.T) hb hy1 hTrdegIdentity (lt_of_le_of_lt hsh hHP) hNormLeMul
    sqrtLog_7 (le_trans hAddBound_15 hMatrixNeNe) hT hT0Impl.le le_rfl (by positivity) (by rw [hDivisorsImageIdentity_6]; exact mul_le_of_le_one_right hMatrixNonneg_3 he1)
  refine ⟨z, hzintInProof, hSupportMonomialIdentity_3, ?_, ?_⟩
  · refine hzDImpl.trans (hy1.ht.trans ?_)
    rw [hDivisorsImageIdentity_6]
    refine le_trans (mul_le_mul_of_nonneg_left (submoduleLePow_9 hT hAddBound_15 hLeTransIdentity_12 hcard (one_le_pow₀ coefficientNormInProof)) hMatrixNonneg_3) ?_
    exact matrixLePow_15 hT hAddBound_15 hMatrixNonneg_3 hDivisorsImageIdentity_4
  ·
    have hVbImpl : ∀ o, |((V o : ℤ) : ℝ)| ≤ ((k : ℝ) + 2) * AlgebraicNumbersImpl (.inr j) := fun o => by
      have h1 : ((U (.inr j) o).val : ℝ) ≤ AlgebraicNumbersImpl (.inr j) := by exact_mod_cast (ZMod.val_lt _).le
      have hv' : (v : ℝ) ≤ k + 2 := by exact_mod_cast zMod_270
      have hSymIdentity_2 : (0 : ℝ) ≤ v := by exact_mod_cast hv0Impl
      have h0 : (0 : ℝ) ≤ v * ((U (.inr j) o).val : ℝ) := mul_nonneg hSymIdentity_2 (Nat.cast_nonneg _)
      simp only [V, lieLeNorm]
      push_cast
      rw [abs_of_nonneg h0]
      exact mul_le_mul hv' h1 (Nat.cast_nonneg _) (by positivity)
    have hw := submoduleZModLePow hXLeExp indepInProof_41 hVbImpl
    have hw' := algebraicNumbersLePow hT hLeTransIdentity_18 hk (by exact_mod_cast (NeZero.pos (AlgebraicNumbersImpl (.inr j)))) polynomialCondition_12
    have hsum := addLePow_14 hT sc.valuePos_2.le hPowEqValuePos (le_trans hw hw')
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hTrdegIdentity hsh (fun P _ hQ E hE => ?_)
    let E'' := submoduleZMod_3 E none (some (.inr j)) (v : ZMod ((P : ℕ) ^ sc.n))
    have hEIdentity_3 : IsUniformLocal (fun o α => E'' α o) := by
      have h := ArithmeticProofFramework.Ultralimits.CombToNNRealTheory.updateGt hE.1 (α := none) (γ := some (.inr j)) (by simp) isUnit_one
        (v : ZMod ((P : ℕ) ^ sc.n))
      have e : E'' = Function.update E none
          (fun o => 1 * E none o + (v : ZMod ((P : ℕ) ^ sc.n)) * E (some (.inr j)) o) := by
        simp only [E'', submoduleZMod_3, one_mul]
      rw [e]
      exact h
    have hEEqBy : ∀ α, eventProbability (fun o => E'' α o ≠ submoduleInProof_2 _ (lieLeNorm (Z α)) o) ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
      intro α
      cases α with
      | none =>
        have s2 := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.addBound_5
          (A := fun o => E (some (.inr j)) o ≠ submoduleInProof_2 _ (lieLeNorm (U (.inr j))) o ∨ lieLeNorm X' o ≠ lieLeNorm X o + V o)
          (B := fun o => E (some (.inr j)) o ≠ submoduleInProof_2 _ (lieLeNorm (U (.inr j))) o)
          (C := fun o => lieLeNorm X' o ≠ lieLeNorm X o + V o) (fun o h1 h2 h3 => h3.elim h1 h2)
        have s1 := ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.addBound_5
          (A := fun o => E'' none o ≠ submoduleInProof_2 _ (lieLeNorm X') o)
          (B := fun o => E none o ≠ submoduleInProof_2 _ (lieLeNorm X) o)
          (C := fun o => E (some (.inr j)) o ≠ submoduleInProof_2 _ (lieLeNorm (U (.inr j))) o ∨ lieLeNorm X' o ≠ lieLeNorm X o + V o)
          (fun o hB hC hA => by
            push Not at hB hC
            apply hA
            simp only [E'', submoduleZMod_3, Function.update_self, submoduleInProof_2] at hB hC ⊢
            rw [hB, hC.1, hC.2]
            simp only [V]
            push_cast
            ring)
        have b1Impl : eventProbability (fun o => E none o ≠ submoduleInProof_2 _ (lieLeNorm X) o) ≤ sc.τ / 4 := hE.2 none
        have b2Impl : eventProbability (fun o => E (some (.inr j)) o ≠ submoduleInProof_2 _ (lieLeNorm (U (.inr j))) o) ≤ sc.τ / 4 := hE.2 (some (.inr j))
        show eventProbability (fun o => E'' none o ≠ submoduleInProof_2 _ (lieLeNorm X') o) ≤ _
        exact le_trans s1 (le_trans (add_le_add b1Impl (le_trans s2 (add_le_add b2Impl le_rfl))) hsum)
      | some β =>
        have e : E'' (some β) = E (some β) := by
          simp only [E'', submoduleZMod_3]
          exact Function.update_of_ne (Option.some_ne_none β) _ _
        show eventProbability (fun o => E'' (some β) o ≠ submoduleInProof_2 _ (lieLeNorm (U β)) o) ≤ _
        rw [e]
        exact (hE.2 (some β)).trans hLe_55
    have hd := hQ E'' hEIdentity_3 hEEqBy
    have hz' := hzy
    rw [hDivisorsImageIdentity_6] at hd hz'
    calc dist (w.A.reduceFiltration P z) (w.lNeCard P sc.n (fun α m μ => matrixInProof_19.toNNReal * a α m μ) E'')
        ≤ dist (w.A.reduceFiltration P z) (w.A.reduceFiltration P (matrixInProof_19.toNNReal • y)) +
          dist (w.A.reduceFiltration P (matrixInProof_19.toNNReal • y)) (w.lNeCard P sc.n (fun α m μ => matrixInProof_19.toNNReal * a α m μ) E'') :=
          dist_triangle _ _ _
      _ ≤ dist z (matrixInProof_19.toNNReal • y) + matrixInProof_19 * (41 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (sc.T ^ 200)⁻¹ +
          (sc.T ^ 200)⁻¹) := add_le_add (distBound_3 P z _) hd
      _ ≤ g.β * (sc.T ^ 190)⁻¹ := by linarith

end ZeroFreeHalfPlane
