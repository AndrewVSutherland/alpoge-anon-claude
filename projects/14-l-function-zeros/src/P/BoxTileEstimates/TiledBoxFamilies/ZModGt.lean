module

public import P.GaloisPrimeEstimates.ScaleParameters.RedData
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.ExistsLabValuationSubring2
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.GaloisPrimeEstimates.DigitExpansions.SpanIdentity
public import P.GaloisReductionEstimates.UniformModularVariables.RecGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

theorem zModGt_14 (hS : PrimesCardCondition_3) : ∃ cS : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → DepTauCardDepData g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.AtTopMeasureCondition sc (q α) (S α).of_applyInProof) (P : Nat.Primes) (s : σ → ℝ)
    (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS),
    (∀ α, (S α).BelowInProof (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → (P : ℝ) ≤ sc.T → (Fintype.card σ : ℝ) ≤ sc.T →
    (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (U : ∀ α, MixedSampleSpace → ZMod (ST.hLogBound_2 α)) (Yv : ∀ α, MixedSampleSpace → ZMod (ST.D α * ST.h ^ 2)),
      IsUniformLocal (fun ω α => (U α ω, Yv α ω)) →
      dist ((w.A.pl P).isUnitIffEval (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) U ⊞₂
          w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) Yv))
        ((w.A.pl P).isUnitIffEval (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal)
            (fun α ω => U α ω - ((P * (Yv α ω).val : ℕ) : ZMod (ST.hLogBound_2 α))) ⊞₂
          w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) Yv)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  obtain ⟨c, hc⟩ := existsLabValuationSubring hS
  refine ⟨c, ?_⟩
  intro w sc g σ _ _ S hi q _ J P s ST xInProof_13 hf hPdimT hcard hs U Yv hU
  obtain ⟨hScIdentity_4, hn', hScIdentity_5, hY', hT'⟩ := ST.hScIdentity_2
  have hAddLeFoldl : ParWidthFactorialBoundTestData c ST.sc' g := ST.scInProof_2
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hTT : sc.T ≤ sc.T ^ 3 := by
    have h3 : 0 ≤ sc.T * (sc.T - 1) * (sc.T + 1) :=
      mul_nonneg (mul_nonneg hT0Impl.le (by linarith)) (by linarith)
    nlinarith [h3]
  have hScEqHT : (1 : ℝ) ≤ ST.sc'.T := by rw [hT']; linarith
  have hβ : 0 < g.β := by
    obtain ⟨-, -, hPowBound_72, -⟩ := hAddLeFoldl.2
    exact lt_of_lt_of_le (pow_pos (by linarith) _) hPowBound_72
  have hA0Impl : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have hdimLe : (P : ℝ) ≤ ST.sc'.T := by rw [hT']; exact hPdimT.trans hTT
  have hcard3 : (2 * Fintype.card σ + 1 : ℝ) ≤ ST.sc'.T := by
    rw [hT']
    have hPowEqLeSelfPow_7 : (10000 : ℝ) ≤ sc.T * sc.T := by nlinarith
    have : sc.T * 10000 ≤ sc.T ^ 3 := by
      rw [show sc.T ^ 3 = sc.T * (sc.T * sc.T) by ring]
      exact mul_le_mul_of_nonneg_left hPowEqLeSelfPow_7 hT0Impl.le
    linarith
  have hf' : ∀ α i, (S α).f i ≤ ST.sc'.n := by rw [hn']; exact hf
  have hs' : ∀ α, s α = 0 ∨ g.β / ST.sc'.T ≤ s α ∧ s α ≤ g.β * ST.sc'.T := by
    intro α
    rcases hs α with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [hT']
      exact ⟨le_trans (div_le_div_of_nonneg_left hβ.le hT0Impl hTT) h1,
        h2.trans (mul_le_mul_of_nonneg_left hTT hβ.le)⟩
  obtain ⟨submoduleInProof_120, hSuppLogBound⟩ : ∃ submoduleInProof_120 : Finset σ → ∀ α, MixedSampleSpace → ZMod (ST.hLogBound_2 α), submoduleInProof_120 = fun A α =>
      if α ∈ A then (fun ω => U α ω - ((P * (Yv α ω).val : ℕ) : ZMod (ST.hLogBound_2 α))) else U α := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset σ → σ ⊕ σ → MixedSampleSpace → ℤ,
      V = fun A k => k.elim (fun α => lieLeNorm (submoduleInProof_120 A α)) (fun α => lieLeNorm (Yv α)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset σ → w.A.M.F, x = fun A => boxSum Finset.univ fun k : σ ⊕ σ => k.elim
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.lab_2 α).Y (submoduleInProof_120 A α))
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.MatrixSuccCondition α).Y (Yv α)) := ⟨_, rfl⟩
  have hTypeInProof_10 : ∀ A : Finset σ, IsUniformLocal (fun ω α => (submoduleInProof_120 A α ω, Yv α ω)) := by
    intro A
    let e : (∀ α, ZMod (ST.hLogBound_2 α) × ZMod (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ZMod (ST.hLogBound_2 α) × ZMod (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t α => (if α ∈ A then (t α).1 - ((P * (t α).2.val : ℕ) : ZMod (ST.hLogBound_2 α)) else (t α).1,
          (t α).2)
        invFun := fun t α => (if α ∈ A then (t α).1 + ((P * (t α).2.val : ℕ) : ZMod (ST.hLogBound_2 α)) else (t α).1,
          (t α).2)
        left_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h]
        right_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h] }
    have h := ExportDependsOnTheory.submoduleIndep hU e
    convert h using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [hSuppLogBound, e, hα]
  have pairInProof_27 : ∀ A α, IsUniformLocal (submoduleInProof_120 A α) ∧ IsUniformLocal (Yv α) ∧ Indep (submoduleInProof_120 A α) (Yv α) := fun A α =>
    indepIff.1 ((iffCardSubmoduleIndep.1 (hTypeInProof_10 A)).1 α)
  have htrImpl : ∀ A, w.SubmoduleZModCondition ST.sc' (fun k : σ ⊕ σ => k.elim
      (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * ST.sc'.T) 0)
      (fun α => rangeFinDet g (S α) (hi α) (s α) P (g.β * ST.sc'.T) 1)) (V A) (x A) := by
    intro A
    rw [hV, hx]
    exact ST.submoduleZMod_16 (submoduleInProof_120 A) Yv (fun α => (pairInProof_27 A α).1) (fun α => (pairInProof_27 A α).2.1)
  have submoduleZMod_124 : ∀ A : Finset σ, ∀ P' ∈ ST.sc'.ω.S, ∃ E : σ ⊕ σ → MixedSampleSpace → ZMod ((P' : ℕ) ^ ST.sc'.n),
      IsUniformLocal (fun ω k => E k ω) ∧ ∀ k, eventProbability (fun ω => E k ω ≠ submoduleInProof_2 _ (V A k) ω) ≤ ST.sc'.τ / 4 := by
    intro A P' hP'
    let idealSpan_3 : σ ⊕ σ → ℕ := fun k => k.elim ST.hLogBound_2 (fun α => ST.D α * ST.h ^ 2)
    haveI hEquivIdentity_2 : ∀ k, NeZero (idealSpan_3 k) := fun k => by
      cases k with
      | inl α => exact ST.neZeroInProof_3 α
      | inr α => exact ST.neZeroInProof_4 α
    let X : (k : σ ⊕ σ) → MixedSampleSpace → ZMod (idealSpan_3 k) := fun k => match k with
      | .inl α => submoduleInProof_120 A α
      | .inr α => Yv α
    let e : (∀ α, ZMod (ST.hLogBound_2 α) × ZMod (ST.D α * ST.h ^ 2)) ≃ (∀ k, ZMod (idealSpan_3 k)) :=
      { toFun := fun t k => match k with
          | .inl α => (t α).1
          | .inr α => (t α).2
        invFun := fun u α => (u (.inl α), u (.inr α))
        left_inv := fun t => rfl
        right_inv := fun u => by
          funext k
          cases k <;> rfl }
    have hX : IsUniformLocal fun ω k => X k ω := by
      have h := ExportDependsOnTheory.submoduleIndep (hTypeInProof_10 A) e
      convert h using 2 with ω
      funext k
      cases k <;> rfl
    have hPY : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.existsComputableEffectiveCase P' hP').2
    have hP0 : (0 : ℝ) ≤ (P' : ℝ) := Nat.cast_nonneg _
    have hMBound_7 : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 hPY _
    have hτ1 : ST.sc'.τ ≤ 1 := by
      refine ST.τ''.2.2.2.trans ?_
      exact inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
    have inlInProof_57 : 0 < ST.sc'.τ := ST.sc'.valuePos_2
    have hbig : ∀ k, 4 * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (idealSpan_3 k : ℝ) ∧ ST.sc'.Y ^ ST.sc'.n ≤ (idealSpan_3 k : ℝ) := by
      intro k
      have hY0Impl : 0 ≤ ST.sc'.Y ^ ST.sc'.n := pow_nonneg (hP0.trans hPY) _
      cases k with
      | inl α =>
        have h1 := ST.hCardLeSc α
        have h2 := ST.hScBound α
        have h3 : ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (ST.hLogBound_2 α : ℝ) :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hScEqHT)) h2
        have h4 : ST.sc'.τ * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ST.sc'.τ * (ST.hLogBound_2 α : ℝ) :=
          mul_le_mul_of_nonneg_left h3 inlInProof_57.le
        have h5 : ST.sc'.τ * (ST.hLogBound_2 α : ℝ) ≤ (ST.hLogBound_2 α : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ST.hLogBound_2 α)]
        exact ⟨h1.trans h4, by simp only [idealSpan_3, Sum.elim_inl]; linarith⟩
      | inr α =>
        have h1 := ST.hCardLeSc α
        have h5 : ST.sc'.τ * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ST.D α * ST.h ^ 2)]
        exact ⟨h1, by simp only [idealSpan_3, Sum.elim_inr]; linarith⟩
    have hm : ∀ k, (P' : ℕ) ^ ST.sc'.n ≤ idealSpan_3 k := fun k => by
      have := hMBound_7.trans (hbig k).2
      exact_mod_cast this
    haveI : NeZero ((P' : ℕ) ^ ST.sc'.n) := ⟨pow_ne_zero _ P'.2.ne_zero⟩
    obtain ⟨E, hE, hErrBound⟩ := zModLePow_2 hX hm
    refine ⟨E, hE, fun k => ?_⟩
    have hq0Impl : (0 : ℝ) < (idealSpan_3 k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hEquivIdentity_2 k).out
    have hb : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) / (idealSpan_3 k : ℝ) ≤ ST.sc'.τ / 4 := by
      rw [div_le_iff₀ hq0Impl]
      linarith [(hbig k).1]
    refine le_trans (le_of_eq ?_) ((hErrBound k).trans hb)
    rw [hV]
    cases k <;> rfl
  have key := hc w ST.sc' g hAddLeFoldl P hdimLe σ hcard3 S hi xInProof_13 hf' s hs' ST.hLogBound_2 (fun α => ST.D α * ST.h ^ 2)
    ST.hScLePow ST.hScBound ST.hPowLeSc ST.hLogLeSc U Yv hU V
    (fun A α => by
      rw [hV, hSuppLogBound]
      simp only [Sum.elim_inl]
      split_ifs <;> rfl)
    (fun A α => by rw [hV]; rfl) submoduleZMod_124 x htrImpl
  have hsplit : ∀ A, (g.β * ST.sc'.T).toNNReal • x A =
      w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) (submoduleInProof_120 A) ⊞₂ w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) Yv := by
    intro A
    have hI := recGt_3 (Z := submoduleInProof_120 A) (Z' := Yv) (iffCardSubmoduleIndep.1 (hTypeInProof_10 A)).2 fun α => (pairInProof_27 A α).2.2
    obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) hI
      (x := fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.lab_2 α).Y (submoduleInProof_120 A α))
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.MatrixSuccCondition α).Y (Yv α))) fun k => by
      cases k with
      | inl α =>
        have hu := (pairInProof_27 A α).1
        refine ⟨matrixCondition_2 ?_, (submoduleMatrixIsClosed (X := w.A.M.F) (submoduleInProof_120 A α)).1.smul _ _ ((ST.lab_2 α).fix _ hu)⟩
        simp only [Sum.elim_inl]
        rw [L2Filtration.mulIdentity_2, (ST.lab_2 α).mean _ hu, mul_zero]
      | inr α =>
        have hu := (pairInProof_27 A α).2.1
        refine ⟨matrixCondition_2 ?_, (submoduleMatrixIsClosed (X := w.A.M.F) (Yv α)).1.smul _ _ ((ST.MatrixSuccCondition α).fix _ hu)⟩
        simp only [Sum.elim_inr]
        rw [L2Filtration.mulIdentity_2, (ST.MatrixSuccCondition α).mean _ hu, mul_zero]
    have hcoefImpl : ∀ α, (g.β * ST.sc'.T).toNNReal * (s α / (g.β * ST.sc'.T)).toNNReal = (s α).toNNReal := by
      intro α
      rw [← Real.toNNReal_mul hA0Impl.le, mul_div_cancel₀ _ hA0Impl.ne']
    rw [hx]
    simp only []
    rw [spanIdentity_30 hK hmem, boxIdentity, spanIdentity_3, spanIdentity_3]
    simp only [PairMemDomUpperData.spanUniv_6, Sum.elim_inl, Sum.elim_inr, smul_smul, hcoefImpl]
  have e0 : submoduleInProof_120 ∅ = U := by
    funext α
    simp [hSuppLogBound]
  have e1 : submoduleInProof_120 Finset.univ = fun α ω => U α ω - ((P * (Yv α ω).val : ℕ) : ZMod (ST.hLogBound_2 α)) := by
    funext α
    simp [hSuppLogBound]
  rw [hsplit, hsplit, e0, e1] at key
  refine key.trans (le_of_eq ?_)
  rw [hT']
  ring

end ZeroFreeHalfPlane
