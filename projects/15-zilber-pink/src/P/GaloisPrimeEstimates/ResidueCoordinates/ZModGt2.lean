module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RedData
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.ExistsLabValuationSubring
public import P.GaloisPrimeEstimates.WitnessContexts.SpanUniv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.DigitExpansions.SpanIdentity
public import P.GaloisReductionEstimates.UniformModularVariables.RecGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

theorem zModGt_14 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : PrimesCardCondition_3 L) :
    ∃ cS : ℕ, ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (lab : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → DepTauCardDepData g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.AtTopMeasureCondition sc lab (q α) (S α).of_applyInProof) (p : valuationSubringInProof L) (s : σ → ℝ)
    (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS),
    (∀ α, (S α).BelowInProof (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    (Fintype.card σ : ℝ) ≤ sc.T → (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (U : ∀ α, MixedSampleSpace → expIdentity w.D (ST.hLogBound_2 α)) (Yv : ∀ α, MixedSampleSpace → expIdentity w.D (ST.D α * ST.h ^ 2)),
      IsUniformLocal (fun ω α => (U α ω, Yv α ω)) →
      dist ((w.surjectiveIffValuation p).isUnitIffEval (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) U ⊞₂
          w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) Yv))
        ((w.surjectiveIffValuation p).isUnitIffEval (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal)
            (fun α => w.submoduleSubfieldZMod lab (U α) fun o => -(π * w.submoduleInProof_5 lab (Yv α) o)) ⊞₂
          w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) Yv)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  obtain ⟨c, hc⟩ := existsLabValuationSubring L hS
  refine ⟨c, ?_⟩
  intro w sc g lab σ _ _ S hi q _ J p s ST xInProof_13 hf hPdimT hcard hs π hValueNeZero hValuationDistinct_4 hWfDvdMonoidExistsIrreducibleFactor hπi U Yv hU
  obtain ⟨hScIdentity_4, hn', hScIdentity_5, hY', hT'⟩ := ST.hScIdentity_2
  have hAddLeFoldl : w.RpowNonnegCondition c ST.sc' g := ST.scInProof_2
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hTT : sc.T ≤ sc.T ^ 3 := by
    have h3 : 0 ≤ sc.T * (sc.T - 1) * (sc.T + 1) :=
      mul_nonneg (mul_nonneg hT0Impl.le (by linarith)) (by linarith)
    nlinarith [h3]
  have hScEqHT : (1 : ℝ) ≤ ST.sc'.T := by rw [hT']; linarith
  have hβ : 0 < g.β := by
    obtain ⟨-, -, hPowBound_72, -⟩ := hAddLeFoldl.1.2
    exact lt_of_lt_of_le (pow_pos (by linarith) _) hPowBound_72
  have hA0Impl : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have hdimLe : ((p.1.P : ℕ) : ℝ) ≤ ST.sc'.T := by rw [hT']; exact hPdimT.trans hTT
  have hNumberFieldEqHT_2 : NumberField.house (π : L) ≤ ST.sc'.T := by rw [hT']; exact hWfDvdMonoidExistsIrreducibleFactor.trans hTT
  have hNumberFieldEqHT : NumberField.house ((π : L)⁻¹) ≤ ST.sc'.T := by rw [hT']; exact hπi.trans hTT
  have hIn : w.subalgebraInProof ST.sc'.ω := hAddLeFoldl.2.2.1.2.1
  have hAlgebraMapLeT : w.algebraMapInProof ^ 10 ≤ sc.T ^ 3 := by rw [← hT']; exact hAddLeFoldl.2.2.2
  have hd : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hOneLeC_2 : (1 : ℝ) ≤ w.algebraMapInProof := hd1Impl.trans hd
  have hcLT : w.algebraMapInProof ≤ sc.T := by
    by_contra h
    push_neg at h
    have h1 : sc.T ^ 10 < w.algebraMapInProof ^ 10 := pow_lt_pow_left₀ h hT0Impl.le (by norm_num)
    have h2 : sc.T ^ 3 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    linarith
  have hAlgebraMapEqBy_14 : w.algebraMapInProof ^ 4 ≤ sc.T ^ 2 := by
    by_contra h
    push_neg at h
    have h1 : (sc.T ^ 2) ^ 5 < (w.algebraMapInProof ^ 4) ^ 5 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    have h2 : (w.algebraMapInProof ^ 10) ^ 2 ≤ (sc.T ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hAlgebraMapLeT 2
    have h3 : sc.T ^ 6 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    rw [← pow_mul, ← pow_mul] at h1 h2
    norm_num at h1 h2
    linarith
  have hcardImpl : (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ ST.sc'.T := by
    rw [hT']
    have h1 : (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T * (3 * sc.T) :=
      mul_le_mul (hd.trans hcLT) (by linarith) (by positivity) hT0Impl.le
    nlinarith
  have hCardAlgebraMap : ∀ α, 4 * (Fintype.card w.D : ℝ) * w.algebraMapInProof ^ 3 * NumberField.house (π : L) *
      ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ST.sc'.τ * ST.hLogBound_2 α := by
    intro α
    have listHeightLog : 0 ≤ NumberField.house (π : L) := NumberField.house_nonneg _
    have a1 : (Fintype.card w.D : ℝ) * w.algebraMapInProof ^ 3 ≤ w.algebraMapInProof ^ 4 := by
      calc (Fintype.card w.D : ℝ) * w.algebraMapInProof ^ 3 ≤ w.algebraMapInProof * w.algebraMapInProof ^ 3 :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ = w.algebraMapInProof ^ 4 := by ring
    have hk : (Fintype.card w.D : ℝ) * w.algebraMapInProof ^ 3 * NumberField.house (π : L) ≤ sc.T ^ 3 := by
      calc (Fintype.card w.D : ℝ) * w.algebraMapInProof ^ 3 * NumberField.house (π : L) ≤ sc.T ^ 2 * sc.T :=
            mul_le_mul (a1.trans hAlgebraMapEqBy_14) hWfDvdMonoidExistsIrreducibleFactor listHeightLog (by positivity)
        _ = sc.T ^ 3 := by ring
    have hq0Impl : (0 : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc 4 * (Fintype.card w.D : ℝ) * w.algebraMapInProof ^ 3 * NumberField.house (π : L) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ)
        = 4 * ((Fintype.card w.D : ℝ) * w.algebraMapInProof ^ 3 * NumberField.house (π : L)) *
          ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by ring
      _ ≤ 4 * sc.T ^ 3 * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by gcongr
      _ ≤ ST.sc'.τ * ST.hLogBound_2 α := ST.hPowLeSc α
  have hf' : ∀ α i, (S α).f i ≤ ST.sc'.n := by rw [hn']; exact hf
  have hs' : ∀ α, s α = 0 ∨ g.β / ST.sc'.T ≤ s α ∧ s α ≤ g.β * ST.sc'.T := by
    intro α
    rcases hs α with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [hT']
      exact ⟨le_trans (div_le_div_of_nonneg_left hβ.le hT0Impl hTT) h1,
        h2.trans (mul_le_mul_of_nonneg_left hTT hβ.le)⟩
  obtain ⟨submoduleInProof_120, hSuppLogBound⟩ : ∃ submoduleInProof_120 : Finset σ → ∀ α, MixedSampleSpace → expIdentity w.D (ST.hLogBound_2 α), submoduleInProof_120 = fun A α =>
      if α ∈ A then w.submoduleSubfieldZMod lab (U α) (fun o => -(π * w.submoduleInProof_5 lab (Yv α) o)) else U α := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset σ → σ ⊕ σ → MixedSampleSpace → 𝓞 L,
      V = fun A k => k.elim (fun α => w.submoduleInProof_5 1 (submoduleInProof_120 A α)) (fun α => w.submoduleInProof_5 1 (Yv α)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset σ → w.W.M.F, x = fun A => boxSum Finset.univ fun k : σ ⊕ σ => k.elim
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.lab_2 α).Y (submoduleInProof_120 A α))
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.MatrixSuccCondition α).Y (Yv α)) := ⟨_, rfl⟩
  have hTypeInProof_10 : ∀ A : Finset σ, IsUniformLocal (fun ω α => (submoduleInProof_120 A α ω, Yv α ω)) := by
    intro A
    let e : (∀ α, expIdentity w.D (ST.hLogBound_2 α) × expIdentity w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, expIdentity w.D (ST.hLogBound_2 α) × expIdentity w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t α => (if α ∈ A then expIdentity_3 (w.linearIndependentMemSubmodule lab) (t α).1 (-(π * lieLeNorm (w.linearIndependentMemSubmodule lab) (t α).2))
            else (t α).1, (t α).2)
        invFun := fun t α => (if α ∈ A then (t α).1 - expIdentity_2 (w.linearIndependentMemSubmodule lab) (ST.hLogBound_2 α) (-(π * lieLeNorm (w.linearIndependentMemSubmodule lab) (t α).2))
            else (t α).1, (t α).2)
        left_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h, expIdentity_3]
        right_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h, expIdentity_3] }
    have h := ExportDependsOnTheory.submoduleIndep hU e
    convert h using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [hSuppLogBound, e, hα, PairMemDomUpperData.submoduleSubfieldZMod, PairMemDomUpperData.submoduleInProof_5]
  have pairInProof_27 : ∀ A α, IsUniformLocal (submoduleInProof_120 A α) ∧ IsUniformLocal (Yv α) ∧ Indep (submoduleInProof_120 A α) (Yv α) := fun A α =>
    indepIff.1 ((iffCardSubmoduleIndep.1 (hTypeInProof_10 A)).1 α)
  have htrImpl : ∀ A, w.SubmoduleZModCondition ST.sc' (mulSemiringActionInProof lab fun k : σ ⊕ σ => k.elim
      (fun α => rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * ST.sc'.T) 0)
      (fun α => rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * ST.sc'.T) 1)) (V A) (x A) := by
    intro A
    rw [hV, hx]
    exact ST.submoduleZMod_16 (submoduleInProof_120 A) Yv (fun α => (pairInProof_27 A α).1) (fun α => (pairInProof_27 A α).2.1)
  have submoduleZMod_124 : ∀ A : Finset σ, ∀ P' ∈ ST.sc'.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P' : ℕ) ^ ST.sc'.n),
      w.ScCondition P' ST.sc'.n (ST.sc'.τ / 4) E (V A) := by
    intro A P' hP'
    let idealSpan_3 : σ ⊕ σ → ℕ := fun k => k.elim ST.hLogBound_2 (fun α => ST.D α * ST.h ^ 2)
    haveI hEquivIdentity_2 : ∀ k, NeZero (idealSpan_3 k) := fun k => by
      cases k with
      | inl α => exact ST.neZeroInProof_3 α
      | inr α => exact ST.neZeroInProof_4 α
    let X : (k : σ ⊕ σ) → MixedSampleSpace → expIdentity w.D (idealSpan_3 k) := fun k => match k with
      | .inl α => submoduleInProof_120 A α
      | .inr α => Yv α
    let e : (∀ α, expIdentity w.D (ST.hLogBound_2 α) × expIdentity w.D (ST.D α * ST.h ^ 2)) ≃ (∀ k, expIdentity w.D (idealSpan_3 k)) :=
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
    have errInProof_14 : P' ∈ w.submoduleAddSubmonoid := hIn (Finset.mem_coe.2 hP')
    have hPY : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.existsComputableEffectiveCase P' hP').2
    have hP2 : (2 : ℝ) ≤ (P' : ℝ) := by exact_mod_cast P'.2.two_le
    have hY0Impl : 0 < ST.sc'.Y := by linarith
    have hMBound_7 : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ (by linarith) hPY _
    have hτ1 : ST.sc'.τ ≤ 1 := by
      refine ST.τ''.2.2.2.trans ?_
      exact inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
    have inlInProof_57 : 0 < ST.sc'.τ := ST.sc'.valuePos_2
    have hbig : ∀ k, 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (idealSpan_3 k : ℝ) := by
      intro k
      cases k with
      | inl α =>
        have h1 := ST.hCardLeSc α
        have h2 := ST.hScBound α
        have h3 : ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (ST.hLogBound_2 α : ℝ) :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hScEqHT)) h2
        exact h1.trans (mul_le_mul_of_nonneg_left h3 inlInProof_57.le)
      | inr α => exact ST.hCardLeSc α
    set B : ℝ := 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n / ST.sc'.τ with hBdefImpl
    have hB0 : 0 < B := by positivity
    have hSubmoduleDepMembership : ST.sc'.Y ^ ST.sc'.n ≤ B := by
      rw [hBdefImpl, le_div_iff₀ inlInProof_57]
      have hSqrtBound_2 : 0 ≤ ST.sc'.Y ^ ST.sc'.n := by positivity
      nlinarith
    have hPQ : (P' : ℕ) ^ ST.sc'.n ≤ ⌈B⌉₊ := by
      have : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ (⌈B⌉₊ : ℝ) := (hMBound_7.trans hSubmoduleDepMembership).trans (Nat.le_ceil _)
      exact_mod_cast this
    have hQ : ∀ k, ⌈B⌉₊ ≤ idealSpan_3 k := fun k =>
      Nat.ceil_le.2 ((div_le_iff₀ inlInProof_57).2 (by linarith [hbig k]))
    obtain ⟨E, hE⟩ := w.zModGt_4 errInProof_14 ST.sc'.n ⌈B⌉₊ hPQ hQ X hX
    have hMaxIdentity_11 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil _
    have hAevalGtElim : (0 : ℝ) < (⌈B⌉₊ : ℝ) := hB0.trans_le hMaxIdentity_11
    have hErrBound : (Fintype.card w.D : ℝ) * ((P' : ℕ) ^ ST.sc'.n : ℕ) / (⌈B⌉₊ : ℝ) ≤ ST.sc'.τ / 4 := by
      rw [div_le_iff₀ hAevalGtElim]
      have hBe : ST.sc'.τ / 4 * B = (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n := by
        rw [hBdefImpl]; field_simp
      calc (Fintype.card w.D : ℝ) * ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n := mul_le_mul_of_nonneg_left hMBound_7 (by positivity)
        _ = ST.sc'.τ / 4 * B := hBe.symm
        _ ≤ ST.sc'.τ / 4 * (⌈B⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hMaxIdentity_11 (by positivity)
    unfold PairMemDomUpperData.ScCondition at hE ⊢
    refine ⟨E, hE.1, fun k τ' => ?_⟩
    have hVLeK : V A k = w.submoduleInProof_5 1 (X k) := by rw [hV]; cases k <;> rfl
    rw [hVLeK]
    exact (hE.2 k τ').trans hErrBound
  have key := hc w ST.sc' g hAddLeFoldl lab p hdimLe π hValueNeZero hValuationDistinct_4 hNumberFieldEqHT_2 hNumberFieldEqHT σ hcardImpl S hi xInProof_13 hf' s hs' ST.hLogBound_2
    (fun α => ST.D α * ST.h ^ 2) ST.hScLePow ST.hScBound hCardAlgebraMap ST.hLogLeSc U Yv hU V
    (fun A α => by
      rw [hV, hSuppLogBound]
      simp only [Sum.elim_inl]
      split_ifs <;> rfl)
    (fun A α => by rw [hV]; rfl) submoduleZMod_124 x htrImpl
  haveI : w.W.IsDense := w.toSubmoduleMaskElimMaskData.toExt.isDense
  have hMatrixConditionIdentity : ∀ (t : ℝ≥0) (y : w.W.M.F), IsPolarToInvariants y → IsPolarToInvariants (t • y) := fun t y hy =>
    (w.toSubmoduleMaskElimMaskData.toExt.isClosedMatrixCondition).2.2 t y hy
  have hsplit : ∀ A, (g.β * ST.sc'.T).toNNReal • x A =
      w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) (submoduleInProof_120 A) ⊞₂ w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) Yv := by
    intro A
    have hI := recGt_3 (Z := submoduleInProof_120 A) (Z' := Yv) (iffCardSubmoduleIndep.1 (hTypeInProof_10 A)).2 fun α => (pairInProof_27 A α).2.2
    obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership (W := w.W) hI
      (x := fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.lab_2 α).Y (submoduleInProof_120 A α))
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.MatrixSuccCondition α).Y (Yv α))) fun k => by
      cases k with
      | inl α =>
        have hu := (pairInProof_27 A α).1
        simp only [Sum.elim_inl]
        exact ⟨hMatrixConditionIdentity _ _ ((ST.lab_2 α).topInProof_2 _ hu), (submoduleMatrixIsClosed (X := w.W.M.F) (submoduleInProof_120 A α)).1.smul _ _ ((ST.lab_2 α).fix _ hu)⟩
      | inr α =>
        have hu := (pairInProof_27 A α).2.1
        simp only [Sum.elim_inr]
        exact ⟨hMatrixConditionIdentity _ _ ((ST.MatrixSuccCondition α).topInProof_2 _ hu), (submoduleMatrixIsClosed (X := w.W.M.F) (Yv α)).1.smul _ _ ((ST.MatrixSuccCondition α).fix _ hu)⟩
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
  have e1 : submoduleInProof_120 Finset.univ = fun α => w.submoduleSubfieldZMod lab (U α) fun o => -(π * w.submoduleInProof_5 lab (Yv α) o) := by
    funext α
    simp [hSuppLogBound]
  rw [hsplit, hsplit, e0, e1] at key
  refine key.trans (le_of_eq ?_)
  rw [hT']
  ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl
