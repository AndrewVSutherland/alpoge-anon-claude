module
public import P.BoxTileEstimates.ModulusFrames.SpanUniv
public import P.BoxTileEstimates.ModulusFrames.InjEqPropext

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction AddLeftCancelDivLtDivOfLtOfDvdTheory

theorem submoduleIdentity_150 (hH : NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (ch : Finset σ) (q' submoduleInProof_35 : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (submoduleInProof_35 α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, submoduleInProof_35 α = univFilter_6 Q A α) →
      (∀ α ∈ ch, (submoduleInProof_35 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (E : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (submoduleInProof_35 k.1))
      (X' : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q' k.1)), IsUniformLocal (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.rootInProof_3 (Q j) (w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X'))
        (w.spanUniv_30 (expInProof_25 sc g) Ω (Q j) (A j) X₁ E) - ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) ≤
      w.rootInProof_3 (Q j) (w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X')) ((expInProof_25 sc g).toNNReal • w.spanUniv_15 ch X₁ E) := by
  refine ⟨6, ?_⟩
  intro c' hc' w hI sc g S z hM σ _ _ N a q Ω _ hF J ch q' submoduleInProof_35 _ _ m Q A hQ hLogLePow_11 hA hNBound_4 hLogBound_45 X₁ E X' hU j
  classical
  obtain ⟨hY, hYLePow, hAsIdealIff⟩ := indepIffMonoGt hU
  set cc : ℝ≥0 := (expInProof_25 sc g).toNNReal with hcc
  let U : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (Q j : ℕ) × ℕ := fun k ω =>
    if k.1 ∈ A j then ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) else (0, 0)
  let R : ∀ k : σ × Fin N, MixedSampleSpace → ℕ × ℕ := fun k ω =>
    if k.1 ∈ A j then ((X₁ k ω).val % Ω k.1, ((X₁ k ω).val + (E k ω).val) % (submoduleInProof_35 k.1 / Q j))
    else if k.1 ∈ ch then ((X₁ k ω).val, (E k ω).val) else (0, 0)
  have hUY : ∀ k, IsDeterminedBy (U k) (pairVariables (X₁ k) (pairVariables (E k) (X' k))) := fun k ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h
    simp only [U, h.1, h.2.1]
  have hAevalAevalIdentity_4 : ∀ k, IsDeterminedBy (R k) (pairVariables (X₁ k) (pairVariables (E k) (X' k))) := fun k ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h
    simp only [R, h.1, h.2.1]
  have hPY : ∀ k, IsDeterminedBy (pairVariables (X₁ k) (E k)) (pairVariables (X₁ k) (pairVariables (E k) (X' k))) := fun k ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1⟩
  have hIndepEqAlgebraicIndependent : MutuallyIndependent U := univFilter_20 hY hUY
  have hCastSuccIdentity_2 : MutuallyIndependent R := univFilter_20 hY hAevalAevalIdentity_4
  have coeffReverse : MutuallyIndependent fun k => pairVariables (U k) (R k) := univFilter_20 hY fun k => zInProof (hUY k) (hAevalAevalIdentity_4 k)
  have hPi : MutuallyIndependent fun k => pairVariables (X₁ k) (E k) := univFilter_20 hY hPY
  have logInProof_161 : ∀ k, Loc (pairVariables (X₁ k) (pairVariables (E k) (X' k))) := fun k => (hYLePow k).1
  have hAlgebraMapBound_8 : ∀ k, Loc (U k) := fun k => (logInProof_161 k).rootSharpMordellConjecture (hUY k)
  have lastInProof_6 : ∀ k, Loc (R k) := fun k => (logInProof_161 k).rootSharpMordellConjecture (hAevalAevalIdentity_4 k)
  have hPl : ∀ k, Loc (pairVariables (X₁ k) (E k)) := fun k => (logInProof_161 k).rootSharpMordellConjecture (hPY k)
  have hsplit : ∀ k : σ × Fin N, k.1 ∈ A j → NeZero (submoduleInProof_35 k.1 / Q j) ∧
      Indep (U k) (R k) ∧ entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k)) =
        entropyFiltration w.A.toGaussianGeometry (U k) ⊞₂ entropyFiltration w.A.toGaussianGeometry (R k) := by
    intro k hk
    have hch := hA j hk
    have hs := mulEqCoprime hQ A hk
    rw [← hNBound_4 k.1 hch] at hs
    have hD : NeZero (submoduleInProof_35 k.1 / Q j) := ⟨fun h0 => by
      rw [h0, mul_zero] at hs; exact NeZero.ne (submoduleInProof_35 k.1) hs.1.symm⟩
    have : NeZero (Q j : ℕ) := ⟨(Q j).2.ne_zero⟩
    have mvPowerSeriesPderiv : 0 < Ω k.1 := Nat.pos_of_ne_zero fun h0 => by
      have hd := hF.hDvd k.1
      rw [h0, zero_dvd_iff] at hd
      exact NeZero.ne (q k.1) hd
    obtain ⟨hi, hf⟩ := indepGtZMod (hAsIdealIff k) (Q j) (submoduleInProof_35 k.1 / Q j) (Ω k.1) mvPowerSeriesPderiv (hF.hDvd k.1) hs.1 hs.2
    have toFunFinsupp : U k = fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) :=
      funext fun ω => by simp [U, hk]
    have eRImpl : R k = fun ω => ((X₁ k ω).val % Ω k.1, ((X₁ k ω).val + (E k ω).val) % (submoduleInProof_35 k.1 / Q j)) :=
      funext fun ω => by simp [R, hk]
    refine ⟨hD, by rw [toFunFinsupp, eRImpl]; exact hi, ?_⟩
    rw [toFunFinsupp, eRImpl, ← (entropyFiltration_pair_and_orthogonal_of_indep hi).1]
    refine leAntisymmSetoidBoundEq hf fun ω ω' h => ?_
    simp only [pairVariables, Prod.mk.injEq] at h ⊢
    simp [h.1, h.2]
  have hUInclusion : ∀ k, Indep (U k) (R k) := by
    intro k
    by_cases hk : k.1 ∈ A j
    · exact (hsplit k hk).2.1
    · have toFunFinsupp : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hk]
      rw [toFunFinsupp]
      exact indepGt _ (lastInProof_6 k)
  have overIndep_2 : Indep (fun ω k => U k ω) (fun ω k => R k ω) := indepGt_19 coeffReverse hIndepEqAlgebraicIndependent hCastSuccIdentity_2 hUInclusion
  have submoduleZMod_127 : ∀ k : σ × Fin N, k.1 ∈ ch → entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k)) =
      entropyFiltration w.A.toGaussianGeometry (U k) ⊞₂ entropyFiltration w.A.toGaussianGeometry (R k) := by
    intro k hk
    by_cases hkA : k.1 ∈ A j
    · exact (hsplit k hkA).2.2
    · have toFunFinsupp : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hkA]
      have eRImpl : R k = fun ω => ((X₁ k ω).val, (E k ω).val) := by
        funext ω; simp [R, hkA, hk]
      rw [toFunFinsupp, valueEqZero_20, xIdentity, eRImpl]
      refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) fun ω ω' h => ?_
      · simp only [Prod.mk.injEq] at h
        simp only [pairVariables, Prod.mk.injEq]
        exact ⟨ZMod.val_injective _ h.1, ZMod.val_injective _ h.2⟩
      · simp only [pairVariables, Prod.mk.injEq] at h
        simp [h.1, h.2]
  have hcent : ∀ (k : σ × Fin N) {Γ : Type} (V : MixedSampleSpace → Γ), Loc V → IsDeterminedBy V (pairVariables (X₁ k) (pairVariables (E k) (X' k))) →
      ∀ c : ℝ≥0, (c • entropyFiltration w.A.toGaussianGeometry V).firstMoment = 0 ∧
        IsFixedByStabilizer (pairVariables (X₁ k) (pairVariables (E k) (X' k))) (c • entropyFiltration w.A.toGaussianGeometry V) := fun k Γ V hV hIndepEqMono c =>
    ⟨by rw [L2Filtration.mulIdentity_2, (matrixCondition hV).eNNRealLeBall, mul_zero],
      (submoduleMatrixIsClosed _).1.smul _ _ ((submoduleMatrix_3 hV).mono hIndepEqMono)⟩
  have hcell : cc • w.spanUniv_15 ch X₁ E = boxSum Finset.univ (fun k => cc • entropyFiltration w.A.toGaussianGeometry (U k)) ⊞₂
      boxSum Finset.univ (fun k => cc • entropyFiltration w.A.toGaussianGeometry (R k)) := by
    obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) hPi
      (x := fun k => entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k))) fun k => ⟨matrixCondition (hPl k), submoduleMatrix_3 (hPl k)⟩
    unfold PairMemDomUpperData.spanUniv_15
    rw [ZeroFreeHalfPlane.spanIdentity_3, spanIdentity_63 spanInProof_19 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => spanInProof_19.smul _ _ (hmem k),
      (zMod_8 hY (fun k => hcent k _ (hAlgebraMapBound_8 k) (hUY k) cc) fun k => hcent k _ (lastInProof_6 k) (hAevalAevalIdentity_4 k) cc).1]
    refine spanIdentity fun k _ => ?_
    split_ifs with hk
    · rw [submoduleZMod_127 k hk, boxIdentity]
    · have hkA : k.1 ∉ A j := fun h => hk (hA j h)
      have toFunFinsupp : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hkA]
      have eRImpl : R k = fun _ => ((0 : ℕ), (0 : ℕ)) := funext fun ω => by simp [R, hkA, hk]
      rw [toFunFinsupp, eRImpl, valueEqZero_20, valueEqZero_20, RadialMetricAction.valueEqZero_10, xIdentity]
  have hAevalNeZero_3 : w.spanUniv_30 (expInProof_25 sc g) Ω (Q j) (A j) X₁ E =
      boxSum Finset.univ (fun k => cc • entropyFiltration w.A.toGaussianGeometry (U k)) := by
    obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) hIndepEqAlgebraicIndependent
      (x := fun k => entropyFiltration w.A.toGaussianGeometry (U k)) fun k => ⟨matrixCondition (hAlgebraMapBound_8 k), submoduleMatrix_3 (hAlgebraMapBound_8 k)⟩
    have toFunFinsupp : ∀ k : σ × Fin N, k.1 ∈ A j → U k =
        fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) :=
      fun k hk => funext fun ω => by simp [U, hk]
    unfold PairMemDomUpperData.spanUniv_30
    rw [spanIdentity_63 spanInProof_19 (fun k : σ × Fin N => k.1 ∈ A j) fun k hk => by
      rw [← toFunFinsupp k hk]; exact spanInProof_19.smul _ _ (hmem k)]
    refine spanIdentity fun k _ => ?_
    split_ifs with hk
    · rw [← toFunFinsupp k hk]
    · have e0 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hk]
      rw [e0, valueEqZero_20, RadialMetricAction.valueEqZero_10]
  rw [spanIdentity_101 _ hIndepEqAlgebraicIndependent hAlgebraMapBound_8, spanIdentity_101 _ hCastSuccIdentity_2 lastInProof_6] at hcell
  rw [spanIdentity_101 _ hIndepEqAlgebraicIndependent hAlgebraMapBound_8] at hAevalNeZero_3
  have hXLeExp : ∀ k, IsUniformLocal (submoduleZMod_41 ch X₁ E X' k) := by
    intro k
    by_cases hk : k.1 ∈ ch
    · have h := IsUniformLocal.addGt (hYLePow k) fun p : ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) =>
        ((p.1.val : ZMod (q k.1)) + ((submoduleInProof_35 k.1 * p.2.val : ℕ) : ZMod (q k.1)))
      have e : submoduleZMod_41 ch X₁ E X' k = fun ω => X₁ k ω +
          (((E k ω).val : ZMod (q k.1)) + ((submoduleInProof_35 k.1 * (X' k ω).val : ℕ) : ZMod (q k.1))) :=
        funext fun ω => by simp [submoduleZMod_41, hk, add_assoc]
      rw [e]
      exact (indepIff.1 h).1
    · have e : submoduleZMod_41 ch X₁ E X' k = X₁ k := funext fun ω => by simp [submoduleZMod_41, hk]
      rw [e]
      exact (indepIff.1 (hYLePow k)).1
  have hXY : ∀ k, IsDeterminedBy (submoduleZMod_41 ch X₁ E X' k) (pairVariables (X₁ k) (pairVariables (E k) (X' k))) := fun k ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h
    simp only [submoduleZMod_41, h.1, h.2.1, h.2.2]
  set y := w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X') with hy
  have hy0 : y.firstMoment = 0 := by
    rw [hy, PairMemDomUpperData.spanUniv_7, PairMemDomUpperData.spanUniv_2]
    exact w.spanEqZero_5 _ _ fun k _ => (J k.1).mean _ (hXLeExp k)
  have hT0Impl : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have logInProof_149 : 1 ≤ g.β * sc.T := by
    have hb : sc.T ^ c' ≤ g.β := hM.logBound.2.2.2.1
    have h1 : 1 ≤ sc.T ^ c' := one_le_pow₀ (by linarith)
    nlinarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hM.hOneLeZ, hM.mulLeDim]
  have hST : S ≤ sc.T := (le_self_pow₀ hS1 (by omega)).trans hM.hPowBound_19
  have hMulMemLattice_2 : 2 * z ≤ sc.T := by
    have h1 : S ^ 2 ≤ S ^ c' := pow_le_pow_right₀ hS1 (by omega)
    nlinarith [hM.mulLeDim, hM.hOneLeZ, hM.hPowBound_19]
  have computableInProof_142 : ∀ k : σ × Fin N, k.1 ∈ ch → H (R k) ≤ sc.T := by
    intro k hk
    have hRP : IsDeterminedBy (R k) (pairVariables (X₁ k) (E k)) := fun ω ω' h => by
      simp only [pairVariables, Prod.mk.injEq] at h
      simp only [R, h.1, h.2]
    have hPowEqLeCeil_3 : (submoduleInProof_35 k.1 : ℝ) ≤ q k.1 := by
      have h1 : (1 : ℝ) ≤ q' k.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have h2 : (1 : ℝ) ≤ (g.β * sc.T) ^ (2 * c') := one_le_pow₀ logInProof_149
      have h3 := hLogBound_45 k.1 hk
      have h0 : (0 : ℝ) ≤ submoduleInProof_35 k.1 := Nat.cast_nonneg _
      calc (submoduleInProof_35 k.1 : ℝ) = submoduleInProof_35 k.1 * 1 * 1 := by ring
        _ ≤ submoduleInProof_35 k.1 * q' k.1 * (g.β * sc.T) ^ (2      * c') :=
          mul_le_mul (mul_le_mul_of_nonneg_left           h1 h0) h2 zero_le_one (by positivity)
        _ ≤ q k.1 := h3
    have hq0Impl : (0 : ℝ) < q k.1 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hn0Impl : (0 : ℝ) < submoduleInProof_35 k.1 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    calc H (R k) ≤ H (pairVariables (X₁ k) (E k)) := logIdentityCardBoundLe (hPl k) hRP
      _ ≤ Real.log (Fintype.card (ZMod (q k.1) × ZMod (submoduleInProof_35 k.1))) := logBound_3 (hPl k)
      _ = Real.log (q k.1) + Real.log (submoduleInProof_35 k.1) := by
          rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul hq0Impl.ne' hn0Impl.ne']
      _ ≤ z + z := add_le_add (hF.hCardBound k.1) ((Real.log_le_log hn0Impl hPowEqLeCeil_3).trans (hF.hCardBound k.1))
      _ ≤ sc.T := by linarith
  have hip : -((((Fintype.card σ * N : ℕ) : ℝ)) * (100 * sc.e * sc.T)) ≤
      conePairing y (entropyFiltration w.A.toGaussianGeometry fun ω k => R k ω) := by
    have e1 : entropyFiltration w.A.toGaussianGeometry (fun ω k => R k ω) =
        boxSum Finset.univ (fun k => (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (R k)) := by
      rw [spanIdentity_101 _ hCastSuccIdentity_2 lastInProof_6, one_smul]
    have hJImpl : ∀ k : σ × Fin N, ((J k.1).Y (submoduleZMod_41 ch X₁ E X' k)).firstMoment = 0 ∧
        IsFixedByStabilizer (pairVariables (X₁ k) (pairVariables (E k) (X' k))) ((J k.1).Y (submoduleZMod_41 ch X₁ E X' k)) := fun k =>
      ⟨(J k.1).mean _ (hXLeExp k), ((J k.1).fix _ (hXLeExp k)).mono (hXY k)⟩
    rw [hy, e1, PairMemDomUpperData.spanUniv_7, PairMemDomUpperData.spanUniv_2, (zMod_8 hY hJImpl fun k => hcent k _ (lastInProof_6 k) (hAevalAevalIdentity_4 k) 1).2.2]
    have hc : ((Fintype.card σ * N : ℕ) : ℝ) = ∑ _k : σ × Fin N, (1 : ℝ) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hc, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [one_smul, one_mul]
    by_cases hk : k.1 ∈ ch
    · exact PairMemDomUpperData.AtTopMeasureCondition.mulLeMatrix w (J k.1) (hXLeExp k) (lastInProof_6 k) (computableInProof_142 k hk)
    · have hkA : k.1 ∉ A j := fun h => hk (hA j h)
      have eRImpl : R k = fun _ => ((0 : ℕ), (0 : ℕ)) := funext fun ω => by simp [R, hkA, hk]
      rw [eRImpl, valueEqZero_20, matrixEqZero]
      have := sc.valuePos
      nlinarith
  have ht0Impl : 0 ≤ expInProof_25 sc g := by
    unfold expInProof_25
    have := g.hValuePos
    positivity
  have ht : expInProof_25 sc g ≤ 2 * z * g.β := by
    unfold expInProof_25
    have h1 : (sc.n : ℝ) * g.β ≤ z * g.β := mul_le_mul_of_nonneg_right hM.addBound_6 g.hValuePos.le
    have h2 := hM.expBound_4
    have h3 : (0 : ℝ) ≤ sc.n * g.β := by have := g.hValuePos; positivity
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by nlinarith [hM.hOneLeZ, g.hValuePos])
      _ = 2 * z * g.β := by ring
  have he : sc.e * sc.T ^ 6 ≤ 1 := by
    have isPreconnectedInProof_12 : 0 < sc.T ^ c' := by positivity
    have h1 : sc.T ^ 6 ≤ sc.T ^ c' := pow_le_pow_right₀ (by linarith) hc'
    have h2 : sc.e * sc.T ^ c' ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hM.logBound.1.1 isPreconnectedInProof_12.le
      rwa [inv_mul_cancel₀ isPreconnectedInProof_12.ne'] at this
    have := sc.valuePos
    nlinarith
  have hnum := mulLePow_78 hT0Impl (hM.hOneLeZ.trans hM.mulLeDim) hM.mulLeDim hST sc.valuePos.le he g.hValuePos.le ht
    (Nat.cast_nonneg (Fintype.card σ * N))
  have hZu : Loc fun ω k => U k ω := locGt_2 hAlgebraMapBound_8
  have hSubmoduleMatrixIdentity_2 : IsFixedByStabilizer (fun ω k => U k ω) (cc • entropyFiltration w.A.toGaussianGeometry fun ω k => U k ω) :=
    (submoduleMatrixIsClosed _).1.smul _ _ (submoduleMatrix_3 hZu)
  have hx0 : (cc • entropyFiltration w.A.toGaussianGeometry fun ω k => U k ω).firstMoment = 0 := by
    rw [L2Filtration.mulIdentity_2, (matrixCondition hZu).eNNRealLeBall, mul_zero]
  have key := matrixBound_216 hI (Q j) overIndep_2.symm hSubmoduleMatrixIdentity_2 hx0 hy0 cc
  have hCoeToNNRealIdentity_5 : (cc : ℝ) = expInProof_25 sc g := Real.coe_toNNReal _ ht0Impl
  have hlowImpl : -(((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2)) ≤
      cc * conePairing y (entropyFiltration w.A.toGaussianGeometry fun ω k => R k ω) := by
    rw [hCoeToNNRealIdentity_5]
    have := mul_le_mul_of_nonneg_left hip ht0Impl
    nlinarith
  unfold PairMemDomUpperData.rootInProof_3
  rw [hAevalNeZero_3, hcell]
  linarith

end ArtinLSeries
