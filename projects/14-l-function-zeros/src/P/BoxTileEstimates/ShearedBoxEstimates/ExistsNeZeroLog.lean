module
public import P.BoxTileEstimates.ShearedBoxEstimates.ExistsNeZeroSubmodule2
public import P.BoxTileEstimates.TiledBoxFamilies.DistLeCard
public import P.GaloisReductionEstimates.UniformModularVariables.LocLeMul
public import P.BoxTileEstimates.ShearedBoxEstimates.FactorialLeExp
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.ProdShearFilterFalseOfMemTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory
open ArtinLSeries.BoxTileEstimates.TargetDecideEqFalseIffNotTheory

open Classical in
theorem arithmeticInProof_4 {ω : TotalDegreeRegularCondition} {ε : ℝ} (hε : 0 ≤ ε) {R : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, R P) :
    ω.EvalGtNcardCondition ε R := by
  unfold TotalDegreeRegularCondition.EvalGtNcardCondition
  rw [Finset.filter_false_of_mem (fun P hP => not_not.2 (h P hP)), Finset.sum_empty]
  exact hε

open Classical in
theorem existsNeZeroLog_10 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (CoprimeSupportSupMatrixToEData : ℝ), 2 ≤ CoprimeSupportSupMatrixToEData → ArtinLSeriesCondition_2 e N 1 CoprimeSupportSupMatrixToEData → ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) → ∀ v : ℤ, (v = 0 ∨ v = 1) →
      sc.ω.EvalGtNcardCondition (sc.T ^ c₁)⁻¹ fun P => ∀ (naturalInProof_35 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), SubmoduleCondition_2 sc.τ E (fun α => lieLeNorm fun o => zMod_2 (B' o) (Z o) α) →
          ∃ ev : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize ev ∧
            dist (w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z) ⊞₂ entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v B')))
              ((w.core P).evalEqZero_2 (boxSum Finset.univ
                (fun π => labSpanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) 0 (E (e.up π)) (E (e.lo π))
                  (((v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ⊞₂ ev)) ≤
              √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) + (sc.T ^ c₁)⁻¹ := by
  classical
  refine ⟨8 * c₁ + 64, ?_⟩
  intro c hc w sc g invLeInv hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC CoprimeSupportSupMatrixToEData hJImpl hMatrixBound Θ hΘ B' Z hU v hvImpl
  apply arithmeticInProof_4 (inv_nonneg.2 (pow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _))
  intro P errInProof_14 naturalInProof_35 _ E hE
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := invLeInv.2.2.2.1
  have logInProof_149 : sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    apply pow_le_pow_left₀ hT0Impl.le
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hβ
    nlinarith
  have cardInProof_130 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine le_trans hC.card_le ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hCardEqBy_108 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) (injectiveInProof_8 e)
  have hPY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P errInProof_14).2
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := hU.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  let Φ : Box Q × Box N ≃ Box Q × Box N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (Equiv.refl (Box N))
      (fun z => Equiv.addRight (fun α => (((z α).val : ℕ) : ZMod (Q α))))).trans (Equiv.prodComm _ _))
  have hBZ : IsUniformLocal (pairVariables (fun o => zMod_2 (B' o) (Z o)) Z) := hU.comp (uniqueApplySymmApply Φ)
  have conjInProof_6 : IsUniformLocal (pairVariables (submoduleZMod_36 e v fun o => zMod_2 (B' o) (Z o)) (submoduleZMod_36 e v Z)) := by
    have h2 := hBZ.comp (uniqueApplySymmApply ((e.mvPolynomialDvdAeval (q := Q) v).prodCongr (e.mvPolynomialDvdAeval (q := N) v)))
    exact h2.comp (boxGtZMod_2 e (Q := Q) (N := N))
  have hZY : IsUniformLocal (pairVariables (submoduleZMod_36 e v Z) (submoduleZMod_36 e v B')) := by
    have h1 := hU.comp (uniqueApplySymmApply (Equiv.prodComm (Box Q) (Box N)))
    have h2 := h1.comp (uniqueApplySymmApply ((e.mvPolynomialDvdAeval (q := N) v).prodCongr (e.mvPolynomialDvdAeval (q := Q) v)))
    exact h2.comp (boxGtZMod_2 e (Q := N) (N := Q))
  have filterInProof_54 : 0 < g.β := lt_of_lt_of_le (pow_pos hT0Impl c) hβ
  have hValuePos_35 : (0 : ℝ) < (g.β * sc.T) ^ c := pow_pos (mul_pos filterInProof_54 hT0Impl) c
  have hCardIdentity_45 : (Fintype.card Pl : ℝ) ≤ sc.T := hCardEqBy_108.trans cardInProof_130
  have isPreconnectedInProof_12 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
  have hContinuousEqContinuousCircleMap : ((g.β * sc.T) ^ c)⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (by positivity) logInProof_149
  have hLHS : w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z) ⊞₂ entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v B')) =
      entropyFiltration (w.A.res P) (pairVariables (submoduleZMod_36 e v Z) (submoduleZMod_36 e v B')) := by
    rw [← (entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.toGaussianGeometry) hZY.pEqZero).1, resIdentity_4 (A := w.A) P hZY.1]
  have hInr : ArtinLSeriesCondition_2 e N (|v| * CoprimeSupportSupMatrixToEData) 1 := by
    intro π
    have h1 := hMatrixBound π
    rcases hvImpl with rfl | rfl
    · simp
    · simpa using h1
  have hPowEqLeTrans_22 : (100 : ℝ) ≤ sc.T ^ (c₁ + 2) := le_trans hT (le_self_pow₀ coefficientNormInProof (by omega))
  have hPowEqPowBound_6 : ∀ α, (N α : ℝ) * (sc.T ^ (c₁ + 2)) ^ 8 ≤ Q α := by
    intro α
    have h8Impl : (sc.T ^ (c₁ + 2)) ^ 8 ≤ sc.T ^ c := by
      rw [← pow_mul]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
    exact le_trans (mul_le_mul_of_nonneg_left h8Impl (Nat.cast_nonneg _)) (hC.hLe_4 α)
  have d1 := ArtinLSeries.BoxTileEstimates.BoxCardLeOfInjectiveTheory.distLeCard_33 (w.A.res P) e v hJImpl hPowEqLeTrans_22 hInr hPowEqPowBound_6 B' Z hU
  have hBBound_12 : ∑ π : Pl, ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) / (Q (e.up π) : ℝ) ≤
      Fintype.card Pl * ((g.β * sc.T) ^ c)⁻¹ := by
    calc ∑ π : Pl, ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) / (Q (e.up π) : ℝ) ≤ ∑ hMap_292 : Pl, ((g.β * sc.T) ^ c)⁻¹ := by
          apply Finset.sum_le_sum
          intro π _
          have hAevalGtElim : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
          have hq := hC.hPowBound_17 (e.up π)
          have hpn : (((P : ℕ) : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) hPY _
          rw [div_le_iff₀ hAevalGtElim, inv_mul_eq_div, le_div_iff₀ hValuePos_35]
          push_cast
          nlinarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCardEqBy_166 : (Fintype.card Pl : ℝ) * ((g.β * sc.T) ^ c)⁻¹ ≤ 3 * sc.T * (sc.T ^ c)⁻¹ := by
    have h0 : (0 : ℝ) ≤ ((g.β * sc.T) ^ c)⁻¹ := by positivity
    have h1 : (0 : ℝ) ≤ (sc.T ^ c)⁻¹ := by positivity
    nlinarith
  obtain ⟨hBox_39, hfB⟩ := mulLePow_16 hT hc (by positivity) hCardEqBy_166
  have hAevalGtElim : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have inlInr : ∀ α, (0 : ℝ) < N α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hcard : Real.log (Fintype.card ((∀ π, ZMod (Q (e.up π))) × (∀ π, ZMod (N (e.up π))))) ≤ sc.T ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun π _ => (hAevalGtElim _).ne')
      (Finset.prod_ne_zero_iff.2 fun π _ => (inlInr _).ne'),
      Real.log_prod (fun π _ => (hAevalGtElim _).ne'), Real.log_prod (fun π _ => (inlInr _).ne')]
    have hb : ∀ π : Pl, Real.log (Q (e.up π)) + Real.log (N (e.up π)) ≤ 2 * (sc.T / 100) := by
      intro π
      have idealAbsNorm_17 : (N (e.up π) : ℝ) ≤ Q (e.up π) := by
        have := hC.hLe_4 (e.up π)
        nlinarith [inlInr (e.up π)]
      have := Real.log_le_log (inlInr _) idealAbsNorm_17
      have := hC.hLogBound_3 (e.up π)
      linarith
    have hs := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => hb π
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    nlinarith
  obtain ⟨k, ConstAlgebraMapMemCondition, hValueEqZero_16, d2⟩ := ArtinLSeries.BoxTileEstimates.LtMulDivSuccMulDivLeTheory.locLeMul_3 (w.A.res P) ((P : ℕ) ^ sc.n)
    (submoduleZMod_36 e v fun o => zMod_2 (B' o) (Z o)) (submoduleZMod_36 e v Z) conjInProof_6 hBBound_12 hBox_39 hcard
  have boxInProof_31 : ArtinLSeriesCondition_2 e Q (|v| * (g.β * sc.T) ^ c) 1 := by
    intro π
    have h1 := hC.tilesInProof π
    have hH := hC.oneBound_4
    have hx : (0 : ℝ) ≤ (g.β * sc.T) ^ c * Q (e.lo π) := mul_nonneg hValuePos_35.le (hAevalGtElim _).le
    rcases hvImpl with rfl | rfl
    · simp
    · simp only [abs_one, Int.cast_one, one_mul, mul_one] at h1 ⊢
      nlinarith
  have hMatrixBound_2 : IsUniformLocal (fun o => zMod_2 (B' o) (Z o)) := hBZ.computableGt
  have hpr := submoduleZModLeCard_2 e (fun o => zMod_2 (B' o) (Z o)) hMatrixBound_2 v hValuePos_35 boxInProof_31 E hE
  have mvPowerSeries_49 : (Fintype.card Pl : ℝ) * (1 / (g.β * sc.T) ^ c + 2 * sc.τ) ≤ 3 * sc.T * (sc.T ^ c)⁻¹ := by
    have he := invLeInv.1.1
    have he0 := sc.valuePos
    have hEBound : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hT0Impl]
      have := sc.addLeLog
      have : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; linarith
      linarith
    have hLe_55 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) hEBound (by norm_num)
    have hτ1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le coefficientNormInProof
    have hτ := sc.hPowBound_2
    have hinv : 1 / (g.β * sc.T) ^ c ≤ (sc.T ^ c)⁻¹ := by rw [one_div]; exact hContinuousEqContinuousCircleMap
    have hsum : 1 / (g.β * sc.T) ^ c + 2 * sc.τ ≤ 3 * (sc.T ^ c)⁻¹ := by linarith
    have hpos : 0 ≤ 1 / (g.β * sc.T) ^ c + 2 * sc.τ := by
      have := sc.valuePos_2
      positivity
    calc (Fintype.card Pl : ℝ) * (1 / (g.β * sc.T) ^ c + 2 * sc.τ) ≤ sc.T * (3 * (sc.T ^ c)⁻¹) :=
          mul_le_mul hCardIdentity_45 hsum hpos hT0Impl.le
      _ = 3 * sc.T * (sc.T ^ c)⁻¹ := by ring
  obtain ⟨hValuePos_61, hfC⟩ := mulLePow_16 hT hc (by have := sc.valuePos_2; positivity) mvPowerSeries_49
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (Fact.out : (P : ℕ).Prime).pos
  have hZModEqBy_3 : Real.log (Fintype.card (Pl → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T ^ 2 := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    have differentiableOnEqExp : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log hP0 hPY
    have hnl := sc.hLogLeT
    have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have hnPImpl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := le_trans (mul_le_mul_of_nonneg_left differentiableOnEqExp hn0Impl) hnl
    have hValueNonneg_30 : 0 ≤ Real.log ((P : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_lt.le)
    have hLogEqMulNonneg_21 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg hn0Impl hValueNonneg_30
    calc (Fintype.card Pl : ℝ) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) ≤ sc.T * sc.T :=
          mul_le_mul hCardIdentity_45 hnPImpl hLogEqMulNonneg_21 hT0Impl.le
      _ = sc.T ^ 2 := by ring
  have hLocGt_4 : Loc (fun o π => (((submoduleZMod_36 e v (fun o => zMod_2 (B' o) (Z o)) o π).val : ℕ) :
      ZMod ((P : ℕ) ^ sc.n))) :=
    hloc (fun p π => (((e.mvPolynomialDvdAeval v (zMod_2 p.1 p.2) (e.up π)).val : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
  have hLocIdentity_19 : Loc (fun o π => E (e.up π) o + (v : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) o) :=
    hE.1.1.comp (fun subringInProof_10 π => subringInProof_10 (e.up π) + (v : ZMod ((P : ℕ) ^ sc.n)) * subringInProof_10 (e.lo π))
  have d3 := ZeroFreeHalfPlane.distLeMul_3 (w.A.res P) hLocGt_4 hLocIdentity_19 hpr hValuePos_61 hZModEqBy_3
  have hsvImpl : ((((v : ZMod (P : ℕ))).val : ℕ) : ZMod ((P : ℕ) ^ sc.n)) = (v : ZMod ((P : ℕ) ^ sc.n)) := by
    haveI : Fact (1 < (P : ℕ)) := ⟨(Fact.out : (P : ℕ).Prime).one_lt⟩
    rcases hvImpl with rfl | rfl
    · simp
    · simp [ZMod.val_one]
  refine ⟨entropyFiltration (w.core P).W' ConstAlgebraMapMemCondition, IsFixedByStabilizer.impMono (submoduleMatrix_3 hValueEqZero_16) hValueEqZero_16, ?_⟩
  rw [hLHS, coreEqRes_3 w P naturalInProof_35 sc.n e E hE.1 (v : ZMod (P : ℕ)) ConstAlgebraMapMemCondition hValueEqZero_16, hsvImpl]
  refine le_trans (dist_triangle _ (entropyFiltration (w.A.res P)
    (pairVariables (submoduleZMod_36 e v fun o => zMod_2 (B' o) (Z o)) (submoduleZMod_36 e v Z))) _) ?_
  refine le_trans (add_le_add d1 (le_trans (dist_triangle _ _ _) (add_le_add d2
    (distLeB_2 (w.A.res P) _ _ _ d3)))) ?_
  have hA : √(Fintype.card σ : ℝ) * (4 * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData)) ≤
      √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoprimeSupportSupMatrixToEData / CoprimeSupportSupMatrixToEData) := by
    refine mulBoundInProof_26 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
    rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α⟩⟩
    · left; simp [Fintype.card_eq_zero]
    · right
      exact powPosHqLe hT (by omega) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α)))
        (hC.hLe_4 α) (hΘ α)
  have hTT : sc.T ≤ sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hsq : √(Fintype.card σ : ℝ) ≤ sc.T :=
    (Real.sqrt_le_sqrt (cardInProof_130.trans hTT)).trans_eq (Real.sqrt_sq hT0Impl.le)
  exact factorialLeExp_3 hT (Real.sqrt_nonneg _) hsq hA hfB hfC

end ArtinLSeries.BoxTileEstimates.ProdShearFilterFalseOfMemTheory
