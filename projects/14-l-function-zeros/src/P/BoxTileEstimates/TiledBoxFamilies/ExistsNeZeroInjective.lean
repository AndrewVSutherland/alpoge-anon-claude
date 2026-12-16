module
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.TiledBoxFamilies.InjectiveBound
public import P.BoxTileEstimates.TiledBoxFamilies.InjectiveLePow
public import P.BoxTileEstimates.TiledBoxFamilies.ExistsNeZeroPrime
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZModFinrankIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxDepthTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

theorem injectiveLePow_6 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Unit Empty σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, FamilyOperations.GcdCondition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
      conePairing ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
               (fun o => zMod_2 (B' o) (Z o))) (entropyFiltration w.A.toGaussianGeometry B') ≤ (sc.T ^ c₁)⁻¹ + 50 * √(∑ α, Real.log (Q α)) / σ' := by
  obtain ⟨cW, hW⟩ := injectiveLePow_5 hS (c₁ + 2)
  obtain ⟨mvPolynomialBound, hC⟩ := existsNeZeroPrime hS (c₁ + 1)
  refine ⟨max cW mvPolynomialBound, fun c hc w sc g hR hG σ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hst hhi hLoLeHi_2 J k ν hν hk hkT realInProof_57 σ' hσ realInProof_65 hMulLeCard hΛ R hR1 hR2Impl s hs realInProof_43 B' Z hBZ => ?_⟩
  have hP := hW c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hCS lo hi hst hhi hLoLeHi_2 J ν hν hk hkT realInProof_57 σ' hσ realInProof_65 hMulLeCard hΛ R hR1 hR2Impl s hs realInProof_43 B' Z hBZ
  have hcard : (Fintype.card σ : ℝ) ≤ 2 := by
    have h2 : Fintype.card σ = 2 := by
      rw [← Fintype.card_congr e]
      simp
    rw [h2]
    norm_num
  have hT2Impl : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hCS.prime.two_le) hCS.oneLtHaveIMem
  have hT0Impl : 0 < sc.T := by linarith
  have hδ : 0 ≤ ((sc.T ^ (c₁ + 2))⁻¹ + 40 / (σ' : ℝ)) * √(∑ α, Real.log (Q α)) := by positivity
  have h1 := hC c (le_of_max_le_right hc) w sc g hR hG m l L q₀ N Q hCS.prime hCS.oneLtHaveIMem hCS.logPos
    hCS.expLeMul hCS.depth hCS.posCardLe hCS.hLe_4 hCS.hLogBound_3 hCS.hPowBound_17 hcard B' Z hBZ _ _ hδ hP
  refine h1.trans ?_
  have hθ : √(∑ α, Real.log (Q α)) ≤ sc.T := by
    have hs1 : ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hCS.hLogBound_3 α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs1
    have hs2Impl : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 := by nlinarith
    calc √(∑ α, Real.log (Q α)) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt hs2Impl
      _ = sc.T := Real.sqrt_sq hT0Impl.le
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e1 : (sc.T ^ (c₁ + 1))⁻¹ = a * sc.T⁻¹ := by rw [pow_succ, mul_inv]
  have e2 : (sc.T ^ (c₁ + 2))⁻¹ = a * sc.T⁻¹ * sc.T⁻¹ := by
    rw [show c₁ + 2 = c₁ + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
  rw [e1, e2]
  have hTi : sc.T⁻¹ * 2 ≤ 1 := by rw [inv_mul_le_iff₀ hT0Impl]; linarith
  have hx : a * sc.T⁻¹ * sc.T⁻¹ * √(∑ α, Real.log (Q α)) ≤ a * sc.T⁻¹ := by
    calc a * sc.T⁻¹ * sc.T⁻¹ * √(∑ α, Real.log (Q α)) ≤ a * sc.T⁻¹ * sc.T⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = a * sc.T⁻¹ := by field_simp
  have algebraMapInProof_146 : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have hy : 40 / (σ' : ℝ) * √(∑ α, Real.log (Q α)) ≤ 50 * √(∑ α, Real.log (Q α)) / σ' := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ algebraMapInProof_146.le
    nlinarith [Real.sqrt_nonneg (∑ α, Real.log (Q α))]
  have h2aImpl := mul_le_mul_of_nonneg_left hTi ha0.le
  nlinarith

end ArtinLSeries.BoxTileEstimates.BoxDepthTheory

namespace ArtinLSeries.BoxTileEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates

theorem existsNeZeroInjective_2 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, FamilyOperations.GcdCondition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
      conePairing ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
               (fun o => zMod_2 (B' o) (Z o))) (entropyFiltration w.A.toGaussianGeometry B') ≤
        (sc.T ^ c₁)⁻¹ + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ' := by
  obtain ⟨cS, hSp⟩ := BoxDepthTheory.injectiveBound_3 hS (c₁ + 1)
  obtain ⟨countablePolynomial, hPl⟩ := BoxDepthTheory.injectiveLePow_6 hS (c₁ + 1)
  refine ⟨max cS countablePolynomial, fun c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hst hhi hLoLeHi_2 J k ν hν hk hkT realInProof_57 σ' hσ realInProof_65 hMulLeCard hΛ R hR1 hR2Impl s hs realInProof_43 B' Z hBZ => ?_⟩
  refine (hSp c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hCS lo hi hst hhi hLoLeHi_2 J ν hν hk hkT realInProof_57 σ' hσ realInProof_65 hMulLeCard hΛ R hR1 hR2Impl s hs realInProof_43 B' Z hBZ).trans ?_
  refine (add_le_add (add_le_add (Finset.sum_le_sum fun π _ =>
    hPl c (le_of_max_le_right hc) w sc g hR hG BoxDepthTheory.emptyInProof (fun i => st (BoxDepthTheory.inlInProof_15 e π i)) m l
      L q₀ (fun i => N (BoxDepthTheory.inlInProof_15 e π i)) (fun i => Q (BoxDepthTheory.inlInProof_15 e π i)) H
      (BoxDepthTheory.emptyGtInl e hCS π) lo hi (fun _ j μ h => hst _ j μ h) hhi hLoLeHi_2
      (fun i => J (BoxDepthTheory.inlInProof_15 e π i)) ν hν hk hkT realInProof_57 σ' hσ realInProof_65 hMulLeCard hΛ R hR1 hR2Impl s hs realInProof_43 _ _
      (BoxDepthTheory.submoduleZModFinrankIdentity e hBZ π)) le_rfl) le_rfl).trans ?_
  have hT2Impl : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hCS.prime.two_le) hCS.oneLtHaveIMem
  have hT0Impl : 0 < sc.T := by linarith
  have algebraMapInProof_146 : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have differentiableOnEqExp : ∀ α, 0 ≤ Real.log (Q α) := fun α =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α)))
  set θ := √(∑ α, Real.log (Q α)) with eNNRealOfReal_14
  have hθπ : ∀ π, √(∑ i, Real.log (Q (BoxDepthTheory.inlInProof_15 e π i))) ≤ θ := fun π => by
    apply Real.sqrt_le_sqrt
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun α => Real.log (Q α))
      (Finset.subset_univ (Finset.univ.map ⟨_, BoxDepthTheory.injectiveInl_3 e π⟩)) fun α _ _ => differentiableOnEqExp α
    rw [Finset.sum_map] at h
    simpa using h
  have hsum : ∑ π, ((sc.T ^ (c₁ + 1))⁻¹ + 50 * √(∑ i, Real.log (Q (BoxDepthTheory.inlInProof_15 e π i))) / (σ' : ℝ)) ≤
      Fintype.card Pl * ((sc.T ^ (c₁ + 1))⁻¹ + 50 * θ / σ') := by
    calc _ ≤ ∑ hMap_292 : Pl, ((sc.T ^ (c₁ + 1))⁻¹ + 50 * θ / (σ' : ℝ)) := Finset.sum_le_sum fun π _ => by
            gcongr
            exact hθπ π
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine le_trans (add_le_add (add_le_add hsum le_rfl) le_rfl) ?_
  have hCardIdentity_9 : (Fintype.card Pl : ℝ) * 2 + Fintype.card rInProof_4 = Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  have cardInProof_130 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hCS.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hCardEqCastNonneg_2 : (0 : ℝ) ≤ Fintype.card rInProof_4 := Nat.cast_nonneg _
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e1 : (sc.T ^ (c₁ + 1))⁻¹ = a * sc.T⁻¹ := by rw [pow_succ, mul_inv]
  rw [e1]
  have hPdimT : ((Fintype.card Pl : ℝ) + 1) * sc.T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hT0Impl]
    linarith
  set u := θ / (σ' : ℝ) with hu
  have hu0 : 0 ≤ u := by positivity
  have d1 : 50 * θ / (σ' : ℝ) = 50 * u := by rw [hu, mul_div_assoc]
  have d2 : 60 * (Fintype.card σ : ℝ) * θ / σ' = 60 * Fintype.card σ * u := by rw [hu, mul_div_assoc]
  have d3 : 100 * (Fintype.card σ : ℝ) * θ / σ' = 100 * Fintype.card σ * u := by rw [hu, mul_div_assoc]
  rw [d1, d2, d3]
  have k1Impl := mul_le_mul_of_nonneg_left hPdimT ha0.le
  have k2Impl : (Fintype.card Pl : ℝ) * 2 * u ≤ Fintype.card σ * u :=
    mul_le_mul_of_nonneg_right (by linarith) hu0
  nlinarith

end ArtinLSeries.BoxTileEstimates
