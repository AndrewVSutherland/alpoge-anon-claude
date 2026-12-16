module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.CardZModCondition
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.RangeLeCard

@[expose] public section

noncomputable section

open MeasureTheory

namespace ArtinLSeries.IoiMeasurableSetIoiTheory

open BiUnionIcoIocMapSuccStrictMonoIdTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ioiLeRange_3 (E : LocalResolutionData L) {a₀ : ℝ} (ha : 0 < a₀) {g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    {c : LocalResolutionData.MvPolynomialSubringCondition L} {s : (L ≃ₐ[ℚ] L) → Finset ℝ}
    (hg0 : ∀ σ u, 0 ≤ g σ u) (hgn : ∀ σ u, g σ u ≤ n)
    (hsupp : ∀ σ u, g σ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁))
    (hs : ∀ σ, (s σ).card ≤ J)
    (hMinStrictBound : ∀ σ u u', (∀ v ∈ s σ, v < min u u' ∨ max u u' < v) → g σ u = g σ u')
    (hgood : ∀ σ j, j < E.intermediateFieldAlgebraicClosure →
      (∀ v ∈ s σ, v < Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) ∨ Real.log (a₀ / E.expInProof_12 j) < v) →
      ∀ μ ∈ E.framePre_2 j, g σ (Real.log (a₀ / μ)) = c σ j)
    {k : ℕ} (hk : 1 ≤ k) (τ : L ≃ₐ[ℚ] L) :
    ∫ μ in Set.Ioi 0, g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g (E.frameInProof ^ k * τ) (Real.log (a₀ / μ)) ≤
      ∑ j ∈ (Finset.range E.intermediateFieldAlgebraicClosure).filter (fun j => j + k * E.m₁ < E.intermediateFieldAlgebraicClosure),
          E.localResolutionData_2 * E.expInProof_12 j * (c (E.frameInProof ^ k * τ) j : ℝ) * c τ (j + k * E.m₁) +
        4 * (n : ℝ) ^ 2 * (E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁) / (E.P : ℝ) ^ k) *
          ((J + 1) * E.localResolutionData_2 + 1 / ((E.N₁ : ℝ) - 1)) := by
  classical
  set F : L ≃ₐ[ℚ] L := E.frameInProof ^ k * τ with hF
  have hβ : 0 < E.g.β := E.g.hValuePos
  have hη : 0 < E.g.η := E.g.hValuePos_2
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hLe_11
  have hN1 : 0 < (E.N₁ : ℝ) - 1 := by linarith
  have ncardInProof_6 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.mBound
  have coneInProof_46 : 0 < (E.P : ℝ) ^ k := pow_pos (by linarith) k
  have hlen : E.g.η ≤ E.localResolutionData_2 := by unfold LocalResolutionData.localResolutionData_2; nlinarith
  have hMulEqUnfold_2 : E.localResolutionData_2 ≤ E.N₁ * E.g.η := by unfold LocalResolutionData.localResolutionData_2; nlinarith
  have hlen1 : E.localResolutionData_2 ≤ 1 := by have := E.hMulBound_4; linarith
  have hlen0 : 0 < E.localResolutionData_2 := lt_of_lt_of_le hη hlen
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlowImpl := valuePos_167 E
  set f : ℝ → ℝ := fun μ => g τ (Real.log (a₀ / μ) - k * Real.log E.P) * g F (Real.log (a₀ / μ)) with hfdefImpl
  have hfnImpl : ∀ μ, f μ ≤ (n : ℝ) ^ 2 := fun μ => by
    rw [sq]; exact mul_le_mul (hgn _ _) (hgn _ _) (hg0 _ _) hn0Impl
  have hshift : ∀ μ, 0 < μ →
      Real.log (a₀ / μ) - k * Real.log E.P = Real.log (a₀ / ((E.P : ℝ) ^ k * μ)) := by
    intro μ hμ
    rw [Real.log_div ha.ne' hμ.ne', Real.log_div ha.ne' (mul_pos coneInProof_46 hμ).ne', Real.log_mul coneInProof_46.ne' hμ.ne',
      Real.log_pow]
    ring
  have hinv : ∀ x, 0 < x → a₀ * Real.exp (-Real.log (a₀ / x)) = x := by
    intro x hx
    rw [Real.exp_neg, Real.exp_log (div_pos ha hx)]
    field_simp
  have hExpEqBy_52 : ∀ μ, 0 < μ → f μ ≠ 0 → E.g.β < μ ∧ (E.P : ℝ) ^ k * μ ≤ E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁) := by
    intro μ hμ hNeInProof
    have h1 : g τ (Real.log (a₀ / μ) - k * Real.log E.P) ≠ 0 := fun h => hNeInProof (by simp only [hfdefImpl, h, zero_mul])
    have h2 : g F (Real.log (a₀ / μ)) ≠ 0 := fun h => hNeInProof (by simp only [hfdefImpl, h, mul_zero])
    have s1 := (hsupp τ _ h1).2
    have s2 := (hsupp F _ h2).1
    rw [hshift μ hμ, hinv _ (by positivity)] at s1
    rw [hinv _ hμ] at s2
    exact ⟨s2, s1⟩
  have hBallEqSetIntegralNonneg : 0 ≤ 4 * (n : ℝ) ^ 2 * (E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁) / (E.P : ℝ) ^ k) *
      ((J + 1) * E.localResolutionData_2 + 1 / ((E.N₁ : ℝ) - 1)) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg (hlowImpl _).le coneInProof_46.le))
      (add_nonneg (mul_nonneg (by positivity) hlen0.le) (one_div_nonneg.2 hN1.le))
  have hRangeNonneg_2 : 0 ≤ ∑ j ∈ (Finset.range E.intermediateFieldAlgebraicClosure).filter (fun j => j + k * E.m₁ < E.intermediateFieldAlgebraicClosure),
      E.localResolutionData_2 * E.expInProof_12 j * (c F j : ℝ) * c τ (j + k * E.m₁) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hlen0.le (hlowImpl j).le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have injRingHom : (k + 1) * E.m₁ = k * E.m₁ + E.m₁ := by ring
  have hIndicatorNonneg := E.hLe_27
  by_cases hM : (k + 1) * E.m₁ ≤ E.intermediateFieldAlgebraicClosure
  swap
  · have hz : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ = 0 := by
      intro μ hμ
      by_contra hNeInProof
      obtain ⟨h1, h2⟩ := hExpEqBy_52 μ hμ hNeInProof
      have hlt : E.intermediateFieldAlgebraicClosure - E.m₁ < 0 + k * E.m₁ := by
        rw [injRingHom] at hM; rw [zero_add]
        generalize k * E.m₁ = t at hM ⊢
        omega
      have h3 := unfoldLocalResolutionDataLt E hlt
      rw [addEqPow_16, localResolutionDataEq] at h3
      have := mul_lt_mul_of_pos_left h1 coneInProof_46
      linarith
    rw [setIntegral_eq_zero_of_forall_eq_zero hz]
    linarith

  set M := E.intermediateFieldAlgebraicClosure - (k + 1) * E.m₁ with hMdefImpl
  have hMk : M + k * E.m₁ = E.intermediateFieldAlgebraicClosure - E.m₁ := by
    have h := hM
    rw [injRingHom] at h
    rw [hMdefImpl, injRingHom]
    generalize k * E.m₁ = t at h ⊢
    omega
  have lieInProof_141 : M ≤ E.intermediateFieldAlgebraicClosure := Nat.sub_le _ _
  set X := E.expInProof_12 M with hX
  have hClosedBallMembership : 0 < X := hlowImpl M
  have polynomialInProof_119 : (E.P : ℝ) ^ k * X = E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁) := by rw [← hMk, addEqPow_16]
  have hXEqCore : E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁) / (E.P : ℝ) ^ k = X := by rw [← polynomialInProof_119]; field_simp
  rw [hXEqCore]
  set indicatorNonneg : (L ≃ₐ[ℚ] L) → ℕ → Prop := fun σ i => ∀ v ∈ s σ,
    v < Real.log (a₀ / (E.expInProof_12 i * Real.exp E.localResolutionData_2)) ∨ Real.log (a₀ / E.expInProof_12 i) < v with logExp_12
  set G := (Finset.range M).filter (fun j => indicatorNonneg F j ∧ indicatorNonneg τ (j + k * E.m₁)) with hG
  set Bd := (Finset.range M).filter (fun j => ¬(indicatorNonneg F j ∧ indicatorNonneg τ (j + k * E.m₁))) with hBd
  have hJLeK : ∀ j, j < M → j < E.intermediateFieldAlgebraicClosure ∧ j + k * E.m₁ < E.intermediateFieldAlgebraicClosure := by
    intro j hj
    have := Nat.sub_le E.intermediateFieldAlgebraicClosure E.m₁
    have h2 := hMk
    generalize k * E.m₁ = t at h2 ⊢
    constructor <;> omega
  have hExpEqExpLog : 1 < Real.exp E.localResolutionData_2 := by linarith [Real.add_one_le_exp E.localResolutionData_2]
  have hCardEqBy_173 : (Bd.card : ℝ) ≤ 2 * J := by
    have hc : Bd.card ≤ J + J :=
      (rangeLeCard E ha (s F) (s τ) (k * E.m₁) M).trans (add_le_add (hs F) (hs τ))
    have : (Bd.card : ℝ) ≤ ((J + J : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at this; linarith
  have rangeConst : ∀ j ∈ G, (c F j : ℝ) ≤ n ∧ (c τ (j + k * E.m₁) : ℝ) ≤ n := by
    intro j hj
    obtain ⟨hJLeM, constantHImpl, hLamBound_5⟩ := Finset.mem_filter.1 hj
    obtain ⟨hj1, hj2⟩ := hJLeK j (Finset.mem_range.1 hJLeM)
    have hmem : ∀ i, E.expInProof_12 i * Real.exp E.localResolutionData_2 ∈ E.framePre_2 i := fun i => by
      rw [iocIdentity_19]
      exact ⟨by have := mul_lt_mul_of_pos_left hExpEqExpLog (hlowImpl i); linarith, le_rfl⟩
    exact ⟨by rw [← hgood F j hj1 constantHImpl _ (hmem j)]; exact hgn _ _,
      by rw [← hgood τ _ hj2 hLamBound_5 _ (hmem _)]; exact hgn _ _⟩

  have hind : ∀ a b C : ℝ, Integrable ((Set.Ioc a b).indicator (fun _ : ℝ => C)) := fun a b C =>
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hIocEqMul : ∀ a b C : ℝ, a ≤ b → ∫ x, (Set.Ioc a b).indicator (fun _ : ℝ => C) x = (b - a) * C :=
    fun a b C hab => by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le hab, smul_eq_mul]
  have hpe : ∀ j, E.expInProof_12 j ≤ E.expInProof_12 j * Real.exp E.localResolutionData_2 := fun j => by
    have := mul_le_mul_of_nonneg_left hExpEqExpLog.le (hlowImpl j).le
    linarith
  have hgeImpl : ∀ j, E.expInProof_12 j * Real.exp E.localResolutionData_2 ≤ E.expInProof_12 (j + 1) := fun j => by
    rw [addEqExp_14]
    have h3 : 1 ≤ Real.exp E.g.η := by linarith [Real.add_one_le_exp E.g.η]
    have := mul_le_mul_of_nonneg_left h3 (mul_pos (hlowImpl j) (Real.exp_pos E.localResolutionData_2)).le
    linarith
  set S1 : ℝ → ℝ := fun μ => ∑ j ∈ G, (Set.Ioc (E.expInProof_12 j) (E.expInProof_12 j * Real.exp E.localResolutionData_2)).indicator
    (fun _ => (c F j : ℝ) * c τ (j + k * E.m₁)) μ with hS1
  set S2Impl : ℝ → ℝ := fun μ => ∑ j ∈ Bd, (Set.Ioc (E.expInProof_12 j) (E.expInProof_12 j * Real.exp E.localResolutionData_2)).indicator
    (fun _ => (n : ℝ) ^ 2) μ with hS2
  set NumberFieldIndepConditionCondition : ℝ → ℝ := fun μ => ∑ j ∈ Finset.range M,
    (Set.Ioc (E.expInProof_12 j * Real.exp E.localResolutionData_2) (E.expInProof_12 (j + 1))).indicator (fun _ => (n : ℝ) ^ 2) μ with frameInProof_2
  have hPowEqLeTrans_10 : ∀ μ, 0 ≤ S1 μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have hValueNonneg_28 : ∀ μ, 0 ≤ S2Impl μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have hPowLeA : ∀ μ, 0 ≤ NumberFieldIndepConditionCondition μ := fun μ => Finset.sum_nonneg fun j _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have hIntegrableEqIntegrableFinsetSum : Integrable S1 := integrable_finset_sum _ fun j _ => hind _ _ _
  have hIntegrableEqIntegrableFinsetSum_3 : Integrable S2Impl := integrable_finset_sum _ fun j _ => hind _ _ _
  have hIntegrableEqIntegrableFinsetSum_2 : Integrable NumberFieldIndepConditionCondition := integrable_finset_sum _ fun j _ => hind _ _ _
  have hptImpl : ∀ μ, 0 < μ → f μ ≤ S1 μ + S2Impl μ + NumberFieldIndepConditionCondition μ := by
    intro μ hμ
    by_cases hNeInProof : f μ = 0
    · rw [hNeInProof]; linarith [hPowEqLeTrans_10 μ, hValueNonneg_28 μ, hPowLeA μ]
    obtain ⟨hByIdentity_67, hValMul_4⟩ := hExpEqBy_52 μ hμ hNeInProof
    have hSmulNeZeroDistinct : μ ≤ X := by
      rw [← polynomialInProof_119] at hValMul_4
      exact le_of_mul_le_mul_left hValMul_4 coneInProof_46
    have hM0Impl : M ≠ 0 := by
      intro h0
      have : X = E.g.β := by rw [hX, h0, localResolutionDataEq]
      linarith
    have hex : ∃ i, μ ≤ E.expInProof_12 (i + 1) :=
      ⟨M - 1, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hM0Impl)]; exact hSmulNeZeroDistinct⟩
    have hj1 : μ ≤ E.expInProof_12 (Nat.find hex + 1) := Nat.find_spec hex
    have hj0 : E.expInProof_12 (Nat.find hex) < μ := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0, localResolutionDataEq]; exact hByIdentity_67
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [Nat.sub_add_cancel hpos] at this
        exact lt_of_not_ge this
    have hJLeM : Nat.find hex < M := by
      have := Nat.find_min' hex (show μ ≤ E.expInProof_12 (M - 1 + 1) by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hM0Impl)]; exact hSmulNeZeroDistinct)
      omega
    set j := Nat.find hex with hJInvEqPow
    have hRangeEqMemRange_2 : j ∈ Finset.range M := Finset.mem_range.2 hJLeM
    by_cases hinImpl : μ ≤ E.expInProof_12 j * Real.exp E.localResolutionData_2
    · have hI : μ ∈ Set.Ioc (E.expInProof_12 j) (E.expInProof_12 j * Real.exp E.localResolutionData_2) := ⟨hj0, hinImpl⟩
      by_cases hgd : indicatorNonneg F j ∧ indicatorNonneg τ (j + k * E.m₁)
      · have hMemFilterIdentity_4 : j ∈ G := Finset.mem_filter.2 ⟨hRangeEqMemRange_2, hgd⟩
        obtain ⟨hIndicatorNonneg_2, hIndicatorNonneg_3⟩ := hJLeK j hJLeM
        have e1 : g F (Real.log (a₀ / μ)) = c F j :=
          hgood F j hIndicatorNonneg_2 hgd.1 μ (by rw [iocIdentity_19]; exact hI)
        have hI' : (E.P : ℝ) ^ k * μ ∈ E.framePre_2 (j + k * E.m₁) := by
          rw [iocIdentity_19, addEqPow_16]
          exact ⟨mul_lt_mul_of_pos_left hj0 coneInProof_46, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hinImpl coneInProof_46.le⟩
        have e2 : g τ (Real.log (a₀ / μ) - k * Real.log E.P) = c τ (j + k * E.m₁) := by
          rw [hshift μ hμ]; exact hgood τ _ hIndicatorNonneg_3 hgd.2 _ hI'
        have hfμ : f μ = (c F j : ℝ) * c τ (j + k * E.m₁) := by
          simp only [hfdefImpl, e1, e2]; ring
        have hle : f μ ≤ S1 μ := by
          rw [hfμ, hS1]
          calc (c F j : ℝ) * c τ (j + k * E.m₁)
              = (Set.Ioc (E.expInProof_12 j) (E.expInProof_12 j * Real.exp E.localResolutionData_2)).indicator
                  (fun _ => (c F j : ℝ) * c τ (j + k * E.m₁)) μ := by rw [Set.indicator_of_mem hI]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.expInProof_12 i)
                  (E.expInProof_12 i * Real.exp E.localResolutionData_2)).indicator (fun _ => (c F i : ℝ) * c τ (i + k * E.m₁)) μ)
                (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) hMemFilterIdentity_4
        linarith [hValueNonneg_28 μ, hPowLeA μ]
      · have hValuationEqBy_6 : j ∈ Bd := Finset.mem_filter.2 ⟨hRangeEqMemRange_2, hgd⟩
        have hle : (n : ℝ) ^ 2 ≤ S2Impl μ := by
          rw [hS2]
          calc (n : ℝ) ^ 2 = (Set.Ioc (E.expInProof_12 j) (E.expInProof_12 j * Real.exp E.localResolutionData_2)).indicator
                  (fun _ => (n : ℝ) ^ 2) μ := by rw [Set.indicator_of_mem hI]
            _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.expInProof_12 i)
                  (E.expInProof_12 i * Real.exp E.localResolutionData_2)).indicator (fun _ => (n : ℝ) ^ 2) μ)
                (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) hValuationEqBy_6
        linarith [hfnImpl μ, hPowEqLeTrans_10 μ, hPowLeA μ]
    · have inlInProof_58 : μ ∈ Set.Ioc (E.expInProof_12 j * Real.exp E.localResolutionData_2) (E.expInProof_12 (j + 1)) := ⟨lt_of_not_ge hinImpl, hj1⟩
      have hle : (n : ℝ) ^ 2 ≤ NumberFieldIndepConditionCondition μ := by
        rw [frameInProof_2]
        calc (n : ℝ) ^ 2 = (Set.Ioc (E.expInProof_12 j * Real.exp E.localResolutionData_2) (E.expInProof_12 (j + 1))).indicator
                (fun _ => (n : ℝ) ^ 2) μ := by rw [Set.indicator_of_mem inlInProof_58]
          _ ≤ _ := Finset.single_le_sum (f := fun i => (Set.Ioc (E.expInProof_12 i * Real.exp E.localResolutionData_2)
                (E.expInProof_12 (i + 1))).indicator (fun _ => (n : ℝ) ^ 2) μ)
              (fun i _ => Set.indicator_nonneg (fun _ _ => by positivity) _) hRangeEqMemRange_2
      linarith [hfnImpl μ, hPowEqLeTrans_10 μ, hValueNonneg_28 μ]

  have rEqZero : ∀ μ, 0 ≤ f μ := fun μ => mul_nonneg (hg0 _ _) (hg0 _ _)
  have isIntegralInProof_185 : Integrable (fun μ => S1 μ + S2Impl μ + NumberFieldIndepConditionCondition μ) := (hIntegrableEqIntegrableFinsetSum.add hIntegrableEqIntegrableFinsetSum_3).add hIntegrableEqIntegrableFinsetSum_2
  have step1Impl : ∫ μ in Set.Ioi 0, f μ ≤ ∫ μ in Set.Ioi 0, (S1 μ + S2Impl μ + NumberFieldIndepConditionCondition μ) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => rEqZero μ) isIntegralInProof_185.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => hptImpl μ hμ)
  have step2Impl : ∫ μ in Set.Ioi 0, (S1 μ + S2Impl μ + NumberFieldIndepConditionCondition μ) ≤ ∫ μ, (S1 μ + S2Impl μ + NumberFieldIndepConditionCondition μ) :=
    setIntegral_le_integral isIntegralInProof_185
      (Filter.Eventually.of_forall fun μ => by
        show (0 : ℝ) ≤ S1 μ + S2Impl μ + NumberFieldIndepConditionCondition μ
        linarith [hPowEqLeTrans_10 μ, hValueNonneg_28 μ, hPowLeA μ])
  have hsplit : ∫ μ, (S1 μ + S2Impl μ + NumberFieldIndepConditionCondition μ) = (∫ μ, S1 μ) + (∫ μ, S2Impl μ) + ∫ μ, NumberFieldIndepConditionCondition μ := by
    have e1 := integral_add (hIntegrableEqIntegrableFinsetSum.add hIntegrableEqIntegrableFinsetSum_3) hIntegrableEqIntegrableFinsetSum_2
    have e2 := integral_add hIntegrableEqIntegrableFinsetSum hIntegrableEqIntegrableFinsetSum_3
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2]
  have hI1 : ∫ μ, S1 μ = ∑ j ∈ G, (E.expInProof_12 j * Real.exp E.localResolutionData_2 - E.expInProof_12 j) *
      ((c F j : ℝ) * c τ (j + k * E.m₁)) := by
    simp only [hS1]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => hIocEqMul _ _ _ (hpe j)
  have hI2 : ∫ μ, S2Impl μ = ∑ j ∈ Bd, (E.expInProof_12 j * Real.exp E.localResolutionData_2 - E.expInProof_12 j) * (n : ℝ) ^ 2 := by
    simp only [hS2]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => hIocEqMul _ _ _ (hpe j)
  have powIdentity_9 : ∫ μ, NumberFieldIndepConditionCondition μ = ∑ j ∈ Finset.range M,
      (E.expInProof_12 (j + 1) - E.expInProof_12 j * Real.exp E.localResolutionData_2) * (n : ℝ) ^ 2 := by
    simp only [frameInProof_2]
    rw [integral_finset_sum _ fun j _ => hind _ _ _]
    exact Finset.sum_congr rfl fun j _ => hIocEqMul _ _ _ (hgeImpl j)
  set subringInProof_5 := ∑ j ∈ Finset.range M, E.expInProof_12 j with hValuationIdentity_2
  have hRangeEqSumNonneg_2 : 0 ≤ subringInProof_5 := Finset.sum_nonneg fun j _ => (hlowImpl j).le
  have hExpIdentity_4 : (Real.exp E.localResolutionData_2 * Real.exp E.g.η - 1) * subringInProof_5 = X - E.g.β := expEqSub E M
  have hr : E.N₁ * E.g.η ≤ Real.exp E.localResolutionData_2 * Real.exp E.g.η - 1 := by
    rw [← Real.exp_add]
    have e : E.localResolutionData_2 + E.g.η = E.N₁ * E.g.η := by unfold LocalResolutionData.localResolutionData_2; ring
    have := Real.add_one_le_exp (E.localResolutionData_2 + E.g.η)
    linarith
  have hNS : (E.N₁ : ℝ) * E.g.η * subringInProof_5 ≤ X := by
    have := mul_le_mul_of_nonneg_right hr hRangeEqSumNonneg_2
    linarith
  have hSBound_7 : E.g.η * subringInProof_5 ≤ X / ((E.N₁ : ℝ) - 1) := by
    rw [le_div_iff₀ hN1]
    have h0 := mul_nonneg hη.le hRangeEqSumNonneg_2
    have e : E.g.η * subringInProof_5 * ((E.N₁ : ℝ) - 1) = (E.N₁ : ℝ) * E.g.η * subringInProof_5 - E.g.η * subringInProof_5 := by ring
    rw [e]
    linarith
  have hRexpEqBy : Real.exp E.localResolutionData_2 - 1 ≤ E.localResolutionData_2 + E.localResolutionData_2 ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := E.localResolutionData_2) (by rw [abs_of_pos hlen0]; exact hlen1)
    linarith [le_abs_self (Real.exp E.localResolutionData_2 - 1 - E.localResolutionData_2)]

  have coefficientNormInProof : ∑ j ∈ G, (E.expInProof_12 j * Real.exp E.localResolutionData_2 - E.expInProof_12 j) * ((c F j : ℝ) * c τ (j + k * E.m₁)) ≤
      ∑ j ∈ (Finset.range E.intermediateFieldAlgebraicClosure).filter (fun j => j + k * E.m₁ < E.intermediateFieldAlgebraicClosure),
        E.localResolutionData_2 * E.expInProof_12 j * (c F j : ℝ) * c τ (j + k * E.m₁) + (n : ℝ) ^ 2 * X * E.localResolutionData_2 := by
    have hper : ∀ j ∈ G, (E.expInProof_12 j * Real.exp E.localResolutionData_2 - E.expInProof_12 j) * ((c F j : ℝ) * c τ (j + k * E.m₁)) ≤
        E.localResolutionData_2 * E.expInProof_12 j * (c F j : ℝ) * c τ (j + k * E.m₁) + E.localResolutionData_2 ^ 2 * (n : ℝ) ^ 2 * E.expInProof_12 j := by
      intro j hj
      obtain ⟨h1, h2⟩ := rangeConst j hj
      have ha' := (hlowImpl j).le
      have hcc : (c F j : ℝ) * c τ (j + k * E.m₁) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) hn0Impl
      have hcc0 : 0 ≤ (c F j : ℝ) * c τ (j + k * E.m₁) := by positivity
      have q1Impl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRexpEqBy ha') hcc0
      have q2Impl := mul_le_mul_of_nonneg_left hcc (mul_nonneg (sq_nonneg E.localResolutionData_2) ha')
      linarith
    have hsub : G ⊆ (Finset.range E.intermediateFieldAlgebraicClosure).filter (fun j => j + k * E.m₁ < E.intermediateFieldAlgebraicClosure) := by
      intro j hj
      obtain ⟨hJLeM, -⟩ := Finset.mem_filter.1 hj
      obtain ⟨h1, h2⟩ := hJLeK j (Finset.mem_range.1 hJLeM)
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h2⟩
    have hs1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ =>
      mul_nonneg (mul_nonneg (mul_nonneg hlen0.le (hlowImpl j).le) (Nat.cast_nonneg (c F j)))
        (Nat.cast_nonneg (c τ (j + k * E.m₁))))
    have hs2Impl : ∑ j ∈ G, E.expInProof_12 j ≤ subringInProof_5 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => (hlowImpl j).le)
    have hEquivIdentity : E.localResolutionData_2 ^ 2 * subringInProof_5 ≤ E.localResolutionData_2 * X := by
      have a0 := mul_le_mul_of_nonneg_right hMulEqUnfold_2 hRangeEqSumNonneg_2
      have a1 := mul_le_mul_of_nonneg_left a0 hlen0.le
      have a2 := mul_le_mul_of_nonneg_left hNS hlen0.le
      linarith
    have b1Impl := mul_le_mul_of_nonneg_left hs2Impl (mul_nonneg (sq_nonneg E.localResolutionData_2) (sq_nonneg (n : ℝ)))
    have b2Impl := mul_le_mul_of_nonneg_left hEquivIdentity (sq_nonneg (n : ℝ))
    calc _ ≤ ∑ j ∈ G, (E.localResolutionData_2 * E.expInProof_12 j * (c F j : ℝ) * c τ (j + k * E.m₁) +
            E.localResolutionData_2 ^ 2 * (n : ℝ) ^ 2 * E.expInProof_12 j) := Finset.sum_le_sum hper
      _ = ∑ j ∈ G, E.localResolutionData_2 * E.expInProof_12 j * (c F j : ℝ) * c τ (j + k * E.m₁) +
            E.localResolutionData_2 ^ 2 * (n : ℝ) ^ 2 * ∑ j ∈ G, E.expInProof_12 j := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  have hT2Impl : ∑ j ∈ Bd, (E.expInProof_12 j * Real.exp E.localResolutionData_2 - E.expInProof_12 j) * (n : ℝ) ^ 2 ≤
      2 * J * (2 * E.localResolutionData_2 * X * (n : ℝ) ^ 2) := by
    have hq0Impl : 0 ≤ 2 * E.localResolutionData_2 * X * (n : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlen0.le) hClosedBallMembership.le) (sq_nonneg _)
    have hper : ∀ j ∈ Bd, (E.expInProof_12 j * Real.exp E.localResolutionData_2 - E.expInProof_12 j) * (n : ℝ) ^ 2 ≤
        2 * E.localResolutionData_2 * X * (n : ℝ) ^ 2 := by
      intro j hj
      have hJLeM := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      have hRatFuncEqHahnSeries : E.expInProof_12 j ≤ X := ltOrEqLe E hJLeM.le
      have q1Impl := mul_le_mul_of_nonneg_left hRexpEqBy (hlowImpl j).le
      have hsq : E.localResolutionData_2 ^ 2 ≤ E.localResolutionData_2 := by
        have := mul_le_mul_of_nonneg_left hlen1 hlen0.le
        linarith
      have q2Impl : E.expInProof_12 j * (E.localResolutionData_2 + E.localResolutionData_2 ^ 2) ≤ X * (2 * E.localResolutionData_2) :=
        mul_le_mul hRatFuncEqHahnSeries (by linarith) (add_nonneg hlen0.le (sq_nonneg _)) hClosedBallMembership.le
      have q3Impl : E.expInProof_12 j * Real.exp E.localResolutionData_2 - E.expInProof_12 j ≤ 2 * E.localResolutionData_2 * X := by linarith
      exact mul_le_mul_of_nonneg_right q3Impl (sq_nonneg _)
    calc _ ≤ ∑ _j ∈ Bd, 2 * E.localResolutionData_2 * X * (n : ℝ) ^ 2 := Finset.sum_le_sum hper
      _ = Bd.card * (2 * E.localResolutionData_2 * X * (n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCardEqBy_173 hq0Impl
  have coefficientNormMvPolynomial : ∑ j ∈ Finset.range M, (E.expInProof_12 (j + 1) - E.expInProof_12 j * Real.exp E.localResolutionData_2) * (n : ℝ) ^ 2 ≤
      (n : ℝ) ^ 2 * (X / ((E.N₁ : ℝ) - 1) + E.localResolutionData_2 * X) := by
    have hper : ∀ j ∈ Finset.range M, (E.expInProof_12 (j + 1) - E.expInProof_12 j * Real.exp E.localResolutionData_2) * (n : ℝ) ^ 2 ≤
        E.g.η * (Real.exp E.localResolutionData_2 * Real.exp E.g.η) * (n : ℝ) ^ 2 * E.expInProof_12 j := by
      intro j _
      have h4 : 0 < E.expInProof_12 j * Real.exp E.localResolutionData_2 := mul_pos (hlowImpl j) (Real.exp_pos _)
      have q := mul_le_mul_of_nonneg_left (expBound_140 E.g.η) h4.le
      have q' : E.expInProof_12 (j + 1) - E.expInProof_12 j * Real.exp E.localResolutionData_2 ≤
          E.g.η * (Real.exp E.localResolutionData_2 * Real.exp E.g.η) * E.expInProof_12 j := by
        rw [addEqExp_14]; linarith
      have := mul_le_mul_of_nonneg_right q' (sq_nonneg (n : ℝ))
      linarith
    have hsum : ∑ j ∈ Finset.range M, E.g.η * (Real.exp E.localResolutionData_2 * Real.exp E.g.η) * (n : ℝ) ^ 2 * E.expInProof_12 j =
        E.g.η * (Real.exp E.localResolutionData_2 * Real.exp E.g.η) * (n : ℝ) ^ 2 * subringInProof_5 := by
      rw [hValuationIdentity_2, Finset.mul_sum]
    have hrS : (Real.exp E.localResolutionData_2 * Real.exp E.g.η) * subringInProof_5 ≤ subringInProof_5 + X := by linarith
    have hSqrtBound_7 : E.g.η * X ≤ E.localResolutionData_2 * X := mul_le_mul_of_nonneg_right hlen hClosedBallMembership.le
    have c1 := mul_le_mul_of_nonneg_left hrS (mul_nonneg hη.le (sq_nonneg (n : ℝ)))
    have c2 := mul_le_mul_of_nonneg_left (add_le_add hSBound_7 hSqrtBound_7) (sq_nonneg (n : ℝ))
    calc _ ≤ _ := Finset.sum_le_sum hper
      _ = _ := hsum
      _ ≤ _ := by linarith
  have hq1Impl : 0 ≤ (n : ℝ) ^ 2 * X * E.localResolutionData_2 := mul_nonneg (mul_nonneg (sq_nonneg _) hClosedBallMembership.le) hlen0.le
  have hq2Impl : 0 ≤ (n : ℝ) ^ 2 * (X / ((E.N₁ : ℝ) - 1)) :=
    mul_nonneg (sq_nonneg _) (div_nonneg hClosedBallMembership.le hN1.le)
  have hq3 : X / ((E.N₁ : ℝ) - 1) = X * (1 / ((E.N₁ : ℝ) - 1)) := by ring
  calc ∫ μ in Set.Ioi 0, f μ ≤ ∫ μ, (S1 μ + S2Impl μ + NumberFieldIndepConditionCondition μ) := step1Impl.trans step2Impl
    _ = _ := by rw [hsplit, hI1, hI2, powIdentity_9]
    _ ≤ _ := by rw [hq3] at coefficientNormMvPolynomial hq2Impl; linarith

end ArtinLSeries.IoiMeasurableSetIoiTheory
