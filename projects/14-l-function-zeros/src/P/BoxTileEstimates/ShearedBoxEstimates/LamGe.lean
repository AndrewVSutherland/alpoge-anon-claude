module

public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.LocEqMeasure
public import P.BoxTileEstimates.ShearedBoxEstimates.SumIdentity
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModLeRangeIoi
public import P.BoxTileEstimates.ShearedBoxEstimates.LamIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.IntegralIccEqIntegralIocSetTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory

theorem logIdentity_205 {σ : Type} [Fintype σ] [DecidableEq σ] (Q N : σ → ℕ) [∀ α, NeZero (Q α)]
    [∀ α, NeZero (N α)] :
    Real.log (Fintype.card (Box Q × Box N)) = ∑ α, Real.log (Q α) + ∑ α, Real.log (N α) := by
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [ZMod.card]
  have hQ : ((∏ α, Q α : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun α _ => NeZero.ne (Q α))
  have hN : ((∏ α, N α : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun α _ => NeZero.ne (N α))
  rw [Nat.cast_mul, Real.log_mul hQ hN, Nat.cast_prod, Nat.cast_prod,
    Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α)),
    Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]

theorem logBound_668 {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ]
    [DecidableEq σ] {e : InjectiveElimCondition Pl rInProof_4 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {Hc : ℝ} (hC : PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q Hc) (α : σ) :
    Real.log (N α) ≤ Real.log (Q α) := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have inlInr : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
  exact Real.log_le_log inlInr (le_trans (le_mul_of_one_le_right inlInr.le (one_le_pow₀ coefficientNormInProof)) (hC.hLe_4 α))

theorem powLeLog_40 {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4]
    [Fintype σ] [DecidableEq σ] {e : InjectiveElimCondition Pl rInProof_4 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {Hc : ℝ} (hC : PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q Hc)
    (w : ZeroFreeHalfPlane.PairMemDomUpperData) {Γ : Type} {B' : MixedSampleSpace → Box Q} {Z : MixedSampleSpace → Box N} (hBZ : IsUniformLocal (pairVariables B' Z)) {V : MixedSampleSpace → Γ}
    (hV : IsDeterminedBy V (pairVariables B' Z)) : radius (entropyFiltration w.A.toGaussianGeometry V) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
  rw [radius_sq_entropyFiltration_eq_entropy (hBZ.1.rootSharpMordellConjecture hV)]
  refine ((logIdentityCardBoundLe hBZ.1 hV).trans_eq hBZ.H).trans ?_
  rw [logIdentity_205]
  have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => logBound_668 hC α
  linarith

theorem boxGt_3 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
      radius ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y (fun o => zMod_2 (B' o) (Z o))) ^ 2 ≤ rangeIoi_4 sc.n st + (sc.T ^ c₁)⁻¹ ∧
      radius ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y (pairVariables B' Z)) ^ 2 ≤
        2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * (sc.T ^ c₁)⁻¹ ∧
      radius (entropyFiltration w.A.toGaussianGeometry (pairVariables (submoduleZMod_36 e 0 Z) (submoduleZMod_36 e 0 B'))) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) ∧
      radius (entropyFiltration w.A.toGaussianGeometry (pairVariables (submoduleZMod_36 e 1 Z) (submoduleZMod_36 e 1 B'))) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
  obtain ⟨cF, hF⟩ := ArtinLSeries.BoxNeZeroTheory_2.zModLeRangeIoi (c₁ + 10)
  refine ⟨cF, ?_⟩
  intro c hc w sc g hR _ Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ Hc hC J u _ B' Z hBZ
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hp : sc.T ^ c₁ * sc.T ≤ sc.T ^ (c₁ + 10) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ coefficientNormInProof (by norm_num)) (by positivity)
  have hδ : (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 10))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    calc (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 10))⁻¹ ≤ sc.T * (sc.T ^ c₁ * sc.T)⁻¹ :=
          mul_le_mul hcard (inv_anti₀ (by positivity) hp) (by positivity) hT0Impl.le
      _ = (sc.T ^ c₁)⁻¹ := by rw [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hT0Impl.ne', mul_one]
  set matrixMorGt : ∀ α, FamImpl w (ZMod (Q α)) := fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl with hJInvIdentity
  set X : MixedSampleSpace → Box Q := fun o => zMod_2 (B' o) (Z o) with hDerivativeIdentity_3
  have hX : IsUniformLocal X := FamilyOperations.comapGt boxGtZMod (pairVariables B' Z) hBZ
  set Y : MixedSampleSpace → Box Q := fun o => e.mvPolynomialDvdAeval u (X o) with differentiableOnBall_3
  have hY : IsUniformLocal Y := FamilyOperations.comapGt (e.submoduleCondition_3 u) X hX
  have hU : ∀ α, IsUniformLocal fun o => Y o α := fun α => (iffCardSubmoduleIndep.mp hY).1 α
  have submoduleZMod_124 : (famBox e matrixMorGt u).Y X = ArtinLSeries.BoxNeZeroTheory_2.sumIdentity_5 (Finset.univ : Finset σ).toList (fun α => (matrixMorGt α).Y (fun o => Y o α)) := rfl
  have hsq : radius ((famBox e matrixMorGt u).Y X) ^ 2 = ∑ α, radius ((matrixMorGt α).Y (fun o => Y o α)) ^ 2 := by
    rw [submoduleZMod_124, ArtinLSeries.BoxNeZeroTheory_2.sumIdentityEqSum hY _ (fun α => (matrixMorGt α).mean _ (hU α)) (fun α => (matrixMorGt α).fix _ (hU α)) _
      (Finset.nodup_toList _), Finset.sum_map_toList]
  have h1 : radius ((famBox e matrixMorGt u).Y X) ^ 2 ≤ rangeIoi_4 sc.n st + (sc.T ^ c₁)⁻¹ := by
    rw [hsq]
    calc ∑ α, radius ((matrixMorGt α).Y (fun o => Y o α)) ^ 2
        ≤ ∑ α, (rangeIoi sc.n (st α) (st α) + (sc.T ^ (c₁ + 10))⁻¹) :=
          Finset.sum_le_sum fun α _ => hF c hc w sc g hR (J α) _ (hU α)
      _ = rangeIoi_4 sc.n st + Fintype.card σ * (sc.T ^ (c₁ + 10))⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      _ ≤ rangeIoi_4 sc.n st + (sc.T ^ c₁)⁻¹ := by linarith
  have hP : radius (entropyFiltration w.A.toGaussianGeometry B') ^ 2 = ∑ α, Real.log (Q α) :=
    ArtinLSeries.BoxTileEstimates.RevMeasureTheoryTheory.powEqLog_3 w B' Z hBZ
  have hMatrixNonneg_4 : (famBox_4 e matrixMorGt u N).Y (pairVariables B' Z) =
      (famBox e matrixMorGt u).Y X ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B' := rfl
  have h2 : radius ((famBox_4 e matrixMorGt u N).Y (pairVariables B' Z)) ^ 2 ≤
      2 * rangeIoi_4 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * (sc.T ^ c₁)⁻¹ := by
    rw [hMatrixNonneg_4, one_smul]
    have ha := RadialMetricAction.valueNonneg ((famBox e matrixMorGt u).Y X)
    have hb := RadialMetricAction.valueNonneg (entropyFiltration w.A.toGaussianGeometry B')
    have hle : radius ((famBox e matrixMorGt u).Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ≤
        radius ((famBox e matrixMorGt u).Y X) + radius (entropyFiltration w.A.toGaussianGeometry B') := by
      have h := distBound ((famBox e matrixMorGt u).Y X) (entropyFiltration w.A.toGaussianGeometry B') 0 0
      rw [boxEqTop] at h
      exact h
    have hs : radius ((famBox e matrixMorGt u).Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ^ 2 ≤
        (radius ((famBox e matrixMorGt u).Y X) + radius (entropyFiltration w.A.toGaussianGeometry B')) ^ 2 :=
      pow_le_pow_left₀ (RadialMetricAction.valueNonneg _) hle 2
    nlinarith [sq_nonneg (radius ((famBox e matrixMorGt u).Y X) - radius (entropyFiltration w.A.toGaussianGeometry B'))]
  have hfunImpl : ∀ v : ℤ, IsDeterminedBy (pairVariables (submoduleZMod_36 e v Z) (submoduleZMod_36 e v B')) (pairVariables B' Z) := fun v o o' h => by
    have hB : B' o = B' o' := congrArg Prod.fst h
    have hZImpl : Z o = Z o' := congrArg Prod.snd h
    show (submoduleZMod_36 e v Z o, submoduleZMod_36 e v B' o) = (submoduleZMod_36 e v Z o', submoduleZMod_36 e v B' o')
    unfold submoduleZMod_36
    rw [hB, hZImpl]
  exact ⟨h1, h2, powLeLog_40 hC w hBZ (hfunImpl 0), powLeLog_40 hC w hBZ (hfunImpl 1)⟩

theorem cardBound_112 {σ : Type} [Fintype σ] {n m : ℕ} {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, MeasurableCondition m (st α))
    (hle : ∀ α j μ, st α j μ ≤ 1) {lo hi : ℝ} (hlo : 0 < lo) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) : rangeIoi_4 n st ≤ Fintype.card σ * m := by
  have key1Impl : ∀ α j, ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ ≤ 1 := by
    intro α j
    set hi' := max lo hi with hLtOfLtOfLeIdentity_2
    have hLoLeHi_2 : lo ≤ hi' := le_max_left _ _
    have hg : Integrable ((Set.Icc lo hi').indicator fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
      exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi') =>
        (ne_of_gt (hlo.trans_le hμ.1))).integrableOn_Icc
    calc ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi').indicator (fun μ : ℝ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (st α j μ).2 (st α j μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : st α j μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (hlo.le.trans hx.1)) μ
            · have hs := hsupp α j μ h
              rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi' from ⟨hs.1, hs.2.trans (le_max_right _ _)⟩)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have ha1Impl : (st α j μ : ℝ) ≤ 1 := by exact_mod_cast hle α j μ
              have ha0 : (0 : ℝ) ≤ st α j μ := (st α j μ).2
              dsimp only
              rw [div_eq_mul_inv]
              calc (st α j μ : ℝ) * st α j μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log (hi' / lo) := by
          rw [setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_right.2 (show Set.Icc lo hi' ⊆ Set.Ioi 0 from fun x hx => hlo.trans_le hx.1),
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLoLeHi_2,
            integral_inv_of_pos hlo (hlo.trans_le hLoLeHi_2)]
      _ ≤ hi' / lo - 1 := Real.log_le_sub_one_of_pos (div_pos (hlo.trans_le hLoLeHi_2) hlo)
      _ ≤ 1 := by
          have memComplSingletonIff_6 : hi' ≤ 19 / 10 * lo := max_le (by linarith) hhi
          have : hi' / lo ≤ 19 / 10 := by rw [div_le_iff₀ hlo]; linarith
          linarith
  have key0Impl : ∀ α j, m ≤ j → ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ = 0 := by
    intro α j hj
    simp [(hst α).2.2.2 j hj]
  have hα : ∀ α, rangeIoi n (st α) (st α) ≤ m := by
    intro α
    unfold rangeIoi
    calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ
        ≤ ∑ j ∈ Finset.range n, (if j < m then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · exact key1Impl α j
          · rw [key0Impl α j (not_lt.1 h)]
      _ = (((Finset.range n).filter (· < m)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ m := by
          have : ((Finset.range n).filter (· < m)) ⊆ Finset.range m := fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2
          exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range m).le
  unfold rangeIoi_4
  calc ∑ α, rangeIoi n (st α) (st α) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ => hα α
    _ = Fintype.card σ * m := by simp [Finset.sum_const, nsmul_eq_mul]

theorem lamGe :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) → ∀ v : ℤ, (v = 0 ∨ v = 1) →
    ∀ lam : ℝ≥0,
      lam • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v Z) ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_36 e v B') =
          lam • entropyFiltration w.A.toGaussianGeometry (pairVariables (submoduleZMod_36 e v Z) (submoduleZMod_36 e v B')) ∧
        w.IsHomogeneousSubalgebraCondition (entropyFiltration w.A.toGaussianGeometry (pairVariables (submoduleZMod_36 e v Z) (submoduleZMod_36 e v B'))) (sc.G / 2) (sc.G ^ 20) (sc.G ^ 4)⁻¹ := by
  refine ⟨30, ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ Hc hC B' Z hBZ v _ lam
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hR.2.2.2.1
  have hPowEqLeSelfPow_16 : sc.T ^ 30 ≤ sc.G := by
    calc sc.T ^ 30 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hAddBound_15) c
      _ ≤ sc.G := hG
  obtain ⟨-, -, overIndep_2⟩ := indepIff.1 hBZ
  have hgV : IsDeterminedBy (submoduleZMod_36 e v Z) Z := fun o o' h => by
    show submoduleZMod_36 e v Z o = submoduleZMod_36 e v Z o'
    unfold submoduleZMod_36
    rw [h]
  have hgV' : IsDeterminedBy (submoduleZMod_36 e v B') B' := fun o o' h => by
    show submoduleZMod_36 e v B' o = submoduleZMod_36 e v B' o'
    unfold submoduleZMod_36
    rw [h]
  have hfVImpl : IsDeterminedBy (submoduleZMod_36 e v Z) (pairVariables B' Z) := fun o o' h => hgV o o' (congrArg Prod.snd h)
  have hHgVIdentity : IsDeterminedBy (submoduleZMod_36 e v B') (pairVariables B' Z) := fun o o' h => hgV' o o' (congrArg Prod.fst h)
  have hind : Indep (submoduleZMod_36 e v Z) (submoduleZMod_36 e v B') := overIndep_2.symm.mono hgV hgV'
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hNatDegreeEqBy_3 : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 / 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogBound_3 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T * (sc.T / 100) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ sc.T ^ 2 / 2 := by nlinarith
  have independentInProof_2 : H (pairVariables B' Z) ≤ sc.T ^ 2 := by
    rw [hBZ.H, logIdentity_205]
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => logBound_668 hC α
    linarith
  have hA := ArtinLSeries.BoxTileEstimates.DivInvEqMulInvLeOneOfOneLeTheory.lamIdentity_28 w (submoduleZMod_36 e v Z) (submoduleZMod_36 e v B') (hBZ.1.rootSharpMordellConjecture hfVImpl)
    (hBZ.1.rootSharpMordellConjecture hHgVIdentity) hind hT hPowEqLeSelfPow_16 ((logIdentityCardBoundLe hBZ.1 hfVImpl).trans independentInProof_2) ((logIdentityCardBoundLe hBZ.1 hHgVIdentity).trans independentInProof_2) 0
    (by simp only [NNReal.coe_zero]; exact pow_nonneg (by linarith [sc.maxBound]) 3)
  refine ⟨?_, hA.2⟩
  rw [(entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.toGaussianGeometry) hind).1, boxIdentity]

end ArtinLSeries.BoxTileEstimates.IntegralIccEqIntegralIocSetTheory
