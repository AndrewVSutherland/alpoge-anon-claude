module
public import P.BoxTileEstimates.ShearedBoxEstimates.ExistsNeZeroInjective2
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModLeErr
public import P.RationalPointApproximation.FamilyOperations.PowBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

set_option maxHeartbeats 800000 in
theorem logBound_206 (hS : NeZeroMeasurableConditionCondition) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) → sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : MixedSampleSpace → Box N), IsUniformLocal Z →
    ∀ D : BinaryForms.Data w.A.M k, (∀ u, D.g u = zMod_9 (ν u)) →
      (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      ∀ p : ℚ × ℚ, p ≠ 0 →
        radius (D.saturatedFiltration.fiber p) ^ 2 ≤ (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * rangeIoi_4 sc.n st - 2 * k * σ' * rangeIoi_10 e sc.n st +
          Θ ^ c * Fintype.card σ * (hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
            k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨cUImpl, hU⟩ := existsNeZeroInjective_5 hS 1
  obtain ⟨algebraMapInProof, hL⟩ := ArtinLSeries.BoxTileEstimates.RevMeasureTheoryTheory.powLeCoeffCondition hS 1
  refine ⟨cUImpl + algebraMapInProof + 20, fun c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H hsetImpl lo hi hsupp
    hHiLeMul hlh Θ hMBound_6 hQ logInProof_151 logInProof_149 J k ν hν hk3 hkT realInProof_57 realInProof_32 σ' hσ1 realInProof_65 hsuppInProof hΛ Z hZImpl D hCastSuccIdentity hRMembership hDz p hp => ?_⟩
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hEquivMapDomain : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have algebraMapInProof_146 : (0 : ℝ) < σ' := by linarith
  have hNegNeZeroDistinct : (0 : ℝ≥0) < σ' := by exact_mod_cast algebraMapInProof_146
  have hAddEqHk : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hk0Impl : (0 : ℝ) < k := by linarith
  have hlo : 0 < lo := by linarith
  have hHiNonneg : 0 ≤ hi := by linarith
  obtain ⟨hTBound_3, hNBound_8⟩ := DivLtDivOfPosRightSqrtOneTheory.coefficientNormLeTransLe (c := c) (by omega) hR logInProof_149 logInProof_151
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hPl : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (show Fintype.card Pl ≤ Fintype.card σ by omega)
  obtain ⟨-, hSqrtEqBy_2⟩ := cardNonneg_5 sc.n st hlo hsupp hHiLeMul hsetImpl.le_one
  have torsionPoints := cardBound_115 e sc.n st hlo hHiNonneg hsupp hsetImpl.le_one
  obtain ⟨hR1, hR2Impl⟩ := hRMembership ⟨0, by omega⟩
  set R : ℕ := D.R ⟨0, by omega⟩
  have mvPolynomialInProof_45 : sc.G ^ 5 ≤ (R : ℝ) / σ' := by
    rw [le_div_iff₀ algebraMapInProof_146]
    linarith [mul_comm (sc.G ^ 5) (σ' : ℝ)]
  set z := fun v : Fin k => subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) N
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have hHomogeneousEqConst : (σ' : ℝ) * (sc.T ^ 1)⁻¹ = σ' / sc.T := by rw [pow_one, div_eq_mul_inv]
  have hlab : ∀ v, dist (BinaryForms.roundedTruncation R (σ' • (z v).Y Z)) (σ' • (z v).Y Z) ≤ 2 * (σ' / sc.T) + 1 := by
    intro v
    obtain ⟨x, hx, hxd⟩ :=
      (hL c (by omega) w sc g hR hG e st m l L q₀ N Q H hsetImpl J (ν v) (realInProof_57 v) _ mvPolynomialInProof_45).2 Z hZImpl
    have h := DivLtDivOfPosRightSqrtOneTheory.distLeOne hNegNeZeroDistinct hx hxd
    rw [hHomogeneousEqConst] at h
    exact h
  have hCardLeFinrank : ∀ v, (σ' • (z v).Y Z).firstMoment = 0 := fun v => by
    rw [L2Filtration.mulIdentity_2, (z v).mean Z hZImpl, mul_zero]
  set D' : BinaryForms.Data w.A.M k := FamilyOperations.supportMonomialData_2 hν σ' R z Z with hD'
  have hz' : ∀ v, D'.z v = BinaryForms.roundedTruncation R (σ' • (z v).Y Z) := fun v => rfl
  have hg : D.g = D'.g := by
    funext v
    rw [hCastSuccIdentity v]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hD', FamilyOperations.supportMonomialData_2, supportMonomialData, FamilyOperations.matrixInProof_13, zMod_9, intMatrixCast]
  set q0 : ℚ × ℚ := (((0 : ℤ) : ℚ), ((1 : ℤ) : ℚ)) with pNat_4
  have hq0Impl : q0 ≠ 0 := by simp [pNat_4]
  have hDistEqBy_39 : ∀ v, dist (D.z v) (D'.z v) ≤ 3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T) := by
    intro v
    have h1 : dist (D.z v) (σ' • (z v).Y Z) ≤ 2 + σ' / sc.T ^ 2 := hDz v
    have h2 : dist (σ' • (z v).Y Z) (D'.z v) ≤ 2 * (σ' / sc.T) + 1 := by
      rw [dist_comm, hz' v]
      exact hlab v
    linarith [dist_triangle (D.z v) (σ' • (z v).Y Z) (D'.z v)]
  have hdist : dist (D.saturatedFiltration.fiber q0) (D'.saturatedFiltration.fiber q0) ≤ k * (3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T)) := by
    calc dist (D.saturatedFiltration.fiber q0) (D'.saturatedFiltration.fiber q0) ≤ ∑ v, dist (D.z v) (D'.z v) := BinaryForms.distBound_11 D D' hg q0 hq0Impl
      _ ≤ ∑ _v : Fin k, (3 + (σ' : ℝ) / sc.T ^ 2 + 2 * (σ' / sc.T)) :=
          Finset.sum_le_sum fun v _ => hDistEqBy_39 v
      _ = k * (3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hAddEqBy_184 : |(D'.saturatedFiltration.fiber q0).firstMoment| ≤ k * (2 * (σ' / sc.T) + 1) := by
    rw [D'.sumIdentity_3 hq0Impl]
    calc |∑ v, (D'.z v).firstMoment| ≤ ∑ v, |(D'.z v).firstMoment| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 * ((σ' : ℝ) / sc.T) + 1) := Finset.sum_le_sum fun v _ => by
          have h := L2Filtration.subLeDist_2 hm (D'.z v) (σ' • (z v).Y Z)
          rw [hCardLeFinrank v, sub_zero] at h
          have h2 := hlab v
          rw [← hz' v] at h2
          linarith
      _ = k * (2 * (σ' / sc.T) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hptImpl : FamilyOperations.GcdCondition ν (0, 1) := ⟨by simp, fun v => by simpa using realInProof_32 v⟩
  have hInjBound := hU c (by omega) w sc g hR hG e st m l L q₀ N Q H hsetImpl lo hi hsupp hHiLeMul hlh J ν hν hk3 hkT realInProof_57
    σ' hσ1 realInProof_65 hsuppInProof hΛ R hR1 hR2Impl 0 hptImpl (by norm_num; linarith [hsetImpl.oneBound_4]) Θ hQ Z hZImpl
  set a := radius ((FamilyOperations.aevalEqAlgebraMap hν (0, 1) σ' R z).Y Z) with mvPowerSeriesSlice
  have ha0 : 0 ≤ a := valueNonneg _
  have hMatrixIdentity_3 : (k : ℝ) ≠ 0 := hk0Impl.ne'
  have hHahnSeriesDistinct : (σ' : ℝ) ≠ 0 := algebraMapInProof_146.ne'
  have hctr : radius (D'.saturatedFiltration.fiber q0).shiftByNegFirstMoment = (k : ℝ) * σ' * a := by
    have hY : (FamilyOperations.aevalEqAlgebraMap hν (0, 1) σ' R z).Y Z = ((k : ℝ≥0) * σ')⁻¹ • (D'.saturatedFiltration.fiber q0).shiftByNegFirstMoment := rfl
    rw [mvPowerSeriesSlice, hY, RadialMetricAction.valuationIdentity_3]
    push_cast
    field_simp
  set s := √(σ' : ℝ) with hs_defImpl
  have hss : (σ' : ℝ) = s * s := (Real.mul_self_sqrt algebraMapInProof_146.le).symm
  have hs1 : 1 ≤ s := by rw [hs_defImpl]; exact Real.one_le_sqrt.mpr hEquivMapDomain
  have hs0 : 0 < s := by linarith
  have hPowLeRangeIoi : a ^ 2 ≤ rangeIoi_4 sc.n st - 2 * rangeIoi_10 e sc.n st / (k * σ') +
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
      c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / s + (sc.T ^ 1)⁻¹ := hInjBound
  have infinitePlaceInProof_44 : ((k : ℝ) * σ' * a) ^ 2 ≤ (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * rangeIoi_4 sc.n st - 2 * k * σ' * rangeIoi_10 e sc.n st +
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 +
      c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) * ((k : ℝ) ^ 2 * σ' * s) + (k : ℝ) ^ 2 * σ' * (σ' / sc.T) := by
    have h := mul_le_mul_of_nonneg_left hPowLeRangeIoi (sq_nonneg ((k : ℝ) * σ'))
    have hE : ((k : ℝ) * σ') ^ 2 * (rangeIoi_4 sc.n st - 2 * rangeIoi_10 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / s + (sc.T ^ 1)⁻¹) =
        (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * rangeIoi_4 sc.n st - 2 * k * σ' * rangeIoi_10 e sc.n st +
        2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 +
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) * ((k : ℝ) ^ 2 * σ' * s) + (k : ℝ) ^ 2 * σ' * (σ' / sc.T) := by
      rw [pow_one, hss]
      field_simp
    calc ((k : ℝ) * σ' * a) ^ 2 = ((k : ℝ) * σ') ^ 2 * a ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := hE
  have hFeqImpl : radius (D.saturatedFiltration.fiber p) = radius (D.saturatedFiltration.fiber q0) := by
    rw [D.saturatedFiltration.oneMulSqrtSqEq hp, D.saturatedFiltration.oneMulSqrtSqEq hq0Impl]
  have hA : radius (D'.saturatedFiltration.fiber q0) ≤ k * σ' * a + k * (2 * (σ' / sc.T) + 1) := by
    have h := L2Filtration.powIdentity_3 hm (D'.saturatedFiltration.fiber q0)
    rw [hctr] at h
    have h1 : (D'.saturatedFiltration.fiber q0).firstMoment ^ 2 ≤ (k * (2 * (σ' / sc.T) + 1)) ^ 2 :=
      sq_le_sq.mpr (hAddEqBy_184.trans (le_abs_self _))
    have hx : 0 ≤ (k : ℝ) * σ' * a := by positivity
    have hy : 0 ≤ (k : ℝ) * (2 * (σ' / sc.T) + 1) := by positivity
    apply DivLtDivOfPosRightSqrtOneTheory.xLeY_4 (by positivity)
    linarith [mul_nonneg hx hy]
  have hF : radius (D.saturatedFiltration.fiber p) ≤ k * σ' * a + k * (4 + 5 * (σ' / sc.T)) := by
    have h := dist_triangle (D.saturatedFiltration.fiber q0) (D'.saturatedFiltration.fiber q0) 0
    have e1 : radius (D.saturatedFiltration.fiber q0) = dist (D.saturatedFiltration.fiber q0) 0 := rfl
    have e2 : radius (D'.saturatedFiltration.fiber q0) = dist (D'.saturatedFiltration.fiber q0) 0 := rfl
    have hTT : (σ' : ℝ) / sc.T ^ 2 ≤ σ' / sc.T :=
      div_le_div_of_nonneg_left algebraMapInProof_146.le hT0Impl (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left hTT hk0Impl.le]
  have hL0Impl : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hL1Impl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hSBound_9 : s ≤ (σ' : ℝ) := by rw [hss]; nlinarith
  have hab := DivLtDivOfPosRightSqrtOneTheory.aLeMatrix hAddEqHk hEquivMapDomain hs0.le hSBound_9 coefficientNormInProof hM1 hPl (Nat.cast_nonneg _) hNBound_8 (Nat.cast_nonneg _) hTBound_3 hc0
    hL0Impl hL1Impl hSqrtEqBy_2 torsionPoints hHiNonneg hsuppInProof ha0 infinitePlaceInProof_44
  have hfin := DivLtDivOfPosRightSqrtOneTheory.powBoundInProof_783 hk0Impl.le hss hs1 coefficientNormInProof hM1 hPl (Nat.cast_nonneg _) hNBound_8 (Nat.cast_nonneg _) hTBound_3 hc0 hL0Impl hL1Impl
    rfl (DivLtDivOfPosRightSqrtOneTheory.addLePow_104 (by omega) hTBound_3) (valueNonneg _) hF hab infinitePlaceInProof_44
  have hrp : (σ' : ℝ) ^ ((3 : ℝ) / 2) = σ' * s := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add algebraMapInProof_146, Real.rpow_one, hs_defImpl,
      Real.sqrt_eq_rpow]
  rw [hrp]
  calc radius (D.saturatedFiltration.fiber p) ^ 2 ≤ _ := hfin
    _ = _ := by ring

end ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory
