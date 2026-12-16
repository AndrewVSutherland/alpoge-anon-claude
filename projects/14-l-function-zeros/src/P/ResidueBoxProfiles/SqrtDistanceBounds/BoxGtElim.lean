module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.DivEqMulOneDivSetIntegralNonnegTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem famLeCard_3 {q : ℕ} [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, NeZeroFamZModCellData w sc q (a x))
    (hζ : ∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) (X : MixedSampleSpace → σ → ZMod q) (hX : IsUniformLocal X) :
    radius ((FamImpl.productSubmodules fun x => (ζ x).toFamImpl).Y X) ^ 2 ≤
      ∑ x, rangeIoi sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
  have hX' : IsUniformLocal fun o (x : σ) => (fun x o => X o x) x o := hX
  obtain ⟨hu, hI⟩ := iffCardSubmoduleIndep.1 hX'
  have hreg := (zMod_8 (A := w.A) hI (x := fun x => (ζ x).Y fun o => X o x)
    (y := fun x => (ζ x).Y fun o => X o x) (fun x => ⟨(ζ x).mean _ (hu x), (ζ x).fix _ (hu x)⟩)
    (fun x => ⟨(ζ x).mean _ (hu x), (ζ x).fix _ (hu x)⟩)).2.1
  have hY : (FamImpl.productSubmodules fun x => (ζ x).toFamImpl).Y X = boxSum Finset.univ fun x => (ζ x).Y fun o => X o x := rfl
  rw [hY, hreg]
  have hc : (Fintype.card σ : ℝ) / sc.T = ∑ _x : σ, 1 / sc.T := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  rw [hc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := (hζ x).powEqFinrank _ (hu x)
  linarith [le_abs_self (radius ((ζ x).Y fun o => X o x) ^ 2 - rangeIoi sc.n (a x) (a x))]

theorem setoidLeCard {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q q' : ℕ} [NeZero q]
    [NeZero q'] {a : SubringOrderExponentTestData Φ β r → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, NeZeroFamZModCellData w sc q (a x)) (hζ : ∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x))
    (v : SpecAlgebraicClosureCarrier) (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q') (hZImpl : IsUniformLocal Z) :
    radius ((setoidInProof v q' (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)).Y Z) ^ 2 ≤
      ∑ x, rangeIoi sc.n (a x) (a x) + (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) / sc.T := by
  set S := ∑ x, rangeIoi sc.n (a x) (a x) + (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) / sc.T
  set ρ : ℝ≥0 := (artinLSeriesCutOutInWeight_2 β r : ℝ≥0)
  set Y := FamImpl.productSubmodules fun x => (ζ x).toFamImpl
  have hS : 0 ≤ S := by
    have hpos : ∀ X : MixedSampleSpace → SubringOrderExponentTestData Φ β r → ZMod q, IsUniformLocal X → 0 ≤ S := fun X hX =>
      le_trans (sq_nonneg _) (famLeCard_3 ζ hζ X hX)
    by_cases h : ∃ X : MixedSampleSpace → SubringOrderExponentTestData Φ β r → ZMod q, IsUniformLocal X
    · obtain ⟨X, hX⟩ := h
      exact hpos X hX
    · have hsum : 0 ≤ ∑ x, rangeIoi sc.n (a x) (a x) := Finset.sum_nonneg fun x _ => by
        unfold rangeIoi
        refine Finset.sum_nonneg fun m _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
        have : (0 : ℝ) < μ := hμ
        positivity
      have hT : 0 ≤ (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) / sc.T := by
        have := sc.tEqLeSelfPowLe
        positivity
      linarith
  have hF : submoduleInProof_46 (FamImpl.smul ρ Y) ≤ ρ * Real.sqrt S := by
    unfold submoduleInProof_46
    split_ifs with h
    · change radius (ρ • Y.Y h.choose) ≤ _
      rw [valuationIdentity_3]
      refine mul_le_mul_of_nonneg_left ?_ ρ.2
      rw [← Real.sqrt_sq (valueNonneg _)]
      exact Real.sqrt_le_sqrt (famLeCard_3 ζ hζ _ h.choose_spec)
    · positivity
  have hE : radius ((ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => q') v (2 * r : ℝ≥0) (FamImpl.smul ρ Y)).Y Z) ≤ ρ * Real.sqrt S := by
    rw [← submoduleIdentity_5 _ Z hZImpl]
    exact (ShiftedCoefficientFamilies.submoduleBound_13 _ _ _).trans hF
  have hL : radius ((setoidInProof v q' Y).Y Z) ≤ Real.sqrt S := by
    change radius (ρ⁻¹ • _) ≤ _
    rw [valuationIdentity_3]
    by_cases hρ : ρ = 0
    · rw [hρ]
      simp
    · calc ((ρ⁻¹ : ℝ≥0) : ℝ) * radius ((ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : SubringOrderExponentTestData Φ β r => q') v (2 * r : ℝ≥0) (FamImpl.smul ρ Y)).Y Z)
          ≤ ((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ * Real.sqrt S) := mul_le_mul_of_nonneg_left hE (ρ⁻¹).2
        _ = Real.sqrt S := by
          rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  calc radius ((setoidInProof v q' Y).Y Z) ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (valueNonneg _) hL 2
    _ = S := Real.sq_sqrt hS

theorem powBoundInProof_1182 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) : 1 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 := by
  have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h0 : (0 : ℝ) ≤ sc.T := by linarith
  unfold ResidueFamilyEstimates.oneInProof
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem boxGtElim : ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {q elimInProof_9 : ℕ} [NeZero q] [NeZero elimInProof_9] {a : SubringOrderExponentTestData Φ β r → ℕ → ℝ → ℝ≥0},
    ResidueFamilyEstimates.TendstoNhdsCondition sc → (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ ζ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q (a x), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) →
      ∀ (v : SpecAlgebraicClosureCarrier) (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9), IsUniformLocal Z →
        radius ((setoidInProof v elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)).Y Z) ^ 2 ≤
          ∑ x, ZeroFreeHalfPlane.rangeIoi sc.n (a x) (a x) + C * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by
  refine ⟨1, ?_⟩
  intro w sc β r Φ _ _ q elimInProof_9 _ _ a hT _ ζ hζ v Z hZImpl
  have h := setoidLeCard ζ hζ v Z hZImpl
  have hc : (0 : ℝ) ≤ (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := Nat.cast_nonneg _
  have he : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) / sc.T ≤ 1 * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by
    rw [div_eq_mul_one_div, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (powBoundInProof_1182 hT) hc
  linarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.DivEqMulOneDivSetIntegralNonnegTheory
