module

public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition5

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField PowerSeries WeierstrassCurve

section Integral

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

private noncomputable def valuationInteger :
    (w.valuation K).integer⟦X⟧ →+* LaurentSeries K :=
  (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map (w.valuation K).integer.subtype)

private lemma hahnSeriesMemValuationInteger (y : K⟦X⟧) (hy : ∀ n, w.valuation K (coeff n y) ≤ 1) :
    HahnSeries.ofPowerSeries ℤ K y ∈ (valuationInteger w).range := by
  refine ⟨PowerSeries.mk fun n => ⟨coeff n y, hy n⟩, ?_⟩
  simp only [valuationInteger, RingHom.coe_comp, Function.comp_apply]
  congr 1
  ext n
  simp

private lemma fEqHahnSeries {f : LaurentSeries K}
    (hf : f ∈ (valuationInteger w).range) :
    ∃ G : K⟦X⟧, f = HahnSeries.ofPowerSeries ℤ K G ∧ ∀ n, w.valuation K (coeff n G) ≤ 1 := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨PowerSeries.map (w.valuation K).integer.subtype g, rfl, fun n => ?_⟩
  rw [coeff_map]
  exact (coeff n g).2

private lemma valuationIntegerMembership {g : (w.valuation K).integer⟦X⟧} (hg : IsUnit g) :
    (valuationInteger w g)⁻¹ ∈ (valuationInteger w).range := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨(u⁻¹ : (w.valuation K).integer⟦X⟧ˣ), ?_⟩
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, Units.mul_inv, map_one]

private lemma isUnitValuation (h6Impl : w.valuation K (6 : K) = 1) :
    IsUnit (1259712 : (w.valuation K).integer) := by
  have h : IsUnit (6 : (w.valuation K).integer) := by
    by_contra hn
    have e : ((6 : (w.valuation K).integer) : K) = 6 :=
      map_ofNat (w.valuation K).integer.subtype 6
    have := Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 hn
    rw [e, h6Impl] at this
    exact lt_irrefl _ this
  have h23 : (6 : (w.valuation K).integer) = 2 * 3 := by norm_num
  rw [h23, IsUnit.mul_iff] at h
  have : (1259712 : (w.valuation K).integer) = 2 ^ 6 * 3 ^ 9 := by norm_num
  rw [this]
  exact (h.1.pow 6).mul (h.2.pow 9)

private lemma hahnSeriesMemValuationInteger_2 (j₀ : ℤ) (h6Impl : w.valuation K (6 : K) = 1) :
    (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ⁻¹ ∈ (valuationInteger w).range := by
  have ht : (HahnSeries.single 1 1 : LaurentSeries K) = valuationInteger w X := by
    simp [valuationInteger, HahnSeries.ofPowerSeries_X]
  have hc := isUnitValuation w h6Impl
  by_cases hj : j₀ = 1728
  · have hΔ : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ =
        valuationInteger w (1259712 * (1 - X ^ 2)) := by
      simp only [weierstrassCurve_2, hj, ↓reduceIte, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ht, map_mul, map_sub,
        map_pow, map_one, map_ofNat]
      ring
    rw [hΔ]
    refine valuationIntegerMembership w ?_
    rw [isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using hc
  · have hΔ : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ =
        valuationInteger w (1259712 * (X ^ 3 - 1)) := by
      simp only [weierstrassCurve_2, hj, ↓reduceIte, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ht, map_mul, map_sub,
        map_pow, map_one, map_ofNat]
      ring
    rw [hΔ]
    refine valuationIntegerMembership w ?_
    rw [isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using hc.neg

private lemma hahnSeriesMemValuationInteger_3 (j₀ : ℤ) :
    (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).c₄ ∈ (valuationInteger w).range ∧
    (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₂ ∈ (valuationInteger w).range ∧
    (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₄ ∈ (valuationInteger w).range ∧
    (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₆ ∈ (valuationInteger w).range := by
  have ht : (HahnSeries.single 1 1 : LaurentSeries K) ∈ (valuationInteger w).range :=
    ⟨X, by simp [valuationInteger, HahnSeries.ofPowerSeries_X]⟩
  have h₄ :
      (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₄ ∈ (valuationInteger w).range := by
    unfold weierstrassCurve_2; split_ifs <;> simp only <;>
      first | exact neg_mem (ofNat_mem _ _) | exact mul_mem (neg_mem (ofNat_mem _ _)) ht
  have h₆ :
      (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₆ ∈ (valuationInteger w).range := by
    unfold weierstrassCurve_2; split_ifs <;> simp only <;>
      first | exact neg_mem (ofNat_mem _ _) | exact mul_mem (neg_mem (ofNat_mem _ _)) ht
  have h₁ : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₁ = 0 := by
    unfold weierstrassCurve_2; split_ifs <;> rfl
  have h₂ : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₂ = 0 := by
    unfold weierstrassCurve_2; split_ifs <;> rfl
  have h₃ : (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₃ = 0 := by
    unfold weierstrassCurve_2; split_ifs <;> rfl
  have hb₂ :
      (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₂ ∈ (valuationInteger w).range := by
    rw [WeierstrassCurve.b₂, h₁, h₂]; simp
  have hNormLtOne :
      (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₄ ∈ (valuationInteger w).range := by
    rw [WeierstrassCurve.b₄, h₁, h₃]
    exact add_mem (mul_mem (ofNat_mem _ _) h₄) (by simp)
  have hNormLtOne_2 :
      (weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₆ ∈ (valuationInteger w).range := by
    rw [WeierstrassCurve.b₆, h₃]
    exact add_mem (by simp) (mul_mem (ofNat_mem _ _) h₆)
  refine ⟨?_, hb₂, hNormLtOne, hNormLtOne_2⟩
  rw [WeierstrassCurve.c₄]
  exact sub_mem (pow_mem hb₂ 2) (mul_mem (ofNat_mem _ _) hNormLtOne)

end Integral

theorem hahnSeriesSingle_3 : NumberFieldHeightOneSpectrum_88 := by
  classical
  intro K _ _ w j₀ p T _ _ h6Impl hx
  have hZModEqInvMul := hahnSeriesMemValuationInteger_2 w j₀ h6Impl
  obtain ⟨hc₄, hb₂, hNormLtOne, hNormLtOne_2⟩ := hahnSeriesMemValuationInteger_3 w j₀
  generalize weierstrassCurve_2 j₀ (HahnSeries.single 1 1 : LaurentSeries K) = W at *
  have hk : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 ∈ (valuationInteger w).range := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨y, hy, hyw⟩ := hx k (by omega) hk.2
    rw [hy]
    exact hahnSeriesMemValuationInteger w y hyw
  apply fEqHahnSeries
  have hN : W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) ∈ (valuationInteger w).range := by
    refine add_mem hc₄ (mul_mem (ofNat_mem _ _) (sum_mem fun k hk' => ?_))
    have := hk k hk'
    exact add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem this 2)) (mul_mem hb₂ this)) hNormLtOne
  have hP : ∏ k ∈ Finset.Ico 1 p, twoCubic W ((k • T).xRep 0) ∈ (valuationInteger w).range := by
    refine prod_mem fun k hk' => ?_
    have := hk k hk'
    unfold twoCubic
    exact add_mem (add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem this 3))
      (mul_mem hb₂ (pow_mem this 2))) (mul_mem (mul_mem (ofNat_mem _ _) hNormLtOne) this)) hNormLtOne_2
  rw [icoXRep, icoTwoCubic, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  exact mul_mem (mul_mem (pow_mem hN 3) (mul_mem (pow_mem hP 2) (pow_mem hZModEqInvMul _))) hZModEqInvMul

end Corollaries
