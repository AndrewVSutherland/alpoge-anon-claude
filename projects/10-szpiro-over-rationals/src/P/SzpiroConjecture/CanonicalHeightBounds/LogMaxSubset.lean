module
public import P.SzpiroConjecture.CanonicalHeightBounds.CorollariesCondition2
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Northcott

namespace Corollaries

open Real Filter Topology WeierstrassCurve

private lemma logMaxNonneg_4 (A B : ℤ) : 0 ≤ logCurveHeight A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma valueNonneg_170 (hL : TendstoNaiveHeightCondition) {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0)
    (P : ShortWeierstrassPoint A B) : 0 ≤ filterLimUnder P :=
  ge_of_tendsto (hL A B hΔ P) (Eventually.of_forall fun m ↦ div_nonneg
    (by rw [Affine.Point.naiveHeight_eq_logHeight]; exact Height.logHeight_nonneg _)
    (by positivity))

private lemma logMaxStrictBound (J₀ : ℝ) : {p : ℤ × ℤ | logCurveHeight p.1 p.2 < J₀}.Finite := by
  set N : ℤ := ⌈exp J₀⌉
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  rintro ⟨a, b⟩ hab
  replace hab : logCurveHeight a b < J₀ := hab
  have hmax : max (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) 2 < exp J₀ :=
    (Real.log_lt_iff_lt_exp (by positivity)).mp hab
  have hN : exp J₀ ≤ (N : ℝ) := Int.le_ceil _
  have ha : |(a : ℝ)| ≤ |(a : ℝ)| ^ 3 := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · exact le_self_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h) (by norm_num)
  have hb : |(b : ℝ)| ≤ (b : ℝ) ^ 2 := by
    rw [← sq_abs]
    rcases eq_or_ne b 0 with rfl | h
    · simp
    · exact le_self_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h) (by norm_num)
  have ha' : |(a : ℝ)| ≤ N :=
    (ha.trans ((le_max_left _ _).trans (le_max_left _ _))).trans (hmax.le.trans hN)
  have hb' : |(b : ℝ)| ≤ N :=
    (hb.trans ((le_max_right _ _).trans (le_max_left _ _))).trans (hmax.le.trans hN)
  rw [← Int.cast_abs] at ha' hb'
  simp only [Set.mem_prod, Set.mem_Icc]
  exact ⟨abs_le.mp (by exact_mod_cast ha'), abs_le.mp (by exact_mod_cast hb')⟩

private lemma isOfFinAddOrderInProof_4 (hL : TendstoNaiveHeightCondition) (hC : NaiveHeightLogMaxCondition)
    (hZImpl : IsOfFinAddOrderCondition) {A B : ℤ} (hΔ : negCubicDiscr A B ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P : ShortWeierstrassPoint A B, ¬ IsOfFinAddOrder P → ε ≤ filterLimUnder P := by
  obtain ⟨C, hClosureMembership⟩ := hC
  let S : Set (ShortWeierstrassPoint A B) := {P | ¬ IsOfFinAddOrder P ∧ filterLimUnder P ≤ 1}
  have hS : S.Finite :=
    (Affine.finite_naiveHeight_le (shortWeierstrass A B).toAffine (1 + C * logCurveHeight A B)).subset
      fun P hP ↦ by
        have := (abs_le.mp (hClosureMembership A B hΔ P)).1
        show P.naiveHeight ≤ 1 + C * logCurveHeight A B
        linarith [hP.2]
  have hpos : ∀ P ∈ S, 0 < filterLimUnder P := fun P hP ↦
    (valueNonneg_170 hL hΔ P).lt_of_ne fun h ↦ hP.1 ((hZImpl A B hΔ P).mp h.symm)
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 := nhdsWithin_le_nhds (eventually_le_nhds one_pos)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P ∈ S, ε ≤ filterLimUnder P :=
    hS.eventually_all.2 fun P hP ↦ nhdsWithin_le_nhds (eventually_le_nhds (hpos P hP))
  filter_upwards [h1, h2] with ε hSubMemPow hε2 P hP
  by_cases h : filterLimUnder P ≤ 1
  · exact hε2 P ⟨hP, h⟩
  · linarith [not_le.mp h]

public theorem logMaxSubset : CorollariesCondition_422 := by
  intro hL hC hZImpl cardCondition_62
  obtain ⟨c₁, J₀, hc₁, expInProof_151⟩ := cardCondition_62
  let I : Set (ℤ × ℤ) := {p | negCubicDiscr p.1 p.2 ≠ 0 ∧ logCurveHeight p.1 p.2 < J₀}
  have hI : I.Finite := (logMaxStrictBound J₀).subset fun p hp ↦ hp.2
  have logHeightLeFinrank : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ I, ∀ P : ShortWeierstrassPoint p.1 p.2,
      ¬ IsOfFinAddOrder P → ε ≤ filterLimUnder P :=
    hI.eventually_all.2 fun p hp ↦ isOfFinAddOrderInProof_4 hL hC hZImpl hp.1
  obtain ⟨m, hm, hmpos⟩ := (logHeightLeFinrank.and self_mem_nhdsWithin).exists
  have hHmposIdentity : 0 < m := hmpos
  have hK : 0 < max J₀ 1 := one_pos.trans_le (le_max_right _ _)
  refine ⟨min c₁ (m / max J₀ 1), lt_min hc₁ (div_pos hHmposIdentity hK), fun A B hΔ hred P hP ↦ ?_⟩
  have hJImpl := logMaxNonneg_4 A B
  by_cases hbig : J₀ ≤ logCurveHeight A B
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hJImpl).trans (expInProof_151 A B hΔ hred hbig P hP)
  · rw [not_le] at hbig
    calc min c₁ (m / max J₀ 1) * logCurveHeight A B ≤ m / max J₀ 1 * max J₀ 1 :=
          mul_le_mul (min_le_right _ _) (hbig.le.trans (le_max_left _ _)) hJImpl
            (div_pos hHmposIdentity hK).le
      _ = m := div_mul_cancel₀ _ hK.ne'
      _ ≤ filterLimUnder P := hm (A, B) ⟨hΔ, hbig⟩ P hP

end Corollaries
