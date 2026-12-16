module

public import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop2
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.AevalIdentity
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Disjoint
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SchemeSetting
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Row
public import P.LocalDegreesAtPrimes.PadicLogBounds.LowGam

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.ModelCondition
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

theorem logBound_658 {R₀ R₁ n : ℕ} (hR₀ : 1 ≤ R₀) (hR₁ : 1 ≤ R₁) (hn : n = 3 * R₀ + R₁) :
    Real.log 2 * (4 * R₁ * (n + R₀)) + lamBinEntropy (2 * n + 2 * R₁) +
        2 * R₁ * (160 * (R₀ : ℝ) ^ 2 * Real.log (2 * R₀) + 3 * lamBinEntropy (4 * R₀ + 3)) +
        3 * lamBinEntropy ((2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) +
        Real.log 2 * (R₁ * n) + 200 * (n : ℝ) ^ 2 * Real.log (2 * n) +
        90 * (2 * (n : ℝ)) ^ 2 * Real.log (2 * 1 * (2 * n)) ≤
      777 * (n : ℝ) ^ 3 * Real.log (2 * n) := by
  have hLeTransIdentity : 4 ≤ n := by omega
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast hLeTransIdentity
  have hHrows_3 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have hHrows_2 : (1 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hnR : (n : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast hn
  have hL : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
  have hl2Impl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have hClosedBallMembership : 0 ≤ Real.log (2 * (R₀ : ℝ)) := Real.log_nonneg (by linarith)
  have h4 : Real.log (2 * 1 * (2 * (n : ℝ))) ≤ 2 * Real.log (2 * n) := by
    have := logBound_288 (H := 1) (m := n) le_rfl (by linarith)
    simpa using this
  have m1 := FromColsSubTheory.logBound_25 (m := 2 * n + 2 * R₁) (n := n) (by omega) (by nlinarith)
  have prodEqMul := FromColsSubTheory.logBound_25 (m := 4 * R₀ + 3) (n := R₀) hR₀ (by nlinarith)
  have maxLeMaxRightMap := FromColsSubTheory.logBound_25 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) (n := n) (by omega) (by nlinarith)
  have hAbsPosIdentity : 0 ≤ Real.log (2 * (n : ℝ)) := le_trans hl2Impl hL
  set L := Real.log (2 * (n : ℝ))
  set X := Real.log (2 * (R₀ : ℝ))
  have q1Impl : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ 8 * (n : ℝ) ^ 2 * L := by
    have : (4 * (R₁ : ℝ) * (n + R₀)) ≤ 8 * n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) hAbsPosIdentity
    linarith
  have q2Impl : Real.log 2 * (R₁ * n) ≤ (n : ℝ) ^ 2 * L := by
    have : ((R₁ : ℝ) * n) ≤ n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) hAbsPosIdentity
    linarith
  have q3Impl : 2 * (R₁ : ℝ) * (160 * (R₀ : ℝ) ^ 2 * X + 3 * lamBinEntropy (4 * R₀ + 3)) ≤ 512 * (n : ℝ) ^ 3 * L := by
    have hmgImpl : 160 * (R₀ : ℝ) ^ 2 * X + 3 * lamBinEntropy (4 * R₀ + 3) ≤ 256 * (R₀ : ℝ) ^ 2 * X := by
      push_cast at prodEqMul; linarith
    have hR : (R₀ : ℝ) ^ 2 * X ≤ (n : ℝ) ^ 2 * L :=
      mul_le_mul (by nlinarith) hX hClosedBallMembership (by positivity)
    have h1 : 2 * (R₁ : ℝ) * (256 * (R₀ : ℝ) ^ 2 * X) ≤ 2 * (n : ℝ) * (256 * ((n : ℝ) ^ 2 * L)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hmgImpl (by positivity : (0 : ℝ) ≤ 2 * R₁)
    nlinarith
  have q4Impl : (n : ℝ) ^ 2 * L ≤ (n : ℝ) ^ 3 * L / 4 := by
    have : (n : ℝ) ^ 2 * 4 ≤ n ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this hAbsPosIdentity
    linarith
  push_cast at m1 maxLeMaxRightMap
  nlinarith

theorem finRangeInProof {C : ℝ} (hC : 777 ≤ C) : d.SupportMonomialDataCondition C := by
  intro a b c E R₀ R₁ ν ha hab habc hcop hR₀ hR₁ hfin hrange hrows hoff
  have h : FromColsSubTheory.SubIffFamCondition a b c E R₀ R₁ ν := ⟨ha, hab, habc, hcop, hR₀, hR₁, hfin, hrange, hrows, hoff⟩
  have hCardLeR := h.dEqAdd
  have hHrows := h.aevalIdentityEqMul
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have ha1Impl : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hac : (a : ℝ) ≤ c := by exact_mod_cast (show a ≤ c by omega)
  have hca : (1 : ℚ) ≤ |((c : ℚ) / a)| := by
    rw [abs_of_pos (div_pos (by exact_mod_cast (show 0 < c by omega)) (by exact_mod_cast (show 0 < a by omega)))]
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < a by omega))]
    rw [one_mul]; exact_mod_cast (show a ≤ c by omega)
  have hz0Impl : BinaryForms.IsIntegerStepWithin (E.z 0) R₀ := by simpa [hrange] using E.int 0
  have sectionsInProof_2 := FromColsCardSumTheory.oneLeLog_4 d (hfin 0) hz0Impl hca
  have differentiableOnEqExp : Real.log |((((c : ℚ) / a : ℚ)) : ℝ)| = Real.log ((c : ℝ) / a) := by
    push_cast; rw [abs_of_pos (div_pos (by linarith) (by linarith))]
  rw [differentiableOnEqExp] at sectionsInProof_2
  have hb := h.finitePlaceEqFinrank d sectionsInProof_2
  have hab' := h.aevalEqZero_3 d (logLogNonneg_2 d (le_refl 200))
  have hg := RedDisjointEmptyLeftTheory.logBound_59 h.aevalIdentity_8 d ν (show 2 * h.aevalIdentity_8.sumR ≤ 2 * E.sumR by rw [hHrows, hCardLeR]; omega)
  have hH : h.aevalIdentity_8.H = 1 := rfl
  have h3 : ∑ v, -d.suppLog ν (h.aevalIdentity_8.z v) = -(d.suppLog ν (E.z 0) + d.suppLog ν (E.z 1) + d.suppLog ν (E.z 2)) := by
    rw [Fin.sum_univ_three]; simp only [neg_add]; rfl
  rw [hH, h3] at hg
  have hm := logBound_658 hR₀ hR₁ hCardLeR
  have hlc : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have hLogEqBy_198 : 8 * (R₁ : ℝ) ^ 2 * Real.log c ≤ 9 * (R₁ : ℝ) ^ 2 * Real.log c := by
    have : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := by positivity
    linarith
  have hL : 0 ≤ (E.sumR : ℝ) ^ 3 * Real.log (2 * E.sumR) := by
    apply mul_nonneg (by positivity)
    have : (2 * (E.sumR : ℝ)) = ((2 * E.sumR : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact Real.log_natCast_nonneg _
  have extInProof_5 := mul_le_mul_of_nonneg_right hC hL
  push_cast at hg
  nlinarith

end ZeroFreeHalfPlane.ModelCondition
