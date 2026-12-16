module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.ResidueConePoints.ProfileSpans.ValuePos

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData}

theorem PairMemDomUpperData.matrixEqCone (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a)
    (hb : MeasurableCondition n b) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    conePairing (w.coneImpl P n a E) (w.coneImpl P n b E) = Cone.cardEqT P n a b := by
  unfold PairMemDomUpperData.coneImpl
  rw [dif_pos h7, dif_pos h7, ((w.core P).isometryDistEqEq_2 _ _).1]
  exact Cone.matrixIdentity_47 (w.sys P h7) ha hb hE

theorem unfoldIndicatorOfMemEq_2 {p : ℕ} (hW : IooCondition) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : aevalEqRange p γ = γ := by
  funext μ
  unfold aevalEqRange
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨h1, lt_of_lt_of_le h2 hlo⟩) γ

theorem measureEqIoi {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂logMeasure p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  unfold logMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • f μ =
      ∫ μ in Set.Ioo (1 : ℝ) p, f μ / μ := by
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ico Set.Ioo_subset_Ico_self]
    · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith [hμ.1])), smul_eq_mul, div_eq_inv_mul]
    · intro μ hμ
      by_cases h : f μ = 0
      · simp [h]
      · exact absurd ⟨(hf μ h).1, (hf μ h).2⟩ hμ.2
  rw [h1, ← setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
    (fun μ (hμ : μ ∈ Set.Ioo (1 : ℝ) p) => (show (0 : ℝ) < μ by linarith [hμ.1]))]
  intro μ hμ
  by_cases h : f μ = 0
  · simp [h]
  · exact absurd (hf μ h) hμ.2

theorem PairMemDomUpperData.AtTopMeasureCondition.existsSubmoduleZMod_2 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a) {X : MixedSampleSpace → ZMod q}
    (hX : IsUniformLocal X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 (sc.τ / 10) E (lieLeNorm X) := by
  obtain ⟨E, hE⟩ := zModLePow (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hpowImpl : (P : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) hPY _
  have hb := J.hat
  push_cast
  rw [div_le_iff₀ hq]
  linarith

theorem UltrafilterTendstoAtTopRepData.oneStrictBound_3 (sc : UltrafilterTendstoAtTopRepData) : sc.e < 1 :=
  sc.addLeLog.trans_lt (by rw [div_lt_one (by linarith [sc.tEqLeSelfPowLe])]; linarith [sc.tEqLeSelfPowLe])

theorem powLeMul_3 {x c e T : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : |x - c| ≤ e) (hcTImpl : c ≤ √T) (he : 0 < e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |x ^ 2 - c ^ 2| ≤ 100 * e * T := by
  have hs1 : 1 ≤ √T := Real.one_le_sqrt.mpr (by linarith)
  have hsTImpl : √T ≤ T := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ T by linarith)]
  have hLamIdentity_2 : x ≤ c + e := by linarith [le_abs_self (x - c)]
  rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hc)]
  calc |x - c| * (x + c) ≤ e * (x + c) := mul_le_mul_of_nonneg_right hxc (add_nonneg hx hc)
    _ ≤ e * (2 * T + T) := by
        apply mul_le_mul_of_nonneg_left _ he.le
        linarith
    _ ≤ 100 * e * T := by nlinarith

theorem UltrafilterTendstoAtTopRepData.oneDivLeOneDivOfLeLe (sc : UltrafilterTendstoAtTopRepData) : sc.e ≤ 1 / 100 :=
  sc.addLeLog.trans (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)

theorem ZModCondition_2.zModCondition {m : ℕ} [NeZero m] {τ τ' : ℝ} {E : MixedSampleSpace → ZMod m} {V V' : MixedSampleSpace → ℤ} (h : ZModCondition_2 τ E V)
    (h' : eventProbability (fun ω => V ω ≠ V' ω) ≤ τ') : ZModCondition_2 (τ + τ') E V' := by
  refine ⟨h.1, ?_⟩
  have hsub : {ω | E ω ≠ submoduleInProof_2 m V' ω} ⊆ {ω | E ω ≠ submoduleInProof_2 m V ω} ∪ {ω | V ω ≠ V' ω} := by
    intro ω hA
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hA (by rw [hc.1]; simp [submoduleInProof_2, hc.2])
  have h2 : eventProbability (fun ω => E ω ≠ submoduleInProof_2 m V' ω) ≤ eventProbability (fun ω => E ω ≠ submoduleInProof_2 m V ω) + eventProbability (fun ω => V ω ≠ V' ω) := by
    unfold eventProbability
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [h.2]

theorem UltrafilterTendstoAtTopRepData.cardBound_106 (sc : UltrafilterTendstoAtTopRepData) :
    (sc.G + sc.G + 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) / (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) ≤ 1 / 4 := by
  have he := sc.valuePos
  have hG : 100 ≤ sc.G := sc.tEqLeSelfPowLe.trans sc.maxBound
  have hG0Impl : 0 < sc.G := by linarith
  have hValueNonneg_23 := sc.ω.hValuePos_5
  have he1 := sc.oneDivLeOneDivOfLeLe
  have hr : 10 ^ 4 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ 10 ^ 4 by norm_num)
    linarith
  have hPowEqBy_159 : (3456192 : ℝ) ≤ (sc.G / sc.e) ^ 17 := by
    calc (3456192 : ℝ) ≤ (10 ^ 4) ^ 2 := by norm_num
      _ ≤ (sc.G / sc.e) ^ 2 := pow_le_pow_left₀ (by norm_num) hr _
      _ ≤ (sc.G / sc.e) ^ 17 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hkeyImpl : 3456192 * sc.G ^ 3 ≤ sc.e ^ 3 * sc.ω.Λ := by
    calc 3456192 * sc.G ^ 3 ≤ (sc.G / sc.e) ^ 17 * sc.G ^ 3 := by gcongr
      _ = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := by field_simp
      _ ≤ sc.e ^ 3 * sc.ω.Λ := by gcongr; exact sc.hPowBound
  rw [div_le_iff₀ (by positivity)]
  have h1 : sc.G + sc.G + 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) ≤ 36002 * sc.G ^ 2 / sc.e := by
    rw [le_div_iff₀ he]
    have pointsInProof_13 : 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) * sc.e = 36000 * sc.G ^ 2 := by
      field_simp
      ring
    nlinarith
  have h2 : 36002 * sc.G ^ 2 / sc.e ≤ 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) := by
    rw [div_le_iff₀ he]
    have hPowEqLeTrans_36 : 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) * sc.e = sc.e ^ 3 * sc.ω.Λ / (96 * sc.G) := by
      field_simp
      ring
    rw [hPowEqLeTrans_36, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem PairMemDomUpperData.distLeAdd_5 (sc : UltrafilterTendstoAtTopRepData) {x x' : w.A.M.F} (hx : w.IsHomogeneousSubalgebraCondition x sc.G sc.G sc.e)
    (hx' : w.IsHomogeneousSubalgebraCondition x' sc.G sc.G sc.e) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.EvalGtNcardCondition ε fun P => dist (w.A.reduceFiltration P x) (w.A.reduceFiltration P x') ≤ η) : dist x x' ≤ η + 13 * sc.e := by
  have he := sc.valuePos
  have he1 := sc.oneDivLeOneDivOfLeLe
  have hG : 100 ≤ sc.G := sc.tEqLeSelfPowLe.trans sc.maxBound
  have hS : sc.G + 2 * sc.e ≤ 3 * sc.G := by linarith
  have hK0 : 0 < sc.e ^ 2 / (24 * sc.G) := by positivity
  have key := w.distLeSqrt hx hx' he hS hS hK0 sc.ω h (by linarith [sc.cardBound_106])
  have h8Impl : √(8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G))) = sc.e := by
    rw [show 8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [h8Impl] at key
  linarith

theorem powLeAdd_7 {x c e s : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : |x - c| ≤ e) (hcs : c ≤ s)
    (he1 : e ≤ 1) : |x ^ 2 - c ^ 2| ≤ e * (2 * s + 1) := by
  have he : 0 ≤ e := (abs_nonneg _).trans hxc
  have hLamIdentity_2 : x ≤ c + e := by linarith [le_abs_self (x - c)]
  rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hc)]
  calc |x - c| * (x + c) ≤ e * (x + c) := mul_le_mul_of_nonneg_right hxc (add_nonneg hx hc)
    _ ≤ e * (2 * s + 1) := mul_le_mul_of_nonneg_left (by linarith) he

end ZeroFreeHalfPlane
