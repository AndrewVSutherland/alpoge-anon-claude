import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

namespace Arithmetic.MilnorWood.FormsL2Norm

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

namespace hdiffHcont

theorem normGt_5 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hNeInProof : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ m : ℕ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
      a * ‖s‖ ^ m ≤ ‖f s‖ ∧ ‖f s‖ ≤ b * ‖s‖ ^ m := by
  have hnz : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    intro h
    obtain ⟨z, hz⟩ := (hNeInProof.and (nhdsWithin_le_nhds h)).exists
    exact hz.1 hz.2
  obtain ⟨n, u, hu, hu0, hfu⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnz
  have hpos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
  have hc := hu.continuousAt.norm
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u 0‖ / 2 < ‖u z‖ := hc.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u z‖ < 2 * ‖u 0‖ := hc.eventually (gt_mem_nhds (by linarith))
  refine ⟨n, ‖u 0‖ / 2, by positivity, 2 * ‖u 0‖, by positivity, ?_⟩
  filter_upwards [hfu, h1, h2] with z hz hz1Impl hz2
  rw [hz, sub_zero, smul_eq_mul, norm_mul, norm_pow]
  have := pow_nonneg (norm_nonneg z) n
  constructor <;> nlinarith

theorem pNeNatDegree {N : ℕ} (hN : 0 < N) {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P (s ^ N)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨ε, hε, hP⟩ := h
  refine ⟨ε ^ N, by positivity, fun t ht ht0Impl => ?_⟩
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hN
  refine hP ?_ ?_
  · rw [dist_zero_right] at ht ⊢
    rw [norm_pow] at ht
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hN.ne').mp ht
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht0Impl ⊢
    rintro rfl
    exact ht0Impl (zero_pow hN.ne')

theorem powIdentity_423 {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (w m : ℕ) (e : ℤ) :
    (q ^ N) ^ ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = (q ^ (e : ℝ) * q ^ m) ^ w := by
  rw [← Real.rpow_natCast_mul hq.le]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℝ) * ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = ((e : ℝ) + (m : ℝ)) * (w : ℕ) := by
    field_simp
  rw [this, Real.rpow_mul_natCast hq.le, Real.rpow_add hq, Real.rpow_natCast]

theorem powIdentity_225 {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (P m : ℕ) (e : ℤ) :
    (q ^ N) ^ (2 * ((P : ℝ) * ((e : ℝ) / N) - (m : ℝ) / N)) * (q ^ m) ^ 2 =
      (q ^ (e : ℝ)) ^ (2 * P) := by
  rw [← Real.rpow_natCast_mul hq.le, ← Real.rpow_mul_natCast hq.le, ← pow_mul,
    ← Real.rpow_natCast q (m * 2), ← Real.rpow_add hq]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  congr 1
  push_cast
  field_simp
  ring

end hdiffHcont

theorem hdiffHcont : DetConditionCondition := by
  intro logMax_19 hsInProof_5 hNB g N e C C' hg hM hC
  obtain ⟨hN, r, hr, hdiff, hvalImpl, Φ, hcont, hiso⟩ := hM
  set μ : ℂ → ℂˣ := fun s => if h : s = 0 then 1 else Units.mk0 s h ^ e with hμ
  have hNatDegreeIdentity_14 : ∀ s : ℂ, s ≠ 0 → ‖((μ s : ℂˣ) : ℂ)‖ = ‖s‖ ^ (e : ℝ) := by
    intro s hs
    simp only [hμ, hs, ↓reduceDIte, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow,
      Real.rpow_intCast]
  have hC0Impl : C ((0 : ℂ) ^ N) = C 0 := by rw [zero_pow hN.ne']
  have valuationAlgebraMap_5 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ ‖s‖ < r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)]
      with s hs hs'
    exact ⟨hs, by simpa using hs'⟩
  have hSubsemiringDepEqBy_3 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → (C (s ^ N)).subsemiringDep (C' s) (μ s) (Φ s) := by
    intro s hs hsr
    have := hiso (Units.mk0 s hs) hsr
    simpa [hμ, hs] using this
  have hdisc : DifferentiableOnBallCondition_7 C' := ⟨r, hr, hdiff, hvalImpl⟩
  have conjInProof_45 := fun j w => hNB g (fun s => C (s ^ N)) C' μ j w hg hdisc (by
    filter_upwards [valuationAlgebraMap_5] with s hs
    refine ⟨(hC _).1, (hC _).2.1, (hC _).2.2.1, ?_, Φ s, hSubsemiringDepEqBy_3 s hs.1 hs.2⟩
    simp only [hC0Impl]; exact (hC _).2.2.2.1)
  obtain ⟨han, -⟩ := conjInProof_45 0 0
  obtain ⟨m, a, ha, b, hb, hab⟩ := hdiffHcont.normGt_5 han (by
    obtain ⟨M, hM⟩ := (conjInProof_45 0 0).2
    exact hM.mono fun s hs => hs.1)
  simp only [hC0Impl] at hab
  have hMatrixGt : ∀ s, adjugateEqPerm (C' s) (C (s ^ N)) = adjugateEqPerm (C' s) (C 0) := by
    intro s; simp only [adjugateEqPerm, aIdentity, (hC (s ^ N)).2.2.2.1]
  have hpos : ∀ s, ∑ a, aIdentity (C (s ^ N)) a = ∑ a, aIdentity (C 0) a := by
    intro s; simp only [aIdentity, (hC (s ^ N)).2.2.2.1]
  refine ⟨(m : ℝ) / N, by positivity, fun j w => ?_, ?_⟩
  · obtain ⟨-, M, hM⟩ := conjInProof_45 j w
    refine ⟨M / a ^ w, hdiffHcont.pNeNatDegree hN ?_⟩
    filter_upwards [hM, valuationAlgebraMap_5, nhdsWithin_le_nhds hab] with s hs hs' hab'
    simp only [hC0Impl] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    rw [norm_pow, hdiffHcont.powIdentity_423 hq hN, le_div_iff₀ (by positivity)]
    calc ‖(C (s ^ N)).c j w‖ * (‖s‖ ^ (e : ℝ) * ‖s‖ ^ m) ^ w * a ^ w
        = ‖(C (s ^ N)).c j w‖ * (‖s‖ ^ (e : ℝ) * (a * ‖s‖ ^ m)) ^ w := by ring
      _ ≤ ‖(C (s ^ N)).c j w‖ * (‖s‖ ^ (e : ℝ) * ‖adjugateEqPerm (C' s) (C 0)‖) ^ w := by
          gcongr; exact hab'.1
      _ = ‖(↑(μ s) * adjugateEqPerm (C' s) (C 0)) ^ w * (C (s ^ N)).c j w‖ := by
          rw [norm_mul, norm_pow, norm_mul, hNatDegreeIdentity_14 s hs'.1]; ring
      _ ≤ M := hs.2
  · obtain ⟨c, hc, hCLeH⟩ := hsInProof_5 g C' hg hdisc
    refine ⟨c / b ^ 2, by positivity, hdiffHcont.pNeNatDegree hN ?_⟩
    obtain ⟨-, M, hM⟩ := conjInProof_45 0 0
    filter_upwards [hM, valuationAlgebraMap_5, nhdsWithin_le_nhds hab, nhdsWithin_le_nhds hCLeH]
      with s hs hs' hab' hAddIdentity_88 H hH
    simp only [hC0Impl] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    have hsr : s ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hs'.2
    have hint' : IsIntegrallyClosed (C' s).ring := by
      have h1 := (hC (s ^ N)).2.2.2.2
      rw [← (hSubsemiringDepEqBy_3 s hs'.1 hs'.2).2]
      exact @IsIntegrallyClosed.of_equiv _ _ _ _
        ((Φ s).subalgebraMap (C (s ^ N)).ring).toRingEquiv h1
    obtain ⟨H', hHImpl⟩ := (logMax_19 g (C' s) (hvalImpl s hsr).2 hint').1
    have heq := (logMax_19 g (C (s ^ N)) (hC _).1 (hC _).2.2.2.2).2 (C' s) (μ s) (Φ s) H H'
      (hC _).2.1 (hvalImpl s hsr).2 (hSubsemiringDepEqBy_3 s hs'.1 hs'.2) hH hHImpl
    rw [hMatrixGt, hpos, hNatDegreeIdentity_14 s hs'.1] at heq
    have hc' := hAddIdentity_88 H' hHImpl
    have hmpos : 0 < ‖adjugateEqPerm (C' s) (C 0)‖ := norm_pos_iff.mpr hs.1
    have key := hdiffHcont.powIdentity_225 hq hN (∑ a, aIdentity (C 0) a) m e
    rw [norm_pow]
    set X := (‖s‖ ^ N) ^ (2 * (((∑ a, aIdentity (C 0) a : ℕ) : ℝ) * ((e : ℝ) / N) - (m : ℝ) / N))
    set Y := ‖s‖ ^ m
    set A2 := (‖s‖ ^ (e : ℝ)) ^ (2 * ∑ a, aIdentity (C 0) a)
    set auxTerm := ‖adjugateEqPerm (C' s) (C 0)‖
    have hA : A2 * c ≤ A2 * H'.det.re := mul_le_mul_of_nonneg_left hc' (by positivity)
    have hPowEqPowLePowLeft_12 : auxTerm ^ 2 ≤ (b * Y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab'.2 2
    have hb0Impl : b ≠ 0 := hb.ne'
    refine le_of_mul_le_mul_right ?_ (pow_pos hmpos 2)
    calc c / b ^ 2 * X * auxTerm ^ 2 ≤ c / b ^ 2 * X * (b * Y) ^ 2 := by gcongr
      _ = c * (X * Y ^ 2) := by field_simp
      _ = A2 * c := by rw [key]; ring
      _ ≤ A2 * H'.det.re := hA
      _ = H.det.re * auxTerm ^ 2 := heq.symm

end Arithmetic.MilnorWood.FormsL2Norm
