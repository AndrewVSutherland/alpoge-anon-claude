module

public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

theorem PrimesPminLogPminData.lowInt {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : PrimesPminLogPminData φ :=
  ⟨mono, C, fun a => by nlinarith [h a, h 0, abs_nonneg (φ 0), abs_nonneg a]⟩

theorem mulGt_53 (t : ℝ≥0) : PrimesPminLogPminData fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => by gcongr, t, fun a => by
    simp only [abs_mul, NNReal.abs_eq]
    nlinarith [t.coe_nonneg, abs_nonneg a]⟩

private theorem mulGtAddIdentityEq {φ ψ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) {K : ℝ≥0}
    (e : ψ + φ = fun a => (K : ℝ) * a) (z V : L2Filtration L) :
    z ⊞₂ comp φ hφ V ⊞₂ comp ψ hψ V = z ⊞₂ K • V := by
  have h : PrimesPminLogPminData (ψ + φ) := by rw [e]; exact mulGt_53 K
  rw [boxMidIdentityEq (z ⊞₂ _), boxMidIdentityEq z, addIdentity_235 _ _ hψ hφ h, maxMinEq K (mulGt_53 K),
    boxMidIdentityEq]
  congr

theorem addIdentity_144 (x V : L2Filtration L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  rw [maxMinEq s (mulGt_53 s), maxMinEq t (mulGt_53 t)]
  exact mulGtAddIdentityEq _ _ (by ext; simp; ring) x V

theorem distBound_249 {φ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a)
    (V x y : L2Filtration L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  obtain ⟨C, hC⟩ := hφ.rankLePow
  have hψ : PrimesPminLogPminData fun a => (K : ℝ) * a - φ a := ⟨h, K + C, fun a => by
    have := abs_sub ((K : ℝ) * a) (φ a)
    rw [abs_mul, NNReal.abs_eq] at this
    nlinarith [hC a, abs_nonneg a, K.coe_nonneg]⟩
  have e := mulGtAddIdentityEq (L := L) hφ hψ (K := K) (by funext a; simp)
  rw [← e x, ← e y]
  simpa using antitoneGeDist (comp _ hψ V) (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) zero_le_one

def of_applyInProof (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def maxMin_6 (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ :=
  ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

private theorem leRflCoeNonnegLe {a b g : ℝ} (h : a ≤ b) :
    (if g ≤ a then (ρ : ℝ) else 0) ≤ if g ≤ b then (ρ : ℝ) else 0 := by
  split_ifs with h1 h2 <;> first | exact le_rfl | exact ρ.coe_nonneg | exact absurd (h1.trans h) h2

private theorem cardAbsSumLeSumAbs {f : ℝ → ℝ} (h : ∀ g, 0 ≤ f g ∧ f g ≤ ρ) :
    |∑ g ∈ s, f g| ≤ s.card * ρ := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun g _ => (h g).1)]
  simpa using Finset.sum_le_sum fun g (_ : g ∈ s) => (h g).2

theorem monotoneOfApply : Monotone (of_applyInProof s ρ) := fun _ _ hab =>
  Finset.sum_le_sum fun _ _ => leRflCoeNonnegLe ρ hab

theorem ofApplyLeCard (a : ℝ) : |of_applyInProof s ρ a| ≤ s.card * ρ :=
  cardAbsSumLeSumAbs s ρ fun g => by split_ifs <;> simp

theorem ofApply_4 : PrimesPminLogPminData (of_applyInProof s ρ) := PrimesPminLogPminData.lowInt (monotoneOfApply s ρ) (ofApplyLeCard s ρ)

theorem ofApplyBound {g a : ℝ} (hg : g ∈ s) (h : a < g) : of_applyInProof s ρ a + ρ ≤ of_applyInProof s ρ g := by
  unfold of_applyInProof
  rw [← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg]
  simp only [not_le.2 h, le_refl, ite_true, ite_false, zero_add]
  linarith [Finset.sum_le_sum fun g' (_ : g' ∈ s.erase g) => leRflCoeNonnegLe ρ (g := g') h.le]

private theorem maxLeMul_10 {a b g : ℝ} (n : ℕ) (h : a ≤ b) :
    ρ * max 0 (min 1 (n * (b - g) + 1)) - ρ * max 0 (min 1 (n * (a - g) + 1)) ≤
      ρ * (n * (b - a)) := by
  rw [← mul_sub]
  gcongr
  simp only [max_def, min_def]
  split_ifs <;> linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem maxMinLeCard (n : ℕ) (a : ℝ) : |maxMin_6 s ρ n a| ≤ s.card * ρ :=
  cardAbsSumLeSumAbs s ρ fun _ => ⟨mul_nonneg ρ.coe_nonneg (le_max_left _ _),
    mul_le_of_le_one_right ρ.coe_nonneg (max_le zero_le_one (min_le_left _ _))⟩

theorem maxMin_15 (n : ℕ) : PrimesPminLogPminData (maxMin_6 s ρ n) :=
  PrimesPminLogPminData.lowInt (fun a b hab => by unfold maxMin_6; gcongr) (maxMinLeCard s ρ n)

theorem monotoneGtCard (n : ℕ) :
    Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - maxMin_6 s ρ n a := by
  intro a b hab
  have := Finset.sum_le_sum fun g (_ : g ∈ s) => maxLeMul_10 ρ (g := g) n hab
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
  simp only [maxMin_6]
  push_cast
  linarith

theorem tendstoGtMaxMin (a : ℝ) : Tendsto (fun n => maxMin_6 s ρ n a) atTop (𝓝 (of_applyInProof s ρ a)) := by
  unfold maxMin_6 of_applyInProof
  refine tendsto_finsetSum _ fun g _ => tendsto_const_nhds.congr' ?_
  by_cases hg : g ≤ a
  · exact .of_forall fun n => by simp [hg, mul_nonneg n.cast_nonneg (sub_nonneg.2 hg)]
  · have hga : 0 < g - a := by linarith [not_le.1 hg]
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1 / (g - a))]
      with n hn
    have : (n : ℝ) * (a - g) + 1 ≤ 0 := by linarith [(div_lt_iff₀ hga).1 hn]
    simp [hg, min_eq_right (this.trans zero_le_one), max_eq_left this]

theorem tendstoGtMaxMin_2 (V : L2Filtration L) :
    Tendsto (fun n => comp _ (maxMin_15 s ρ n) V) atTop (𝓝 (comp _ (ofApply_4 s ρ) V)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hint : Tendsto (fun n : ℕ => ∫ a, (maxMin_6 s ρ n a - of_applyInProof s ρ a) ^ 2 ∂V.rankMeasure) atTop
      (𝓝 (∫ _a, (0 : ℝ) ∂V.rankMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2)
      (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun a => ?_)
      (Eventually.of_forall fun a => ?_)
    · exact (((maxMin_15 s ρ n).mono.measurable.sub (monotoneOfApply s ρ).measurable).pow_const
        2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow, two_mul]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (maxMinLeCard s ρ n a) (ofApplyLeCard s ρ a))) 2
    · simpa using ((tendstoGtMaxMin s ρ a).sub_const (of_applyInProof s ρ a)).pow 2
  rw [integral_zero] at hint
  refine (Real.sqrt_zero ▸ hint.sqrt).congr fun n => ?_
  rw [← distEqIntegral _ _ (maxMin_15 s ρ n) (ofApply_4 s ρ) V, Real.sqrt_sq dist_nonneg]

theorem distGe_2 (V x y : L2Filtration L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (ofApply_4 s ρ) V) (y ⊞₂ comp _ (ofApply_4 s ρ) V) := by
  have hc (z : L2Filtration L) := (continuousGt.tendsto _).comp
    ((tendsto_const_nhds (x := z)).prodMk_nhds (tendstoGtMaxMin_2 s ρ V))
  refine ge_of_tendsto ((hc x).dist (hc y)) (Eventually.of_forall fun n => ?_)
  exact (ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _).trans
    (distBound_249 (maxMin_15 s ρ n) (monotoneGtCard s ρ n) V x y)

theorem stepBoundInProof_58 {φ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (V : L2Filtration L) (g : ℝ) :
    V.step g ≤ (comp φ hφ V).step (φ g) := by
  rw [comp_step]
  exact le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g
    (le_refl (φ g)) le_rfl

theorem stepBoundInProof_44 {φ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (V : L2Filtration L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g := by
  rw [comp_step]
  exact iSup₂_le fun b hb => V.anti (not_lt.1 fun hbg => (h b hbg).not_ge hb)

theorem stepBoundInProof_33 {φ : ℝ → ℝ} (hφ : PrimesPminLogPminData φ) (V : L2Filtration L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g := by
  by_cases hb : ∃ b ≤ g, a ≤ φ b
  · obtain ⟨b, hbg, hab⟩ := hb
    exact .inl ((V.anti hbg).trans ((stepBoundInProof_58 hφ V b).trans ((comp φ hφ V).anti hab)))
  · push Not at hb
    exact .inr (stepBoundInProof_44 hφ V fun b hbg => hb b hbg.le)

theorem cLeStep {x Z : L2Filtration L} {A α β : ℝ} (hx : LowStepFtopData x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (completionIdentity : α + 2 * A ≤ β) (t : ℝ) :
    c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  by_cases ht : t ≤ β - A
  · have e := stepBoundInProof_3 x Z (-A) (t + A)
    simp [hx.low (-A) le_rfl] at e
    exact .inl (hβ.trans ((Z.anti (by linarith)).trans e))
  · right
    rw [stepEqIcc]
    refine (iInf₂_le ((α + A + t) / 2) (Set.mem_Iio.2 (by linarith))).trans (iSup_le fun a => ?_)
    by_cases ha : a ≤ A
    · exact inf_le_right.trans (hα _ (by linarith))
    · simp [hx.high a (not_le.1 ha)]

theorem stepLeOfApply {x : L2Filtration L} {A : ℝ≥0} (hx : LowStepFtopData x A) (V : L2Filtration L) {g : ℝ}
    (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (ofApply_4 s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (ofApply_4 s (2 * A)) V).step t ≤ V.step g := by
  refine cLeStep (α := of_applyInProof s (2 * A) g - 2 * A) hx
    (stepBoundInProof_58 (ofApply_4 s (2 * A)) V g)
    (fun a ha => stepBoundInProof_44 (ofApply_4 s (2 * A)) V fun b hb => ?_) (by linarith) t
  have := ofApplyBound s (2 * A) hg hb
  push_cast at this
  linarith
end L2Filtration

end ArithmeticProofFramework
