module
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
import P.Framework.GaussianModels.StepRankIntegrals.AlgebraMapIff

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.ToRealLeOfLeOfRealLeInfTheory
open ClosedSubmoduleSystem SubalgebraIsFractionRingCondition

theorem antitoneGt_3 {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 :=
  fun _ _ _ => by dsimp only; split_ifs <;> linarith

theorem integralLeMul_5 {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have hV : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have hV' : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    (mono.comp fun _ _ h => sub_le_sub_right h φ).intervalIntegrable
  have h₁ := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((hV a c).sub hV') fun t _ => inc t
  rw [intervalIntegral.integral_sub (hV a c) hV', intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm' (hV _ _) (hV _ _) (hV _ _)] at h₁
  have up := intervalIntegral.integral_mono_on (by linarith : c - φ ≤ c) (hV _ _) intervalIntegrable_const
    fun t _ => le t
  have low := intervalIntegral.integral_mono_on (by linarith : a - φ ≤ a) intervalIntegrable_const (hV _ _)
    fun _ ht => mono ht.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at up low
  nlinarith

theorem integralLeB_2 {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have key : ∀ s, 0 ≤ s → ∫ t in (-s)..s, (l t / φ - if t < 0 then m else 0) ≤
      B + m * φ - (V (-(s + φ)) + (s + φ) * m) := fun s hs => by
    rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (antitoneGt_3 hm).intervalIntegrable,
      intervalIntegral.integral_div, stepEqIoc (by linarith) hs (antitoneGt_3 hm)]
    have h := integralLeMul_5 mono le hφ.le anti inc (by linarith : -s ≤ s)
    rw [show -s - φ = -(s + φ) by ring] at h
    linarith [(div_le_iff₀ hφ).2 (by linarith : ∫ t in (-s)..s, l t ≤ (B - V (-(s + φ))) * φ)]
  have := le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id)
    ((tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ))
    ((eventually_ge_atTop 0).mono key)
  linarith

variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def integralIdentity_33 (n : T.Sub ι) (t : ℝ) : ℝ := T.toLatticeSystem.logIndex (n ⊓ T.scale (-t) (T.o.pow ι))

private theorem infMemMem (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.scale t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (hSTendstoMem t (T.pow_mem ι))

private theorem monotoneInProof_38 (hn : n ∈ T.L ι) : Monotone (integralIdentity_33 n) := fun _ _ h =>
  integralIdentityBound (infMemMem hn _) (infMemMem hn _) (inf_le_inf_left n (subAddCancelSubNonnegLe (neg_le_neg h) hSSIdentityMem))

private theorem subBound_47 (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.scale (-t) S ≤ n) (hφ : 0 ≤ φ) : T.normLeN S φ ≤ integralIdentity_33 n t - integralIdentity_33 n (t - φ) := by
  have sub : T.scale (-(t - φ)) (T.o.pow ι) ≤ T.scale (-t) (T.o.pow ι) := subAddCancelSubNonnegLe (by linarith) hSSIdentityMem
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (monotoneInProof_38 hn (by linarith))) ?_
  rw [integralIdentity_33, integralIdentity_33, ← relEqENNReal_12 (infMemMem hn _) (infMemMem hn _) (inf_le_inf_left n sub)]
  calc T.rel S (T.scale φ (T.o.pow ι)) = T.rel (T.scale (-t) S) (T.scale (-(t - φ)) (T.o.pow ι)) := by
        rw [← relEqENNReal (-t) hS (toRealAddMem φ), addIdentity_61, show -t + φ = -(t - φ) by ring]
    _ ≤ T.rel (n ⊓ T.scale (-t) (T.o.pow ι)) (T.scale (-(t - φ)) (T.o.pow ι)) :=
        T.toMeasuredSubmoduleSystem.relBound_3 (le_inf le ((monotoneInProof (-t) hS hSSIdentityMem).2 ho)) _
    _ = _ := T.toMeasuredSubmoduleSystem.relIdentity_3 (by rw [inf_eq_right.2 (inf_le_inf_left n sub), inf_assoc, inf_eq_right.2 sub])

private theorem tendstoGtCard_3 (hn : n ∈ T.L ι) :
    Tendsto (fun t => integralIdentity_33 n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have key : ∀ t : ℝ, integralIdentity_33 n (-t) + t * Fintype.card ι = -(T.rel (T.scale t (T.o.pow ι)) n).toReal := fun t => by
    have hW := hSTendstoMem t (T.pow_mem ι)
    have e' : T.rel (T.scale t (T.o.pow ι)) n = T.rel (T.scale t (T.o.pow ι)) (n ⊓ T.scale t (T.o.pow ι)) := by
      rw [← T.toMeasuredSubmoduleSystem.rel_inf _ n, inf_comm]
    rw [integralIdentity_33, neg_neg, e', relEqENNReal_12 hW (infMemMem hn t) inf_le_right, ENNReal.toReal_ofReal (sub_nonneg.2 (integralIdentityBound hW (infMemMem hn t) inf_le_right)),
      integralIdentityIdentity_6 t (T.pow_mem ι), T.toLatticeSystem.integralIdentityEqZero ι]
    ring
  simpa [key] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_nhds_bot_mono' (T.tails n hn) fun _ => le_add_self)).neg

theorem cardBound_73 (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.scale (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.normLeN (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.normLeN (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.toLatticeSystem.logIndex n :=
  integralLeB_2 (V := integralIdentity_33 n) (monotoneInProof_38 hn)
    (fun _ => integralIdentityBound hn (infMemMem hn _) inf_le_left) hφ (Nat.cast_nonneg _) (tendstoGtCard_3 hn)
    (fun _ _ h => eNNRealToRealMonoLe (ho _) (anti h) hφ.le) (fun t => subBound_47 hn (hA t) (ho t) (le t) hφ.le) int

end ArithmeticProofFramework.ToRealLeOfLeOfRealLeInfTheory
