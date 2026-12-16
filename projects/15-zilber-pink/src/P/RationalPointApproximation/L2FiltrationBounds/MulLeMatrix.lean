module
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory Set
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

theorem mulLeMatrix_15 {𝔏 : Type} [CompleteRankLattice 𝔏] (u : L2Filtration 𝔏) {lo hi : ℝ} (hLoNonneg_2 : 0 ≤ lo) (hLoLeHi_2 : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ conePairing (L2Filtration.ofLatticeElement B) u - conePairing (L2Filtration.ofLatticeElement A) u ∧
      conePairing (L2Filtration.ofLatticeElement B) u - conePairing (L2Filtration.ofLatticeElement A) u ≤ hi * (val B - val A) := by
  set D := val B - val A
  set g : ℝ → ℝ := fun a =>
    (val (B ⊓ u.step a) - if a ≤ 0 then val B else 0) - (val (A ⊓ u.step a) - if a ≤ 0 then val A else 0)
  have hint : Integrable g := (L2Filtration.integrableGtStep B u).sub (L2Filtration.integrableGtStep A u)
  have heq : conePairing (L2Filtration.ofLatticeElement B) u - conePairing (L2Filtration.ofLatticeElement A) u = ∫ a, g a := by
    rw [L2Filtration.stepIdentity_3, L2Filtration.stepIdentity_3,
      ← integral_sub (L2Filtration.integrableGtStep B u) (L2Filtration.integrableGtStep A u)]
  have htop : ∀ a, a ≤ lo → u.step a = ⊤ := fun a ha => top_unique (hlo ▸ u.anti ha)
  have hmono : ∀ a, 0 ≤ val (B ⊓ u.step a) - val (A ⊓ u.step a) := fun a =>
    sub_nonneg.2 (L2Filtration.strictMonotoneLe (inf_le_inf_right _ hAB))
  have hle : ∀ a, val (B ⊓ u.step a) - val (A ⊓ u.step a) ≤ D := fun a => by
    have := RealValuedLattice.subLeAdd (u.step a) hAB
    rw [inf_comm (u.step a) B, inf_comm (u.step a) A] at this
    exact this
  have hind : ∀ c : ℝ, Integrable ((Ioc (0 : ℝ) c).indicator fun _ => D) := fun c =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  have hvalImpl : ∀ c : ℝ, 0 ≤ c → ∫ a, (Ioc (0 : ℝ) c).indicator (fun _ => D) a = c * D := fun c hc => by
    rw [integral_indicator_const _ measurableSet_Ioc]
    simp [Real.volume_real_Ioc, hc]
  refine ⟨?_, ?_⟩
  · rw [heq, ← hvalImpl lo hLoNonneg_2]
    refine integral_mono (hind lo) hint fun a => ?_
    by_cases h0 : a ≤ 0
    · have hs := htop a (h0.trans hLoNonneg_2)
      have hmem : a ∉ Ioc (0 : ℝ) lo := fun h => absurd h.1 (not_lt.2 h0)
      rw [indicator_of_notMem hmem]
      simp [g, h0, hs]
    · by_cases h1 : a ≤ lo
      · have hs := htop a h1
        have hmem : a ∈ Ioc (0 : ℝ) lo := ⟨lt_of_not_ge h0, h1⟩
        simp [g, indicator_of_mem hmem, h0, hs, D]
      · have hmem : a ∉ Ioc (0 : ℝ) lo := fun h => h1 h.2
        rw [indicator_of_notMem hmem]
        simp only [g, h0, if_false, sub_zero]
        exact hmono a
  · rw [heq, ← hvalImpl hi (hLoNonneg_2.trans hLoLeHi_2)]
    refine integral_mono hint (hind hi) fun a => ?_
    by_cases h0 : a ≤ 0
    · have hs := htop a (h0.trans hLoNonneg_2)
      have hmem : a ∉ Ioc (0 : ℝ) hi := fun h => absurd h.1 (not_lt.2 h0)
      rw [indicator_of_notMem hmem]
      simp [g, h0, hs]
    · by_cases h1 : a ≤ hi
      · have hmem : a ∈ Ioc (0 : ℝ) hi := ⟨lt_of_not_ge h0, h1⟩
        rw [indicator_of_mem hmem]
        simp only [g, h0, if_false, sub_zero]
        exact hle a
      · have hmem : a ∉ Ioc (0 : ℝ) hi := fun h => h1 h.2
        have hs := hhi a (lt_of_not_ge h1)
        rw [indicator_of_notMem hmem]
        simp [g, h0, hs]

end ZeroFreeHalfPlane.Field
