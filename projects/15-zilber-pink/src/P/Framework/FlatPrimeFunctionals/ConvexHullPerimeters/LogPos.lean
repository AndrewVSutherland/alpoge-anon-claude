module

public import P.Framework.TensorValuations.LabelSpaceGeometry.TensorValuationSpec

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory

theorem addBound_257 {α β L t δ ρ : ℝ} (hL : 0 < L) (hs : L ≤ α + β) (ht : t * (α + β) = α)
    (hρ : 0 < ρ) (hδ : δ ^ 2 ≤ (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * L ^ 2) :
    δ ≤ ρ + (L / (4 * ρ) + 1 / 2) * (α + β - L) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = 4 * ρ * k := ⟨L / (4 * ρ), by field_simp⟩
  have hk : 4 * ρ * k / (4 * ρ) = k := by field_simp
  rw [hk]
  have hk0Impl : 0 ≤ k := by nlinarith
  have hξ : 0 ≤ α + β - 4 * ρ * k := by linarith
  have h1 : (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * (4 * ρ * k) ^ 2
      = t * (1 - t) * ((α + β) ^ 2 - (4 * ρ * k) ^ 2) := by
    linear_combination (t * (α + β) - α) * ht
  have h2 := mul_le_mul_of_nonneg_right
    (show t * (1 - t) ≤ 1 / 4 by nlinarith [sq_nonneg (2 * t - 1)])
    (show 0 ≤ (α + β) ^ 2 - (4 * ρ * k) ^ 2 by nlinarith)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [mul_nonneg hρ.le hξ,
    mul_nonneg (mul_nonneg hk0Impl (by linarith : (0 : ℝ) ≤ k + 1)) (sq_nonneg (α + β - 4 * ρ * k))]

theorem lamLeAdd {α β L t δ ρ a M c lam η : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hL : 0 < L)
    (hs : L ≤ α + β) (ht0Impl : 0 ≤ t) (ht : t * (α + β) = α) (hρ : 0 < ρ)
    (hδ : δ ^ 2 ≤ (1 - t) * α ^ 2 + t * β ^ 2 - t * (1 - t) * L ^ 2) (ha : M + c / L - η ≤ a)
    (hc : 0 ≤ c) (hη : 0 ≤ η) (hlam : 0 ≤ lam) (hM : η + lam * (L / (4 * ρ) + 1 / 2) ≤ M) :
    M * L + t * c - (η * L + lam * ρ) + lam * δ ≤ α * a + β * M := by
  have htc : t * c ≤ α * (c / L) := by
    have h : t * L * (c / L) ≤ α * (c / L) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    rwa [mul_assoc, mul_div_cancel₀ _ hL.ne'] at h
  nlinarith [mul_le_mul_of_nonneg_left (addBound_257 hL hs ht hρ hδ) hlam,
    mul_le_mul_of_nonneg_left ha hα, mul_le_mul_of_nonneg_left hM (by linarith : 0 ≤ α + β - L),
    mul_nonneg hβ hη]

theorem algebraMapEqMatrixDependent {P : Type} (F : TensorValuation P) (k w x : P) (pt : Set.Icc (0 : ℝ) 1 → P)
    {L ρ a M c lam η : ℝ} (hL : 0 < L) (hkx : F.d k x = L)
    (hptImpl : ∀ t, F.d k (pt t) = t * L ∧ F.d (pt t) x = (1 - t) * L) (hρ : 0 < ρ)
    (ha : M + c / L - η ≤ a) (hc : 0 ≤ c) (hη : 0 ≤ η) (hlam : 0 ≤ lam)
    (hM : η + lam * (L / (4 * ρ) + 1 / 2) ≤ M) :
    ∃ t : Set.Icc (0 : ℝ) 1,
      M * L + t * c - (η * L + lam * ρ) + lam * F.d w (pt t) ≤ F.d k w * a + F.d w x * M := by
  have hs : L ≤ F.d k w + F.d w x := hkx ▸ F.addBound_12 k w x
  have hr : F.d k w / (F.d k w + F.d w x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (F.valueNonneg_14 k w) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [F.valueNonneg_14 w x])⟩
  obtain ⟨h1, h2⟩ := hptImpl ⟨_, hr⟩
  have hcnImpl := F.distBound_5 (x := k) (v := x) (c := pt ⟨_, hr⟩) hr (by rw [h1, hkx]) (by rw [h2, hkx]) w
  rw [F.orCommEq x w, hkx] at hcnImpl
  refine ⟨⟨_, hr⟩, ?_⟩
  rw [F.orCommEq w (pt _)]
  exact lamLeAdd (F.valueNonneg_14 k w) (F.valueNonneg_14 w x) hL hs hr.1 (div_mul_cancel₀ _ (by linarith))
    hρ hcnImpl ha hc hη hlam hM

theorem logPos_13 {η : ℝ} (hη : 0 < η) : ∀ᶠ m : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → ∃ d : ℕ, 0 < d ∧
    Real.log m + s - η ≤ Real.log d ∧ Real.log d ≤ Real.log m + s := by
  have hq : 0 < 1 - Real.exp (-η) := by
    have := Real.exp_lt_exp.2 (neg_lt_zero.2 hη)
    rw [Real.exp_zero] at this
    linarith
  filter_upwards [eventually_ge_atTop (max 1 ⌈1 / (1 - Real.exp (-η))⌉₊)] with m hm s hs
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (le_max_left _ _).trans hm
  have hmqImpl : 1 ≤ (m : ℝ) * (1 - Real.exp (-η)) := by
    rw [← div_le_iff₀ hq]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have uniformPoints := Real.one_le_exp hs
  have hy : 1 ≤ (m : ℝ) * Real.exp s := by nlinarith
  have hd : (0 : ℝ) < ⌊(m : ℝ) * Real.exp s⌋₊ := by exact_mod_cast Nat.floor_pos.2 hy
  have differentiableOnEqExp : Real.log m + s = Real.log ((m : ℝ) * Real.exp s) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos s).ne', Real.log_exp]
  refine ⟨_, Nat.floor_pos.2 hy, ?_, differentiableOnEqExp ▸ Real.log_le_log hd (Nat.floor_le (by linarith))⟩
  calc Real.log m + s - η = Real.log ((m : ℝ) * Real.exp s * Real.exp (-η)) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', ← differentiableOnEqExp, Real.log_exp]; ring
    _ ≤ _ := Real.log_le_log (by positivity) (by
        nlinarith [Nat.lt_floor_add_one ((m : ℝ) * Real.exp s),
          mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ m) hq.le) (sub_nonneg.2 uniformPoints)])

end ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory
