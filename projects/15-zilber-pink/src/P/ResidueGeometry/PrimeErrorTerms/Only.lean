module

public import P.ResidueGeometry.PrimeErrorTerms.OnePointZMod

@[expose] public section

open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.IsBigOReflAsymptoticsTheory
open RadialMetricAction

def only {σ : Type} (α : σ) : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
@[simp] theorem shortEq {σ : Type} (α : σ) (u : Unit) : only α u = α := rfl

theorem ofApplyEqRange (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    cardEqT σ n κ x y = cardEqT σ n 1 x y * κ := by
  unfold cardEqT
  by_cases hxy : x = y <;> simp [hxy]

theorem singleSumEqSingleGt {Γ : Type} [Fintype Γ] {E : Unit → MixedSampleSpace → Γ} (h : IsUniformLocal fun ω α => E α ω) : IsUniformLocal (E ()) := by
  have h' := ResidueGeometry.iffCardSubmoduleIndep.1 h
  exact h'.1 ()

theorem distBound_109 {L : Type*} [CompleteRankLattice L] (x y : L2Filtration L) (A : ℝ≥0) :
    dist x (x.truncate A) ≤ 2 * dist x y + dist y (y.truncate A) := by
  have hlip : dist (x.truncate A) (y.truncate A) ≤ dist x y := by
    simpa using (L2Filtration.lipschitzWithGtLam A).dist_le_mul x y
  have t1 := dist_triangle x y (x.truncate A)
  have t2 := dist_triangle y (y.truncate A) (x.truncate A)
  rw [dist_comm (y.truncate A) (x.truncate A)] at t2
  linarith

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : SubmoduleZModSmulOnePointData ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod (p ^ n)}
  (hE : IsUniformLocal fun ω α => E α ω)
include h hE

theorem valueEqZero_87 : ζ E 0 = 0 := by
  have hs := h.smul E 0 0 hE
  rw [zero_smul] at hs
  rw [hs, RadialMetricAction.zero_smul']

theorem singleIdentity_23 (q : σ × Fin n) (t : ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have hoff : ∀ r : σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t : σ × Fin n → ℝ≥0) r = 0 := by
    intro r hr
    apply Pi.single_eq_of_ne
    rintro rfl
    exact hr ⟨(), rfl⟩
  rw [h.sub E (only q.1) _ hE hoff]
  congr 1
  ext ⟨u, j⟩
  simp [Pi.single_apply, Prod.ext_iff]

theorem distLePow_20 (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : RadialMetricAction.radius (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).truncate (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have htail := h.tail E a (A * t) hE
  have h4 : RadialMetricAction.radius (ζ E a) ^ 4 ≤ (c * t) ^ 4 := pow_le_pow_left₀ (RadialMetricAction.valueNonneg _) hc 4
  have hsq : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).truncate (A * t)) ≤ 2 * (c * t) ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg ((c * t) ^ 2)]
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  push_cast at hsq
  rw [div_mul_eq_mul_div, le_div_iff₀ hA']
  nlinarith

end ArithmeticProofFramework.Ultralimits.IsBigOReflAsymptoticsTheory
