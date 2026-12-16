module

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.MeasureGeLeExpMulMgfCharFunDualTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : Ultralimits.BotStepLinesCases W n} {κ κ₁ : ℝ}
  {l : ℝ≥0} {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → MixedSampleSpace → ZMod (p ^ n)}

def inrEqPow (n : ℕ) (α : τ) (i : ℕ) : τ × Fin n → ℝ≥0 := fun q =>
  if q.1 = α ∧ (q.2 : ℕ) + 1 = i then 1 else 0

omit [Fintype τ] in
theorem valueEqZero_186 (α : τ) : inrEqPow n α 0 = 0 := by
  funext q
  simp [inrEqPow]

omit [Fintype τ] in
theorem addEqSingle_2 (α : τ) (i : Fin n) : inrEqPow n α (i + 1) = Pi.single (α, i) 1 := by
  funext q
  simp [inrEqPow, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

variable (h : Ultralimits.SubmoduleZModSmulOnePointData ζ κ κ₁ l) (hE : IsUniformLocal fun ω α => E α ω)
include h hE

theorem valueEqZero_87 : ζ E 0 = 0 := by
  simpa using h.smul E 0 0 hE

theorem sumEqSpan_2 {J : Type} (s : Finset J) (a : J → τ × Fin n → ℝ≥0) :
    ζ E (∑ k ∈ s, a k) = boxSum s fun k => ζ E (a k) := by
  rw [boxSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simpa using valueEqZero_87 h hE
  | cons k l ih => simp [h.add E _ _ hE, ih]

theorem addEqSingle (α : τ) (i : Fin n) :
    ζ E (inrEqPow n α (i + 1)) = ζ (fun _ : Unit => E α) (Pi.single ((), i) 1) := by
  rw [addEqSingle_2, h.sub E (⟨fun _ => α, fun _ _ _ => rfl⟩ : Unit ↪ τ) _ hE fun q hq => ?_]
  · congr 1
    funext q
    simp [Pi.single_apply, Prod.ext_iff]
    exact if_congr (and_iff_right rfl) rfl rfl
  · rw [Pi.single_eq_of_ne]
    rintro rfl
    exact hq ⟨(), rfl⟩

theorem matrixIdentity_232 (a b c : τ × Fin n → ℝ≥0) :
    conePairing (ζ E a) (ζ E (b + c)) = conePairing (ζ E a) (ζ E b) + conePairing (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem matrixEqMin_7 (α γ : τ) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    conePairing (ζ E (inrEqPow n α i)) (ζ E (inrEqPow n γ k)) = if α = γ then (min i k : ℕ) * κ else 0 := by
  obtain _ | i := i
  · simp [valueEqZero_186, valueEqZero_87 h hE]
  obtain _ | k := k
  · simp [valueEqZero_186, valueEqZero_87 h hE]
  rw [show inrEqPow n α (i + 1) = _ from addEqSingle_2 α ⟨i, hi⟩,
    show inrEqPow n γ (k + 1) = _ from addEqSingle_2 γ ⟨k, hk⟩, h.gram E _ _ hE,
    Fintype.sum_eq_single (α, ⟨i, hi⟩) fun x hx => by simp [hx],
    Fintype.sum_eq_single (γ, ⟨k, hk⟩) fun y hy => by simp [hy]]
  simp [Ultralimits.cardEqT, min_add_add_right]

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.MeasureGeLeExpMulMgfCharFunDualTheory
