import P.TranscendenceValuations.ResidueMaps.SubalgebraAckMembershipCondition
import P.TranscendenceValuations.ResidueMaps.TransitionMap
set_option autoImplicit false

namespace UniformPoints.IsTranscendenceBasisMulLeMulTheory.C
open UniformBounds Set UniformBoundedness.ReductionModP.J
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] {z : σ → K}
  {D : σ → Derivation k K K} {μ : ValuationSubring K → ℕ} {m : ℕ} {w w' : ∀ O : ValuationSubring K, O.ValueGroup} {g : K}

theorem subringElim_2 (h : subalgebraInProof_8 D μ m w g) {a : K} (l : ∀ O, KillKillData k O → O.valuation a * w O ≤ w' O) : subalgebraInProof_8 D μ m w' (a * g) :=
  fun O o π u => mul_assoc a g _ ▸ (h O o π u).smul (l O o)

theorem g0Impl : subalgebraInProof_8 D μ 0 (fun _ => 1) 1 := fun O _ π _ => mvPolynomialEqZero_2.2 (by simp)

theorem low {y : ι → K} (h : ∀ a ∈ insert 1 (range y), subalgebraInProof_8 D μ m (fun _ => 1) (g * a)) :
    subalgebraInProof_8 D μ m (fun O => (ht y O)⁻¹) g := fun O o π u => by
  obtain ⟨β, a, b, c⟩ := valuationDistinct y O
  have := (h β a O o π u).smul (g' := β⁻¹) (γ' := (ht y O)⁻¹) (by rw [mul_one, map_inv₀, c])
  rwa [mul_right_comm, mul_comm β⁻¹, mul_inv_cancel_right₀ b] at this

variable [CharZero k] (uniformBounds_4 : SubmoduleSubalgebraCondition) (f : subringInProof_4 z D)
include uniformBounds_4 f

theorem subalgebraGtMul_2 {m' : ℕ} {g' : K} (h : subalgebraInProof_8 D μ m w g) (h' : subalgebraInProof_8 D μ m' w' g') : subalgebraInProof_8 D μ (m + m') (fun O => w O * w' O) (g * g') :=
  ((uniformBounds_4 k K f.fg σ z D f μ m w).2.2 g h).1 m' w' g' h'

theorem subalgebraGtPow (h : subalgebraInProof_8 D μ m w g) (n : ℕ) : subalgebraInProof_8 D μ (m * n) (fun O => w O ^ n) (g ^ n) := by
  induction n with
  | zero => simpa using g0Impl
  | succ n ih => simpa only [← pow_succ, ← Nat.mul_succ] using subalgebraGtMul_2 uniformBounds_4 f ih h

theorem zMemSubmodule (vEqZero : MatrixIsHomogeneousCondition) (uniformBounds_2 : RelativeInequalityAtCardCondition) {y : σ → K} (tb : IsTranscendenceBasis k y) (n : g ≠ 0)
    (h : subalgebraInProof_8 D μ m (fun O => (ht y O)⁻¹) g) : ∃ c ≠ 0, subalgebraInProof_8 D μ (m * (2 * Fintype.card σ) + 1) (fun _ => 1) c := by
  obtain ⟨⟨D', f', -⟩, r⟩ := vEqZero k K f.fg σ y tb
  have := subalgebraGtMul_2 uniformBounds_4 f (subalgebraGtPow uniformBounds_4 f h (2 * Fintype.card σ)) ((uniformBounds_4 k K f.fg σ z D f μ 1 fun O => ht y O ^ (2 * Fintype.card σ)).2.1
    (evalInProof D y) fun O o => ((uniformBounds_2 k K f.fg σ y D' f' O o).1).imp fun u p => ⟨p.1, by
      rw [(r z D f).2 D' f' u, pow_one, map_mul, mul_left_comm]
      exact le_mul_of_one_le_right' (by simpa using p.2)⟩)
  exact ⟨_, mul_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ n) (r z D f).1), subringElim_2 this fun O _ => by
    rw [map_one, one_mul, ← mul_pow, inv_mul_cancel₀ (valuePos_14 y O).ne', one_pow]⟩

theorem den (subMembership : SubringSubCondition) {y : σ → K} (tb : IsTranscendenceBasis k y) (n : g ≠ 0) (h : subalgebraInProof_8 D μ m (fun O => (ht y O)⁻¹) g)
    (x : ι → K) : ∃ d ≠ 0, ∃ L, ∀ a ∈ insert 1 (range x), subalgebraInProof_8 D μ (m * L) (fun _ => 1) (d * a) := by
  obtain ⟨d, d0, L, hL⟩ := subMembership k K σ ι y x fun i => tb.isAlgebraic_field.isAlgebraic _
  refine ⟨d * g ^ L, mul_ne_zero d0 (pow_ne_zero _ n), L, fun a m => mul_right_comm d a _ ▸ subringElim_2 (subalgebraGtPow uniformBounds_4 f h L) fun O o => ?_⟩
  rw [inv_pow, mul_inv_le_iff₀ (pow_pos (valuePos_14 y O) L), one_mul, map_mul]
  refine le_trans (mul_le_mul' le_rfl ?_) (hL O o.2)
  obtain rfl | ⟨i, rfl⟩ := m
  exacts [(map_one _).trans_le (oneBound_2 x O), heightBound x O i]

end UniformPoints.IsTranscendenceBasisMulLeMulTheory.C
