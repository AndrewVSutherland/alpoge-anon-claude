import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.EmbeddingOfIsRealExp
import P.ClassFieldTheory.LSeriesContinuation.IsRealInfinitePlace
import P.ClassFieldTheory.LSeriesContinuation.LogSpaceLeR

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem aevalIdentityEqCexp (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (Y : InfinitePlace K → ℝ) : aevalIdentity_4 S w A Y = ∑' a : S, w a * cexpInProof A (a : K) Y := by
  unfold aevalIdentity_4 cexpInProof
  exact tsum_congr fun a => by ring

theorem polyIdentity_7 (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    polyInProof_4 A y * cexpInProof A ((ε : K) * a) (fun v ↦ t * expInProof_37 y v) =
      embeddingOfIsReal A ((ε : 𝓞 K) : K) * (polyInProof_4 A (y + logEmbedding K (Additive.ofMul ε)) *
        cexpInProof A a (fun v ↦ t * expInProof_37 (y + logEmbedding K (Additive.ofMul ε)) v)) := by
  have hε : (ε : K) ≠ 0 := coe_ne_zero ε
  have hpos : ∀ v : InfinitePlace K, 0 < v (ε : K) := fun v => pos_iff.mpr hε
  have hu : ∀ v, expInProof_37 (y + logEmbedding K (Additive.ofMul ε)) v =
      expInProof_37 y v * v (ε : K) ^ 2 := by
    intro v
    unfold expInProof_37
    rw [logEmbeddingEqLog, Real.exp_add, two_mul, Real.exp_add, Real.exp_log (hpos v)]
    ring
  have hU : polyInProof_4 A (y + logEmbedding K (Additive.ofMul ε)) =
      polyInProof_4 A y * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    unfold polyInProof_4
    rw [← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [logEmbeddingEqLog, add_div, Real.exp_add]
    congr 1
    rw [show 2 * Real.log (v.1 (ε : K)) / 2 = Real.log (v.1 (ε : K)) by ring,
      Real.exp_log (hpos v.1)]
  have hLtInProof_10 : (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) =
      embeddingOfIsReal A ((ε : 𝓞 K) : K) * ((∏ v ∈ A, v.1 (ε : K) : ℝ) : ℂ) := by
    unfold embeddingOfIsReal
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← norm_embedding_of_isReal v.2, Real.norm_eq_abs]
    unfold modulusInProof
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring
  have hprodImpl : (∏ v ∈ A, ((embedding_of_isReal v.2 ((ε : K) * a) : ℝ) : ℂ)) =
      (∏ v ∈ A, ((embedding_of_isReal v.2 (ε : K) : ℝ) : ℂ)) *
        ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_mul]
    push_cast
    ring
  have hexpImpl : (∑ v : InfinitePlace K, (v.mult : ℝ) * (t * expInProof_37 y v) * v ((ε : K) * a) ^ 2) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) *
        (t * expInProof_37 (y + logEmbedding K (Additive.ofMul ε)) v) * v a ^ 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hu, map_mul]
    ring
  unfold cexpInProof
  rw [hexpImpl, hprodImpl, hLtInProof_10, hU]
  ring

theorem polyIdentity_4 (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * embeddingOfIsReal A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (y : logSpace K) (ε : (𝓞 K)ˣ) :
    polyInProof_4 A (y + logEmbedding K (Additive.ofMul ε)) *
        aevalIdentity_4 (S : Set K) w A (fun v ↦ t * expInProof_37 (y + logEmbedding K (Additive.ofMul ε)) v) =
      polyInProof_4 A y * aevalIdentity_4 (S : Set K) w A (fun v ↦ t * expInProof_37 y v) := by
  have hmem : ∀ (u : (𝓞 K)ˣ) (a : K), a ∈ (S : Set K) → (u : K) * a ∈ (S : Set K) := by
    intro u a ha
    have h := Submodule.smul_mem (S : Submodule (𝓞 K) K) (u : 𝓞 K) ha
    rw [Algebra.smul_def] at h
    exact h
  have hinv : ∀ b : K, ((ε⁻¹ : (𝓞 K)ˣ) : K) * ((ε : K) * b) = b := by
    intro b
    rw [← mul_assoc, ← coe_mul, inv_mul_cancel]
    simp
  have hinv' : ∀ b : K, (ε : K) * (((ε⁻¹ : (𝓞 K)ˣ) : K) * b) = b := by
    intro b
    rw [← mul_assoc, ← coe_mul, mul_inv_cancel]
    simp
  let e : (S : Set K) ≃ (S : Set K) :=
    { toFun := fun a => ⟨(ε : K) * a, hmem ε a a.2⟩
      invFun := fun a => ⟨((ε⁻¹ : (𝓞 K)ˣ) : K) * a, hmem ε⁻¹ a a.2⟩
      left_inv := fun a => Subtype.ext (hinv a)
      right_inv := fun a => Subtype.ext (hinv' a) }
  rw [aevalIdentityEqCexp, aevalIdentityEqCexp,
    ← e.tsum_eq (fun a => w a * cexpInProof A (a : K) (fun v ↦ t * expInProof_37 y v)),
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  change _ = polyInProof_4 A y * (w ((ε : K) * a) * cexpInProof A ((ε : K) * a) _)
  rw [mul_left_comm (polyInProof_4 A y), polyIdentity_7, ← mul_assoc (w _) (embeddingOfIsReal _ _),
    hunit ε a a.2]
  ring

end LSeriesContinuation

end DeductionImpl
