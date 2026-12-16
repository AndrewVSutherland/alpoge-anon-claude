import P.MilnorWoodMethod.BranchedCoverFunctions.SumLeNorm

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

theorem memClosedBallSelfLeTrans : ArithmeticCondition_466 := by
  intro sh lm n X _ U ι _ f m mvPolynomialInProof_1018 r b hU hf hr hb ξ
  have h₀ := hb mvPolynomialInProof_1018 (mem_closedBall_self hr.le)
  have hb₀ : 0 ≤ b := le_trans (finsum_nonneg fun x => finsum_nonneg fun _ => valueNonneg_9 _) h₀.2
  by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
  · rw [emptyIdentity_3 hU hξ, finsum_mem_empty]
    positivity
  rcases le_or_gt ‖ξ - mvPolynomialInProof_1018‖ r with hle | hlt
  · exact (hb ξ (mem_closedBall_iff_norm.2 hle)).2.trans (le_mul_of_one_le_right hb₀ (one_le_pow₀ (le_max_left _ _)))
  set t := ‖ξ - mvPolynomialInProof_1018‖ / r with ht
  have ht₁ : 1 ≤ t := (one_le_div hr).2 hlt.le
  have ht₀ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans_le ht₁).ne'
  have subIff_4 : ‖(t : ℂ)‖ = t := Complex.norm_of_nonneg (zero_le_one.trans ht₁)
  set v := (t : ℂ)⁻¹ • (ξ - mvPolynomialInProof_1018) with hvImpl
  have submoduleZMod_125 : ‖v‖ = r := by
    have := (hr.trans hlt).ne'
    rw [hvImpl, norm_smul, norm_inv, subIff_4, ht]
    field_simp
  have hinImpl : ∀ s : ℂ, ‖s‖ ≤ 1 → mvPolynomialInProof_1018 + s • v ∈ closedBall mvPolynomialInProof_1018 r := fun s hs => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, submoduleZMod_125]
    exact mul_le_of_le_one_left hr.le hs
  have he : mvPolynomialInProof_1018 + (t : ℂ) • v = ξ := by rw [hvImpl, smul_inv_smul₀ ht₀, add_sub_cancel]
  have hT := FinsumMemEmptyFiniteSetOfPredIsTheory.mvPolynomialIdentity_291 h₀.1 v
  obtain ⟨C, hC⟩ := FinsumMemEmptyFiniteSetOfPredIsTheory.sumLeNorm sh hU hf mvPolynomialInProof_1018 v
  have key := lm hT.toFinset (fun s => ∑ᶠ x ∈ U.detLogIff (mvPolynomialInProof_1018 + s • v), sNeMass f x) m b C
    (fun s hs => not_le.1 fun h => (hb _ (hinImpl s h)).1 (hT.mem_toFinset.1 hs))
    (fun s hs => FinsumMemEmptyFiniteSetOfPredIsTheory.analyticAtIdentity_8 sh hU (fun i => (hf i).1) mvPolynomialInProof_1018 v fun h => hs (hT.mem_toFinset.2 h))
    (fun s _ => hC s) (fun s hs => (hb _ (hinImpl s hs.le)).2) t
    (fun h => hξ (he ▸ hT.mem_toFinset.1 h)) (subIff_4.symm ▸ ht₁)
  rwa [he, subIff_4, ← max_eq_right ht₁] at key

end Arithmetic.MilnorWood.BranchedCoverAnalysis
