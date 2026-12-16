import P.AbcRelativeForms.FinitePlaceNorms.BelowFinitePlace

noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module Arithmetic.One

namespace ArithmeticVariantsCondition_20

private lemma valuationIdentityIdentity_64 {k : Type} [Field k] [NumberField k] {d s : ℕ} (t : Fin d → k) (c : Fin s → k)
    (v : Matrix (Fin s) (Fin d) k) (f : MvPolynomial (Fin d) ℚ) :
    valuationIdentity_9 t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * valuationIdentity_9 t (v b) f := by
  simp only [valuationIdentity_9, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

private lemma valuationIdentityLeMin_2 {k F L ι : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
    [NumberField L] [Algebra k L] {d s e : ℕ} {x₀ : F} {v : Matrix (Fin s) (Fin d) k} {x : ι → k}
    {V : Matrix (Fin s) ι k} (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L) (C : Matrix (Fin s) (Fin s) k)
    (hSB : NumberFieldAbsoluteValueCondition) (hG : FinrankLinearIndependentCondition_2 k d s e x₀ v x V)
    (hW : ∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) (b a : Fin s) :
    W (ψ a (valuationIdentity_5 x₀ ((C * v) b))) ≤ (4 * d * 4 ^ d) ^ d * min (W (ψ a x₀)) (W (1 - ψ a x₀)) := by
  obtain ⟨hd, h0, h1, -, subgroupSubgroupEquiv_5, withTopInProof_4⟩ := hG
  have mulLeAdd : (C * v) b = fun l => ∑ b', C b b' * v b' l := by
    ext l
    simp [Matrix.mul_apply]
  obtain ⟨γ, hγ⟩ := subgroupSubgroupEquiv_5 (C b)
  rw [← mulLeAdd] at hγ
  let w : AbsoluteValue F ℝ := W.1.comp (ψ a).toRingHom.injective
  have hw : ∀ z, w z = W (ψ a z) := fun z => rfl
  let τ : F →+* ℂ := W.embedding.comp (ψ a).toRingHom
  have hτ : ∀ z, w z = ‖τ z‖ := fun z => by
    rw [hw]
    exact (InfinitePlace.norm_embedding_eq W (ψ a z)).symm
  have differentiableOnEqExp : ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (valuationIdentity_9 (lmulCharpoly k d x₀) ((C * v) b) f)) ≤ 1 := by
    intro f hf
    by_cases hz : MvPolynomial.aeval (lmulCharpoly k d x₀) f = 0
    · simp [valuationIdentity_9, hz]
    obtain ⟨l, -, hV⟩ := withTopInProof_4 f hf hz
    have hsum : valuationIdentity_9 (lmulCharpoly k d x₀) ((C * v) b) f = (C * V) b l / x l := by
      rw [mulLeAdd, valuationIdentityIdentity_64]
      simp only [← hV, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
    rw [hsum, hw, AlgHom.commutes]
    exact hW b l
  have hfac : max 1 (w (d.factorial : F))⁻¹ = 1 := by
    rw [hτ, map_natCast, Complex.norm_natCast]
    exact max_eq_left (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos d)))
  have key := (hSB k F w d x₀ ((C * v) b) γ hd h0 h1 hγ (Or.inr ⟨τ, hτ⟩) differentiableOnEqExp).1
  rw [hfac, mul_one, hw, hw, hw, map_sub, map_one] at key
  exact key

end ArithmeticVariantsCondition_20

open ArithmeticVariantsCondition_20 in
theorem embeddingMapMatrix : ArithmeticVariantsCondition_20 := by
  intro hSB skelInProof_2 k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ W C hG hW
  have hK : (0 : ℝ) ≤ (4 * d * 4 ^ d) ^ d := by positivity
  have hdetImpl := skelInProof_2 s ((W.embedding).mapMatrix (Matrix.of fun b a => ψ a (valuationIdentity_5 x₀ ((C * v) b))))
    ((4 * d * 4 ^ d) ^ d) (fun a => min (W (ψ a x₀)) (W (1 - ψ a x₀))) hK fun b a => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, InfinitePlace.norm_embedding_eq]
      exact valuationIdentityLeMin_2 ψ W C hSB hG hW b a
  rw [← RingHom.map_det, InfinitePlace.norm_embedding_eq, ← pow_mul] at hdetImpl
  exact hdetImpl

end Arithmetic.RelativeForm
