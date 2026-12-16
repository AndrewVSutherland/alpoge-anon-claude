import P.PureShimuraVarieties.SymplecticEmbeddings.Clear
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AckAckAckLtAckMaxAddTwo
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.T
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.ThetaGaloisAction hiding matrixInProof_8 matrixInProof_6 zeroLocusGt
open W (PowLePowRightOneLeTwoCondition CardCondition)
open W.ConsInjectiveIffLinearIndependentTheory
variable {g : ℕ} {τ : Pt g} {s : ℂ} {B : ℝ}
theorem baseOnePos_2 (base : PureShimuraBounds.SizeBounds.SubringBaseCondition) : MvPolynomialSubringCondition_5 := fun g => by
  obtain ⟨M₀, m0, H⟩ := base g 1 one_pos
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := H M hM hd
  have pm := PureShimuraBounds.SizeBounds.RelativeInequalityAt.differentiableOnGtEval (PureShimuraBounds.SizeBounds.AckAckLtAckMaxAddTwoAckTwoTheory.cardLeFactorial g M)
  refine ⟨⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (toLexInProof g M)), by have := Fintype.card_pos (α := Equiv.Perm (toLexInProof g M)); positivity,
    fun δ s τ hτ _ h => ?_⟩, fun δ h => Subgroup.subset_closure fun τ hτ => ?_⟩
  · obtain ⟨π, ζ, z1Impl, -, z2Impl⟩ := b.mono δ
    obtain ⟨t, t2, t3Impl⟩ := z2Impl _ hτ
    obtain ⟨i, hi⟩ := valueNeZero_55 b hτ
    have k : ∀ k : ℕ, (s ^ (8 * M ^ 2)) ^ k * spanBound M τ ((π ^ k : Equiv.Perm _) i) ^ (8 * M ^ 2) =
        (t ^ (8 * M ^ 2)) ^ k * spanBound M τ i ^ (8 * M ^ 2) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := congrArg (· ^ (8 * M ^ 2)) (t3Impl ((π ^ k : Equiv.Perm _) i))
        simp only [h, Pi.smul_apply, smul_eq_mul, mul_pow, z1Impl, mul_one] at this
        rw [pow_succ' π, Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih, pow_succ' _ k, mul_assoc]
    have := k (Fintype.card (Equiv.Perm (toLexInProof g M)))
    rw [pow_card_eq_one, Equiv.Perm.one_apply, mul_left_inj' (pow_ne_zero _ hi)] at this
    rw [pow_mul', pow_mul, this, pow_mul _ (8 * M ^ 2), ← t2]
    ring
  · obtain ⟨κ, mvPolynomialInProof, v⟩ := (ringEquivGt coefficientNormInProof_2 zmultiplesInProof δ hτ (aevalIdentityIdentity_15 coefficientNormInProof_2 (Or.inl h))).val
    refine ⟨κ⁻¹, inv_ne_zero mvPolynomialInProof, funext fun c => ?_⟩
    obtain ⟨n, hn⟩ := InrInlCondition.addIdentity_159 h (InrInlCondition.spanBoundSubmodule c)
    have := v M _ (by positivity) dvd_rfl (InrInlCondition.spanBoundSubmodule c)
    rw [hn, show ((2 * M ^ 2 : ℕ) : ℤ) • n = ((2 * M : ℕ) : ℤ) • (M : ℤ) • n by rw [smul_smul]; congr 1; push_cast; ring,
      InrInlCondition.addEqAevalIdentity_3 _ _ _ hM, ← InrInlCondition.spanBoundIdentity_2, ← InrInlCondition.spanBoundIdentity_2, GaloisOrbitLemmas.aevalIdentity_2, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hM.ne'), mulEqPow, one_mul, RingEquiv.refl_apply] at this
    rw [Pi.smul_apply, this, smul_eq_mul, inv_mul_cancel_left₀ mvPolynomialInProof]
end PureShimura.InvariantKernel.T
