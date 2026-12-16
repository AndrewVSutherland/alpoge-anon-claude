module
public import P.EllipticGaloisImages.KroneckerCongruences.AddGtSub
public import P.EllipticGaloisImages.KroneckerCongruences.CorollariesCondition10Const

@[expose] public section
namespace Corollaries

open UpperHalfPlane

variable {N : ℕ} {I J K : AddSubgroup ℂ} {f g : ℍ → ℂ}

theorem CorollariesCondition_10.mul (hN : 0 < N) (hIJ : ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K) (hf : CorollariesCondition_10 N I f)
    (hg : CorollariesCondition_10 N J g) : CorollariesCondition_10 N K fun τ => f τ * g τ := by
  obtain ⟨A, β, hβ, hfd, hfsImpl⟩ := hf
  obtain ⟨B, γ, hγ, hgd, hgs⟩ := hg
  refine ⟨A + B,
    fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, β kl.1 * γ kl.2,
    fun n => K.sum_mem fun kl _ => hIJ _ (hβ _) _ (hγ _), hfd.mul hgd, fun τ => ?_⟩
  have hsa := MDiffHasSumCondition.summableGtCoeff hN ⟨hfd, hfsImpl⟩ τ
  have hsbImpl := MDiffHasSumCondition.summableGtCoeff hN ⟨hgd, hgs⟩ τ
  set q := Function.Periodic.qParam N τ
  have key :
      (fun n => (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, β kl.1 * γ kl.2) * q ^ n) =
        fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
          β kl.1 * q ^ kl.1 * (γ kl.2 * q ^ kl.2) := by
    funext n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl existsDenCast => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at existsDenCast
    rw [← existsDenCast, pow_add]
    ring
  rw [key]
  convert (summable_norm_sum_mul_antidiagonal_of_summable_norm hsa hsbImpl).of_norm.hasSum using 1
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsa hsbImpl, (hfsImpl τ).tsum_eq,
    (hgs τ).tsum_eq, pow_add]
  ring


theorem CorollariesCondition_10.pow (hN : 0 < N) {S : Subring ℂ} (hf : CorollariesCondition_10 N S.toAddSubgroup f) (n : ℕ) :
    CorollariesCondition_10 N S.toAddSubgroup fun τ => f τ ^ n := by
  induction n with
  | zero => simpa using CorollariesCondition_10.const (N := N) (I := S.toAddSubgroup) (c := 1) S.one_mem
  | succ n ih =>
    simp only [pow_succ]
    exact CorollariesCondition_10.mul hN (fun x hx y hy => S.mul_mem hx hy) ih hf

end Corollaries
