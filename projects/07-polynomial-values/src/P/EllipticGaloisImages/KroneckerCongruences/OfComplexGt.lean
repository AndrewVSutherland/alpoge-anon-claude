module
public import P.EllipticGaloisImages.KroneckerCongruences.PeriodPair

@[expose] public section
namespace Corollaries

open UpperHalfPlane
open scoped Manifold

private lemma ofComplexEqMul_3 {l : ℕ} (hl : 0 < l) (τ : ℍ) :
    (ofComplexInProof l none τ : ℂ) = (l : ℂ) * τ := by
  have himImpl : 0 < ((l : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hl) τ.im_pos
  simp only [ofComplexInProof]
  rw [ofComplex_apply_of_im_pos himImpl]

private lemma mDiffOfComplex {l : ℕ} (hl : 0 < l) :
    MDiff (ofComplexInProof l none) := by
  intro τ
  have himImpl : 0 < ((l : ℂ) * τ).im := by
    rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    exact mul_pos (by exact_mod_cast hl) τ.im_pos
  have hmul : MDiff fun σ : ℍ => (l : ℂ) * σ := by
    rw [mdifferentiable_iff]
    exact (differentiable_id.const_mul (l : ℂ)).differentiableOn.congr fun z hz => by
      simp [ofComplex_apply_of_im_pos hz]
  exact (mdifferentiableAt_ofComplex himImpl).comp τ (hmul τ)

private lemma periodicIdentity_8 (N l : ℕ) (z : ℂ) :
    Function.Periodic.qParam N ((l : ℂ) * z) = Function.Periodic.qParam N z ^ l := by
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem SummableExpCondition.ofComplexGt {N A l : ℕ} (hl : 0 < l) {f : ℍ → ℂ} {β : ℕ → ℂ}
    (h : SummableExpCondition N A f β) :
    SummableExpCondition N (l * A) (fun τ => f (ofComplexInProof l none τ)) fun n =>
      if l ∣ n then β (n / l) else 0 := by
  refine ⟨fun τ => (h.1 _).comp τ (mDiffOfComplex hl τ), fun τ => ?_⟩
  have hs := h.2 (ofComplexInProof l none τ)
  rw [ofComplexEqMul_3 hl, periodicIdentity_8] at hs
  have hinj : Function.Injective fun m : ℕ => l * m := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left hl hab
  rw [← hinj.hasSum_iff]
  · rw [pow_mul]
    convert hs using 1
    funext m
    simp [Function.comp, Nat.mul_div_cancel_left m hl, pow_mul]
  · intro n hn
    have : ¬ l ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    simp [this]

theorem CorollariesCondition_10.ofComplexGt {N l : ℕ} (hl : 0 < l) {I : AddSubgroup ℂ} {f : ℍ → ℂ}
    (h : CorollariesCondition_10 N I f) : CorollariesCondition_10 N I fun τ => f (ofComplexInProof l none τ) := by
  obtain ⟨A, β, hβ, hA⟩ := h
  refine ⟨l * A, _, fun n => ?_, hA.ofComplexGt hl⟩
  split_ifs
  · exact hβ _
  · exact I.zero_mem

end Corollaries
