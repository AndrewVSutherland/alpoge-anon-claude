module

public import P.EllipticGaloisImages.ModularPolynomials.OfComplexEqAdd
public import P.EllipticGaloisImages.ModularPolynomials.HasSumIdentity
public import P.EllipticGaloisImages.ModularPolynomials.HasSumAlgebraMapCondition
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Minpoly

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

theorem existsIntegralClosureDiscriminant {m : ℕ} {x : ℕ × ℕ × ℕ}
    (hx : x ∈ divisorsAntidiagonalBiUnion m) :
    ∃ c : ℕ → integralClosure ℤ ℂ,
      HasSumAlgebraMapCondition m (m ^ 2) c fun τ ↦ discriminantInProof_2 (ofComplexInProof_2 x τ) := by
  obtain ⟨a, b, d⟩ := x
  obtain ⟨sumBound, hm, -⟩ := mulIff_5.1 hx
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦ hm (by simp [← sumBound, h])
  have ha : 0 < a := Nat.pos_of_ne_zero fun h ↦ hm (by simp [← sumBound, h])
  have ham : a ≤ m := sumBound ▸ Nat.le_mul_of_pos_right a hd
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.pow_le_pow_left ham 2)
  obtain ⟨c, -, -, hc⟩ := hasSumIdentity
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d) with aevalInProof_102
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  let z : integralClosure ℤ ℂ := ⟨ζ, hζ.isIntegral hd⟩
  let g : ℕ → ℕ := fun n ↦ a ^ 2 * n + r
  have hg : g.Injective := fun n k h ↦
    Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_right_cancel h)
  refine ⟨Function.extend g (fun n ↦ algebraMap ℤ _ (c n) * z ^ (b * (d - 1) + b * n)) 0,
    fun τ ↦ ?_⟩
  set T := Function.Periodic.qParam (m : ℝ) (τ : ℂ) with hT
  have hQ : Function.Periodic.qParam 1 (ofComplexInProof_2 (a, b, d) τ : ℂ) = ζ ^ b * T ^ (a ^ 2) := by
    have hmcImpl : (m : ℂ) = a * d := by exact_mod_cast sumBound.symm
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [ofComplexEqAdd hx, aevalInProof_102, hT]
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    rw [hmcImpl]
    field_simp
    ring
  have hValueNeZero_28 : ζ ^ (b * (d - 1)) * ζ ^ b = 1 := by
    rw [← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd, pow_mul',
      hζ.pow_eq_one, one_pow]
  have hsum := (hc (ofComplexInProof_2 (a, b, d) τ)).mul_left (ζ ^ (b * (d - 1)) * T ^ r)
  rw [← hg.hasSum_iff fun k hk ↦ by rw [Function.extend_apply' _ _ _ hk]; simp]
  convert hsum using 1
  · funext n
    simp only [Function.comp_apply, hg.extend_apply, hQ, g, z]
    simp [pow_add, pow_mul, mul_pow]
    ring
  · rw [hQ, hr, pow_add]
    linear_combination -(T ^ (a ^ 2) * T ^ r * discriminantInProof_2 (ofComplexInProof_2 (a, b, d) τ)) * hValueNeZero_28

end UpperHalfPlaneMatrixGroupsTheory_2
