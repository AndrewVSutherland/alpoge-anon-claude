module
public import P.EllipticGaloisImages.KroneckerCongruences.CorollariesCondition10Mul
public import P.EllipticGaloisImages.KroneckerCongruences.Rename

@[expose] public section
namespace Corollaries

open UpperHalfPlane

variable {σ : Type*} {N : ℕ} {S : Subring ℂ} {I : AddSubgroup ℂ} {P Q : ℍ → MvPolynomial σ ℂ}

private theorem toAddSubgroupConst :
    CoeffCondition_8 (σ := σ) N S.toAddSubgroup fun _ => 1 := by
  simpa using mvPolynomialGt_6 (σ := σ) (CorollariesCondition_10.const (N := N) (I := S.toAddSubgroup) S.one_mem)

theorem CoeffCondition_8.mul (hN : 0 < N) (hI : ∀ x ∈ S, ∀ y ∈ I, x * y ∈ I)
    (hP : CoeffCondition_8 N S.toAddSubgroup P) (hQ : CoeffCondition_8 N I Q) :
    CoeffCondition_8 N I fun τ => P τ * Q τ := by
  classical
  intro m
  change CorollariesCondition_10 N I fun τ => (P τ * Q τ).coeff m
  simp only [MvPolynomial.coeff_mul]
  exact CorollariesCondition_10.mprInProof _ fun x _ =>
    CorollariesCondition_10.mul hN (fun a ha b hb => hI a ha b hb) (hP x.1) (hQ x.2)

theorem CoeffCondition_8.mul' (hN : 0 < N) (hI : ∀ x ∈ S, ∀ y ∈ I, x * y ∈ I)
    (hP : CoeffCondition_8 N I P) (hQ : CoeffCondition_8 N S.toAddSubgroup Q) :
    CoeffCondition_8 N I fun τ => P τ * Q τ := by
  rw [show (fun τ => P τ * Q τ) = fun τ => Q τ * P τ from funext fun τ => mul_comm _ _]
  exact hQ.mul hN hI hP


theorem CoeffCondition_8.pow (hN : 0 < N) (hP : CoeffCondition_8 N S.toAddSubgroup P) (n : ℕ) :
    CoeffCondition_8 N S.toAddSubgroup fun τ => P τ ^ n := by
  induction n with
  | zero => simpa using toAddSubgroupConst (σ := σ) (N := N) (S := S)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hN (fun a ha b hb => S.mul_mem ha hb) hP

theorem CoeffCondition_8.eval₂ (hN : 0 < N) {ι : Type*} (Φ : MvPolynomial ι ℤ)
    {h : ι → ℍ → MvPolynomial σ ℂ} (hh : ∀ i, CoeffCondition_8 N S.toAddSubgroup (h i)) :
    CoeffCondition_8 N S.toAddSubgroup fun τ =>
      MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial σ ℂ)) (fun i => h i τ) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    have key : (fun τ => MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial σ ℂ)) (fun i => h i τ)
        (MvPolynomial.C a)) = fun _ => MvPolynomial.C ((a : ℤ) : ℂ) :=
      funext fun _ => by rw [MvPolynomial.eval₂_C]; simp
    rw [key]
    exact mvPolynomialGt_6 (CorollariesCondition_10.const (intCast_mem S a))
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul hN (fun a ha b hb => S.mul_mem ha hb) (hh i)

end Corollaries
