module
public import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition
public import P.VojtaSharpForm.GermDepthBounds.GermCoeProp

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)

namespace GermCondition_5

private theorem aevalEqOptionEquivLeft_8 {σ S : Type} [CommRing S] (y : S) (t : σ → S)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim y t) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval t : MvPolynomial σ ℤ →ₐ[ℤ] S).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

private theorem supportCoeffBound_15 {σ : Type} (P : MvPolynomial (Option σ) ℤ) (n : ℕ) :
    supportCoeff ((optionEquivLeft ℤ σ P).coeff n) ≤ supportCoeff P := by
  classical
  unfold supportCoeff
  have hc : ∀ m, ((optionEquivLeft ℤ σ P).coeff n).coeff m = P.coeff (m.optionElim n) := by
    intro m
    have := optionEquivLeft_coeff_some_coeff_none ℤ σ (m.optionElim n) P
    rwa [Finsupp.optionElim_apply_none, Finsupp.some_optionElim] at this
  have hinj : Set.InjOn (fun m : σ →₀ ℕ => m.optionElim n)
      ((optionEquivLeft ℤ σ P).coeff n).support := by
    intro m _ m' _ h
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h
  calc ∑ m ∈ ((optionEquivLeft ℤ σ P).coeff n).support,
        (((optionEquivLeft ℤ σ P).coeff n).coeff m).natAbs
      = ∑ a ∈ ((optionEquivLeft ℤ σ P).coeff n).support.image (fun m => m.optionElim n),
          (P.coeff a).natAbs := by
        rw [Finset.sum_image hinj]; simp [hc]
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro a ha
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
          exact (mem_support_coeff_optionEquivLeft ℤ).mp hm
        · intros; exact Nat.zero_le _

private theorem optionEquivLeftCoeff_3 {σ : Type} {X b : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (h : MatrixDerivationCondition X b P) (n : ℕ) : MatrixDerivationCondition X b ((optionEquivLeft ℤ σ P).coeff n) :=
  ⟨by
    by_cases hn : n ≤ P.totalDegree
    · exact (Nat.le_of_add_right_le (totalDegree_coeff_optionEquivLeft_add_le ℤ σ P n hn)).trans h.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree P none).trans_lt (by omega))]
      simp,
    (supportCoeffBound_15 P n).trans h.2⟩

end GermCondition_5

open GermCondition_5 in
theorem optionEquivLeftInjective : GermCondition_5 := by
  intro F _ 𝒢 a X L f hR hf rEqZero hvImpl
  obtain ⟨hA, P, hP0, hPs, hPe⟩ := hf
  obtain ⟨-, -, hX, hH⟩ := hR
  set p := optionEquivLeft ℤ (Fin 𝒢.s) P with hp
  have hp0 : p ≠ 0 := by
    intro h; exact hP0 ((optionEquivLeft ℤ (Fin 𝒢.s)).injective (by rw [← hp, h, map_zero]))
  set n := p.natTrailingDegree
  obtain ⟨q, hq⟩ : Polynomial.X ^ n ∣ p :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hq0Impl : q.coeff 0 = p.coeff n := by
    rw [hq, Polynomial.coeff_X_pow_mul']; simp
  set Q := (optionEquivLeft ℤ (Fin 𝒢.s)).symm q
  have hQ : ∀ {S : Type} [CommRing S] (y : S) (t : Fin 𝒢.s → S),
      aeval (fun o : Option (Fin 𝒢.s) => o.elim y t) Q =
        q.eval₂ (aeval t : MvPolynomial (Fin 𝒢.s) ℤ →ₐ[ℤ] S).toRingHom y := by
    intro S _ y t; rw [aevalEqOptionEquivLeft_8]; simp [Q]
  have hQf : aeval (fun o : Option (Fin 𝒢.s) => o.elim f 𝒢.T) Q = 0 := by
    rw [aevalEqOptionEquivLeft_8] at hPe
    rw [hQ]
    rw [← hp, hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hPe
    exact (mul_eq_zero.mp hPe).resolve_left (pow_ne_zero _ rEqZero)
  have hmem : ∀ o : Option (Fin 𝒢.s), o.elim f 𝒢.T ∈ 𝒢.z.A := by
    intro o; cases o
    · exact hA
    · exact 𝒢.mem _
  obtain ⟨-, hvalImpl⟩ := mvPolynomialIdentity_3 𝒢.z _ hmem Q
  have hcomp : (𝒢.z.val ∘ fun o : Option (Fin 𝒢.s) => o.elim f 𝒢.T) =
      fun o => o.elim 0 (𝒢.z.val ∘ 𝒢.T) := by
    funext o; cases o
    · exact hvImpl
    · rfl
  rw [hQf, valueEqZero_2, hcomp, hQ, Polynomial.eval₂_at_zero, hq0Impl] at hvalImpl
  refine hH (p.coeff n) ?_ ?_ hvalImpl.symm
  · exact mt Polynomial.trailingCoeff_eq_zero.mp hp0
  · simpa using sizeInProof_2 (by omega) le_rfl (sizeBound_2 (Nat.le_succ L)) (optionEquivLeftCoeff_3 hPs n)

end Arithmetic.V.SharpForm
