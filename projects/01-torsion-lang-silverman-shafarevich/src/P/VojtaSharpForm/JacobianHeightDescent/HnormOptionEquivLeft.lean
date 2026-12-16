module

public import P.VojtaSharpForm.JacobianHeightDescent.SizeDimCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)

namespace MvPolynomialPolynomialCondition_5

lemma aevalEqOptionEquivLeft_2 {σ K : Type} [CommRing K] (y : K) (x : σ → K)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim y x) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval x).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

lemma coeffLeSupportCoeff {σ : Type} (P : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (P.coeff m).natAbs ≤ supportCoeff P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm]
    simp

lemma aevalEqZero_185 {F : Type} [Field F] (𝒢 : Germ F) {σ : Type} (x : σ → 𝒢.K)
    (hx : ∀ i, x i ∈ 𝒢.z.A) (g : 𝒢.K) (hg : g ∈ 𝒢.z.A) (hg0 : g ≠ 0) (hvalImpl : 𝒢.z.val g = 0)
    (Q : Polynomial (MvPolynomial σ ℤ)) (hQ : Q.eval₂ (aeval x).toRingHom g = 0) :
    aeval (𝒢.z.val ∘ x) (Q.coeff Q.natTrailingDegree) = 0 := by
  set θ : MvPolynomial σ ℤ →+* 𝒢.z.A := (aeval fun i => (⟨x i, hx i⟩ : 𝒢.z.A)).toRingHom
  have hθ : 𝒢.z.A.subtype.comp θ = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [θ]
    · intro i; simp [θ]
  have hAevalIdentity_50 : 𝒢.z.φ.comp θ = (aeval (𝒢.z.val ∘ x)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [θ]
    · intro i; simp [θ, PointImpl.val, hx i]
  set gAImpl : 𝒢.z.A := ⟨g, hg⟩
  have hgA : gAImpl ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
  have hφg : 𝒢.z.φ gAImpl = 0 := by simpa [PointImpl.val, hg, gAImpl] using hvalImpl
  obtain ⟨R, hR⟩ : Polynomial.X ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h1 : Q.eval₂ θ gAImpl = 0 := by
    apply Subtype.val_injective
    have := Polynomial.hom_eval₂ Q θ 𝒢.z.A.subtype gAImpl
    simp only [Subring.coe_subtype] at this
    rw [this, hθ]
    simpa [gAImpl] using hQ
  have h2 : R.eval₂ θ gAImpl = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hgA)
  have h3 : Q.coeff Q.natTrailingDegree = R.coeff 0 := by
    have := Polynomial.coeff_X_pow_mul R Q.natTrailingDegree 0
    rw [← hR, zero_add] at this
    exact this
  have h4 := Polynomial.hom_eval₂ R θ 𝒢.z.φ gAImpl
  rw [h2, hφg, Polynomial.eval₂_at_zero, map_zero, hAevalIdentity_50] at h4
  rw [h3]
  exact h4.symm

end MvPolynomialPolynomialCondition_5

open MvPolynomialPolynomialCondition_5 in
theorem hnormOptionEquivLeft : MvPolynomialPolynomialCondition_5 := by
  intro F _ 𝒢 X L g hg hg0 hvalImpl ⟨P, hP0, ⟨hdegImpl, hnorm⟩, boundedDegree_141⟩
  set Q := optionEquivLeft ℤ (Fin 𝒢.s) P
  refine ⟨Q.coeff Q.natTrailingDegree, ?_, ?_, ?_, ?_⟩
  · have hQ : Q ≠ 0 := by simpa [Q] using hP0
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hQ
  · exact (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans hdegImpl
  · intro e
    rw [optionEquivLeft_coeff_coeff]
    exact (coeffLeSupportCoeff _ _).trans hnorm
  · refine aevalEqZero_185 𝒢 𝒢.T 𝒢.mem g hg hg0 hvalImpl Q ?_
    rw [← aevalEqOptionEquivLeft_2]
    exact boundedDegree_141

end Arithmetic.V.SharpForm
