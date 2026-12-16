import Mathlib

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms.MetricBallTheory.CharZeroValuationSubringCondition_2.ExistsSubOneMemAndSmulEqZeroOfFgOfTheory

open MvPolynomial

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem mvPolynomialIdentity_78 (χ : A →ₐ[L] L) (y z : A) (P : MvPolynomial (Fin 2) L) :
    χ (aeval ![y, z] P) = eval ![χ y, χ z] P := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hvImpl : (fun i => χ (![y, z] i)) = ![χ y, χ z] := by
    funext i
    fin_cases i <;> rfl
  rw [hvImpl]
  exact congrFun (MvPolynomial.aeval_eq_eval _) P

theorem rangeIdeal_2 (y z : A) (F : MvPolynomial (Fin 2) L)
    (hkerImpl : ∀ G : MvPolynomial (Fin 2) L, aeval ![y, z] G = 0 → F ∣ G) (hF : aeval ![y, z] F = 0)
    (hfin : Module.Finite (aeval (R := L) ![y, z]).range A)
    (hptImpl : ∀ J : Ideal A, J ≠ ⊤ → ∃ χ : A →ₐ[L] L, J ≤ RingHom.ker χ) :
    F.coeff 0 = 0 ↔ ∃ χ : A →ₐ[L] L, χ y = 0 ∧ χ z = 0 := by
  constructor
  · intro h0
    have hJImpl : Ideal.span {y, z} ≠ (⊤ : Ideal A) := by
      intro hJImpl
      set B := (aeval (R := L) ![y, z]).range
      have hyBImpl : y ∈ B := ⟨X 0, by simp⟩
      have hBBound_8 : z ∈ B := ⟨X 1, by simp⟩
      let I : Ideal B := Ideal.span {⟨y, hyBImpl⟩, ⟨z, hBBound_8⟩}
      have hle : (⊤ : Submodule B A) ≤ I • ⊤ := by
        intro x _
        have hx : x ∈ Ideal.span {y, z} := hJImpl ▸ Submodule.mem_top
        obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
        have h1 : (⟨y, hyBImpl⟩ : B) • a ∈ I • (⊤ : Submodule B A) :=
          Submodule.smul_mem_smul (Ideal.subset_span (by simp)) Submodule.mem_top
        have h2 : (⟨z, hBBound_8⟩ : B) • b ∈ I • (⊤ : Submodule B A) :=
          Submodule.smul_mem_smul (Ideal.subset_span (by simp)) Submodule.mem_top
        have e1 : (⟨y, hyBImpl⟩ : B) • a = a * y := by
          rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
        have e2 : (⟨z, hBBound_8⟩ : B) • b = b * z := by
          rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
        rw [← e1, ← e2]
        exact Submodule.add_mem _ h1 h2
      obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I ⊤
        (Module.Finite.fg_top) hle
      have hr' : r = 0 := by
        have := hr0 1 Submodule.mem_top
        rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at this
        exact Subtype.ext this
      rw [hr', zero_sub, neg_mem_iff] at hr
      obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp hr
      obtain ⟨P, hP⟩ := p.2
      obtain ⟨Q, hQ⟩ := q.2
      have hG : aeval ![y, z] (P * X 0 + Q * X 1 - 1) = 0 := by
        have := congrArg Subtype.val hpq
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_one] at this
        have hP' : aeval ![y, z] P = p := hP
        have hQ' : aeval ![y, z] Q = q := hQ
        simp only [map_sub, map_add, map_mul, aeval_X, map_one]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hP', hQ', this, sub_self]
      obtain ⟨H, hH⟩ := hkerImpl _ hG
      have := congrArg constantCoeff hH
      simp only [map_sub, map_add, map_mul, constantCoeff_X, mul_zero, add_zero, map_one, zero_sub] at this
      rw [constantCoeff_eq, h0, zero_mul] at this
      exact one_ne_zero (neg_eq_zero.mp this)
    obtain ⟨χ, hχ⟩ := hptImpl _ hJImpl
    exact ⟨χ, hχ (Ideal.subset_span (by simp)), hχ (Ideal.subset_span (by simp))⟩
  · rintro ⟨χ, hy, hz⟩
    have := congrArg χ hF
    rw [mvPolynomialIdentity_78, hy, hz, map_zero] at this
    have h00Impl : (![0, 0] : Fin 2 → L) = 0 := by
      funext i
      fin_cases i <;> rfl
    rw [h00Impl, eval_zero, constantCoeff_eq] at this
    exact this

end Arithmetic.MilnorWood.GenusImpl.NormalForms.MetricBallTheory.CharZeroValuationSubringCondition_2.ExistsSubOneMemAndSmulEqZeroOfFgOfTheory
