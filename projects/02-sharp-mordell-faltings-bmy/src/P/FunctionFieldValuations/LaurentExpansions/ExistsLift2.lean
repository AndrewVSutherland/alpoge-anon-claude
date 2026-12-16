import P.FunctionFieldValuations.LaurentExpansions.Points

namespace Arithmetic.FunctionFieldValuations.LaurentExpansions.SingleNonnegMemSpanRangeIffExistsTheory
open AlgebraicFunctionFields.V

theorem exists_liftImpl {F A S R : Type} [Field F] [CommRing A] [Algebra F A] [CommRing S] [Algebra F S] [CommRing R]
    (φ : A →+* R) (ρ : S →+* R) (hρ : Function.Injective ρ) (hc : ∀ c, φ (algebraMap F A c) = ρ (algebraMap F S c))
    {s : Set A} (hs : Algebra.adjoin F s = ⊤) (h : ∀ a ∈ s, φ a ∈ ρ.range) : ∃ χ : A →ₐ[F] S, ∀ a, ρ (χ a) = φ a := by
  have H : ∀ a, φ a ∈ ρ.range := fun a => by
    have m : a ∈ Algebra.adjoin F s := hs ▸ Algebra.mem_top
    induction m using Algebra.adjoin_induction with
    | mem a m => exact h a m
    | algebraMap c => exact ⟨_, (hc c).symm⟩
    | add a b _ _ p q => rw [map_add]; exact add_mem p q
    | mul a b _ _ p q => rw [map_mul]; exact mul_mem p q
  choose χ hχ using H
  exact ⟨{ toFun := χ
           map_one' := hρ (by rw [hχ, map_one, map_one])
           map_mul' := fun a b => hρ (by rw [hχ, map_mul, map_mul, hχ, hχ])
           map_zero' := hρ (by rw [hχ, map_zero, map_zero])
           map_add' := fun a b => hρ (by rw [hχ, map_add, map_add, hχ, hχ])
           commutes' := fun c => hρ (by rw [hχ, hc]) }, hχ⟩

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [submoduleInProof_4 K L]

omit [IsAlgClosed K] [submoduleInProof_4 K L] in
theorem logBound_5 (P : valuationSubringInProof K L) (c : K) : P.1 (algebraMap K L c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | h
  · simp
  · exact (P.2.2 c h).le

omit [IsAlgClosed K] [submoduleInProof_4 K L] in
theorem constEqC (P : valuationSubringInProof K L) (c : K) : P.ev (algebraMap K L c) = c := P.optionEquivLeftEqAeval (by simp)

theorem ringHomEqCoeff {A : Type} (P : valuationSubringInProof K L) (w : A → L) (hw : ∀ a, P.1 (w a) ≤ 1) (c : A → K) (s : Finset A) :
    P.1 (∑ a ∈ s, c a • w a) ≤ 1 ∧ P.ev (∑ a ∈ s, c a • w a) = ∑ a ∈ s, c a * P.ev (w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, P.optionEquivLeftEqAeval (by simp)⟩
  | insert a s m ih =>
    have p : P.1 (c a • w a) ≤ 1 := by
      rw [Algebra.smul_def, map_mul]; exact mul_le_one' (logBound_5 P _) (hw a)
    rw [Finset.sum_insert m, Finset.sum_insert m, P.addIdentity_16 p ih.1, ih.2, Algebra.smul_def,
      P.searchProcedureMvPolynomial (logBound_5 P _) (hw a), constEqC]
    exact ⟨P.1.map_add_le (Algebra.smul_def (c a) (w a) ▸ p) ih.1, rfl⟩

end Arithmetic.FunctionFieldValuations.LaurentExpansions.SingleNonnegMemSpanRangeIffExistsTheory
