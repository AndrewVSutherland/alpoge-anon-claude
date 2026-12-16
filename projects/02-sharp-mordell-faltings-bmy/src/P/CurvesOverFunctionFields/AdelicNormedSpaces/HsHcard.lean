import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair

open Module

namespace NPowNpowTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem mulLeAdd_25 (hL : CardInjectiveSupportMonomialPrimes) (A B : EqnLocallyOpensToBaseData k F) : pImpl k A * pImpl k B ≤ pImpl k (A + B) := by
  rw [Submodule.mul_le]
  intro f hf g hg
  rw [hL.placeCondition k F] at hf hg ⊢
  intro P
  have h := P.algebraMapInProof_3 hL.unfoldVAdd (hf P) (hg P)
  exact P.leTransInProof (by simp only [Finsupp.add_apply]; omega) h

omit [IrreducibleSubmoduleCondition k F] in
theorem powEqNPow (M : Submodule k F) (n : ℕ) : M ^ n = @NPow.npow (Submodule k F) Monoid.toNPow n M := by
  induction n with
  | zero => rw [Submodule.pow_zero]; exact (pow_zero M).symm
  | succ n ih => rw [Submodule.pow_succ, ih]; exact (pow_succ M n).symm

theorem nPowBound (hL : CardInjectiveSupportMonomialPrimes) (A : EqnLocallyOpensToBaseData k F) (n : ℕ) :
    @NPow.npow (Submodule k F) Monoid.toNPow n (pImpl k A) ≤ pImpl k (n • A) := by
  rw [← powEqNPow]
  induction n with
  | zero =>
    rw [Submodule.pow_zero, zero_smul, Submodule.one_le]
    simpa using algebraMapMembership_4 (k := k) (F := F) hL.placeCondition hL.ratFunc 1
  | succ n ih =>
    rw [Submodule.pow_succ, succ_nsmul]
    exact (mul_le_mul' ih le_rfl).trans (mulLeAdd_25 hL _ _)

theorem submoduleInProof_550 (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k F) (U U₁ : Submodule k F) (hU : U ≤ X.R 2 0)
    (h₁ : U₁ ≤ U) : Module.Finite k (U₁ ^ 95 * U ^ 5 : Submodule k F) := by
  have hA : U ≤ pImpl k ((2 : ℤ) • X.K + 0) := hU
  have hle : U₁ ^ 95 * U ^ 5 ≤ pImpl k (95 • ((2 : ℤ) • X.K + 0) + 5 • ((2 : ℤ) • X.K + 0)) :=
    (mul_le_mul' ((pow_le_pow_left' (h₁.trans hA) 95).trans (nPowBound hL _ 95))
      ((pow_le_pow_left' hA 5).trans (nPowBound hL _ 5))).trans (mulLeAdd_25 hL _ _)
  have := hL.ratFunc_5 k F (95 • ((2 : ℤ) • X.K + 0) + 5 • ((2 : ℤ) • X.K + 0))
  exact Submodule.finiteDimensional_of_le hle

end NPowNpowTheory

open NPowNpowTheory in
theorem hsHcard : TowerConstantsFinrankCondition_2 := by
  intro hL hCompInProof_9 nPow argInProof_13 k F _ _ _ _ X U U₁ c E hU h₁ hdim hg transcendentalAlgebraMap_9 h2 hlo hhi
  obtain ⟨s, hs, s', hs', Γ, hs0, hFinitePlaceIdentity_2, hcard, hΓ⟩ := hCompInProof_9 k F U₁ E X.K transcendentalAlgebraMap_9 h2
  obtain ⟨W, hRangeEqBy_10, hFiniteDimensionalIdentity, hCardEqCardImageLe_3, hOrder⟩ := nPow k F X U c Γ hU hdim hg (by omega)
    fun P hP => (hΓ P hP).1
  have hT := argInProof_13 k F s s' Γ W 95 hs0 hFinitePlaceIdentity_2 (fun P hP => (hΓ P hP).2) hFiniteDimensionalIdentity hOrder
  have hspanImpl : Submodule.span k {s, s'} ≤ U₁ := by
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hs
    · exact hs'
  have hle : (Submodule.span k {s, s'} ^ 95 * W : Submodule k F) ≤ U₁ ^ 95 * U ^ 5 :=
    mul_le_mul' (pow_le_pow_left' hspanImpl 95) hRangeEqBy_10
  have := submoduleInProof_550 hL X U U₁ hU h₁
  have e := powEqNPow (Submodule.span k {s, s'}) 95
  replace hT := e ▸ hT
  have key : (95 + 1) * finrank k W ≤ finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F) :=
    le_trans hT (Submodule.finrank_mono hle)
  generalize finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F) = b at key ⊢
  generalize finrank k W = a at key hCardEqCardImageLe_3
  omega

end Arithmetic.FunctionFieldCurves.Pair
