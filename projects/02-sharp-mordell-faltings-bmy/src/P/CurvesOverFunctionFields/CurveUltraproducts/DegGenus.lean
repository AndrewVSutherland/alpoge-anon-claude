import P.CurvesOverFunctionFields.CurveUltraproducts.Frames
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.Parshin.UnivFilterCondition

open Module FunctionFieldCurves

namespace FinrankSpanSingletonAlgebraMapEqTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K]

theorem submoduleIdentity_267 (L : CardInjectiveSupportMonomialPrimes) : pImpl k (0 : EqnLocallyOpensToBaseData k K) = Submodule.span k {(1 : K)} := by
  apply le_antisymm
  · intro f hf
    rw [L.placeCondition k K] at hf
    obtain ⟨c, rfl⟩ := L.ratFunc_15 k K f fun P => by simpa using hf P
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    simpa using algebraMapMembership_4 (F := K) L.placeCondition L.ratFunc (1 : k)

theorem finrankEqOne_2 (L : CardInjectiveSupportMonomialPrimes) : finrank k (pImpl k (0 : EqnLocallyOpensToBaseData k K)) = 1 := by
  rw [submoduleIdentity_267 L]
  exact finrank_span_singleton one_ne_zero

end FinrankSpanSingletonAlgebraMapEqTheory

open FinrankSpanSingletonAlgebraMapEqTheory in
theorem degGenus : GroundAvoidsCentersCondition := by
  intro L k K _ _ _ _ X w hg
  have hK : X.K.asIdealEqP = 2 * (genusImpl k K : ℤ) - 2 := L.ratFunc_7 k K X
  refine ⟨?_, ?_, ?_⟩
  · exact L.ratFunc_5 k K _
  · rintro rfl
    have h := L.saturationInProof k K X X.K
    rw [sub_self, finrankEqOne_2 L, hK] at h
    have h1 : finrank k (pImpl k X.K) = genusImpl k K := by omega
    unfold Frame.R
    have e : ((1 : ℕ) : ℤ) • X.K + 0 = X.K := by
      ext P
      simp
    rw [e]
    exact h1
  · intro hw
    have hdegImpl : ((w : ℤ) • X.K + 0).asIdealEqP = w * (2 * (genusImpl k K : ℤ) - 2) := by
      rw [add_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hK]
    have hlt : 2 * (genusImpl k K : ℤ) - 2 < ((w : ℤ) • X.K + 0).asIdealEqP := by
      rw [hdegImpl]
      have hg' : (2 : ℤ) ≤ genusImpl k K := by exact_mod_cast hg
      have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
      nlinarith
    have h := L.ratFunc_10 k K _ hlt
    rw [hdegImpl] at h
    unfold Frame.R
    have e : ((dim (genusImpl k K) w : ℕ) : ℤ) = (2 * w - 1) * (genusImpl k K - 1) := by
      unfold dim
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * w), Nat.cast_sub (by omega : 1 ≤ genusImpl k K)]
      ring
    have : (finrank k (pImpl k ((w : ℤ) • X.K + 0)) : ℤ) = (dim (genusImpl k K) w : ℕ) := by
      rw [h, e]
      ring
    exact_mod_cast this

end Arithmetic.Parshin.UnivFilterCondition
