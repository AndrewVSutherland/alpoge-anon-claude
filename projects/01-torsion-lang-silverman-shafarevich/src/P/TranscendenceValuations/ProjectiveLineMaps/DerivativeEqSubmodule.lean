import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.EvalEvalBivariate
import P.TranscendenceValuations.ProjectiveLineMaps.MvPolynomialIdeal
import P.TranscendenceValuations.ProjectiveLineMaps.DegreeLTEvalEval

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open Polynomial

variable {L : Type} [Field L]

theorem derivativeEqSubmodule [CharZero L] {m : ℕ} {submoduleInProof : L[X][X]} (submoduleInProof_682 : IrreducibleSubmoduleCondition m submoduleInProof) :
    ((polynomialEvalEval submoduleInProof ∩ polynomialEvalEval (derivative submoduleInProof)).Finite ∧
        (polynomialEvalEval submoduleInProof ∩ polynomialEvalEval (derivative submoduleInProof)).ncard ≤ 2 * m ^ 3) ∧
      ∀ x : L, submoduleInProof.leadingCoeff.eval x ≠ 0 → (submoduleInProof.map (evalRingHom x)).Splits →
        (∀ y : L, (x, y) ∈ polynomialEvalEval submoduleInProof → (x, y) ∉ polynomialEvalEval (derivative submoduleInProof)) →
        {y : L | (x, y) ∈ polynomialEvalEval submoduleInProof}.ncard = natDegreeInProof_2 submoduleInProof := by
  classical
  refine ⟨?_, ?_⟩
  · have prodMulDistribHprod : derivative submoduleInProof ∈ box m m := by
      show mvPolynomialLeOne (derivative submoduleInProof) ≤ m ∧ natDegreeInProof_2 (derivative submoduleInProof) ≤ m
      refine ⟨C.coeffIff_6.mpr (fun j => ?_), ?_⟩
      · rw [coeff_derivative, ← Nat.cast_succ]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast, add_zero]
        exact (C.coeffIff_6.mp le_rfl (j + 1)).trans submoduleInProof_682.2.2.1
      · exact (natDegree_derivative_le submoduleInProof).trans ((Nat.sub_le _ _).trans submoduleInProof_682.2.2.2.2)
    have hdvd : ¬ submoduleInProof ∣ derivative submoduleInProof := by
      intro h
      have hb : 1 ≤ natDegreeInProof_2 submoduleInProof := submoduleInProof_682.2.2.2.1
      have hdegImpl : submoduleInProof.natDegree ≠ 0 := by
        intro h0
        have : natDegreeInProof_2 submoduleInProof = 0 := h0
        omega
      have hd0Impl : derivative submoduleInProof ≠ 0 := fun h0 => hdegImpl (natDegree_eq_zero_of_derivative_eq_zero h0)
      have e1 := natDegree_le_of_dvd h hd0Impl
      have e2 := natDegree_derivative_lt hdegImpl
      omega
    have hfin : (polynomialEvalEval submoduleInProof ∩ polynomialEvalEval (derivative submoduleInProof)).Finite := by
      by_contra hinf
      obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (m ^ 2 * (m + m) + 1)
      have := C2Impl submoduleInProof_682 prodMulDistribHprod hdvd t (fun z hz => ht hz)
      omega
    refine ⟨hfin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have := C2Impl submoduleInProof_682 prodMulDistribHprod hdvd hfin.toFinset (fun z hz => (Set.Finite.mem_toFinset hfin).1 hz)
    calc _ ≤ m ^ 2 * (m + m) := this
      _ = 2 * m ^ 3 := by ring
  · intro x hlc hspImpl hno
    obtain ⟨f, hf⟩ : ∃ f : L[X], f = submoduleInProof.map (evalRingHom x) := ⟨_, rfl⟩
    rw [← hf] at hspImpl
    have hdegImpl : f.natDegree = natDegreeInProof_2 submoduleInProof := by
      rw [hf]
      exact natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [coe_evalRingHom])
    have hfne : f ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hdegImpl
      have := submoduleInProof_682.2.2.2.1
      omega
    have logHeightLeFinrank : ∀ y, f.eval y = evalEval x y submoduleInProof := fun y => by rw [hf, map_evalRingHom_eval]
    have hDerivativeEqEvalEval : ∀ y, (derivative f).eval y = evalEval x y (derivative submoduleInProof) := fun y => by
      rw [hf, derivative_map, map_evalRingHom_eval]
    have hRootEqBy : f.roots.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro y
      rw [count_roots]
      by_contra hlt
      push_neg at hlt
      obtain ⟨hr, hdr⟩ := (one_lt_rootMultiplicity_iff_isRoot hfne).1 hlt
      rw [IsRoot.def, logHeightLeFinrank] at hr
      rw [IsRoot.def, hDerivativeEqEvalEval] at hdr
      exact hno y hr hdr
    have hsetImpl : {y : L | (x, y) ∈ polynomialEvalEval submoduleInProof} = ↑f.roots.toFinset := by
      ext y
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hfne, IsRoot.def, logHeightLeFinrank]
      exact Iff.rfl
    rw [hsetImpl, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hRootEqBy,
      ← hspImpl.natDegree_eq_card_roots, hdegImpl]

end ProjectiveLineDynamics
