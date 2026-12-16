import Mathlib
import P.TranscendenceValuations.ProjectiveLineMaps.BinaryPolynomial2
import P.TranscendenceValuations.ProjectiveLineMaps.DerivativeEqSubmodule

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open Polynomial

namespace C

theorem mvPolynomialInProof_638 : ProjectiveLineDynamics.mvPolynomialInProof_2.derivativeEqSubmodule := by
  intro L _ _ m submoduleInProof submoduleInProof_682
  classical
  obtain ⟨⟨hfin, hcard⟩, hSLeUniv⟩ := ProjectiveLineDynamics.derivativeEqSubmodule submoduleInProof_682
  have hNeInProof : submoduleInProof ≠ 0 := submoduleInProof_682.1.ne_zero
  have hlc : submoduleInProof.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hNeInProof
  refine ⟨submoduleInProof.leadingCoeff.roots.toFinset ∪ hfin.toFinset.image Prod.fst, ?_, ?_⟩
  · have h1 : submoduleInProof.leadingCoeff.roots.toFinset.card ≤ m :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((C.coeffIff_6.mp le_rfl submoduleInProof.natDegree).trans submoduleInProof_682.2.2.1))
    have h2 : (hfin.toFinset.image Prod.fst).card ≤ 2 * m ^ 3 :=
      Finset.card_image_le.trans (by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard)
    have := Finset.card_union_le submoduleInProof.leadingCoeff.roots.toFinset (hfin.toFinset.image Prod.fst)
    omega
  · intro x hx hspImpl
    rw [Finset.mem_union, not_or] at hx
    have hLogLeLx : submoduleInProof.leadingCoeff.eval x ≠ 0 := fun h0 =>
      hx.1 (Multiset.mem_toFinset.2 ((mem_roots hlc).2 h0))
    have hno : ∀ y, (x, y) ∈ polynomialEvalEval submoduleInProof → (x, y) ∉ polynomialEvalEval (derivative submoduleInProof) := fun y h1 h2 =>
      hx.2 (Finset.mem_image.2 ⟨(x, y), (Set.Finite.mem_toFinset hfin).2 ⟨h1, h2⟩, rfl⟩)
    have hfne : ringHomBound submoduleInProof x ≠ 0 := C.submoduleNeZero submoduleInProof_682 x
    have hsetImpl : (↑(pts submoduleInProof x) : Set L) = {y : L | (x, y) ∈ polynomialEvalEval submoduleInProof} := by
      ext y
      rw [Finset.mem_coe]
      unfold pts
      rw [Multiset.mem_toFinset, mem_roots hfne, IsRoot.def]
      unfold ringHomBound
      rw [map_evalRingHom_eval]
      exact Iff.rfl
    rw [← Set.ncard_coe_finset, hsetImpl]
    exact hSLeUniv x hLogLeLx hspImpl hno

end C

end ProjectiveLineDynamics
