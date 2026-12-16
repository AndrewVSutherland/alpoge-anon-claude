import P.MilnorWoodMethod.BranchedCoverFunctions.EvalDistinctEqComapSubmodule

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace EventuallyBindEventuallyPureTheory

theorem addMemO (n : ℕ) (O : Set (Space (n + 1))) (hO : IsOpen O) (hNeInProof : O.Nonempty) :
    ∃ᶠ L in evalIdentity_9 n, ∃ s : ℂ, L.1 + s • L.2 ∈ O := by
  induction n with
  | zero =>
    obtain ⟨ξ, hξ⟩ := hNeInProof
    refine frequently_pure.2 ⟨ξ 0, ?_⟩
    convert hξ using 1
    funext j
    simp [Fin.fin_one_eq_zero j]
  | succ n ih =>
    obtain ⟨ξ, hξ⟩ := hNeInProof
    have hA : IsOpen {a : Space (n + 2) | evalDistinctEqComapSubmodule a (Fin.tail ξ) ∈ O} :=
      hO.preimage (differentiableGt_4 _).continuous
    have hpos : volume {a : Space (n + 2) | evalDistinctEqComapSubmodule a (Fin.tail ξ) ∈ O} ≠ 0 :=
      (hA.measure_pos _ ⟨Pi.single 0 (ξ 0), by rwa [mem_ofPred_eq, singleIdentity_65]⟩).ne'
    intro h
    simp only [evalIdentity_9, eventually_bind, eventually_map] at h
    obtain ⟨a, ha, h⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually h).exists
    refine ih (evalDistinctEqComapSubmodule a ⁻¹' O) (hO.preimage (differentiableInProof_3 a).continuous) ⟨_, ha⟩ (h.mono ?_)
    rintro L hL ⟨s, hs⟩
    rw [mem_preimage, addEqCons] at hs
    exact hL ⟨s, hs⟩

theorem evalIdentityNeBot (n : ℕ) : (evalIdentity_9 n).NeBot :=
  frequently_true_iff_neBot _ |>.1 ((addMemO n univ isOpen_univ univ_nonempty).mono fun _ _ => trivial)

theorem lastIdentity_7 (n : ℕ) : ∀ᶠ L in evalIdentity_9 n, L.1 (Fin.last n) = 0 ∧ L.2 (Fin.last n) = 1 := by
  induction n with
  | zero => exact eventually_pure.2 ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [evalIdentity_9, eventually_bind, eventually_map]
    refine Eventually.of_forall fun a => ih.mono fun L hL => ?_
    simpa only [← Fin.succ_last, Fin.cons_succ] using hL

end EventuallyBindEventuallyPureTheory

end Arithmetic.MilnorWood.BranchedCoverAnalysis
