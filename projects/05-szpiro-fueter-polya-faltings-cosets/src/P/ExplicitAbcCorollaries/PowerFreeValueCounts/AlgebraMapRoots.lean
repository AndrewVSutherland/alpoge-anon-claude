module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.PowerSavingExponent

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

namespace CastRingHomSeparableCondition_16

theorem separableInProof_2 {K : Type*} [Field K] {g : K[X]} (hg : g.Separable) (c : K) :
    (g.comp (X + C c)).Separable := by
  obtain ⟨a, b, h⟩ := (separable_def' g).1 hg
  refine (separable_def' _).2 ⟨a.comp (X + C c), b.comp (X + C c), ?_⟩
  rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
  have h' := congrArg (fun p => p.comp (X + C c)) h
  simpa [add_comp, mul_comp] using h'

theorem subalgebraEndEqCastRingHom (f : ℤ[X]) (S : Finset ℤ) :
    (subalgebraEnd_4 f S).map (Int.castRingHom ℚ) =
      ∏ s ∈ S, (f.map (Int.castRingHom ℚ)).comp (X + C (s : ℚ)) := by
  simp [subalgebraEnd_4, Polynomial.map_prod, Polynomial.map_comp]

theorem addMemAlgebraMap {g : ℚ[X]} (hg : g ≠ 0) {c : ℚ} {z : ℂ}
    (hz : aeval z (g.comp (X + C c)) = 0) : z + (c : ℂ) ∈ (g.map (algebraMap ℚ ℂ)).roots := by
  rw [mem_roots_map hg, ← aeval_def]
  simpa [aeval_comp] using hz

def algebraMapRoots (g : ℚ[X]) : ℝ :=
  ∑ α ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ∑ β ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β - α‖

theorem normBoundInProof_168 {g : ℚ[X]} {α β : ℂ} (hα : α ∈ (g.map (algebraMap ℚ ℂ)).roots)
    (hβ : β ∈ (g.map (algebraMap ℚ ℂ)).roots) : ‖β - α‖ ≤ algebraMapRoots g := by
  classical
  unfold algebraMapRoots
  calc ‖β - α‖ ≤ ∑ β' ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β' - α‖ :=
        Finset.single_le_sum (f := fun β' => ‖β' - α‖) (fun _ _ => norm_nonneg _)
          (Multiset.mem_toFinset.2 hβ)
    _ ≤ _ := Finset.single_le_sum
        (f := fun α' => ∑ β' ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β' - α'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Multiset.mem_toFinset.2 hα)

theorem isCoprimeInProof_20 {g : ℚ[X]} (hg : g ≠ 0) {s t : ℤ} (hst : algebraMapRoots g < |(s : ℝ) - t|) :
    IsCoprime (g.comp (X + C (s : ℚ))) (g.comp (X + C (t : ℚ))) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra h
  push Not at h
  have hle := normBoundInProof_168 (addMemAlgebraMap hg h.1) (addMemAlgebraMap hg h.2)
  have e : (z + (((t : ℚ)) : ℂ)) - (z + (((s : ℚ)) : ℂ)) = ((t - s : ℤ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_intCast, Int.cast_sub, abs_sub_comm] at hle
  linarith

end CastRingHomSeparableCondition_16

theorem unfoldCastRingHom : CastRingHomSeparableCondition_16 := by
  unfold CastRingHomSeparableCondition_16
  intro f hf
  refine ⟨⌈CastRingHomSeparableCondition_16.algebraMapRoots (f.map (Int.castRingHom ℚ))⌉₊, fun S hS => ?_⟩
  rw [CastRingHomSeparableCondition_16.subalgebraEndEqCastRingHom]
  refine separable_prod' (fun s hs t ht hNeInProof => ?_)
    (fun s _ => CastRingHomSeparableCondition_16.separableInProof_2 hf _)
  refine CastRingHomSeparableCondition_16.isCoprimeInProof_20 hf.ne_zero ?_
  have h := hS s hs t ht hNeInProof
  have h' : ((⌈CastRingHomSeparableCondition_16.algebraMapRoots (f.map (Int.castRingHom ℚ))⌉₊ : ℕ) : ℝ) < |(s : ℝ) - t| := by
    exact_mod_cast h
  exact (Nat.le_ceil _).trans_lt h'

end Arithmetic.PolynomialAbcCorollaries
