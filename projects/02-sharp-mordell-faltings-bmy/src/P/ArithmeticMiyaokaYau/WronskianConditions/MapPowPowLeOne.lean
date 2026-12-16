import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem mapPowPowLeOne : SpanFinrankConditionCondition := by
  intro T hb h1 h2 h3 h4 L Ω F _ _ _ _ _ _ t₀ hB X b hg A hA hf η hη
  obtain ⟨S, M, E, μ, hM, hE, hμ⟩ := h1 L Ω F t₀ hB X b hg (η / 3) (by positivity)
  obtain ⟨S', M', P, p1, p2, p3Impl⟩ := h4 L Ω F t₀ hB hg X b S M hM E μ hE A hA hf
  have μ1 : ∀ n : ℕ, b.1 (μ ^ n) ≤ 1 := fun n => by
    rw [map_pow]
    exact pow_le_one' hE.small.2.le n
  refine ⟨S', M', P, μ ^ 3, p1, pow_ne_zero _ hE.small.1, μ1 3, ?_, p2, fun φ hφ g hg' => ?_⟩
  · rw [map_pow, subEqCard_2]
    push_cast
    linarith
  obtain ⟨f, f1, f2, f3Impl⟩ := h3 L Ω F t₀ hB hg X b S M hM hE.primInProof E hE.mulMemOfReal A hA (μ • φ)
    ((hb L Ω F t₀ hB X b S M hM.pre 2).2.2.1 (spanIdentityEq hE.small.2.le (aMembership_8 ((tailGtIff_2 ..).mp hφ).1)))
    (p3Impl φ hφ) g hg'
  convert addIdentity_7 (affinePointSubset (fun _ h => aMembership_8 (Set.mem_union_left (prodsImpl A (tailGt X b.1 30)) h))
    (h2 L Ω F t₀ hB hg X b S M hM E μ hE f f1 f2))
    (spanIdentityEq (μ1 2) (affinePointSubset (fun _ h => aMembership_8 (Set.mem_union_right _ h)) f3Impl)) using 1
  simp only [Algebra.smul_def, map_pow]
  ring

end Arithmetic.Parshin.Loc
