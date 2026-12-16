import P.DiophantineApplications.TwoAdicOcticApproximation.TwoNotation

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
local notation "A" => subringInProof_32 K t
local notation "T" => sumIffAeval K t

variable {C : RealDepData K t} {μ φ a δ : subringInProof_32 K t}
namespace matrixInProof_2

theorem powIdentity_1197 (N : matrixInProof_2 C μ φ a δ) : C.z ^ 4 - 1 =
    μ ^ 4 * (μ ^ 5 * φ ^ 16 * a + 3 * μ ^ 2 * φ ^ 8 * a ^ 2 + μ ^ 7 * φ ^ 16 * a ^ 3 + a ^ 4 : subringInProof_32 K t) := by
  rw [N.hz]
  linear_combination (μ * a * (2 + μ ^ 4 * φ ^ 8) + 3 * μ ^ 2 * a ^ 2 + μ ^ 3 * a ^ 3 * (2 + μ ^ 4 * φ ^ 8)) * N.two

theorem starIdentity_2 (N : matrixInProof_2 C μ φ a δ) : ∃ r, C.x ^ 4 + 1 - T ^ 4 - C.z ^ 4 = μ ^ 4 * φ ^ 4 * (δ ^ 4 + φ ^ 4 * μ ^ 2 * r) := by
  obtain ⟨r, hr⟩ := powIdentity_215 μ (φ ^ 8) a (φ * δ) T N.two
  rw [← N.hz, ← N.hx] at hr
  exact ⟨r, by linear_combination hr + μ ^ 2 * r * N.two⟩

theorem nonnegativeLeMax (N : matrixInProof_2 C μ φ a δ) (k₀ : A) :
    pairedWronskianRatio (g0Impl C.x C.z * C.p - k₀ * (T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5) - (T ^ 7 * -(T * C.p) + C.p)) ≤
      max (pairedWronskianRatio (μ ^ 8 * φ ^ 4)) (pairedWronskianRatio (C.p - k₀ * C.x * C.z)) := by
  obtain ⟨r, he⟩ := N.starIdentity_2
  have hP := N.powIdentity_1197
  have e1 : g0Impl C.x C.z * C.p - k₀ * (T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5) - (T ^ 7 * -(T * C.p) + C.p) =
      μ ^ 8 * φ ^ 4 * ((δ ^ 4 + φ ^ 4 * μ ^ 2 * r) *
        (μ ^ 5 * φ ^ 16 * a + 3 * μ ^ 2 * φ ^ 8 * a ^ 2 + μ ^ 7 * φ ^ 16 * a ^ 3 + a ^ 4) * C.p) +
      (C.x ^ 4 * T ^ 4 - C.z ^ 4) * (C.p - k₀ * C.x * C.z) := by
    unfold g0Impl
    linear_combination (C.z ^ 4 - 1) * C.p * he + μ ^ 4 * φ ^ 4 * (δ ^ 4 + φ ^ 4 * μ ^ 2 * r) * C.p * hP
  rw [e1]
  exact addGt_3 ((nonnegativeBound _ _).trans (le_max_left _ _)) ((nonnegativeBound_3 _ _).trans (le_max_right _ _))
end matrixInProof_2

end Arithmetic.TwoAdicEighthPowers
