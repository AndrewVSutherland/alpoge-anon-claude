module
public import P.SmallPlaneModels.SectionLatticeNorms.ExistsMatrixIsUnit
public import P.SmallPlaneModels.SectionLatticeNorms.SizeIffSubmodule

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {E : F[X][Y]}
  (hE : TranscendentalTranscendentalMonic x y E) (submoduleSpanInProof_53 : (sizeMax F J).finsuppEqAdd.size E ≤ G^[i] b)
include hG hE submoduleSpanInProof_53

theorem TranscendentalTranscendentalMonic.sumIffSubmodule_2 {ι : Type*} [Fintype ι] {u : ι → K} (hι : Nat.card ι ≤ G^[i] b)
    (hu : ∀ a, SizeMaxSizeCondition F J x y (G^[i] b) (u a)) :
    ∃ z : ι → ι → F, (∀ a l, (sizeMax F J).size (z a l) ≤ G^[i + 22] b) ∧
      ∀ c : ι → F, ∑ a, c a • u a = 0 ↔ c ∈ Submodule.span F (Set.range z) := by
  obtain ⟨N, M, hMs, hM⟩ := TranscendentalTranscendentalMonic.existsMatrixIsUnit_2 hG hE submoduleSpanInProof_53 hι hu
  obtain ⟨z, hzs, hz⟩ := sizeIffSubmodule hG (hG.up hι (by omega)) hMs
  exact ⟨z, fun a l => hG.up (hzs a l) (by omega), fun c => (hM c).trans (hz c)⟩

end Arithmetic.CurveReduction
