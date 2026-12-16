module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.EvalIffLogCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairLatticeTheory

open AbcStatement Matrix
open scoped Classical

namespace PrimeIntermediateFieldCondition_5

theorem cDistinct_21 {p : ℕ} [Fact p.Prime] {ν : Fin 2 → ZMod p}
    {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hν : ν ≠ 0) (hg : g ∈ matrixZMod_6 ν) (hu : IsUnit g) :
    ∃ c : ZMod p, c ≠ 0 ∧ ν ᵥ* g = c • ν := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨c, ?_, hc⟩
  rintro rfl
  obtain ⟨w, rfl⟩ := hu
  apply hν
  have h0 : ν ᵥ* (w * w⁻¹ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ).val = 0 := by
    rw [Units.val_mul, ← Matrix.vecMul_vecMul, hc, zero_smul, Matrix.zero_vecMul]
  simpa using h0

theorem zModIdentity_348 {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M] (ν : Fin 2 → ZMod p)
    (c : ZMod p) (hc : c ≠ 0) (f : (Fin 2 → ZMod p) → M) :
    ∑ t : ZMod p, f (t • c • ν) = ∑ t : ZMod p, f (t • ν) := by
  refine Fintype.sum_equiv (Equiv.mulRight₀ c hc) _ _ fun t => ?_
  simp [smul_smul]

end PrimeIntermediateFieldCondition_5

open PrimeIntermediateFieldCondition_5 in
theorem algebraicZMod : PrimeIntermediateFieldCondition_5 := by
  intro p _ L j Λ ν h hν hG
  obtain ⟨-, -, ⟨u, -, hu, -⟩, x, y, hxy, hσ⟩ := hG
  set s : AlgebraicImpl := ∑ t : ZMod p, (6 * x h (t • ν) ^ 2 - (u : AlgebraicImpl) / 2) with hs_defImpl
  have hs : s ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
    intro σ hMatrixZModEqAdd
    obtain ⟨g, hgA, hgu, hg⟩ := hσ σ hMatrixZModEqAdd
    obtain ⟨c, hc, hHnpos⟩ := cDistinct_21 hν hgA hgu
    have hMapMulIdentity : σ (u : AlgebraicImpl) = u := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hMatrixZModEqAdd _ u.2
    have hOneLeAlgebraMap : ∀ t : ZMod p, σ (x h (t • ν)) = x h (t • c • ν) := fun t => by
      rw [(hg h _).1, Matrix.smul_vecMul, hHnpos]
    simp only [hs_defImpl, map_sum, map_sub, map_mul, map_pow, map_div₀, map_ofNat, hMapMulIdentity, hOneLeAlgebraMap]
    exact zModIdentity_348 ν c hc fun a => 6 * x h a ^ 2 - (u : AlgebraicImpl) / 2
  refine ⟨⟨s, hs⟩, ?_⟩
  simp only [hs_defImpl]
  push_cast
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(hxy h _).1, hu]
  rfl

end Corollaries.EllipticTranscendence.PeriodPairLatticeTheory
