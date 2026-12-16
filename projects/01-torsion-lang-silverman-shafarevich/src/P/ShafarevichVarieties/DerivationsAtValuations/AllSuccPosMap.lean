import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.ProdLeProdMulLeMul

set_option autoImplicit false
namespace ProjectiveVarieties
theorem allSuccPosMap : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → IsAlgebraicIntermediateField := by
  intro _ _ k K ι κ _ _ _ _ _ z w h
  obtain ⟨P, l, n, a, b⟩ := ProdLeProdMemRangeSuccIffTheory.all z h
  refine ⟨P, l + 1, l.succ_pos, n, fun O o => ?_⟩
  have g : 1 ≤ UniformBounds.ht z O := le_max_left _ _
  have c : ∀ i, O.valuation (z i) ≤ UniformBounds.ht z O := fun i => le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ i))
  have p : 0 < O.valuation (MvPolynomial.aeval z P) := zero_lt_iff.2 ((map_ne_zero _).2 n)
  refine le_trans ((le_div_iff₀' p).1 (max_le ((le_div_iff₀' p).2 ((mul_one _).trans_le (a O _ o g c))) (Finset.sup_le fun i _ => (le_div_iff₀' p).2 ?_))) (pow_le_pow_right₀ g l.le_succ)
  exact (map_mul _ _ _).ge.trans (b i O _ o g c)
end ProjectiveVarieties
