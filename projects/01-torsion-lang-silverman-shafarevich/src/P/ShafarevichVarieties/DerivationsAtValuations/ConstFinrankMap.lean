import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.DerivationsAtValuations.FractionalIdealMinkowskiBound
import P.ShafarevichVarieties.DerivationsAtValuations.IntNsmulMem
set_option autoImplicit false

namespace ProjectiveVarieties.E
open NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl

theorem constFinrankMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → NumberFieldIdealCondition_5 → NumberFieldFinrankCondition_121 := by
  rintro o e ⟨c, h⟩
  refine ⟨fun σ => σ + (c + 3), ((e.searchInProof id fun _ => c + 3).2 .id (.const _)).1, fun σ N hN K _ _ M D g D0Impl hg => ?_⟩
  have d := OfRealLtOfRealIffOfNonnegMulLtMulTheory.inrLeCard K
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast D0Impl
  obtain ⟨h1, h2⟩ := h K (D ^ 2) (Nat.pow_pos D0Impl)
  generalize |(discr K : ℝ)| = x at d h1 h2 ⊢
  generalize finrank ℚ K = r at r1 h1 h2 ⊢
  have p : 0 ≤ valuationLePow c r x := (zero_le_one.trans d).trans (e.searchInProof_2 c 0 r 0 0 x 0 r1 d).1
  have ddImpl := one_le_mul_of_one_le_of_one_le D1 d
  obtain ⟨γ, t, t0, t1, a, b⟩ := MulNsmulNsmulAddTheory.rangeEqIdeal o.smoothHypersurfaces_5 g D0Impl (DerivationMvPolynomialCondition ((D ^ 2 : ℕ) * valuationLePow c r x))
    ⟨isIntegral_zero, fun ι => by rw [map_zero, norm_zero]; positivity⟩ h1 h2 hg
  refine ⟨γ, t, t0, t1.trans ((e.searchInProof_2 c 0 r 0 N x 0 r1 d).2.2.2.2.1.trans ((e.searchInProof_2 (c + N) (σ + (c + 3)) r r 0 x x r1 d).2.2.1 (by omega) le_rfl le_rfl)),
    fun O v i j => by simpa only [Nat.cast_one, one_mul] using a O v i j, fun i j => ⟨(b i j).1, fun ι => ((b i j).2 ι).trans ?_⟩⟩
  have k := e.searchInProof_2 0 0 r 0 2 (D * x) 0 r1 ddImpl
  have k1Impl : (D : ℝ) ^ 2 ≤ valuationLePow (0 + 2) r (D * x) := (pow_le_pow_left₀ (by positivity) ((le_mul_of_one_le_right (by positivity) d).trans k.1) 2).trans k.2.2.2.2.1
  have k2Impl := (e.searchInProof_2 c c r r 0 x (D * x) r1 d).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (by linarith) D1)
  rw [Nat.cast_pow]
  exact (mul_le_mul k1Impl k2Impl p ((sq_nonneg _).trans k1Impl)).trans ((e.searchInProof_2 (0 + 2) c r 0 0 (D * x) 0 r1 ddImpl).2.2.2.1.trans
    ((e.searchInProof_2 (0 + 2 + c + 1) (σ + (c + 3)) r r 0 (D * x) (D * x) r1 ddImpl).2.2.1 (by omega) le_rfl le_rfl))

end ProjectiveVarieties.E
