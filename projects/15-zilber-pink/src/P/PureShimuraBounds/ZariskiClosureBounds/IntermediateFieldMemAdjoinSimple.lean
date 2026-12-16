import Mathlib
import P.PureShimuraBounds.ZariskiClosureBounds.ContainsSpecialLinearDetCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses.idealMvPowerSeries
open Polynomial

theorem factorialEqA (R : ℕ) (a : ℂ) (ha : IsAlgebraicSubringCondition R a) (σ : ℂ ≃+* ℂ) : (σ ^ R.factorial) a = a := by
  classical
  obtain ⟨P, p0, d, -, e⟩ := ha
  let S : Finset ℂ := (P.aroots ℂ).toFinset
  have mem : ∀ z, z ∈ S ↔ aeval z P = 0 := fun z => by
    simp only [S, Multiset.mem_toFinset, mem_aroots', ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℤ ℂ).injective_int, p0,
      not_false_eq_true, true_and]
  have card : S.card ≤ R := by
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((natDegree_map_le).trans d))
  refine PureShimura.SpecialPointFrobenius.mapsToIdentity card (fun z m => ?_) ((mem a).2 e)
  rw [mem] at m ⊢
  have : σ (aeval z P) = aeval (σ z) P := (aeval_algHom_apply ((σ : ℂ →+* ℂ).toIntAlgHom) z P).symm
  rw [← this, m, map_zero]

theorem intermediateFieldMemAdjoinSimple : SubalgebraSubmoduleMatrixCondition := by
  intro R a ha σ x hx
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ℚ) x).1 hx
  rw [map_div₀, PureShimura.SpecialPointFrobenius.polynomialIdentity_3, PureShimura.SpecialPointFrobenius.polynomialIdentity_3, factorialEqA R a ha σ]

end PureShimuraBounds.EffectiveWitnesses.idealMvPowerSeries
