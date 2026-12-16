import P.PureShimuraBounds.EffectiveWitnesses.SubmoduleIsHomogeneousCondition

set_option autoImplicit false
namespace PureShimuraBounds.NumberFieldFullCondition
open ValInvImpTheory
theorem powBoundInProof_498 {f : ℕ → ℕ} (a : PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory.HFCondition f) {b : ℕ} (l : f 2 ≤ b) : ∃ c ≤ b, ∀ W, 2 ≤ W → f W ≤ W ^ c :=
  a.elim fun p a => ⟨_, l, fun W h => by
    have := (aevalLeEval p (x := W) (by exact_mod_cast h)).1
    rw [a, a]
    exact_mod_cast (evalLeUniv_2 p (le_refl (W : ℝ))).trans ((le_add_of_nonneg_right zero_le_one).trans this)⟩
theorem infinitePlaceEqFinrank_6 {n x : ℕ} {f : Fin n → ℤ} (p : ∀ i, |f i| ≤ x) : ∑ i, |f i| ≤ (n * x : ℕ) :=
  (Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp)
theorem detBound_3 {D : PureShimura.Dt} {R : ℕ} (h : ValInvImpTheory.TotalDegreeCondition D R) (i k) : |PureShimura.isKillingDistinct D.L ℤ i k| ≤ (D.n * (D.n * (R * R)) : ℕ) := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h.2 i j k)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (infinitePlaceEqFinrank_6 fun a => (Finset.abs_sum_le_sum_abs _ _).trans (infinitePlaceEqFinrank_6 fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))))
def submoduleContainsSpecialLinear (D : PureShimura.Dt) (P : PureShimura.memPts D.n) (c : ℝ) := valuationLePow fun h : PureShimura.LieDerivationCondition ∧ 0 < c => h.1 D P c h.2
end PureShimuraBounds.NumberFieldFullCondition
