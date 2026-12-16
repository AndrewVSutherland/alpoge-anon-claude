module
public import P.ThetaIntegralModels.UniformCechExactness.LinearOrderIsEmptyCondition

public section

noncomputable section

universe u

namespace Arithmetic.AbelianHeights.UniformCechExactness

open MvPolynomial

private theorem isHomogeneousIdentity_16 {ι B : Type u} [Finite ι] [CommRing B]
    [IsNoetherianRing B] (𝔞 : Ideal (MvPolynomial ι B))
    (hValuationSubringBound : ∀ G ∈ 𝔞, ∀ m, homogeneousComponent m G ∈ 𝔞) :
    ∃ (b : ℕ) (g : Fin b → MvPolynomial ι B) (t : Fin b → ℕ),
      (∀ l, (g l).IsHomogeneous (t l)) ∧ Ideal.span (Set.range g) = 𝔞 := by
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian 𝔞)
  let N := Finset.univ.sup fun i => (s i).totalDegree
  refine ⟨n * (N + 1), fun l => homogeneousComponent (finProdFinEquiv.symm l).2
    (s (finProdFinEquiv.symm l).1), fun l => (finProdFinEquiv.symm l).2,
    fun l => homogeneousComponent_isHomogeneous _ _, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact hValuationSubringBound _ (hs ▸ Submodule.subset_span ⟨_, rfl⟩) _
  · rw [← hs, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← sum_homogeneousComponent (s i)]
    refine Ideal.sum_mem _ fun m hm => Ideal.subset_span ⟨finProdFinEquiv (i, ⟨m, ?_⟩), by simp⟩
    exact Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans
      (Finset.le_sup (f := fun i => (s i).totalDegree) (Finset.mem_univ i)))

theorem hspanDiff : ArithmeticAbelianHeightsCondition_291.{u} := by
  intro hR ι B _ _ _ 𝔞 hValuationSubringBound
  obtain ⟨b, g, t, hg, hspanImpl⟩ := isHomogeneousIdentity_16 𝔞 hValuationSubringBound
  obtain ⟨C, h₀, h₁, addBoundCls, -, hD, hex⟩ := hR ι B 1 b (fun _ l => g l) 0 (fun l => t l)
    fun _ l _ => ⟨t l, by simp, hg l⟩
  refine ⟨C, h₀, fun k => by simp [addBoundCls], fun v => ?_, hex⟩
  have hmul : ∀ u k, (C.diff 0).mulVec u k = ∑ l, g l * u (Fin.cast h₁.symm l) := by
    intro u k
    simp only [Matrix.mulVec, dotProduct, hD]
    exact Fintype.sum_equiv (finCongr h₁) _ _ fun l => by simp
  constructor
  · rintro ⟨u, rfl⟩ k
    rw [hmul, ← hspanImpl]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
  · intro hvImpl
    have : Subsingleton (Fin (C.rank 0)) := by rw [h₀]; infer_instance
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp
      (hspanImpl ▸ hvImpl (Fin.cast h₀.symm 0))
    refine ⟨fun l => c (Fin.cast h₁ l), funext fun k => ?_⟩
    rw [hmul, Subsingleton.elim k (Fin.cast h₀.symm 0), ← hc]
    simp [mul_comm]

end Arithmetic.AbelianHeights.UniformCechExactness
