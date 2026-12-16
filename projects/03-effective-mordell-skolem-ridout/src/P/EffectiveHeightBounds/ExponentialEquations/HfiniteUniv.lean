module
public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

private lemma arithmeticRoth_121 {K : Type} [Field K] [NumberField K]
    {T T' : Finset (FinitePlace K)} (hT : T ⊆ T') {x : K} (hx : FinitePlaceCondition T x) :
    FinitePlaceCondition T' x :=
  ⟨hx.1, fun v hvImpl => hx.2 v fun h => hvImpl (hT h)⟩

private lemma hcardMulSum {ι K : Type} [Field K] {y z : ι → K} {I : Finset ι}
    {c : K} (hc : c ≠ 0) (hz : ∀ j ∈ I, z j = c * y j) (hy : CardCondition_22 y I) :
    CardCondition_22 z I := by
  obtain ⟨hcard, hNeInProof, hsum, hsub⟩ := hy
  have hJImpl : ∀ J ⊆ I, ∑ j ∈ J, z j = c * ∑ j ∈ J, y j := fun J hJI => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => hz j (hJI hj)
  refine ⟨hcard, fun j hj => ?_, ?_, fun J hJI hJne => ?_⟩
  · rw [hz j hj]
    exact mul_ne_zero hc (hNeInProof j hj)
  · rw [hJImpl I subset_rfl, hsum, mul_zero]
  · rw [hJImpl J hJI.subset]
    exact mul_ne_zero hc (hsub J hJI hJne)

private lemma expEqProd_2 {K : Type} [Field K] {k : ℕ} (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    expInProof_13 γ n / expInProof_13 δ n = ∏ i, (γ i / δ i) ^ n i := by
  unfold expInProof_13
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => (div_zpow (γ i) (δ i) (n i)).symm

theorem hfiniteUniv : ArithmeticRothCondition_46 := by
  classical
  intro hSumBound_3 hfinite K _ _ r k a β I j₀ hMulLeAdd
  choose T hT using fun j : Fin r => hSumBound_3 K (Fin k) fun i => β j i / β j₀ i
  refine (hfinite K (Finset.univ.biUnion T) r a I j₀ hMulLeAdd).subset ?_
  rintro ρ ⟨n, hminImpl, rfl⟩
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · simp [expInProof_54, hMulLeAdd]
  · simp [expInProof_54, hj]
  · simp only [expInProof_54, hj, ↓reduceIte, expEqProd_2]
    exact arithmeticRoth_121 (Finset.subset_biUnion_of_mem T (Finset.mem_univ j)) (hT j n)
  · refine hcardMulSum (c := ((expInProof_13 (β j₀) n)⁻¹ : Kˣ)) (Units.ne_zero _)
      (fun j hj => ?_) hminImpl
    simp only [expInProof_54, hj, ↓reduceIte, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val]
    ring

end Arithmetic.Roth.Subspace
