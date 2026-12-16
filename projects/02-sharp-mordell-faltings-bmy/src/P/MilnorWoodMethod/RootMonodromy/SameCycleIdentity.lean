import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic.MilnorWood.RootMonodromy.SameCyclePowRightSameCycleTheory
open _root_.Arithmetic.MilnorWood.Order _root_.Arithmetic.MilnorWood.TranspositionSystems Complex

variable {k d : ℕ}

private theorem colEqT (Q : SchemeBranchSmoothCurveIntegralData k (d + 2)) (w : ValuationCondition k (d + 2)) (L : ℕ) (a : ℕ → ℝ)
    (col : Fin (d + 2) → ℕ) (t : ℕ) (ha : StrictMono a) (hcol : LawsCondition Q.R w L a col) (i : Fin (d + 2))
    (hi : (Q.R.y w.aevalIdentity_17 i).re ∈ Ioo (a t) (a (t + 1))) : col i = t := by
  obtain ⟨h₁, h₂⟩ := (hcol.2 i).2
  rcases lt_trichotomy (col i) t with hlt | heq | hgt
  · have : a (col i + 1) ≤ a t := ha.monotone (by omega)
    linarith [hi.1]
  · exact heq
  · have : a (t + 1) ≤ a (col i) := ha.monotone (by omega)
    linarith [hi.2]

theorem sameCycleIdentity (orderFilter : CarryLiftFlatNormalFormData) (infinityInProof : FrameIooCondition_2) (Q : SchemeBranchSmoothCurveIntegralData k (d + 2))
    (w : ValuationCondition k (d + 2)) (L : ℕ) (a : ℕ → ℝ) (col : Fin (d + 2) → ℕ) (t : ℕ) (h' : ℝ) (ha : StrictMono a)
    (hcol : LawsCondition Q.R w L a col)
    (hColMembership : ∀ v, ∀ g ∈ intermediateFieldGt {i | col i = t}, ∃ n : ℕ,
      subalgebraMatrixInl (Q.ε w) v g = subalgebraMatrixInl (Q.ε w) v (cardLeAdd {i | col i = t} ^ n))
    (hat : Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = {i | col i = t})
    (hadm : IntegralIdentityLogCondition w.1 (a t) (a (t + 1)) h') (j₀ : Fin k) :
    ∃ e : ℂ × ℂ → ℂ, (∀ z ∈ w.1.aevalEqAlgebraMap {T | T.re ∈ Ioo (a t) (a (t + 1))},
        ‖e z‖ ≤ 1 ∧ ∀ᶠ z' in 𝓝[w.1.aevalEqAlgebraMap univ] z, e z' = e z) ∧
      ∀ x ∈ Ioo (a t) (a (t + 1)), (∀ y, CoeffEvalCondition w.1 x y) → ∀ y j,
        e (⟨x, y⟩, Q.S.Y j (w.1, x, y)) = if (Q.S.M w.1 (a t) (a (t + 1)) h').SameCycle j₀ j then 1 else 0 := by
  classical
  set σ := Q.S.M w.1 (a t) (a (t + 1)) h' with hσ
  set c : Order.DualNumberInProof (d + 2) := cardLeAdd {i | col i = t} with hc
  have hmul : ∀ v g g', subalgebraMatrixInl (Q.ε w) v (g * g') = subalgebraMatrixInl (Q.ε w) (subalgebraMatrixInl (Q.ε w) v g) g' := fun v g g' =>
    (((orderFilter.cardEqPos d (Fin k) (Q.ε w) v).2.2.2.2 g).1 g').1
  have honeImpl : ∀ v, subalgebraMatrixInl (Q.ε w) v 1 = v := fun v => (orderFilter.cardEqPos d (Fin k) (Q.ε w) v).2.1
  have hatImpl : Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = ({i | col i = t} : Finset (Fin (d + 2))) := by
    ext i
    simpa using Set.ext_iff.1 hat i
  have hstepImpl : ∀ v, σ v = subalgebraMatrixInl (Q.ε w) v c := fun v => by
    rw [hσ, (Q.edges w).2.2 _ _ _ v hadm, hatImpl]
  have hpowImpl : ∀ (n : ℕ) v, subalgebraMatrixInl (Q.ε w) v (c ^ n) = (σ ^ n) v := by
    intro n
    induction n with
    | zero => intro v; simp [honeImpl]
    | succ n ih => intro v; rw [pow_succ, hmul, ih, pow_succ', Perm.mul_apply, hstepImpl]
  set l : Fin k → ℂ := fun j => if σ.SameCycle j₀ j then 1 else 0 with hl
  have hinv : ∀ a' b' h j, a t < a' → b' < a (t + 1) → IntegralIdentityLogCondition w.1 a' b' h → l (Q.S.M w.1 a' b' h j) = l j := by
    intro a' b' h j ha' hb' hadm'
    set P := Q.R.at w {T | T.re ∈ Ioo a' b' ∧ T.im < h} with hP
    have hsub : cardLeAdd P ∈ intermediateFieldGt {i | col i = t} := by
      unfold cardLeAdd matrixNeNatAbs
      apply Subgroup.list_prod_mem
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have hHomogeneousIdentity : i ∈ P := by simpa using (List.mem_filter.1 hi).2
      have hreImpl : (Q.R.y w.aevalIdentity_17 i).re ∈ Ioo a' b' := by
        simp only [hP, LamCountableCondition.at, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hHomogeneousIdentity
        exact hHomogeneousIdentity.1
      have hColIdentity_2 : col i = t := colEqT Q w L a col t ha hcol i ⟨ha'.trans hreImpl.1, hreImpl.2.trans hb'⟩
      exact Subgroup.subset_closure ⟨i, by simpa using hColIdentity_2, rfl⟩
    obtain ⟨n, hn⟩ := hColMembership j _ hsub
    rw [(Q.edges w).2.2 _ _ _ j hadm', ← hP, hn, hpowImpl]
    simp only [hl, Perm.sameCycle_pow_right]
  obtain ⟨e, he₁, he₂⟩ := infinityInProof k (d + 2) Q.S w.1 (a t) (a (t + 1)) l Q.pos hinv
  refine ⟨e, fun z hz => ⟨?_, (he₁ z hz).2⟩, fun x hx hreg y j => he₂ x hx hreg y j⟩
  obtain ⟨j, hj⟩ := (he₁ z hz).1
  rw [← hj, hl]
  dsimp only
  split_ifs <;> simp

end Arithmetic.MilnorWood.RootMonodromy.SameCyclePowRightSameCycleTheory
