import P.EffectiveAbelianVarieties.RationalPeriodLattices.TorsionBound

namespace ExplicitAbelianVarieties

open Finset QExpansionSystems ComputableAlgebraicNumbers

private theorem computableGtPow_17 :
    Computable fun p : ℕ × ℕ => domainInProof (towerConstantsGt p.1 p.2) 8 (4 * (p.1 + 1)) (4 ^ p.1) := by
  have h₁ : Computable factorialInProof_24 := by
    unfold factorialInProof_24
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => towerConstantsGt (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (hvImpl : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold towerConstantsGt
    generalize factorialInProof_24 = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => domainInProof (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold domainInProof
    fun_prop
  exact h₃ _ _ (h₂ _ _ .fst .snd) .fst

private theorem computableGtRange_11 {f : ℕ → ℕ → ℕ} (hf : Computable fun x : ℕ × ℕ => f x.1 x.2) :
    Computable fun t => ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  show Computable fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map (f g)).sum).sum from
    affineHeightIdeal.computableGtSum (affineHeightIdeal.map (by fun_prop) (affineHeightIdeal.computableGtSum (affineHeightIdeal.map (by fun_prop) (hf.comp ((Computable.snd.comp .fst).pair .snd)))))

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

attribute [local irreducible] Computable in
private theorem computableRangeFactorial (he : Computable e) (hC : Computable₂ C) :
    Computable (rangeFactorial_6 e) ∧ Computable (rangeFactorial_2 e C) := by
  obtain ⟨N, hN, matrixInProof_52⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * factorialInProof x.1 :=
    ⟨_, by unfold factorialInProof; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, mvPolynomialInProof_20⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = factorialInProof_15 x.1 x.2 (N x) :=
    ⟨_, by unfold factorialInProof_15; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = denseInProof_7 x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold denseInProof_7 denseInProof; fun_prop, fun _ => rfl⟩
  obtain ⟨s, hs, mvPolynomialSubring⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = formInProof_2 (n x) :=
    ⟨_, by unfold formInProof_2; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, evalIdentity⟩ : ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = boundInProof e (n x) (s x * d x + 1) :=
    ⟨_, (IsLeftHeightTheory.computableGtBound he).comp (by fun_prop), fun _ => rfl⟩
  obtain ⟨u, hu, euImpl⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ range (b x), C m 1 :=
    ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
      affineHeightIdeal.computableGtSum (affineHeightIdeal.map (affineHeightIdeal.computableGtRange hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
  obtain ⟨w, hw, vAddRingChar⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = systemInProof_4 x.1 (N x) :=
    ⟨_, Computable₂.comp (f := systemInProof_4) (computableInProof.comp computableGtPow_17) .fst hN, fun _ => rfl⟩
  refine ⟨affineHeightIdeal.mul (.const 2) (affineHeightIdeal.instFactorialMax (computableGtRange_11 ?_)), computableGtRange_11 ?_⟩
  · simp only [← matrixInProof_52, ← mvPolynomialInProof_20, ← en, boundInProof_3, ← mvPolynomialSubring, ← evalIdentity]
    fun_prop
  · simp only [← matrixInProof_52, ← mvPolynomialInProof_20, ← en, factorialInProof_58, factorialInProof_26, ← mvPolynomialSubring, ← evalIdentity, ← euImpl, ← vAddRingChar]
    fun_prop

attribute [local irreducible] Computable rangeFactorial_6 rangeFactorial_2 in
theorem computableTorsionBound (he : Computable e) (hC : Computable₂ C) : Computable₂ (torsionBoundImpl e C) := by
  obtain ⟨hr, hB⟩ := computableRangeFactorial he hC
  have hz : Computable factorialInProof_11 := by
    unfold factorialInProof_11 denseInProof
    fun_prop
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := affineHeightIdeal.computableGt .snd
  have t : Computable fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 := affineHeightIdeal.add .fst k
  have a := affineHeightIdeal.instFactorialMax (hz.comp (affineHeightIdeal.add t (hr.comp t)))
  have p := affineHeightIdeal.pow (affineHeightIdeal.mul a k) .fst
  have step : Computable fun G => ((descendedBlowupData e C G)^[G + 1] (1, 1)).2 := affineHeightIdeal.snd (affineHeightIdeal.iterate (h := descendedBlowupData e C)
    ((affineHeightIdeal.mul (affineHeightIdeal.mul k k) a).pair (affineHeightIdeal.mul (affineHeightIdeal.snd .snd) (affineHeightIdeal.add (affineHeightIdeal.add (hB.comp t) (affineHeightIdeal.mul p p)) (.const 1))))
    .succ (.const _))
  exact step.comp (g := fun x : ℕ × ℕ => 8 * x.1 * factorialInProof_50 (x.1 + x.2)) (by unfold factorialInProof_50; fun_prop)

end ExplicitAbelianVarieties
