module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
open RadialMetricAction IsCompleteCAT0
section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} {𝒦 : Set X} {s : Finset σ}
  {u v : σ → X}
theorem coneGen (h : SmulBoxMatrixInfixlData 𝒦) : SmulBoxSpanDisjointUnionRightData 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem spanEqZero (u : σ → X) : boxSum ∅ u = 0 := by simp [boxSum]
theorem spanIdentity (h : ∀ i ∈ s, u i = v i) : boxSum s u = boxSum s v := by
  rw [boxSum, boxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem spanIdentity_3 (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • boxSum s u = boxSum s fun i => c • u i := by
  simp only [boxSum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simp [boxIdentity, ih]
theorem shiftElimEq (h : SmulBoxMatrixInfixlData 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦)
    (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [← h.elimInProof (h.box _ hx _ hy) hz hw, h.elimInProof hx hy hz, boxMidIdentityEq y z, ← h.elimInProof hx hz hy,
    h.elimInProof (h.box _ hx _ hz) hy hw]
theorem spanIdentity_5 (h : SmulBoxMatrixInfixlData 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (hvImpl : ∀ i ∈ s, v i ∈ 𝒦) :
    (boxSum s fun i => u i ⊞₂ v i) = boxSum s u ⊞₂ boxSum s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨arithmeticActionDistBound, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    obtain ⟨va, sumLeIsNonarchimedean⟩ := (Finset.forall_mem_insert _ _ _).1 hvImpl
    rw [spanIdentity_4 h ha fun i hi => h.box _ (hu i hi) _ (hvImpl i hi), spanIdentity_4 h ha hu,
      spanIdentity_4 h ha hvImpl, ih us sumLeIsNonarchimedean, shiftElimEq h arithmeticActionDistBound va ((coneGen h).spanInProof us) ((coneGen h).spanInProof sumLeIsNonarchimedean)]
theorem spanEqCard (h : SmulBoxMatrixInfixlData 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (boxSum s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [spanIdentity_4 h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ,
      add_comm, ← addIdentity_5, one_smul]
theorem matrixIdentity_40 (h : SmulBoxMatrixInfixlData 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    conePairing z (boxSum s u) = ∑ i ∈ s, conePairing z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨arithmeticActionDistBound, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    rw [spanIdentity_4 h ha hu, h.add _ arithmeticActionDistBound _ ((coneGen h).spanInProof us) _ hz, ih us, Finset.sum_insert ha]
theorem spanIdentity_7 (h : SmulBoxMatrixInfixlData 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ}
    (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) : boxSum (t.map f) u = boxSum t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    obtain ⟨arithmeticActionDistBound, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    rw [Finset.map_insert, spanIdentity_4 h (by simpa using ha), spanIdentity_4 h ha hu, ih us]
    simpa using ⟨arithmeticActionDistBound, us⟩
variable {u : ℕ → X} {n : ℕ}
theorem spanIdentity_22 (h : SmulBoxMatrixInfixlData 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    boxSum (Finset.range (n + 1)) u = boxSum (Finset.range n) u ⊞₂ u n := by
  have hu' : ∀ i ∈ Finset.range (n + 1), u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_range.1 hi)
  rw [Finset.range_add_one] at hu' ⊢
  rw [spanIdentity_4 h Finset.notMem_range_self hu', boxMidIdentityEq]
theorem spanIdentity_25 (h : SmulBoxMatrixInfixlData 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    boxSum (Finset.range (n + 1)) u = u 0 ⊞₂ boxSum (Finset.range n) fun i => u (i + 1) := by
  have hu' : ∀ i ∈ Finset.range (n + 1), u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_range.1 hi)
  rw [Finset.range_add_one'] at hu' ⊢
  rw [spanIdentity_4 h (by simp) hu']
  exact congrArg (u 0 ⊞₂ ·) (spanIdentity_7 h _ fun i hi => hu (i + 1) (by simp at hi; omega))
theorem spanIdentity_31 (h : SmulBoxMatrixInfixlData 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    boxSum (Finset.range n) u = boxSum Finset.univ fun i : Fin n => u i := by
  rw [show Finset.range n = (Finset.univ : Finset (Fin n)).map Fin.valEmbedding by ext; simp]
  exact spanIdentity_7 h _ fun i _ => hu i i.isLt
theorem spanIdentity_44 (h : SmulBoxMatrixInfixlData 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : boxSum (Finset.range n) u = boxSum (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ m hjm ih =>
    have hK : ∀ i < m + 1, u i ∈ 𝒦 := fun i hi => (lt_or_ge i j).elim (hu i) fun hji => by
      rw [h0 i hji hi]; exact h.zero
    rw [spanIdentity_22 h hK, h0 m hjm (by omega), boxEqTop, ih fun i hi hi' => h0 i hi (by omega)]
theorem evalIffSmul_6 {n n' : X} (h : n ⊞₂ n' = 0) : SmulBoxSpanDisjointUnionRightData {z | IdealIndRenameBindData n n' z} :=
  ⟨evalIff_2 n n', fun c _ hz => hz.smul c, fun _ hx _ hy => hx.box h hy⟩
end Cone
variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense]
omit [W.IsDense] in
theorem matrixCondition_3 : IsPolarToInvariants (0 : W.M.F) := fun p _ => (matrixEqZero_2 p).le
theorem spanMatrixCondition {σ : Type} (s : Finset σ) {n n' : σ → W.M.F}
    (topInProof : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, IdealIndRenameBindData (n i) (n' i) (n l) ∧ IdealIndRenameBindData (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, IsPolarToInvariants (n i) ∧ SubmoduleMatrixSubmoduleSize_2 (n i)) (hn' : ∀ i ∈ s, IsPolarToInvariants (n' i) ∧ SubmoduleMatrixSubmoduleSize_2 (n' i)) :
    boxSum s n ⊞₂ boxSum s n' = 0 ∧ IsPolarToInvariants (boxSum s n) ∧ IsPolarToInvariants (boxSum s n') ∧
      ∀ z, (∀ i ∈ s, IdealIndRenameBindData (n i) (n' i) z) → IdealIndRenameBindData (boxSum s n) (boxSum s n') z := by
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s) → let x := (l.map n).foldr (· ⊞₂ ·) 0
      let x' := (l.map n').foldr (· ⊞₂ ·) 0
      x ⊞₂ x' = 0 ∧ IsPolarToInvariants x ∧ IsPolarToInvariants x' ∧ (∀ b ∈ s, IdealIndRenameBindData (n b) (n' b) x ∧ IdealIndRenameBindData (n b) (n' b) x') ∧
        ∀ z, (∀ i ∈ s, IdealIndRenameBindData (n i) (n' i) z) → IdealIndRenameBindData x x' z by
    obtain ⟨h1, h2, h3, -, h5⟩ := this s.toList fun i => Finset.mem_toList.1
    exact ⟨h1, h2, h3, h5⟩
  intro l hl
  induction l with
  | nil => exact ⟨boxEqTop 0, matrixCondition_3, matrixCondition_3, fun _ _ => ⟨evalIff_2 _ _, evalIff_2 _ _⟩,
      fun z _ => by simp [IdealIndRenameBindData]⟩
  | cons a l ih =>
    obtain ⟨o, hN, hN', hp, hz⟩ := ih fun i hi => hl i (.tail _ hi)
    have ha := hl a (.head _)
    obtain ⟨e, ez⟩ := matrixIdentityHnEq (topInProof a ha) o (hp a ha).1 (hp a ha).2
    have sh := fun {x} (hx : IsPolarToInvariants x) (k : IdealIndRenameBindData (n a) (n' a) x) =>
      matrixCondition_5 (topInProof a ha) (hn a ha) (hn' a ha) hx ((L2Filtration.IsOpposite.iffStepAddComm (topInProof a ha)).2 k) 1
    simp only [List.map_cons, List.foldr_cons, boxMidIdentityEq (n a), boxMidIdentityEq (n' a)]
    exact ⟨e, by simpa using (sh hN (hp a ha).1).1, by simpa using (sh hN' (hp a ha).2).2,
      fun b hb => ⟨(hp b hb).1.box (topInProof b hb) (comm b hb a ha).1,
        (hp b hb).2.box (topInProof b hb) (comm b hb a ha).2⟩, fun z hz' => ez z (hz' a ha) (hz z hz')⟩
variable {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}
theorem matrixIdentity_51 (h : Indep Z Z') {x y u : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z' y)
    (hu : IsFixedByStabilizer Z' u) : conePairing (x ⊞₂ y) u = conePairing y u := by
  have := (distIdentity_2 h hN matrixCondition_3 (by rwa [boxEqTop]) hx (submoduleMatrixIsClosed Z).1.zero hy hu).2.1
  rwa [xIdentity, matrixEqZero, zero_add] at this
theorem distIdentity_51 (h : Indep Z Z') {x y y' : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z' y)
    (hy' : IsFixedByStabilizer Z' y') (a b : ℝ≥0) : conePairing (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * radius x ^ 2 + conePairing y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := distIdentity_2 h (hN.smul a) (hN.smul b) (by rw [addIdentity_5]; exact hN.smul _)
    ((submoduleMatrixIsClosed Z).1.smul a x hx) ((submoduleMatrixIsClosed Z).1.smul b x hx) hy hy'
  rw [matrixIdentity_9, matrixEqPow, addIdentity_5] at this
  exact this.2
theorem matrixInProof_149 (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : IsPolarToInvariants F) (hF : IsFixedByStabilizer Z F) (powerSeriesCoeff_13 : IsFixedByStabilizer Z' Ξ)
    (hx : IsFixedByStabilizer Z' x) (hy : IsFixedByStabilizer Z' y) (c : ℝ≥0) (hn : IsAsymptotic Ξ x y) :
    IsAsymptotic (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have ht := fun t : ℝ≥0 => (submoduleMatrixIsClosed Z').1.smul t Ξ powerSeriesCoeff_13
  have key : ∀ (t : ℝ≥0) {w}, IsFixedByStabilizer Z' w →
      (F ⊞₂ w) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (w ⊞₂ t • Ξ) := fun t w hw => by
    rw [boxIdentity, smul_smul, ← (distIdentity_51 h hN hF hw (ht t) 1 (t * c)).2, one_smul]
  unfold IsAsymptotic asymptoticDist at hn ⊢
  simp only [key _ hx, key _ hy, (distIdentity_3 h (hN.smul _) ((submoduleMatrixIsClosed Z).1.smul _ F hF)
    ((submoduleMatrixIsClosed Z').1.box _ hx _ (ht _)) ((submoduleMatrixIsClosed Z').1.box _ hy _ (ht _))).1]
  exact hn
end ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
