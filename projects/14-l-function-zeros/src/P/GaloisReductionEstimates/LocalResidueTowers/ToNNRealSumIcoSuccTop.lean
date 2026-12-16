module

public import P.GaloisReductionEstimates.LocalResidueTowers.ToNNReal

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.ToNNRealSumOfNonnegToNNRealAddTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X}

theorem elimEqInProof (h : SmulBoxMatrixInfixlData 𝒦) {x y z : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  rw [← h.elimInProof hx hy hz, boxMidIdentityEq x y, h.elimInProof hy hx hz]

theorem foldrMemK (h : SmulBoxMatrixInfixlData 𝒦) : ∀ {l : List X}, (∀ x ∈ l, x ∈ 𝒦) → l.foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | x :: _, hl => h.box _ (hl x List.mem_cons_self) _ (foldrMemK h fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem foldrIdentity (h : SmulBoxMatrixInfixlData 𝒦) {l₁ l₂ : List X} (hp : l₁.Perm l₂) :
    (∀ x ∈ l₁, x ∈ 𝒦) → l₁.foldr (· ⊞₂ ·) 0 = l₂.foldr (· ⊞₂ ·) 0 := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  | swap x y _ =>
    intro hl
    simp only [List.foldr_cons]
    exact elimEqInProof h (hl y (by simp)) (hl x (by simp)) (foldrMemK h fun z hz => hl z (by simp [hz]))
  | trans p₁ _ ih₁ ih₂ =>
    intro hl
    exact (ih₁ hl).trans (ih₂ fun z hz => hl z (p₁.symm.subset hz))

theorem spanMembership {σ : Type} (h : SmulBoxMatrixInfixlData 𝒦) {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    boxSum s u ∈ 𝒦 := by
  unfold boxSum
  refine foldrMemK h fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hu i (Finset.mem_toList.1 hi)

theorem spanIdentity_4 {σ : Type} [DecidableEq σ] (h : SmulBoxMatrixInfixlData 𝒦) {s : Finset σ} {a : σ} (ha : a ∉ s)
    {u : σ → X} (hu : ∀ i ∈ insert a s, u i ∈ 𝒦) : boxSum (insert a s) u = u a ⊞₂ boxSum s u := by
  unfold boxSum
  rw [foldrIdentity h ((Finset.toList_insert ha).map u) fun x hx => ?_]
  · rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact hu i (Finset.mem_toList.1 hi)

def natDegreeNeEval {ι : Type} [Fintype ι] (b : ι → X) (c : ι → ℝ≥0) : X := boxSum Finset.univ fun α => c α • b α

variable {ι : Type} [Fintype ι] {b : ι → X}

theorem addMemLifts (h : SmulBoxMatrixInfixlData 𝒦) (hb : ∀ α, b α ∈ 𝒦) (c : ι → ℝ≥0) : natDegreeNeEval b c ∈ 𝒦 :=
  spanMembership h fun α _ => h.smul _ _ (hb α)

theorem addEqBox (h : SmulBoxMatrixInfixlData 𝒦) (hb : ∀ α, b α ∈ 𝒦) (c c' : ι → ℝ≥0) :
    natDegreeNeEval b c ⊞₂ natDegreeNeEval b c' = natDegreeNeEval b (c + c') := by
  unfold natDegreeNeEval
  rw [← IndepIsDenseTheory.spanIdentity_5 h (fun α _ => h.smul _ _ (hb α)) (fun α _ => h.smul _ _ (hb α))]
  exact IndepIsDenseTheory.spanIdentity fun α _ => by rw [addIdentity_5]; rfl

theorem unfoldSpanIdentityEq_4 (a : ℝ≥0) (c : ι → ℝ≥0) : a • natDegreeNeEval b c = natDegreeNeEval b (a • c) := by
  unfold natDegreeNeEval
  rw [IndepIsDenseTheory.spanIdentity_3]
  exact IndepIsDenseTheory.spanIdentity fun α _ => by rw [smul_smul]; rfl

theorem lEqZero (h : SmulBoxMatrixInfixlData 𝒦) : natDegreeNeEval b (0 : ι → ℝ≥0) = 0 := by
  unfold natDegreeNeEval
  rw [IndepIsDenseTheory.spanIdentity (v := fun _ => (0 : X)) fun α _ => by simp,
    IndepIsDenseTheory.spanEqCard h h.zero, RadialMetricAction.valueEqZero_10]

theorem spanIdentity_76 {σ : Type} [DecidableEq σ] (h : SmulBoxMatrixInfixlData 𝒦) (hb : ∀ α, b α ∈ 𝒦) (s : Finset σ)
    (c : σ → ι → ℝ≥0) : boxSum s (fun j => natDegreeNeEval b (c j)) = natDegreeNeEval b (∑ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty => rw [IndepIsDenseTheory.spanEqZero, Finset.sum_empty, lEqZero h]
  | insert a s ha ih =>
    rw [spanIdentity_4 h ha fun i _ => addMemLifts h hb _, ih, addEqBox h hb, Finset.sum_insert ha]

theorem matrixIdentity_396 [DecidableEq ι] (h : SmulBoxMatrixInfixlData 𝒦) (hb : ∀ α, b α ∈ 𝒦) (α : ι) : natDegreeNeEval b (Pi.single α 1) = b α := by
  unfold natDegreeNeEval
  rw [← Finset.insert_erase (Finset.mem_univ α),
    spanIdentity_4 h (Finset.notMem_erase α _) fun i _ => h.smul _ _ (hb i),
    IndepIsDenseTheory.spanIdentity (v := fun _ => (0 : X)) fun i hi => by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), RadialMetricAction.valueEqZero_3],
    IndepIsDenseTheory.spanEqCard h h.zero, RadialMetricAction.valueEqZero_10, boxEqTop, Pi.single_eq_same, one_smul]

theorem rangeIdentity_28 (σ : ℕ → ℝ) (hσ : Antitone σ) {r : ℕ} (h0 : ∀ j, r ≤ j → σ j = 0) {i : ℕ} (hi : i ≤ r) :
    ∑ j ∈ Finset.Ico i r, (σ j - σ (j + 1)).toNNReal = (σ i).toNNReal := by
  rw [← Real.toNNReal_sum_of_nonneg fun j _ => sub_nonneg.2 (hσ (Nat.le_succ j)),
    Finset.sum_Ico_eq_sum_range]
  have e := Finset.sum_range_sub' (fun k => σ (i + k)) (r - i)
  simp only [Nat.add_sub_cancel' hi, h0 r le_rfl, sub_zero, add_zero] at e
  rw [← e]
  rfl

theorem abel (h : SmulBoxMatrixInfixlData 𝒦) {d : ℕ → X} (hd : ∀ i, d i ∈ 𝒦) (a : ℕ → ℝ≥0) (n : ℕ) :
    boxSum (Finset.range n) (fun j => a j • boxSum (Finset.range (j + 1)) d) =
      boxSum (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i n, a j) • d i) := by
  have hD : ∀ m, boxSum (Finset.range m) d ∈ 𝒦 := fun m => spanMembership h fun i _ => hd i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [IndepIsDenseTheory.spanIdentity_22 h (fun i _ => h.smul _ _ (hD _)), ih,
      IndepIsDenseTheory.spanIdentity_22 h (fun i _ => h.smul _ _ (hd i))]
    have e1 : boxSum (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i (n + 1), a j) • d i) =
        boxSum (Finset.range n) (fun i => (∑ j ∈ Finset.Ico i n, a j) • d i) ⊞₂
          boxSum (Finset.range n) (fun i => a n • d i) := by
      rw [← IndepIsDenseTheory.spanIdentity_5 h (fun i _ => h.smul _ _ (hd i)) (fun i _ => h.smul _ _ (hd i))]
      refine IndepIsDenseTheory.spanIdentity fun i hi => ?_
      rw [addIdentity_5, Finset.sum_Ico_succ_top (Nat.le_of_lt (Finset.mem_range.1 hi))]
    have e2 : a n • boxSum (Finset.range (n + 1)) d = boxSum (Finset.range n) (fun i => a n • d i) ⊞₂ a n • d n := by
      rw [IndepIsDenseTheory.spanIdentity_22 h (fun i _ => hd i), boxIdentity, IndepIsDenseTheory.spanIdentity_3]
    rw [e1, e2, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    exact (h.elimInProof (spanMembership h fun i _ => h.smul _ _ (hd i)) (spanMembership h fun i _ => h.smul _ _ (hd i))
      (h.smul _ _ (hd n))).symm

theorem spanEqSum_6 {σ : Type} [DecidableEq σ] (h : SmulBoxMatrixInfixlData 𝒦) {y : X} (hy : y ∈ 𝒦) (a : σ → ℝ≥0)
    (s : Finset σ) : boxSum s (fun j => a j • y) = (∑ j ∈ s, a j) • y := by
  induction s using Finset.induction_on with
  | empty => rw [IndepIsDenseTheory.spanEqZero, Finset.sum_empty, RadialMetricAction.valueEqZero_3]
  | insert b s hb ih =>
    rw [spanIdentity_4 h hb fun i _ => h.smul _ _ hy, ih, addIdentity_5, Finset.sum_insert hb]

theorem spanIdentity_103 (h : SmulBoxMatrixInfixlData 𝒦) {d e : ℕ → X} (hd : ∀ i, d i ∈ 𝒦) (he : ∀ i, e i ∈ 𝒦) {c : X} (hc : c ∈ 𝒦)
    (σ : ℕ → ℝ) (hσ : Antitone σ) {r : ℕ} (h0 : ∀ j, r ≤ j → σ j = 0) :
    (boxSum (Finset.range r) fun j => (σ j).toNNReal • (d j ⊞₂ e j)) ⊞₂
        ((boxSum (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) ⊞₂ (σ 0).toNNReal • c) =
      boxSum (Finset.range r) fun j =>
        (σ j - σ (j + 1)).toNNReal • (boxSum (Finset.range (j + 1)) d ⊞₂ (boxSum (Finset.range r) e ⊞₂ c)) := by
  have hE : boxSum (Finset.range r) e ∈ 𝒦 := spanMembership h fun i _ => he i
  have hY : boxSum (Finset.range r) e ⊞₂ c ∈ 𝒦 := h.box _ hE _ hc
  have hD : ∀ m, boxSum (Finset.range m) d ∈ 𝒦 := fun m => spanMembership h fun i _ => hd i
  have hpos : ∀ j, 0 ≤ σ j := fun j => by
    rcases le_total r j with hj | hj
    · rw [h0 j hj]
    · exact (h0 r le_rfl).symm.le.trans (hσ hj)
  have eRImpl : (boxSum (Finset.range r) fun j =>
        (σ j - σ (j + 1)).toNNReal • (boxSum (Finset.range (j + 1)) d ⊞₂ (boxSum (Finset.range r) e ⊞₂ c))) =
      (boxSum (Finset.range r) fun i => (σ i).toNNReal • d i) ⊞₂
        (σ 0).toNNReal • (boxSum (Finset.range r) e ⊞₂ c) := by
    rw [IndepIsDenseTheory.spanIdentity (v := fun j => (σ j - σ (j + 1)).toNNReal • boxSum (Finset.range (j + 1)) d ⊞₂
        (σ j - σ (j + 1)).toNNReal • (boxSum (Finset.range r) e ⊞₂ c)) fun j _ => boxIdentity _ _ _,
      IndepIsDenseTheory.spanIdentity_5 h (fun j _ => h.smul _ _ (hD _)) (fun j _ => h.smul _ _ hY), abel h hd,
      spanEqSum_6 h hY, Finset.range_eq_Ico, rangeIdentity_28 σ hσ h0 (Nat.zero_le r), ← Finset.range_eq_Ico]
    congr 1
    exact IndepIsDenseTheory.spanIdentity fun i hi =>
      by rw [rangeIdentity_28 σ hσ h0 (Nat.le_of_lt (Finset.mem_range.1 hi))]
  rw [eRImpl, boxIdentity, IndepIsDenseTheory.spanIdentity_3]
  rw [IndepIsDenseTheory.spanIdentity (v := fun j => (σ j).toNNReal • d j ⊞₂ (σ j).toNNReal • e j) fun j _ => boxIdentity _ _ _,
    IndepIsDenseTheory.spanIdentity_5 h (fun j _ => h.smul _ _ (hd j)) (fun j _ => h.smul _ _ (he j))]
  have logInProof_5 : (boxSum (Finset.range r) fun j => (σ j).toNNReal • e j) ⊞₂
      (boxSum (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) =
      boxSum (Finset.range r) fun j => (σ 0).toNNReal • e j := by
    rw [← IndepIsDenseTheory.spanIdentity_5 h (fun j _ => h.smul _ _ (he j)) (fun j _ => h.smul _ _ (he j))]
    refine IndepIsDenseTheory.spanIdentity fun j _ => ?_
    rw [addIdentity_5, ← Real.toNNReal_add (hpos j) (sub_nonneg.2 (hσ (Nat.zero_le j))), add_sub_cancel]
  have hA : (boxSum (Finset.range r) fun j => (σ j).toNNReal • d j) ∈ 𝒦 := spanMembership h fun j _ => h.smul _ _ (hd j)
  have hB : (boxSum (Finset.range r) fun j => (σ j).toNNReal • e j) ∈ 𝒦 := spanMembership h fun j _ => h.smul _ _ (he j)
  have hC : (boxSum (Finset.range r) fun j => (σ 0 - σ j).toNNReal • e j) ∈ 𝒦 :=
    spanMembership h fun j _ => h.smul _ _ (he j)
  rw [h.elimInProof hA hB (h.box _ hC _ (h.smul _ _ hc)), ← h.elimInProof hB hC (h.smul _ _ hc), logInProof_5]

end ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.ToNNRealSumOfNonnegToNNRealAddTheory

end
