module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.CardZModCondition

@[expose] public section

noncomputable section

open MeasureTheory

namespace ArtinLSeries.IoiMeasurableSetIoiTheory.BiUnionIcoIocMapSuccStrictMonoIdTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem iocIdentity_19 (E : LocalResolutionData L) (j : ℕ) :
    E.framePre_2 j = Set.Ioc (E.expInProof_12 j) (E.expInProof_12 j * Real.exp E.localResolutionData_2) := by
  have hmono : Monotone fun t : ℕ => E.g.β * Real.exp (t * E.g.η) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ E.g.hValuePos.le
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) E.g.hValuePos_2.le
  have h := hmono.biUnion_Ico_Ioc_map_succ (j * E.N₁) ((j + 1) * E.N₁ - 1)
  have hN : 1 ≤ E.N₁ := le_trans (by norm_num) E.hLe_11
  have e1 : E.expInProof_12 j = E.g.β * Real.exp (((j * E.N₁ : ℕ) : ℝ) * E.g.η) := by
    simp only [LocalResolutionData.expInProof_12]; push_cast; ring_nf
  have e2 : E.expInProof_12 j * Real.exp E.localResolutionData_2 =
      E.g.β * Real.exp ((((j + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η) := by
    have hle : 1 ≤ (j + 1) * E.N₁ := le_trans hN (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
    simp only [LocalResolutionData.expInProof_12, LocalResolutionData.localResolutionData_2]
    rw [Nat.cast_sub hle, mul_assoc, ← Real.exp_add]
    push_cast; ring_nf
  rw [e2, e1]
  refine Eq.trans ?_ h
  ext μ
  simp [LocalResolutionData.framePre_2, LocalResolutionData.framePre, ZeroFreeHalfPlane.TendstoFinsetSumCondition.tendstoGtElimDistinct, Finset.mem_Ico, Set.mem_Ico, Set.mem_Ioc,
    Order.succ_eq_add_one, and_assoc, and_left_comm]

theorem valuePos_167 (E : LocalResolutionData L) (j : ℕ) : 0 < E.expInProof_12 j := by
  unfold LocalResolutionData.expInProof_12; exact mul_pos E.g.hValuePos (Real.exp_pos _)

theorem localResolutionDataEq (E : LocalResolutionData L) : E.expInProof_12 0 = E.g.β := by
  simp [LocalResolutionData.expInProof_12]

theorem addEqExp_14 (E : LocalResolutionData L) (j : ℕ) :
    E.expInProof_12 (j + 1) = E.expInProof_12 j * Real.exp E.localResolutionData_2 * Real.exp E.g.η := by
  simp only [LocalResolutionData.expInProof_12, LocalResolutionData.localResolutionData_2, mul_assoc, ← Real.exp_add]
  congr 1; congr 1; push_cast; ring

theorem unfoldLocalResolutionDataLt (E : LocalResolutionData L) {i i' : ℕ} (h : i < i') : E.expInProof_12 i < E.expInProof_12 i' := by
  unfold LocalResolutionData.expInProof_12
  apply mul_lt_mul_of_pos_left _ E.g.hValuePos
  apply Real.exp_lt_exp.2
  have hN : (0 : ℝ) < E.N₁ := by have := E.hLe_11; positivity
  have hi : (i : ℝ) < i' := by exact_mod_cast h
  have := mul_lt_mul_of_pos_right hi (mul_pos hN E.g.hValuePos_2)
  nlinarith

theorem ltOrEqLe (E : LocalResolutionData L) {i i' : ℕ} (h : i ≤ i') : E.expInProof_12 i ≤ E.expInProof_12 i' := by
  rcases h.lt_or_eq with h | h
  · exact (unfoldLocalResolutionDataLt E h).le
  · rw [h]

theorem addEqPow_16 (E : LocalResolutionData L) (j k : ℕ) :
    E.expInProof_12 (j + k * E.m₁) = (E.P : ℝ) ^ k * E.expInProof_12 j := by
  have hP : (0 : ℝ) < E.P := by exact_mod_cast E.p.1.P.prop.pos
  have hm := E.cellInProof
  unfold LocalResolutionData.expInProof_12
  have e : ((j + k * E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η = j * E.N₁ * E.g.η + k * Real.log E.P := by
    push_cast
    rw [show ((E.P : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) from rfl, ← hm]; ring
  rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_log hP]; ring

theorem expBound_140 (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hx := Real.exp_pos x
  have e : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right h hx.le
  nlinarith

theorem expEqSub (E : LocalResolutionData L) (M : ℕ) :
    (Real.exp E.localResolutionData_2 * Real.exp E.g.η - 1) * ∑ j ∈ Finset.range M, E.expInProof_12 j = E.expInProof_12 M - E.g.β := by
  induction M with
  | zero => simp [LocalResolutionData.expInProof_12]
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, addEqExp_14 E M]; ring

theorem rangeLeCard_10 {A B : ℕ → ℝ} (hAB : ∀ i i', i < i' → B i' < A i) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (s : Finset ℝ) (M : ℕ) :
    ((Finset.range M).filter (fun j => ∃ v ∈ s, A (φ j) ≤ v ∧ v ≤ B (φ j))).card ≤ s.card := by
  classical
  have hsub : (Finset.range M).filter (fun j => ∃ v ∈ s, A (φ j) ≤ v ∧ v ≤ B (φ j)) ⊆
      s.biUnion (fun v => (Finset.range M).filter (fun j => A (φ j) ≤ v ∧ v ≤ B (φ j))) := by
    intro j hj
    obtain ⟨hJLeM, v, hvImpl, h1, h2⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_biUnion.2 ⟨v, hvImpl, Finset.mem_filter.2 ⟨hJLeM, h1, h2⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ v ∈ s, ((Finset.range M).filter (fun j => A (φ j) ≤ v ∧ v ≤ B (φ j))).card
      ≤ ∑ _v ∈ s, 1 := Finset.sum_le_sum fun v _ => by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        obtain ⟨-, ha1Impl, ha2Impl⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 hb
        by_contra hNeInProof
        rcases lt_or_gt_of_ne hNeInProof with h | h
        · have := hAB _ _ (hφ h); linarith
        · have := hAB _ _ (hφ h); linarith
    _ = s.card := by simp

theorem logStrictBound_17 (E : LocalResolutionData L) {a₀ : ℝ} (ha : 0 < a₀) {i i' : ℕ} (hii : i < i') :
    Real.log (a₀ / E.expInProof_12 i') < Real.log (a₀ / (E.expInProof_12 i * Real.exp E.localResolutionData_2)) := by
  have hlowImpl := valuePos_167 E
  have hExpEqExpLog : 1 < Real.exp E.localResolutionData_2 := by
    have : 0 < E.localResolutionData_2 := by
      unfold LocalResolutionData.localResolutionData_2
      have := E.hLe_11
      have h2 : (1 : ℝ) < E.N₁ := by exact_mod_cast this
      exact mul_pos (by linarith) E.g.hValuePos_2
    linarith [Real.add_one_le_exp E.localResolutionData_2]
  have h1 : E.expInProof_12 i * Real.exp E.localResolutionData_2 < E.expInProof_12 i' := by
    have h2 : E.expInProof_12 (i + 1) ≤ E.expInProof_12 i' := ltOrEqLe E hii
    have h3 : 1 < Real.exp E.g.η := by linarith [Real.add_one_le_exp E.g.η, E.g.hValuePos_2]
    have h4 : 0 < E.expInProof_12 i * Real.exp E.localResolutionData_2 := mul_pos (hlowImpl i) (Real.exp_pos _)
    rw [addEqExp_14] at h2
    have := mul_lt_mul_of_pos_left h3 h4
    linarith
  apply Real.log_lt_log (div_pos ha (hlowImpl i'))
  rw [div_lt_div_iff₀ (hlowImpl i') (mul_pos (hlowImpl i) (Real.exp_pos _))]
  exact mul_lt_mul_of_pos_left h1 ha

theorem rangeLeCard (E : LocalResolutionData L) {a₀ : ℝ} (ha : 0 < a₀) (s s' : Finset ℝ) (d M : ℕ) :
    ((Finset.range M).filter (fun j => ¬((∀ v ∈ s, v < Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) ∨
        Real.log (a₀ / E.expInProof_12 j) < v) ∧ (∀ v ∈ s', v < Real.log (a₀ / (E.expInProof_12 (j + d) *
        Real.exp E.localResolutionData_2)) ∨ Real.log (a₀ / E.expInProof_12 (j + d)) < v)))).card ≤ s.card + s'.card := by
  classical
  have hAB := fun i i' (h : i < i') => logStrictBound_17 E ha h
  have c1 := rangeLeCard_10 (A := fun i => Real.log (a₀ / (E.expInProof_12 i * Real.exp E.localResolutionData_2)))
    (B := fun i => Real.log (a₀ / E.expInProof_12 i)) hAB id strictMono_id s M
  have c2 := rangeLeCard_10 (A := fun i => Real.log (a₀ / (E.expInProof_12 i * Real.exp E.localResolutionData_2)))
    (B := fun i => Real.log (a₀ / E.expInProof_12 i)) hAB (fun j => j + d) (fun a b h => Nat.add_lt_add_right h _) s' M
  refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans (add_le_add c1 c2))
  intro j hj
  obtain ⟨hJLeM, hn⟩ := Finset.mem_filter.1 hj
  rcases not_and_or.1 hn with h | h
  · simp only [not_forall, not_or, not_lt] at h
    obtain ⟨v, hvImpl, h1, h2⟩ := h
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hJLeM, v, hvImpl, h1, h2⟩)
  · simp only [not_forall, not_or, not_lt] at h
    obtain ⟨v, hvImpl, h1, h2⟩ := h
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hJLeM, v, hvImpl, h1, h2⟩)

end ArtinLSeries.IoiMeasurableSetIoiTheory.BiUnionIcoIocMapSuccStrictMonoIdTheory
