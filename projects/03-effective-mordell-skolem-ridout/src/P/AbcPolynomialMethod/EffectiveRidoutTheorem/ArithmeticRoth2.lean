module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.CardVolumeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth

private def iocInProof_2 {N : ℕ} (m : Fin N → ℕ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun j => Set.Ico (m j : ℝ) (m j + 1)

private theorem iocIffAdd_2 {N : ℕ} {m : Fin N → ℕ} {u : Fin N → ℝ} :
    u ∈ iocInProof_2 m ↔ ∀ j, (m j : ℝ) ≤ u j ∧ u j < m j + 1 := by
  simp [iocInProof_2]

private theorem measurableSetIoc {N : ℕ} (m : Fin N → ℕ) : MeasurableSet (iocInProof_2 m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem volumeEqOne {N : ℕ} (m : Fin N → ℕ) :
    MeasureTheory.volume (iocInProof_2 m) = 1 := by
  rw [iocInProof_2, Real.volume_pi_Ico]
  simp

private theorem volumeEqCard_3 {N : ℕ} (S : Finset (Fin N → ℕ)) :
    MeasureTheory.volume (⋃ m ∈ S, iocInProof_2 m) = S.card := by
  have hdisj : (S : Set (Fin N → ℕ)).PairwiseDisjoint iocInProof_2 := by
    intro a _ b _ hNeInProof
    refine Set.disjoint_left.mpr fun u hu hu' => hNeInProof (funext fun j => ?_)
    obtain ⟨h₁, h₂⟩ := iocIffAdd_2.mp hu j
    obtain ⟨h₃, h₄⟩ := iocIffAdd_2.mp hu' j
    have h₅ : a j < b j + 1 := by exact_mod_cast h₁.trans_lt h₄
    have h₆ : b j < a j + 1 := by exact_mod_cast h₃.trans_lt h₂
    omega
  rw [MeasureTheory.measure_biUnion_finset hdisj fun m _ => measurableSetIoc m]
  simp [volumeEqOne]

private theorem mulLeSum_6 {N : ℕ} {w u : Fin N → ℝ} (hw : ∀ j, 0 < w j) (hu : ∀ j, 0 ≤ u j)
    (j : Fin N) : w j * u j ≤ ∑ k, w k * u k :=
  Finset.single_le_sum (f := fun k => w k * u k) (fun k _ => mul_nonneg (hw k).le (hu k))
    (Finset.mem_univ j)

private theorem sumBound_250 {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 < w j) (E : ℝ) :
    {m : Fin N → ℕ | ∑ j, w j * m j ≤ E}.Finite := by
  refine (Set.Finite.pi' fun j => Set.finite_Iic ⌈E / w j⌉₊).subset fun m hm j => ?_
  have h : w j * m j ≤ E :=
    (mulLeSum_6 (u := fun k => (m k : ℝ)) hw (fun k => Nat.cast_nonneg _) j).trans hm
  have h' : (m j : ℝ) ≤ E / w j := by
    rw [le_div_iff₀ (hw j)]
    linarith
  exact Nat.cast_le.mp (h'.trans (Nat.le_ceil _))

private theorem sumNeTop {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 < w j) (E : ℝ)
    (P : (Fin N → ℝ) → Prop) :
    MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E ∧ P u} ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (isCompact_univ_pi fun j => isCompact_Icc (a := (0 : ℝ)) (b := E / w j)).measure_lt_top.ne
    (MeasureTheory.measure_mono fun u hu => ?_)
  refine Set.mem_univ_pi.mpr fun j => ⟨hu.1 j, ?_⟩
  rw [le_div_iff₀ (hw j), mul_comm]
  exact (mulLeSum_6 hw hu.1 j).trans hu.2.1

theorem sumLeNcard_3 (N : ℕ) (w : Fin N → ℝ) (E : ℝ) (hw : ∀ j, 0 < w j) :
    (MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E}).toReal ≤
      ({m : Fin N → ℕ | ∑ j, w j * m j ≤ E}.ncard : ℝ) := by
  have hfin := sumBound_250 hw E
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hle : MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E} ≤
      (hfin.toFinset.card : ENNReal) := by
    rw [← volumeEqCard_3]
    refine MeasureTheory.measure_mono fun u hu => ?_
    have hm : ∀ j, ((⌊u j⌋₊ : ℕ) : ℝ) ≤ u j ∧ u j < (⌊u j⌋₊ : ℕ) + 1 := fun j =>
      ⟨Nat.floor_le (hu.1 j), Nat.lt_floor_add_one _⟩
    have hmem : (fun j => ⌊u j⌋₊) ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j).1 (hw j).le).trans hu.2
    exact Set.mem_biUnion hmem (iocIffAdd_2.mpr hm)
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle

theorem sumLeToReal (N : ℕ) (w : Fin N → ℝ) (X : Finset (Fin N)) (E V : ℝ)
    (hw : ∀ j, 0 < w j) :
    ({m : Fin N → ℕ | ∑ j, w j * m j ≤ E ∧ ∑ j ∈ X, w j * m j < V}.ncard : ℝ) ≤
      (MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E + ∑ j, w j ∧
        ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j}).toReal := by
  have hfin : {m : Fin N → ℕ | ∑ j, w j * m j ≤ E ∧ ∑ j ∈ X, w j * m j < V}.Finite :=
    (sumBound_250 hw E).subset fun m hm => hm.1
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hle : (hfin.toFinset.card : ENNReal) ≤ MeasureTheory.volume {u : Fin N → ℝ |
      (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E + ∑ j, w j ∧
        ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j} := by
    rw [← volumeEqCard_3]
    refine MeasureTheory.measure_mono (Set.iUnion₂_subset fun m hm u hu => ?_)
    rw [Set.Finite.mem_toFinset] at hm
    have hc := iocIffAdd_2.mp hu
    have hupImpl : ∀ j, w j * u j ≤ w j * m j + w j := fun j => by
      have := mul_le_mul_of_nonneg_left (hc j).2.le (hw j).le
      linarith
    refine ⟨fun j => (Nat.cast_nonneg _).trans (hc j).1, ?_, ?_⟩
    · calc ∑ j, w j * u j ≤ ∑ j, (w j * m j + w j) := Finset.sum_le_sum fun j _ => hupImpl j
        _ = ∑ j, w j * m j + ∑ j, w j := Finset.sum_add_distrib
        _ ≤ E + ∑ j, w j := by linarith [hm.1]
    · calc ∑ j ∈ X, w j * u j ≤ ∑ j ∈ X, (w j * m j + w j) :=
            Finset.sum_le_sum fun j _ => hupImpl j
        _ = ∑ j ∈ X, w j * m j + ∑ j ∈ X, w j := Finset.sum_add_distrib
        _ < V + ∑ j ∈ X, w j := by linarith [hm.2]
  have hSumIdentity_69 := sumNeTop hw (E + ∑ j, w j) fun u => ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j
  simpa using ENNReal.toReal_mono hSumIdentity_69 hle

theorem arithmeticRoth_87 : VolumeToRealCondition_2 := fun N w X E V hw =>
  ⟨sumLeNcard_3 N w E hw, sumLeToReal N w X E V hw⟩

end Arithmetic.Roth
