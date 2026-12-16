module

public import P.Framework.SubmoduleSystems.L2Filtrations.CompStep

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {L : Type*} [CompleteRankLattice L]

theorem directedGeLeIInfLe {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L}
    (hu : Antitone u) (hvImpl : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  have h1 : ⨅ c, u c ⊔ v c ≤ ⨅ c, ⨅ d, u c ⊔ v d :=
    le_iInf₂ fun c d => (iInf_le _ (max c d)).trans
      (sup_le_sup (hu (le_max_left c d)) (hvImpl (le_max_right c d)))
  refine h1.trans (le_of_eq ?_)
  simp_rw [← CompleteRankLattice.supLeSupLeftSupLeSupRightEq hvImpl.directed_ge, sup_comm _ (⨅ d, v d)]
  exact (CompleteRankLattice.supLeSupLeftSupLeSupRightEq hu.directed_ge _).symm

theorem supBound {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) :
    ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp only [Finset.sup_insert]
    have hs : Antitone fun c => s.sup (u · c) := fun a b h =>
      Finset.sup_mono_fun fun j _ => hu j h
    exact (directedGeLeIInfLe (hu k) hs).trans (sup_le_sup_left ih _)

structure CoeffCondition (x : L2Filtration L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem strictMonoEqUniv {x : L2Filtration L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), CoeffCondition x β := by
  classical
  obtain ⟨n, β, hβ, h0, hx⟩ := strictMonoEqStep hx
  refine ⟨n, β, hβ, h0, fun a => ?_, fun a ha => ?_⟩
  · by_cases h : ∃ i, a ≤ β i
    · right
      set t := Finset.univ.filter fun i => a ≤ β i
      have ht : t.Nonempty := let ⟨i, hi⟩ := h; ⟨i, by simp [t, hi]⟩
      have hm := (Finset.mem_filter.1 (t.min'_mem ht)).2
      refine ⟨t.min' ht, hm, le_antisymm ?_ (x.anti hm)⟩
      rw [hx a]
      refine iSup₂_le fun j hj => x.anti (hβ.monotone (t.min'_le j ?_))
      simp [t, hj]
    · left
      push Not at h
      rw [hx a]
      exact le_bot_iff.1 (iSup₂_le fun j hj => absurd hj (not_le.2 (h j)))
  · rw [hx a]
    refine le_bot_iff.1 (iSup₂_le fun j hj => absurd hj (not_le.2 ?_))
    exact lt_of_le_of_lt (hβ.monotone (Fin.le_last j)) ha

theorem CoeffCondition.numberFieldEqOne {x : L2Filtration L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : CoeffCondition x β) :
    ∃ a, x.step a = ⊥ :=
  ⟨β (Fin.last n) + 1, h.high _ (lt_add_one _)⟩

theorem CoeffCondition.stepEqUniv {x : L2Filtration L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : CoeffCondition x β) (y : L2Filtration L)
    (c : ℝ) : ⨆ a, x.step a ⊓ y.step (c - a) =
      Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a => ?_)
    (Finset.sup_le fun i _ => le_iSup (fun a => x.step a ⊓ y.step (c - a)) (β i))
  rcases h.next a with h0 | ⟨i, hi, he⟩
  · simp [h0]
  · rw [he]
    refine le_trans (inf_le_inf_left _ (y.anti ?_)) 
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ i))
    linarith

theorem iioLeStep (y : L2Filtration L) (c b : ℝ) : ⨅ c' : Iio c, y.step (c' - b) ≤ y.step (c - b) := by
  rw [y.left (c - b)]
  refine le_iInf₂ fun d hd => (iInf_le _ ⟨d + b, ?_⟩).trans (by simp)
  simp only [mem_Iio] at hd ⊢
  linarith

theorem stepIdentity_44 {x : L2Filtration L} (hx : (range x.step).Finite) (y : L2Filtration L) (c : ℝ) :
    (convolution x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := strictMonoEqUniv hx
  rw [stepEqIio_2]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a =>
    inf_le_inf_left _ (y.anti (by simp only [mem_Iio] at hc'; linarith)))
  rw [h.stepEqUniv, iInf_subtype']
  simp_rw [h.stepEqUniv]
  have : Nonempty (Iio c) := ⟨⟨c - 1, by simp⟩⟩
  refine (supBound (u := fun i (c' : Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i a b hab => inf_le_inf_left _ (y.anti (by
      have : (a : ℝ) ≤ b := hab
      linarith))) _).trans (Finset.sup_mono_fun fun i _ => ?_)
  exact le_inf (iInf_le_of_le ⟨c - 1, by simp⟩ inf_le_left)
    ((iInf_mono fun _ => inf_le_right).trans (iioLeStep y c (β i)))

theorem stepMemS {S : Sublattice L} {x y : L2Filtration L} (hx : (range x.step).Finite)
    (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (convolution x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := strictMonoEqUniv hx
  rw [stepIdentity_44 hx, h.stepEqUniv]
  exact S.supClosed.finsetSup_mem Finset.univ_nonempty fun i _ => S.infClosed (hxS _) (hyS _)

private theorem stepBoundInProof_63 (x y : L2Filtration L) (c : ℝ) :
    ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
  iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])

theorem convolution_comm (x y : L2Filtration L) : convolution x y = convolution y x := by
  ext c
  simp only [stepEqIio_2]
  exact le_antisymm (iInf₂_mono fun c' _ => stepBoundInProof_63 x y c')
    (iInf₂_mono fun c' _ => stepBoundInProof_63 y x c')

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
