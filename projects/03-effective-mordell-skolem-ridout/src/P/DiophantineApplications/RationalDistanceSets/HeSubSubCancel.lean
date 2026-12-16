module
public import P.DiophantineApplications.RationalDistanceSets.LiftCondition3

public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open NumberField Height IsDedekindDomain Module Real AbcStatement
open Corollaries.CharZeroTrdegCondition Corollaries.IsSquareCosphericalTheory

variable {L : Type} [Field L] [NumberField L]

private lemma heightOneSpectrumDistinct_3 {y : L} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 L) | v.valuation L y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) y).union
    (HeightOneSpectrum.Support.finite (𝓞 L) y⁻¹)).subset fun v hvImpl => ?_
  rcases lt_or_gt_of_ne hvImpl with h | h
  · right
    change 1 < v.valuation L y⁻¹
    rwa [(v.valuation L).one_lt_val_iff (inv_ne_zero hy), inv_inv]
  · exact Or.inl h

private lemma heightOneSpectrumValuation_21 {N : ℕ} {e : Fin N → L} (he : InjectiveCondition_2 e) :
    {v : HeightOneSpectrum (𝓞 L) | ¬ ValuationCondition_4 e v}.Finite := by
  have hroots := Set.finite_iUnion fun a => heightOneSpectrumDistinct_3 (he.2 a)
  have hdiff : (⋃ a, ⋃ b, {v : HeightOneSpectrum (𝓞 L) |
      a ≠ b ∧ v.valuation L (e a - e b) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun a => Set.finite_iUnion fun b => ?_
    by_cases hab : a = b
    · simp [hab]
    · exact (heightOneSpectrumDistinct_3 (sub_ne_zero.2 (he.1.ne hab))).subset fun v hvImpl => hvImpl.2
  refine (hroots.union hdiff).subset fun v hvImpl => ?_
  simp only [ValuationCondition_4, not_forall, not_and_or] at hvImpl
  obtain ⟨a, h | ⟨b, hab, h⟩⟩ := hvImpl
  · exact Or.inl (Set.mem_iUnion.2 ⟨a, h⟩)
  · exact Or.inr (Set.mem_iUnion₂.2 ⟨a, b, hab, h⟩)

private lemma heightOneSpectrumLtValuation_2 {N : ℕ} (e e' : Fin N → L) {x : L}
    (hx : ∀ a, x ≠ e a) :
    {v : HeightOneSpectrum (𝓞 L) | ValuationCondition_4 e v ∧ ValuationCondition_4 e' v ∧
      (1 < v.valuation L x ∨ ∃ a, v.valuation L (x - e a) < 1)}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) x).union (Set.finite_iUnion fun a =>
    heightOneSpectrumDistinct_3 (sub_ne_zero.2 (hx a)))).subset fun v hvImpl => ?_
  rcases hvImpl.2.2 with h | ⟨a, h⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion.2 ⟨a, h.ne⟩)

private lemma sumIdentity_801 {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → ℝ)
    (s : Finset α) (hs : ∀ a, p a → a ∈ s) :
    ∑ᶠ (a) (_ : p a), f a = ∑ a ∈ s, if p a then f a else 0 := by
  rw [finsum_eq_sum_of_support_subset _ (s := s) fun a ha => ?_]
  · exact Finset.sum_congr rfl fun a _ => finsum_eq_if
  · rw [Function.mem_support, finsum_eq_if] at ha
    by_contra h
    exact ha (ite_eq_right fun hp => h (hs a hp))

private lemma sumBound_102 {α ι : Type*} [Fintype ι] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {p q₁ q₂ : α → Prop} {r : ι → α → Prop} (h₁ : {a | q₁ a}.Finite) (h₂ : {a | q₂ a}.Finite)
    (hr : ∀ j, {a | r j a}.Finite) (h : ∀ a, p a → q₁ a ∨ q₂ a ∨ ∃ j, r j a) :
    ∑ᶠ (a) (_ : p a), f a ≤
      ∑ᶠ (a) (_ : q₁ a), f a + ∑ᶠ (a) (_ : q₂ a), f a + ∑ j, ∑ᶠ (a) (_ : r j a), f a := by
  classical
  have hW := (h₁.union h₂).union (Set.finite_iUnion hr)
  have hmem : ∀ a, (q₁ a ∨ q₂ a ∨ ∃ j, r j a) → a ∈ hW.toFinset := fun a ha => by
    simpa [or_assoc] using ha
  have hnn : ∀ a (q : Prop) [Decidable q], 0 ≤ if q then f a else 0 := fun a q _ => by
    split_ifs
    exacts [hf a, le_rfl]
  rw [sumIdentity_801 p f _ fun a ha => hmem a (h a ha),
    sumIdentity_801 q₁ f _ fun a ha => hmem a (Or.inl ha),
    sumIdentity_801 q₂ f _ fun a ha => hmem a (Or.inr (Or.inl ha)),
    Finset.sum_congr rfl fun j _ =>
      sumIdentity_801 (r j) f _ fun a ha => hmem a (Or.inr (Or.inr ⟨j, ha⟩)),
    Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hp : p a
  · simp only [hp, ↓reduceIte]
    have hs := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hnn a (r j a)
    rcases h a hp with hq | hq | ⟨j, hj⟩
    · simp only [hq, ↓reduceIte]
      linarith [hnn a (q₂ a)]
    · simp only [hq, ↓reduceIte]
      linarith [hnn a (q₁ a)]
    · have hle := Finset.single_le_sum (f := fun j => if r j a then f a else 0)
        (fun j _ => hnn a (r j a)) (Finset.mem_univ j)
      simp only [hj, ↓reduceIte] at hle
      linarith [hnn a (q₁ a), hnn a (q₂ a)]
  · simp only [hp, ↓reduceIte]
    exact add_nonneg (add_nonneg (hnn a _) (hnn a _)) (Finset.sum_nonneg fun j _ => hnn a _)

private lemma valuationBound_150 {N k : ℕ} {e e' : Fin N → L} {x : Fin k → L}
    (he : InjectiveCondition_2 e) (heImpl : InjectiveCondition_2 e') (hx : ∀ i a, x i ≠ e a) :
    heightOneSpectrumValuation_10 e x ≤ heightOneSpectrumValuation_13 e + heightOneSpectrumValuation_13 e' +
      ∑ i, eNNRealLeMetric e e' fun v => 1 < v.valuation L (x i) ∨ ∃ a, v.valuation L (x i - e a) < 1 := by
  unfold heightOneSpectrumValuation_10 heightOneSpectrumValuation_13 eNNRealLeMetric
  rw [← Finset.sum_div, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right (sumBound_102 (fun v => Real.log_natCast_nonneg _)
    (heightOneSpectrumValuation_21 he) (heightOneSpectrumValuation_21 heImpl)
    (fun i => heightOneSpectrumLtValuation_2 e e' (hx i)) fun v hvImpl => ?_) (Nat.cast_nonneg _)
  by_cases hg : ValuationCondition_4 e v
  · by_cases hg' : ValuationCondition_4 e' v
    · refine Or.inr (Or.inr ?_)
      rcases hvImpl with ⟨a, h⟩ | ⟨i, h⟩ | ⟨a, b, hab, h⟩ | ⟨i, a, h⟩
      · exact absurd (hg a).1 h
      · exact ⟨i, hg, hg', Or.inl h⟩
      · exact absurd ((hg a).2 b hab) h.ne
      · exact ⟨i, hg, hg', Or.inr ⟨a, h⟩⟩
    · exact Or.inr (Or.inl hg')
  · exact Or.inl hg

private lemma logHeightCons_5 {n : ℕ} (w : Fin n → L) :
    logHeight (Fin.cons (α := fun _ => L) 1 w) ≤ ∑ j, logHeight₁ (w j) := by
  classical
  have hprodImpl := logHeight_fun_prod_eq (K := L) (x := fun j : Fin n => ![w j, 1])
    fun j h => by simpa using congrFun h 1
  simp only [← logHeight₁_eq_logHeight] at hprodImpl
  rw [← hprodImpl]
  refine le_of_eq_of_le ?_ (logHeight_comp_le
    (Fin.cons (α := fun _ => Fin n → Fin 2) (fun _ => 1) fun j l => if l = j then 0 else 1) _)
  congr 1
  funext m
  refine Fin.cases ?_ (fun j => ?_) m
  · simp
  · simp only [Function.comp_apply, Fin.cons_succ]
    rw [Finset.prod_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
    simp

private lemma elimLeSum {N k : ℕ} (e : Fin N → L) (x : Fin k → L) :
    logHeightFinrank_4 (elimInProof_17 e x) ≤ encardInProof e + ∑ i, ht (x i) := by
  unfold logHeightFinrank_4 elimInProof_17 encardInProof ht
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
  refine div_le_div_of_nonneg_right ((logHeightCons_5 _).trans (le_of_eq ?_))
    (Nat.cast_nonneg _)
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

theorem heSubSubCancel : NumberFieldInjectiveCondition_16 := by
  intro L _ _ N k e e' x he heImpl hx
  refine ⟨?_, elimLeSum e x⟩
  simp only [integralIdentityCoeffIdentity, sub_sub_cancel]
  exact valuationBound_150 he heImpl hx

end Corollaries.RationalDistanceSets
