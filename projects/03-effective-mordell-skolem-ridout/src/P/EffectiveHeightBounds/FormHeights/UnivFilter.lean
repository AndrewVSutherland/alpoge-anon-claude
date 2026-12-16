module
public import P.EffectiveHeightBounds.FormHeights.RangeSupAlgebraMap
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth6
public import P.EffectiveHeightBounds.FormHeights.UnfoldLogNonneg

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K]

private theorem consInProof_25 (g : K → ℝ) {n r : ℕ} (α : Fin n → K) (f : Fin r → Fin n) :
    ⨆ j : Fin (r + 1), g ((Fin.cons 1 (α ∘ f) : Fin (r + 1) → K) j) ≤
      ⨆ j : Fin (n + 1), g ((Fin.cons 1 α : Fin (n + 1) → K) j) := by
  have hb := (Set.finite_range fun j : Fin (n + 1) => g ((Fin.cons 1 α : Fin (n + 1) → K) j)).bddAbove
  refine ciSup_le fun j => ?_
  refine Fin.cases ?_ (fun j' => ?_) j
  · exact le_ciSup_of_le hb 0 (by simp)
  · exact le_ciSup_of_le hb (f j').succ (by simp)

variable [NumberField K]

private theorem formHeightBound_4 {n r : ℕ} (α : Fin n → K) (f : Fin r → Fin n) : formHeight (α ∘ f) ≤ formHeight α :=
  formHeightBound_2 _ _ (fun w => consInProof_25 (fun y => w y) α f)
    (fun v => consInProof_25 (fun y => v y) α f)

private theorem valueNonneg_197 {n : ℕ} (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : 0 ≤ formHeightCoeff e α P :=
  add_nonneg (formHeightNonneg α) (Finset.sum_nonneg fun i _ => formHeightNonneg _)

private theorem unfoldFormHeightLe {n r : ℕ} (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K)
    {f : Fin r → Fin n} (hf : Function.Injective f) : formHeightCoeff e (α ∘ f) (P ∘ f) ≤ formHeightCoeff e α P := by
  classical
  unfold formHeightCoeff
  have h1 := formHeightBound_4 α f
  have h2 : ∑ j, formHeight (fun i : Fin (e + 1) => ((P ∘ f) j).coeff i) ≤
      ∑ i, formHeight (fun j : Fin (e + 1) => (P i).coeff j) := by
    have himImpl := Finset.sum_image (s := Finset.univ) (g := f)
      (f := fun i => formHeight (fun j : Fin (e + 1) => (P i).coeff j)) (fun a _ b _ h => hf h)
    simp only [Function.comp_apply] at himImpl ⊢
    rw [← himImpl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => formHeightNonneg _)
  linarith

private theorem evalNeZero_64 {R : ℕ → ℕ → ℕ → ℕ} (hR : ComputableCondition_10 R) {n e d : ℕ}
    (hd : Module.finrank ℚ K = d) (α : Fin n → K) (P : Fin n → Polynomial K) (hα : ArithmeticRothCondition α)
    (hdegImpl : ∀ i, (P i).natDegree ≤ e) {k : ℕ}
    (hk : ((rangeSup_5 R n e d : ℝ) + 1) * (1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)|) ≤ k)
    {r : ℕ} (g : Fin r → Fin n) (hg : Function.Injective g) (hNeInProof : ∀ j, (P (g j)).eval (k : K) ≠ 0)
    (hr : 0 < r) : ∑ j, (P (g j)).eval (k : K) * α (g j) ^ k ≠ 0 := by
  intro h0
  have hα' : ArithmeticRothCondition (α ∘ g) :=
    ⟨fun j => hα.1 _, fun i j hij q hq => hα.2 _ _ (hg.ne hij) q hq⟩
  have hb := hR r e d K hd (α ∘ g) (P ∘ g) hα' (fun j => hdegImpl _) (k : ℤ)
    (by simpa [Function.comp_apply, zpow_natCast] using h0) ⟨⟨0, hr⟩, by simpa using hNeInProof _⟩
  have hb' : (k : ℝ) ≤ R r e d * (1 + formHeightCoeff e (α ∘ g) (P ∘ g) + Real.log |(discr K : ℝ)|) :=
    le_trans (le_of_eq (by simp)) hb
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_injective g hg
  have isLtInProof_6 : (R r e d : ℝ) ≤ rangeSup_5 R n e d := by
    exact_mod_cast Finset.le_sup (f := fun n' => R n' e d) (Finset.mem_range.2 (by omega))
  have hH := unfoldFormHeightLe e α P hg
  have hH0 := valueNonneg_197 e (α ∘ g) (P ∘ g)
  have hD := logNonneg (K := K)
  have h1 : (R r e d : ℝ) * (1 + formHeightCoeff e (α ∘ g) (P ∘ g) + Real.log |(discr K : ℝ)|) ≤
      rangeSup_5 R n e d * (1 + formHeightCoeff e α P + Real.log |(discr K : ℝ)|) :=
    mul_le_mul isLtInProof_6 (by linarith) (by linarith) (Nat.cast_nonneg _)
  nlinarith

theorem univFilter_36 : NumberFieldFinrankCondition_200 := by
  classical
  intro R hR K _ _ n e d hd α P hα hdegImpl k hk hex
  set S := Finset.univ.filter fun i => (P i).eval (k : K) ≠ 0 with hS
  let ι : Fin S.card → Fin n := fun l => (S.equivFin.symm l : Fin n)
  have hι : Function.Injective ι := Subtype.val_injective.comp S.equivFin.symm.injective
  have hNeInProof : ∀ l, (P (ι l)).eval (k : K) ≠ 0 := fun l => (Finset.mem_filter.1 (S.equivFin.symm l).2).2
  have hsub : ∀ J : Finset (Fin S.card), J.Nonempty → ∑ l ∈ J, evalInProof_11 α P ι k l ≠ 0 := by
    intro J hJImpl
    have h := evalNeZero_64 hR hd α P hα hdegImpl hk (fun j => ι (J.equivFin.symm j))
      (hι.comp (Subtype.val_injective.comp J.equivFin.symm.injective)) (fun j => hNeInProof _)
      (Finset.card_pos.2 hJImpl)
    have heq : ∑ j, (P (ι (J.equivFin.symm j))).eval (k : K) * α (ι (J.equivFin.symm j)) ^ k =
        ∑ l ∈ J, evalInProof_11 α P ι k l := by
      rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp J.equivFin.symm]
      rfl
    rwa [heq] at h
  have hsum : ∑ i, (P i).eval (k : K) * α i ^ k = ∑ l, evalInProof_11 α P ι k l := by
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => (P i).eval (k : K) ≠ 0)
      (fun i _ h hz => h (by rw [hz, zero_mul]))]
    rw [← hS, ← Finset.sum_coe_sort S, ← Equiv.sum_comp S.equivFin.symm]
    rfl
  obtain ⟨i₀, hi₀⟩ := hex
  have hMemFilterIdentity_15 : i₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨i₀, hMemFilterIdentity_15⟩
  have hu : ∑ l, evalInProof_11 α P ι k l ≠ 0 := hsub Finset.univ ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  refine ⟨S.card, ι, hι, hNeInProof, fun i hi => ⟨S.equivFin ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩,
    by simp [ι]⟩, hsum, fun l => mul_ne_zero (hNeInProof l) (pow_ne_zero _ (hα.1 _)), hu, ?_⟩
  set y := evalInProof_11 α P ι k with hy
  set x : Fin (S.card + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
  intro I hI hSupportMonomialIdentity
  set J := Finset.univ.filter fun l : Fin S.card => l.succ ∈ I with hJImpl
  have hsplit : ∑ i ∈ I, x i = (if (0 : Fin (S.card + 1)) ∈ I then -(∑ l, y l) else 0) + ∑ l ∈ J, y l := by
    have h1 : ∑ i ∈ I, x i = ∑ i, if i ∈ I then x i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Fin.sum_univ_succ, hJImpl, Finset.sum_filter]
    simp only [hx, Fin.cons_zero, Fin.cons_succ]
  rw [hsplit]
  by_cases h0 : (0 : Fin (S.card + 1)) ∈ I
  ·
    rw [if_pos h0]
    obtain ⟨i, hi⟩ : ∃ i, i ∉ I := by
      by_contra h
      push_neg at h
      exact hSupportMonomialIdentity (Finset.eq_univ_of_forall h)
    have hi0Impl : i ≠ 0 := fun h => hi (h ▸ h0)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hi0Impl
    have hc : (Jᶜ).Nonempty := ⟨l, by simp [hJImpl, hi]⟩
    have hcomp := Finset.sum_add_sum_compl J y
    have hne' := hsub _ hc
    intro hz
    apply hne'
    linear_combination hcomp - hz
  · rw [if_neg h0, zero_add]
    obtain ⟨i, hi⟩ := hI
    have hi0Impl : i ≠ 0 := fun h => h0 (h ▸ hi)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hi0Impl
    exact hsub J ⟨l, by simp [hJImpl, hi]⟩

end Arithmetic.Roth.Subspace
