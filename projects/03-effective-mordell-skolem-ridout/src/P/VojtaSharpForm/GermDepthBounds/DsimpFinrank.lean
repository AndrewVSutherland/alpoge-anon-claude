import P.VojtaSharpForm.GermDepthBounds.Depth

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Height Arithmetic.V.EffectiveForm
open Fintype (card)

namespace TowerConditionCondition_4

variable {σ ν μ F : Type}

theorem pderivEqZero_19 [DecidableEq σ] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ) {l l' : ν} (h : l' ≠ l) :
    pderiv (.inr l') (dualNumber_3 R l) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ hm)
  cases o <;> simp_all

theorem renameEqDualNumber (R : ν → MvPolynomial (Option σ) ℤ) (k : μ → ν) (l : μ) :
    rename (Sum.map id k) (dualNumber_3 (R ∘ k) l) = dualNumber_3 R (k l) := by
  simp only [dualNumber_3, rename_rename, Function.comp_apply]
  rw [show (Sum.map id k ∘ fun o : Option σ => o.elim (.inr l) .inl) = fun o => o.elim (.inr (k l)) .inl from
    funext fun o => by cases o <;> rfl]

theorem aevalIdentity_685 [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) (m : σ ⊕ μ) (l : μ) :
    aeval (x ∘ Sum.map id k) (pderiv m (dualNumber_3 (R ∘ k) l)) =
      aeval x (pderiv (Sum.map id k m) (dualNumber_3 R (k l))) := by
  rw [← renameEqDualNumber R k l, pderiv_rename (Function.injective_id.sumMap hk), aeval_rename]

theorem matrixIdentity_1135 [DecidableEq σ] [DecidableEq ν] [DecidableEq μ] [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν}
    (hk : Function.Injective k) (x : σ ⊕ ν → F) :
    Matrix.of (fun i j => aeval (x ∘ Sum.map id k) (pderiv (.inr j) (dualNumber_3 (R ∘ k) i))) =
      Matrix.diagonal fun i => aeval x (pderiv (.inr (k i)) (dualNumber_3 R (k i))) := by
  ext i j
  rw [Matrix.of_apply, aevalIdentity_685 R hk]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.diagonal_apply_ne _ hij, Sum.map_inr, pderivEqZero_19 R (hk.ne (Ne.symm hij)), map_zero]

theorem tangentGt_5 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
    [Field F] (R : ν → MvPolynomial (Option σ) ℤ) {k : μ → ν} (hk : Function.Injective k)
    (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (h : TangentImpl (dualNumber_3 R) x v) :
    TangentImpl (dualNumber_3 (R ∘ k)) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
  obtain ⟨h0, hdetImpl, hvImpl, hsum⟩ := h
  have hdiag : ∀ l, aeval x (pderiv (.inr l) (dualNumber_3 R l)) ≠ 0 := by
    have := matrixIdentity_1135 R Function.injective_id x
    simp only [Function.comp_id, Sum.map_id_id] at this
    rw [show (Matrix.of fun i j => aeval x (pderiv (.inr j) (dualNumber_3 R i))) = _ from this,
      Matrix.det_diagonal] at hdetImpl
    exact fun l => Finset.prod_ne_zero_iff.1 hdetImpl l (Finset.mem_univ l)
  refine ⟨fun l => ?_, ?_, fun s t => hvImpl s t, fun s l => ?_⟩
  · rw [← aeval_rename, renameEqDualNumber]
    exact h0 (k l)
  · rw [matrixIdentity_1135 R hk, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hdiag (k i)
  · rw [← hsum s (k l)]
    refine Fintype.sum_of_injective (Sum.map id k) (Function.injective_id.sumMap hk) _ _ ?_ ?_
    · rintro (t | l') hl'
      · exact absurd ⟨.inl t, rfl⟩ hl'
      · have hNeInProof : l' ≠ k l := fun h => hl' ⟨.inr l, by rw [h]; rfl⟩
        rw [pderivEqZero_19 R hNeInProof, map_zero, mul_zero]
    · intro m
      exact congrArg (v s (Sum.map id k m) * ·) (aevalIdentity_685 R hk x m l)

theorem valueNeZero_235 [Fintype σ] [DecidableEq σ] [Field F] {ι : Type} (x : ι → F) (v : σ → ι → F) (I : σ → ι)
    (h : matrixDet_3 x v I ≠ 0) (s : σ) : x (I s) ≠ 0 := by
  intro hs
  exact h (Matrix.det_eq_zero_of_column_eq_zero s fun t => by simp [hs])

theorem hrangeInl [Fintype σ] [DecidableEq σ] [Field F] [NumberField F] {k : μ → ν} (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F)
    (hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k) (c : ℝ)
    (h : InfinitePlaceFinitePlaceCondition_2 (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) c) : InfinitePlaceFinitePlaceCondition_2 x v c := by
  have hrange : ∀ (I : σ → σ ⊕ ν), matrixDet_3 x v I ≠ 0 → ∀ s, ∃ m, Sum.map id k m = I s := by
    intro I hI s
    have hs := valueNeZero_235 x v I hI s
    rcases hIs : I s with t | l
    · exact ⟨.inl t, rfl⟩
    · obtain ⟨m, rfl⟩ := hx l (hIs ▸ hs)
      exact ⟨.inr m, rfl⟩
  intro a b ha hb
  choose a' ha' using fun w => hrange (a w) (ha w)
  choose b' hb' using fun w => hrange (b w) (hb w)
  obtain rfl : a = fun w => Sum.map id k ∘ a' w := funext fun w => funext fun s => (ha' w s).symm
  obtain rfl : b = fun w => Sum.map id k ∘ b' w := funext fun w => funext fun s => (hb' w s).symm
  exact h a' b' ha hb

end TowerConditionCondition_4

open TowerConditionCondition_4 in
theorem dsimpFinrank : TowerConditionCondition_4 := by
  intro cardCondition_62 injectiveId injectiveId_2 n β σ ν _ _ _ _ R hσ hν hR F _ _ x v hT
  dsimp only
  set m := n + finrank ℚ F
  set J := ∑ i, logHeight₁ (x (.inl i)) with hJImpl
  have hJ0Impl : 0 ≤ J := Finset.sum_nonneg fun i _ => Real.log_nonneg (one_le_mulHeight₁ _)
  have oneLeExpExp : 0 < arithmeticInProof_35 m β := by unfold arithmeticInProof_35; positivity
  have hE : 2 ^ size (depthInProof_12 m β) ≤ towerInProof m β :=
    (Nat.le_add_left _ 1).trans ((Nat.le_mul_of_pos_left _ oneLeExpExp).trans (injectiveId_2 m β))
  by_cases transcendentalAlgebraMap_9 : ∃ i, x (.inl i) = 0
  · left
    obtain ⟨i, hi⟩ := transcendentalAlgebraMap_9
    refine ⟨X i, X_ne_zero i, ⟨?_, ?_⟩, by simp [hi]⟩
    · rw [totalDegree_X]
      exact Nat.one_le_two_pow.trans hE
    · simp [support_X, Nat.one_le_two_pow]
  simp only [not_exists] at transcendentalAlgebraMap_9
  have : DecidablePred fun l : ν => x (.inr l) ≠ 0 := Classical.decPred _
  set e := (Fintype.equivFin {l : ν // x (.inr l) ≠ 0}).symm
  set k : Fin (card {l : ν // x (.inr l) ≠ 0}) → ν := fun j => (e j).val
  have hk : Function.Injective k := Subtype.val_injective.comp e.injective
  have hx : ∀ l, x (.inr l) ≠ 0 → l ∈ Set.range k := fun l hl => ⟨e.symm ⟨l, hl⟩, by simp [k]⟩
  have hP : CardFinrankCondition m β (R ∘ k) (x ∘ Sum.map id k) (fun s => v s ∘ Sum.map id k) := by
    refine ⟨Nat.add_le_add_right hσ _, (Fintype.card_subtype_le _).trans hν, fun l => hR (k l), ?_,
      tangentGt_5 R hk x v hT⟩
    rintro (i | j)
    · exact transcendentalAlgebraMap_9 i
    · exact (e j).2
  have hN : (arithmeticInProof_35 m β : ℝ) * (1 + ((2 ^ size (depthInProof_12 m β) : ℕ) : ℝ)) ≤ towerInProof m β := by
    exact_mod_cast injectiveId_2 m β
  have evalEqNatDegree : 0 ≤ (1 / 2 ^ β : ℝ) * J := by positivity
  by_cases hbig : ((2 ^ size (depthInProof_12 m β) : ℕ) : ℝ) ≤ J
  · rcases cardCondition_62 F σ m β _ (R ∘ k) _ _ hP hbig with hex | hfb
    · left
      obtain ⟨H, hH, ⟨hd, hc⟩, h0⟩ := hex
      exact ⟨H, hH, ⟨hd.trans hE, hc.trans (Nat.pow_le_pow_right two_pos hE)⟩, h0⟩
    · right
      intro a b ha hb
      have h1 := hrangeInl x v hx _ hfb a b ha hb
      have h2 : (0 : ℝ) ≤ towerInProof m β := Nat.cast_nonneg _
      have h3 : J / 2 ^ β = (1 / 2 ^ β : ℝ) * J := by ring
      change _ ≤ _ + J / 2 ^ β at h1
      linarith
  · right
    intro a b ha hb
    have h1 := hrangeInl x v hx _ (injectiveId F σ m β _ (R ∘ k) _ _ hP) a b ha hb
    change _ ≤ _ + (arithmeticInProof_35 m β : ℝ) * (1 + J) at h1
    have h2 : (arithmeticInProof_35 m β : ℝ) * (1 + J) ≤ arithmeticInProof_35 m β * (1 + ((2 ^ size (depthInProof_12 m β) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

end Arithmetic.V.SharpForm
