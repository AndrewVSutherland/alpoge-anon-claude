import P.CanonicalClassInequality.LatticeChernInequality.Count
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

inductive SubmoduleBotStepEqOfLeOfFinrankEq (L Ω : Type) {K W : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
    [AddCommGroup W] [Module K W] (B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ) (G : Finset W) (D : IsPrimeTrdegCondition K) :
    Submodule K W → IsPrimeTrdegCondition K → ℝ → Prop
  | bot : SubmoduleBotStepEqOfLeOfFinrankEq L Ω B G D ⊥ 0 0
  | step {A : Submodule K W} {c : IsPrimeTrdegCondition K} {r : ℝ} {w : W} {M : IsPrimeTrdegCondition K} : SubmoduleBotStepEqOfLeOfFinrankEq L Ω B G D A c r →
      MatrixTranslateIsSymmPhaseCases L Ω G A w M → SubmoduleBotStepEqOfLeOfFinrankEq L Ω B G D (A ⊔ K ∙ w) (c + (M - D)) (r + B (M - D) (M - D))

theorem finrankIdentity_79 {K W : Type} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
    {P : Submodule K W} {w : W} (h : w ∉ P) : finrank K ↥(P ⊔ K ∙ w) = finrank K P + 1 := by
  have h0 : w ≠ 0 := fun e => h (e ▸ P.zero_mem)
  have hd : P ⊓ K ∙ w = ⊥ := by
    rw [eq_bot_iff]
    intro v hvImpl
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hvImpl.2
    by_cases ha : a = 0
    · simp [ha]
    have := P.smul_mem a⁻¹ hvImpl.1
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
    exact absurd this h
  have := Submodule.finrank_sup_add_finrank_inf_eq P (K ∙ w)
  rw [hd, finrank_span_singleton h0] at this
  simp at this
  omega

theorem hspanClosed : MatrixBaseCondition_3 := by
  intro hSLImpl hspanInProof_4 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D hspanImpl
  have := hx.closed
  have hex : ∀ n, ∀ A : Submodule K W, finrank K A = n → ∃ c r, SubmoduleBotStepEqOfLeOfFinrankEq L Ω B G D A c r := by
    intro n
    induction n with
    | zero =>
      intro A hA
      rw [Submodule.finrank_eq_zero] at hA
      subst hA
      exact ⟨0, 0, .bot⟩
    | succ n ih =>
      intro A hA
      have hNeInProof : A ≠ ⊥ := by rintro rfl; simp at hA
      obtain ⟨w, hwA, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
      obtain ⟨f, hfw, -⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule K W)) (v := w)
        (by simpa using hw0)
      have hLinearMapIdentity_14 : w ∉ A ⊓ LinearMap.ker f := fun h => hfw (LinearMap.mem_ker.mp h.2)
      have hsup : A ⊓ LinearMap.ker f ⊔ K ∙ w = A := by
        apply le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hwA))
        intro v hvImpl
        refine Submodule.mem_sup.mpr ⟨v - (f v / f w) • w, ⟨A.sub_mem hvImpl (A.smul_mem _ hwA), ?_⟩,
          (f v / f w) • w, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w), sub_add_cancel _ _⟩
        show f (v - (f v / f w) • w) = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw, sub_self]
      have hr := finrankIdentity_79 hLinearMapIdentity_14
      rw [hsup, hA] at hr
      obtain ⟨c, r, hvImpl⟩ := ih (A ⊓ LinearMap.ker f) (by omega)
      obtain ⟨M, hM⟩ := (hSLImpl L Ω K t x ht hx W G (A ⊓ LinearMap.ker f) w).1 hspanImpl hLinearMapIdentity_14
      exact ⟨_, _, hsup ▸ hvImpl.step hM⟩
  have hinv : ∀ {A c r}, SubmoduleBotStepEqOfLeOfFinrankEq L Ω B G D A c r → (A = ⊥ ∧ c = 0 ∧ r = 0) ∨ ∃ A₀ c₀ r₀ w M,
      SubmoduleBotStepEqOfLeOfFinrankEq L Ω B G D A₀ c₀ r₀ ∧ MatrixTranslateIsSymmPhaseCases L Ω G A₀ w M ∧ A = A₀ ⊔ K ∙ w ∧ c = c₀ + (M - D) ∧
        r = r₀ + B (M - D) (M - D) := by
    intro A c r h
    cases h with
    | bot => exact Or.inl ⟨rfl, rfl, rfl⟩
    | step hvImpl hs => exact Or.inr ⟨_, _, _, _, _, hvImpl, hs, rfl, rfl, rfl⟩
  have hnb : ∀ (A₀ : Submodule K W) w M, MatrixTranslateIsSymmPhaseCases L Ω G A₀ w M → A₀ ⊔ K ∙ w ≠ ⊥ := fun A₀ w M s h => by
    have : w ∈ (⊥ : Submodule K W) := by
      rw [← h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    exact s.1 ((Submodule.mem_bot K).mp this ▸ A₀.zero_mem)
  have huniq : ∀ n, ∀ A : Submodule K W, finrank K A = n → ∀ c r c' r', SubmoduleBotStepEqOfLeOfFinrankEq L Ω B G D A c r →
      SubmoduleBotStepEqOfLeOfFinrankEq L Ω B G D A c' r' → ProjectiveVarietiesCondition_3 L Ω c c' ∧ r = r' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A hn c r c' r' h h'
    rcases hinv h with ⟨rfl, rfl, rfl⟩ | ⟨A₁, c₁, r₁, w₁, M₁, v₁, s₁, rfl, rfl, rfl⟩ <;>
      rcases hinv h' with ⟨hA2, rfl, rfl⟩ | ⟨A₂, c₂, r₂, w₂, M₂, v₂, s₂, heq, rfl, rfl⟩
    · exact ⟨ProjectiveVarietiesCondition_3.rfl, rfl⟩
    · exact absurd heq.symm (hnb _ _ _ s₂)
    · exact absurd hA2 (hnb _ _ _ s₁)
    have hr1 := finrankIdentity_79 s₁.1
    have hr2Impl := finrankIdentity_79 s₂.1
    rw [← heq] at hr2Impl
    by_cases hA : A₁ = A₂
    · subst hA
      obtain ⟨l, e⟩ := ih _ (by omega) A₁ rfl c₁ r₁ c₂ r₂ v₁ v₂
      have hM := (hSLImpl L Ω K t x ht hx W G A₁ w₁).2 M₁ w₂ M₂ s₁ s₂ heq
      refine ⟨l.add (hM.intermediateFieldGt ProjectiveVarietiesCondition_3.rfl), ?_⟩
      rw [e, ProjectiveVarietiesCondition_3.both hB (hM.intermediateFieldGt ProjectiveVarietiesCondition_3.rfl) (hM.intermediateFieldGt ProjectiveVarietiesCondition_3.rfl)]
    have hle1 : A₁ ≤ A₁ ⊔ K ∙ w₁ := le_sup_left
    have hle2 : A₂ ≤ A₁ ⊔ K ∙ w₁ := heq ▸ le_sup_left
    have hSubmoduleIdentity_10 : ¬ A₁ ≤ A₂ := fun h => hA (Submodule.eq_of_le_of_finrank_eq h (by omega))
    have hSubmoduleIdentity_139 : ¬ A₂ ≤ A₁ := fun h => hA (Submodule.eq_of_le_of_finrank_eq h (by omega)).symm
    obtain ⟨u₁, hNotLeIffExists_4, hNotLeIffExists_2⟩ := SetLike.not_le_iff_exists.mp hSubmoduleIdentity_10
    obtain ⟨lamSubmodule, hLamSubmoduleNotLeIffExists, hLamSubmoduleNotLeIffExists_2⟩ := SetLike.not_le_iff_exists.mp hSubmoduleIdentity_139
    have hLamSubmoduleEqSubmodule : A₁ ⊔ K ∙ lamSubmodule = A₁ ⊔ K ∙ w₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le hle1 ((Submodule.span_singleton_le_iff_mem _ _).mpr (hle2 hLamSubmoduleNotLeIffExists)))
      (by rw [finrankIdentity_79 hLamSubmoduleNotLeIffExists_2]; omega)
    have hSubmoduleIdentity_144 : A₂ ⊔ K ∙ u₁ = A₁ ⊔ K ∙ w₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le hle2 ((Submodule.span_singleton_le_iff_mem _ _).mpr (hle1 hNotLeIffExists_4)))
      (by rw [finrankIdentity_79 hNotLeIffExists_2]; omega)
    have hLeAntisymmIdentity_8 : A₁ ⊔ A₂ = A₁ ⊔ K ∙ w₁ := le_antisymm (sup_le hle1 hle2)
      (hLamSubmoduleEqSubmodule ▸ sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hLamSubmoduleNotLeIffExists) _)
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq A₁ A₂
    rw [hLeAntisymmIdentity_8] at hdim
    have hEqOfLeOfFinrankEq : u₁ ∉ A₁ ⊓ A₂ := fun h => hNotLeIffExists_2 h.2
    have hLamSubmoduleIdentity_2 : lamSubmodule ∉ A₁ ⊓ A₂ := fun h => hLamSubmoduleNotLeIffExists_2 h.1
    have hcomapImpl : A₁ ⊓ A₂ ⊔ K ∙ u₁ = A₁ := Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hNotLeIffExists_4))
      (by rw [finrankIdentity_79 hEqOfLeOfFinrankEq]; omega)
    have submoduleMatrix_8 : A₁ ⊓ A₂ ⊔ K ∙ lamSubmodule = A₂ := Submodule.eq_of_le_of_finrank_eq
      (sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr hLamSubmoduleNotLeIffExists))
      (by rw [finrankIdentity_79 hLamSubmoduleIdentity_2]; omega)
    obtain ⟨c₀, r₀, v₀⟩ := hex _ (A₁ ⊓ A₂) rfl
    obtain ⟨N₁, t₁⟩ := (hSLImpl L Ω K t x ht hx W G (A₁ ⊓ A₂) u₁).1 hspanImpl hEqOfLeOfFinrankEq
    obtain ⟨N₂, t₂⟩ := (hSLImpl L Ω K t x ht hx W G (A₁ ⊓ A₂ ⊔ K ∙ u₁) lamSubmodule).1 hspanImpl (by rw [hcomapImpl]; exact hLamSubmoduleNotLeIffExists_2)
    obtain ⟨N₃, t₃⟩ := (hSLImpl L Ω K t x ht hx W G (A₁ ⊓ A₂) lamSubmodule).1 hspanImpl hLamSubmoduleIdentity_2
    obtain ⟨N₄, t₄⟩ := (hSLImpl L Ω K t x ht hx W G (A₁ ⊓ A₂ ⊔ K ∙ lamSubmodule) u₁).1 hspanImpl (by rw [submoduleMatrix_8]; exact hNotLeIffExists_2)
    obtain ⟨hS, hBe⟩ := hspanInProof_4 L Ω K t x ht hx B hB W G (A₁ ⊓ A₂) u₁ lamSubmodule N₁ N₂ N₃ N₄ t₁ t₂ t₃ t₄
    have w1Impl := v₀.step t₁
    rw [hcomapImpl] at w1Impl
    have w2Impl := v₀.step t₃
    rw [submoduleMatrix_8] at w2Impl
    obtain ⟨l1, e1⟩ := ih _ (by omega) A₁ rfl _ _ _ _ v₁ w1Impl
    obtain ⟨l2Impl, e2⟩ := ih _ (by omega) A₂ rfl _ _ _ _ v₂ w2Impl
    rw [hcomapImpl] at t₂
    rw [submoduleMatrix_8] at t₄
    have m1 := (hSLImpl L Ω K t x ht hx W G A₁ w₁).2 M₁ lamSubmodule N₂ s₁ t₂ hLamSubmoduleEqSubmodule.symm
    have prodEqMul := (hSLImpl L Ω K t x ht hx W G A₂ w₂).2 M₂ u₁ N₄ s₂ t₄ (by rw [← heq, hSubmoduleIdentity_144])
    have L1 : ProjectiveVarietiesCondition_3 L Ω (c₁ + (M₁ - D)) (c₀ + (N₁ - D) + (N₂ - D)) := l1.add (m1.intermediateFieldGt ProjectiveVarietiesCondition_3.rfl)
    have L2 : ProjectiveVarietiesCondition_3 L Ω (c₂ + (M₂ - D)) (c₀ + (N₃ - D) + (N₄ - D)) := l2Impl.add (prodEqMul.intermediateFieldGt ProjectiveVarietiesCondition_3.rfl)
    have SubmoduleFinrankCondition : ProjectiveVarietiesCondition_3 L Ω (c₀ + (N₁ + N₂ - (D + D))) (c₀ + (N₃ + N₄ - (D + D))) := ProjectiveVarietiesCondition_3.rfl.add (hS.natDegreeNeEval.intermediateFieldGt ProjectiveVarietiesCondition_3.rfl)
    rw [show c₀ + (N₁ + N₂ - (D + D)) = c₀ + (N₁ - D) + (N₂ - D) by abel,
      show c₀ + (N₃ + N₄ - (D + D)) = c₀ + (N₃ - D) + (N₄ - D) by abel] at SubmoduleFinrankCondition
    refine ⟨L1.trans (SubmoduleFinrankCondition.trans L2.symm), ?_⟩
    have b1Impl : B (M₁ - D) (M₁ - D) = B (N₂ - D) (N₂ - D) := ProjectiveVarietiesCondition_3.both hB (m1.intermediateFieldGt ProjectiveVarietiesCondition_3.rfl) (m1.intermediateFieldGt ProjectiveVarietiesCondition_3.rfl)
    have b2Impl : B (M₂ - D) (M₂ - D) = B (N₄ - D) (N₄ - D) := ProjectiveVarietiesCondition_3.both hB (prodEqMul.intermediateFieldGt ProjectiveVarietiesCondition_3.rfl) (prodEqMul.intermediateFieldGt ProjectiveVarietiesCondition_3.rfl)
    have hX : B (N₁ + N₂) D = B (N₃ + N₄) D := ProjectiveVarietiesCondition_3.both hB hS.natDegreeNeEval ProjectiveVarietiesCondition_3.rfl
    rw [e1, e2, b1Impl, b2Impl]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at hX ⊢
    rw [hB.symm D N₁, hB.symm D N₂, hB.symm D N₃, hB.symm D N₄]
    linarith
  choose cc rr hcrImpl using fun A : Submodule K W => hex _ A rfl
  refine ⟨cc, rr, ⟨hspanImpl, ?_, ?_⟩⟩
  · rcases hinv (hcrImpl ⊥) with ⟨-, h1, h2⟩ | ⟨A₀, _, _, w, M, _, s, heq, -, -⟩
    · exact ⟨h1, h2⟩
    · exact absurd heq.symm (hnb _ _ _ s)
  · intro A w M hs
    obtain ⟨l, e⟩ := huniq _ _ rfl _ _ _ _ (hcrImpl (A ⊔ K ∙ w)) ((hcrImpl A).step hs)
    refine ⟨?_, by rw [e]; ring⟩
    have := l.intermediateFieldGt (ProjectiveVarietiesCondition_3.rfl : ProjectiveVarietiesCondition_3 L Ω (cc A) (cc A))
    rwa [add_sub_cancel_left] at this

end Arithmetic.Parshin.LatticeChernInequality
