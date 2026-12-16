import P.VojtaSharpForm.GermDepthBounds.TowerConditionTowerCondition

noncomputable section
namespace Arithmetic.V.SharpForm
open Arithmetic.CompleteVarieties Arithmetic.WittVectorMethod.NumberFieldSide

namespace LangCondition_18

private lemma sizeInProof_2 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h : b ≤ b')
    (hP : MatrixDerivationCondition X b P) : MatrixDerivationCondition X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

private lemma sizeDim {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.IntermediateFieldValMaskMaskData a X L k) (hL : L ≤ L') (hle : L' + dimInProof a k' ≤ L + dimInProof a k) :
    𝒢.IntermediateFieldValMaskMaskData a X L' k' := by
  obtain ⟨hs, hALeL, hX, hH⟩ := h
  refine ⟨hs, hALeL.trans hL, hX, fun H hH0 hsmImpl => hH H hH0 (sizeInProof_2 (by omega) ?_ hsmImpl)⟩
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hle)

private lemma dimIdentity_31 (a : ℕ) : dimInProof a 4 = dimInProof a 2 * dimInProof a 2 := by
  unfold dimInProof; ring

private lemma addLeDim (a : ℕ) : a + 2 ≤ dimInProof a 2 := by
  unfold dimInProof
  calc a + 2 ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _

private lemma dimInProof_21 {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : CharZeroGermCondition)
    {a X L : ℕ} (hX : 2 ≤ X) (hr : 𝒢.IntermediateFieldValMaskMaskData a X L 4) {ι : Type} (v : ι → Derivation ℚ 𝒢.K 𝒢.K)
    (hvImpl : ∀ l i, 𝒢.CoeffEvalCondition X (L + 2 * dimInProof a 2) (v l (𝒢.T i))) {h : 𝒢.K} (hh : 𝒢.CoeffEvalCondition X L h)
    (Λ : List ι) (hΛ : Λ.length < a) :
    𝒢.CoeffEvalCondition X (L + (Λ.length + 2) * dimInProof a 2) (foldrInProof_2 v Λ h) := by
  induction Λ with
  | nil =>
    exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by simp) hh
  | cons l Λ ih =>
    simp only [List.length_cons] at hΛ ⊢
    have hc := addLeDim a
    set c := dimInProof a 2 with hCEqAdd
    have hk : Λ.length + 3 ≤ c := by omega
    have pNat_3 : 𝒢.IntermediateFieldValMaskMaskData a X (L + (Λ.length + 2) * c) 2 := by
      refine sizeDim hr (by omega) ?_
      rw [dimIdentity_31, ← hCEqAdd]
      have : (Λ.length + 3) * c ≤ c * c := Nat.mul_le_mul_right c hk
      nlinarith
    have hvl : ∀ i, 𝒢.CoeffEvalCondition X (L + (Λ.length + 2) * c) (v l (𝒢.T i)) := fun i =>
      (hR F 𝒢 a X (L + 2 * c)).1 _ _ _ (by omega) le_rfl
        (by nlinarith) (hvImpl l i)
    have := (hR F 𝒢 a X (L + (Λ.length + 2) * c)).2.2.2.2.2.1 _ (v l) pNat_3
      (ih (by omega)) hvl
    have heq : L + (Λ.length + 2) * c + c = L + (Λ.length + 1 + 2) * c := by ring
    rw [heq] at this
    exact this

private lemma dimDerivation {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} (hR : CharZeroGermCondition)
    (hgateInProof : PrimeCharPCondition_4) {a X L s : ℕ} (hX : 2 ≤ X) (hr : 𝒢.IntermediateFieldValMaskMaskData a X L 4) {t : Fin s → 𝒢.K}
    (ht : ∀ j, 𝒢.CoeffEvalCondition X L (t j)) (I : Fin 𝒢.s → Fin s) (l i : Fin 𝒢.s) :
    𝒢.CoeffEvalCondition X (L + 2 * dimInProof a 2) (derivationInProof_14 𝒢.D (t ∘ I) l (𝒢.T i)) := by
  have hc := addLeDim a
  have hr2Impl : 𝒢.IntermediateFieldValMaskMaskData a X L 2 := sizeDim hr le_rfl (by
    rw [dimIdentity_31]; nlinarith)
  have hDimEqSizeDim : 𝒢.IntermediateFieldValMaskMaskData a X (L + dimInProof a 2) 2 := sizeDim hr (by omega) (by
    rw [dimIdentity_31]; nlinarith)
  have hD := ((hR F 𝒢 a X L).2.1 hX).1.2
  set M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b k => 𝒢.D b ((t ∘ I) k) with hM
  have hNormLeX : ∀ b k, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (M b k) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 _ (𝒢.D b) hr2Impl (ht (I k)) fun i => hD b i
  have hinv := ((hgateInProof F 𝒢 a X (L + dimInProof a 2) hDimEqSizeDim).2.1 (Fin 𝒢.s) M
    (by rw [Fintype.card_fin]; exact hr.1) hNormLeX).2.1 l i
  have hvalImpl : derivationInProof_14 𝒢.D (t ∘ I) l (𝒢.T i) = M⁻¹ l i := by
    rw [derivationInProof_14, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    simp only [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, 𝒢.dual, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hM]
  rw [hvalImpl, show L + 2 * dimInProof a 2 = L + dimInProof a 2 + dimInProof a 2 by ring]
  exact hinv

private lemma finsuppLeCard (a : ℕ) : a + a * (a + 1) ^ (2 * a) ≤ (a + 1) ^ (2 * a + 1) := by
  have h : a ≤ (a + 1) ^ (2 * a) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · exact (Nat.le_succ a).trans (Nat.le_self_pow (by omega) _)
  rw [pow_succ]
  nlinarith

end LangCondition_18

open LangCondition_18 in
theorem langCondition_9 : LangCondition_18 := by
  intro hR hgateInProof F _ _ 𝒢 a X L s t h hr hs ht hh
  classical
  have hX : 2 ≤ X := hr.2.2.1
  have hna : 𝒢.s ≤ a := hr.1
  let g : (Σ k : Fin 𝒢.s, (Fin 𝒢.s → Fin s) × (Fin k → Fin 𝒢.s)) → 𝒢.K :=
    fun p => foldrInProof_2 (derivationInProof_14 𝒢.D (t ∘ p.2.1)) (List.ofFn p.2.2) h
  have hsub : rangeDerivation 𝒢.D t h ⊆
      ↑(Finset.univ.image t ∪ Finset.univ.image g) := by
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · simp
    · refine Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨⟨⟨Λ.length, hΛ⟩, I, Λ.get⟩, Finset.mem_univ _, ?_⟩))
      simp only [g, List.ofFn_get]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_, ?_⟩
  · refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Finset.card_union_le _ _).trans ?_
    refine (add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_sigma]
    refine le_trans (add_le_add hs (Finset.sum_le_card_nsmul _ _ ((a + 1) ^ (2 * a)) ?_))
      ?_
    · intro k _
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul
        ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hna))
        ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by have := k.isLt; omega)))
    · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact (add_le_add le_rfl (Nat.mul_le_mul_right _ hna)).trans (finsuppLeCard a)
  · have hc := addLeDim a
    rintro u (⟨j, rfl⟩ | ⟨I, Λ, hΛ, rfl⟩)
    · exact (hR F 𝒢 a X L).1 _ _ _ (by omega) le_rfl (by omega) (ht j)
    · have := dimInProof_21 hR hX hr _ (dimDerivation hR hgateInProof hX hr ht I) hh Λ (by omega)
      refine (hR F 𝒢 a X _).1 _ _ _ (by omega) le_rfl ?_ this
      rw [dimIdentity_31]
      have : (Λ.length + 2) * dimInProof a 2 ≤ dimInProof a 2 * dimInProof a 2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega

end Arithmetic.V.SharpForm
