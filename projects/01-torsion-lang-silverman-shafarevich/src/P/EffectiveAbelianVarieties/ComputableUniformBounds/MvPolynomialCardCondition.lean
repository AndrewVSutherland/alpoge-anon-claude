import P.EffectiveAbelianVarieties.ComputableUniformBounds.MulLeCard

namespace IsLeftHeightTheory

open IsWeightedHomogeneousLogHeightTheory MvPolynomial NumberField Height Module Function Set

open private rangeIff_11 inrIffRange matrixCardGt inlIdentity_22 from P.EffectiveAbelianVarieties.ComputableUniformBounds.MatrixCard
open private subtypeErase from P.EffectiveAbelianVarieties.ComputableUniformBounds.MulLeCard

def MvPolynomialCardCondition_27 (F : Type) [Field F] [NumberField F] (e : ℕ → ℕ) (t : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, MatrixDerivationCondition β n (ρ i)) →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ MatrixDerivationCondition (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, logHeightInProof β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, logHeightInProof β x b + t n

variable {e : ℕ → ℕ} {t : ℕ → ℝ} {τ : ℝ} {n r : ℕ} {F : Type} [Field F] [NumberField F]

theorem inlIdentity_89 (h : MvPolynomialCardCondition_27 F e t) {σ ι B : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype B]
    [DecidableEq B] (β : ι → B) {f : σ → ι} (hf : Injective f) {ρ : ι → MvPolynomial ι ℤ} (hn : Fintype.card ι ≤ n)
    (hρ : ∀ l ∉ range f, MatrixDerivationCondition β n (ρ l)) {x : ι → F} (hx : SubmoduleColIdentityCondition f ρ x) :
    (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ MatrixDerivationCondition (β ∘ f) (e n) H ∧ aeval (x ∘ f) H = 0) ∨ ∃ v, BijectiveOfRealCondition f ρ x v ∧
      logHeight (fun I : {I : σ → ι // β ∘ I = β ∘ f} => inlInProof_3 v I.1) ≤ ∑ s, logHeightInProof β x (β (f s)) +
        (1 / (n + 1) : ℝ) * ∑ b, logHeightInProof β x b + t n := by
  classical
  let E : σ ⊕ {l // l ∉ range f} ≃ ι := .ofBijective (Sum.elim f Subtype.val)
    ⟨hf.sumElim Subtype.val_injective fun s l hl => l.2 ⟨s, hl⟩, fun l => by
      by_cases hl : l ∈ range f
      · exact hl.elim fun s hs => ⟨.inl s, hs⟩
      · exact ⟨.inr ⟨l, hl⟩, rfl⟩⟩
  have hE : ∀ s, E.symm (f s) = .inl s := fun s => E.symm_apply_eq.2 rfl
  have hxE : (x ∘ E) ∘ E.symm = x := by ext l; simp
  have key : ∀ (w : _ → F) (l : ι), ∑ m, w m * aeval (x ∘ E) (pderiv m (rename E.symm (ρ l))) =
      valuationIdentity_5 x (w ∘ E.symm) (ρ l) := fun w l => (valuationIdentityIdentity_11 E.symm (x ∘ E) w (ρ l)).trans (by rw [hxE])
  set M : Matrix {l // l ∉ range f} {l // l ∉ range f} F :=
    .of fun i j => aeval (x ∘ E) (pderiv (.inr j) (rename E.symm (ρ i))) with hM
  have hdetImpl : M.det ≠ 0 := fun h0 => by
    obtain ⟨u, hu, boundedDegree_139⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hx.unique (Sum.elim 0 u ∘ E.symm) (fun s => by simp [hE]) fun l hl => by
      rw [← key, Fintype.sum_sum_type, ← Pi.zero_apply (M := fun _ => F) (⟨l, hl⟩ : {l // l ∉ range f}), ← boundedDegree_139]
      simp [hM, Matrix.mulVec, dotProduct, mul_comm]
    exact hu (funext fun j => by simpa using congrFun this (E (.inr j)))
  choose u hu using fun s : σ => Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det M).2 hdetImpl.isUnit) fun i => -aeval (x ∘ E) (pderiv (.inl s) (rename E.symm (ρ i)))
  have htan : ∀ s (i : {l // l ∉ range f}), ∑ m, Sum.elim (fun t => if s = t then 1 else 0) (u s) m *
      aeval (x ∘ E) (pderiv m (rename E.symm (ρ i))) = 0 := fun s i => by
    have := congrFun (hu s) i
    simp only [hM, Matrix.mulVec, dotProduct, Matrix.of_apply] at this
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_comm (u s _), this, add_neg_cancel]
  have hb : ∀ b, logHeightInProof (β ∘ E) (x ∘ E) b ≤ logHeightInProof β x b := fun b =>
    logHeightBound_12 fun l => ⟨⟨E l.1, l.2⟩, rfl⟩
  refine (h n σ _ B (β ∘ E) (fun i => rename E.symm (ρ i)) ((Fintype.card_congr E).trans_le hn)
    (fun i => submoduleMatrixRename id (fun l => by simp) E.symm.injective (hρ i i.2)) (x ∘ E)
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s))
    (fun i => by rw [aeval_rename, hxE]; exact hx.zero i i.2) hdetImpl (fun _ _ => rfl) htan).imp_right fun hI => ?_
  refine ⟨fun s => Sum.elim (fun t => if s = t then 1 else 0) (u s) ∘ E.symm,
    ⟨fun s t => by simp [hE], fun s l hl => (key _ l).symm.trans (htan s ⟨l, hl⟩)⟩, le_trans ?_ (hI.trans ?_)⟩
  · refine logHeightBound_12 fun I => ⟨⟨E.symm ∘ I.1, funext fun s => ?_⟩, rfl⟩
    exact (congrArg β (E.apply_symm_apply _)).trans (congrFun I.2 s)
  · gcongr with s _ b
    exacts [hb _, hb _]

variable {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι}
  {R : ι → MvPolynomial (Z ⊕ ι) ℤ} {z : Z → F}

theorem logHeightLeCard_9 (h : MvPolynomialCardCondition_27 F e t) (hf : Injective f) {α : Type} [Fintype α] {a : α → Z} (ha : Injective a)
    {G : Z → MvPolynomial Z ℤ} (hn : Fintype.card Z + r * Fintype.card ι ≤ n)
    (hG : ∀ i ∉ range a, MatrixDerivationCondition (fun _ => ()) n (G i)) (hR : ∀ b ∉ range f, MatrixDerivationCondition Sum.isLeft n (R b))
    (hz : SubmoduleColIdentityCondition a G z) {x : Fin r → ι → F} (hx : ∀ j, SubmoduleColIdentityCondition f (fun b => detLogIff z (R b)) (x j)) :
    (∃ H : MvPolynomial (α ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ MatrixDerivationCondition elimEqMatrix (e n) H ∧
      eval (fun v => x v.1 (f v.2)) (detLogIff (z ∘ a) H) = 0) ∨
    ∃ v : Fin r → σ → ι → F, (∀ j, BijectiveOfRealCondition f (fun b => detLogIff z (R b)) (x j) (v j)) ∧
      ∑ j, logHeight (inlInProof_3 (v j)) ≤ Fintype.card α * logHeight z + Fintype.card σ * ∑ j, logHeight (x j) +
        (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) + t n := by
  classical
  have hβ : (elimEqMatrix : Z ⊕ Fin r × ι → _) ∘ Sum.map a (Prod.map id f) = elimEqMatrix := by ext1 (s | s) <;> rfl
  refine (inlIdentity_89 (n := n) h elimEqMatrix (ha.sumMap (injective_id.prodMap hf)) (by simpa using hn) ?_
    (matrixCardGt hz hx)).imp ?_ ?_
  · rintro (i | ⟨j, b⟩) hl
    · exact submoduleMatrixRename (fun _ => none) (fun _ => rfl) Sum.inl_injective (hG i (mt rangeIff_11.2 hl))
    · exact submoduleMatrixRename (fun c => if c then none else some j) (by rintro (_ | _) <;> rfl)
        (injective_id.sumMap (Prod.mk_right_injective j)) (hR b (mt inrIffRange.2 hl))
  · rintro ⟨H, h0, hs, hH⟩
    refine ⟨H, h0, hβ ▸ hs, ?_⟩
    rw [← coe_aeval_eq_eval, RingHom.coe_coe, aevalIdentity_90, ← hH]
    congr 2
    ext (s | s) <;> rfl
  · rintro ⟨v, hvImpl, hI⟩
    obtain ⟨h1, h2⟩ := inlIdentity_22 hz hx hvImpl
    refine ⟨_, h1, le_trans ?_ (hI.trans ?_)⟩
    · rw [← logHeight_fun_prod_eq fun j h0 => ?_]
      · exact logHeightBound_12 fun I => ⟨⟨_, by ext1 (s | s) <;> rfl⟩, h2 I⟩
      · have := congrFun h0 f
        rw [inlInProof_3, show (Matrix.of fun s t => v (.inr (j, s)) (.inr (j, f t))) = 1 from
          Matrix.ext fun s t => (h1 j).dual s t, Matrix.det_one] at this
        exact one_ne_zero this
    · have b0Impl : logHeightInProof elimEqMatrix (Sum.elim z fun v => x v.1 v.2) none ≤ logHeight z :=
        logHeightBound_12 (by rintro ⟨i | l, hl⟩; exacts [⟨i, rfl⟩, nomatch hl])
      have b1Impl : ∀ j, logHeightInProof elimEqMatrix (Sum.elim z fun v => x v.1 v.2) (some j) ≤ logHeight (x j) := fun j =>
        logHeightBound_12 (by
          rintro ⟨i | ⟨j', l⟩, hl⟩
          · exact nomatch hl
          · obtain rfl : j' = j := Option.some_injective _ hl
            exact ⟨l, rfl⟩)
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Finset.mul_sum]
      gcongr with j _ j
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => b0Impl).trans_eq (by simp)
      · exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => b1Impl j).trans_eq (by simp)
      · exact b1Impl j

private theorem polynomialIdentityLeCard_4 (h : MvPolynomialCardCondition_27 F e t) (hf : Injective f) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, SubmoduleColIdentityCondition f (fun b => detLogIff z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, BijectiveOfRealCondition f (fun b => detLogIff z (R b)) x v → η + Fintype.card σ * logHeight x ≤ logHeight (inlInProof_3 v))
    {T : ℕ} (hd : OverValuationCondition_2 r T f P) (hτ : ∀ m < T, t m ≤ τ) (k : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < k → Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, MatrixDerivationCondition Sum.isLeft n (R b)) → (∀ i ∉ A, MatrixDerivationCondition (fun _ => ()) n (G i)) →
      SubmoduleColIdentityCondition (Subtype.val : A → Z) G z → (polynomialIdentity_2 e)^[k] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + μ + τ := by
  classical
  induction k with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ k ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : polynomialIdentity_2 e n ≤ T := (nLePolynomialIdentity e k _).trans hT
  have hs : n ≤ polynomialIdentity_2 e n := nLePolynomialIdentity e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ MatrixDerivationCondition elimEqMatrix (e n) H ∧ detLogIff (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, hz0Impl⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := gNeAeval h0
      (by simpa using submoduleMatrixRename (β' := fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) hz0Impl
    obtain ⟨G', h4, h5, s, h6Impl⟩ := aevalIdentity_73 h1 h2 h3
    refine ih (polynomialIdentity_2 e n) _ _ (by have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => sizeInProof_2 (hR b hb) hs) (fun i hi => ?_) (subtypeErase hz h5 h6Impl) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact submoduleMatrixRename (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (sizeInProof_2 h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact sizeInProof_2 (hG i (by simpa [his] using hi)) hs
  have hAZ : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := hMemS (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add hAZ (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn) (e n)
  obtain ⟨x, hx, hNeInProof⟩ := hd ((S.filter fun H => H ≠ 0 ∧ MatrixDerivationCondition elimEqMatrix (e n) H).image (detLogIff (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (totalDegreeBound_3 _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, IsWeightedHomogeneousSingleCondition.detLogIff _ this.2.1⟩)
  obtain ⟨H, h0, hH, hz0Impl⟩ | ⟨v, hvImpl, hI⟩ := logHeightLeCard_9 h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd hz0Impl (hNeInProof _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2, h0, hH⟩)))
  have h1 : r * η + Fintype.card σ * ∑ j, logHeight (x j) ≤ ∑ j, logHeight (inlInProof_3 (v j)) := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hP _ (hx j)).2.2 _ (hvImpl j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ, mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  nlinarith [hτ n (lt_of_lt_of_le (by unfold polynomialIdentity_2; omega) hT'),
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hAZ) h3]

theorem mulLeCard_11 (h : MvPolynomialCardCondition_27 F e t) (hf : Injective f) (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, MatrixDerivationCondition Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, SubmoduleColIdentityCondition f (fun b => detLogIff z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, BijectiveOfRealCondition f (fun b => detLogIff z (R b)) x v → η + Fintype.card σ * logHeight x ≤ logHeight (inlInProof_3 v))
    (hd : OverValuationCondition_2 r (bound e n) f P) (hτ : ∀ m < bound e n, t m ≤ τ) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + μ + τ :=
  polynomialIdentityLeCard_4 h hf hμ hP hd hτ (n + 1) n Finset.univ 0 (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end IsLeftHeightTheory
