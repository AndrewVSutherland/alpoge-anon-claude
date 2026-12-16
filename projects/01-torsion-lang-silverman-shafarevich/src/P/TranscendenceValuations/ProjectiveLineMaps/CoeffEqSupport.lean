import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

open Matrix

namespace X

variable {L : Type} [Field L]

noncomputable def isUnitIffEval {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L)
    (i : ι) : ℝ :=
  ⨆ l, v (M i l)

noncomputable def submoduleInProof_43 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) : ℝ :=
  ∑ i, Real.log (isUnitIffEval v M i) - Real.log (v M.det)

noncomputable def isNonarchimedeanFactorial (v : AbsoluteValue L ℝ) (r : ℕ) : ℝ := by
  classical
  exact if IsNonarchimedean ⇑v then 1 else (r.factorial : ℝ) * (r : ℝ) ^ r

noncomputable def coeffEqSupport (v : AbsoluteValue L ℝ) (n : ℕ) : ℝ := by
  classical
  exact if IsNonarchimedean ⇑v then 1 else (n : ℝ)

lemma oneIdentity_183 {v : AbsoluteValue L ℝ} (hvImpl : IsNonarchimedean ⇑v) (n : ℕ) :
    coeffEqSupport v n = 1 := by
  simp [coeffEqSupport, hvImpl]

lemma nIdentity_24 {v : AbsoluteValue L ℝ} (hvImpl : ¬ IsNonarchimedean ⇑v) (n : ℕ) :
    coeffEqSupport v n = n := by
  simp [coeffEqSupport, hvImpl]

lemma oneBound_157 (v : AbsoluteValue L ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ coeffEqSupport v n := by
  by_cases hvImpl : IsNonarchimedean ⇑v
  · rw [oneIdentity_183 hvImpl]
  · rw [nIdentity_24 hvImpl]
    exact_mod_cast hn

lemma factorialIdentity_7 (v : AbsoluteValue L ℝ) (r : ℕ) : isNonarchimedeanFactorial v r = coeffEqSupport v r.factorial * coeffEqSupport v r ^ r := by
  by_cases hvImpl : IsNonarchimedean ⇑v
  · simp [isNonarchimedeanFactorial, coeffEqSupport, hvImpl]
  · simp [isNonarchimedeanFactorial, coeffEqSupport, hvImpl]

lemma valuePos_247 (v : AbsoluteValue L ℝ) {r : ℕ} (hr : 1 ≤ r) : 0 < isNonarchimedeanFactorial v r := by
  rw [factorialIdentity_7]
  have h1 := oneBound_157 v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r))
  have h2 := oneBound_157 v hr
  exact mul_pos (by linarith) (pow_pos (by linarith) _)

lemma valueNonneg_64 {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L) (i : ι) :
    0 ≤ isUnitIffEval v M i :=
  Real.iSup_nonneg_of_nonnegHomClass v (M i)

lemma leCiSupOfLeLeRflLe {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L) (i : ι)
    (l : κ) : v (M i l) ≤ isUnitIffEval v M i :=
  Finite.le_ciSup_of_le l le_rfl

lemma valuePos_140 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) (i : ι) : 0 < isUnitIffEval v M i := by
  by_contra h
  apply hM
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro l
  by_contra hl
  exact h (lt_of_lt_of_le (v.pos hl) (leCiSupOfLeLeRflLe v M i l))

lemma sumLeCard_4 {β : Type} (v : AbsoluteValue L ℝ) (s : Finset β) (f : β → L) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ x ∈ s, v (f x) ≤ B) :
    v (∑ x ∈ s, f x) ≤ coeffEqSupport v s.card * B := by
  by_cases hvImpl : IsNonarchimedean ⇑v
  · rw [oneIdentity_183 hvImpl, one_mul]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hB
    · exact (IsNonarchimedean.apply_sum_le_sup hvImpl hs).trans (Finset.sup'_le hs _ h)
  · rw [nIdentity_24 hvImpl]
    calc v (∑ x ∈ s, f x) ≤ ∑ x ∈ s, v (f x) := v.sum_le s f
      _ ≤ ∑ _x ∈ s, B := Finset.sum_le_sum h
      _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma detBound_4 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (N : Matrix ι ι L) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ σ : Equiv.Perm ι, ∏ i, v (N i (σ i)) ≤ B) :
    v N.det ≤ coeffEqSupport v (Fintype.card ι).factorial * B := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have key := sumLeCard_4 v Finset.univ
    (fun σ : Equiv.Perm ι => Equiv.Perm.sign σ • ∏ i, Nᵀ (σ i) i) B hB (by
      intro σ _
      have hs : v (Equiv.Perm.sign σ • ∏ i, Nᵀ (σ i) i) = v (∏ i, Nᵀ (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      rw [hs, map_prod]
      simpa [Matrix.transpose_apply] using h σ)
  simpa [Finset.card_univ, Fintype.card_perm] using key

lemma injectiveNeZero {α κ : Type} [Fintype κ] [DecidableEq κ] (u : α → κ → L)
    (hu : ∀ c : κ → L, (∀ x, ∑ b, u x b * c b = 0) → c = 0) :
    ∃ g : κ → α, Function.Injective g ∧ (Matrix.of fun a b => u (g a) b).det ≠ 0 := by
  classical
  have hspanImpl : Submodule.span L (Set.range u) = ⊤ := by
    by_contra hNeInProof
    obtain ⟨φ, hφ, hmapImpl⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hNeInProof) inferInstance
    apply hφ
    have hc : (fun b : κ => φ (fun j => if b = j then 1 else 0)) = 0 := by
      apply hu
      intro x
      have hx : φ (u x) = 0 := by
        have hmem : φ (u x) ∈ (Submodule.span L (Set.range u)).map φ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)
        rw [hmapImpl] at hmem
        exact (Submodule.mem_bot L).mp hmem
      rw [LinearMap.pi_apply_eq_sum_univ φ (u x)] at hx
      simpa [smul_eq_mul] using hx
    apply LinearMap.ext
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ φ y]
    simp [fun b => congrFun hc b]
  obtain ⟨κ', a, ha, hspImpl, hli⟩ := exists_linearIndependent' L u
  have : Finite κ' := hli.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = Fintype.card κ := by
    rw [← finrank_span_eq_card hli, hspImpl, hspanImpl, finrank_top, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ κ' := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have linearIndependentInProof_54 : LinearIndependent L (Matrix.of fun i b => u ((a ∘ e) i) b).row :=
    hli.comp e e.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at linearIndependentInProof_54
  exact linearIndependentInProof_54.ne_zero

end X

variable {L : Type} [Field L]

theorem injectiveNeSubmatrix {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (S : Matrix ι κ L)
    (hS : LinearIndependent L (fun a : κ => fun l : ι => S l a)) :
    ∃ g : κ → ι, Function.Injective g ∧ (S.submatrix g id).det ≠ 0 ∧
      ∀ l a, v ((S * (S.submatrix g id)⁻¹) l a) ≤ 1 := by
  classical
  obtain ⟨g0Impl, hg0, hdet0⟩ := X.injectiveNeZero (fun l : ι => S l) (by
    intro c hc
    have h0 := (Fintype.linearIndependent_iff.mp hS) c (by
      funext l
      simpa [Finset.sum_apply, mul_comm] using hc l)
    funext b
    exact h0 b)
  let F : (κ ↪ ι) → ℝ := fun e => v (S.submatrix e id).det
  have : Nonempty (κ ↪ ι) := ⟨⟨g0Impl, hg0⟩⟩
  obtain ⟨e0, he0⟩ := Finite.exists_max F
  have hpos : 0 < F e0 := lt_of_lt_of_le (v.pos hdet0) (he0 ⟨g0Impl, hg0⟩)
  have hA : (S.submatrix e0 id).det ≠ 0 := fun h => by simp [F, h] at hpos
  refine ⟨e0, e0.injective, hA, ?_⟩
  intro l a
  set A := S.submatrix e0 id with hAEqAdd
  set X := S * A⁻¹ with hAlgebraMapEqEval
  have eqvInProof_52 : X * A = S := by
    rw [hAlgebraMapEqEval, Matrix.mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
      Matrix.mul_one]
  have mulLeAdd : S l = ∑ b, X l b • A b := by
    funext k
    rw [← eqvInProof_52]
    simp [Matrix.mul_apply, Finset.sum_apply]
  have hupd : (A.updateRow a (S l)).det = X l a * A.det := by
    rw [mulLeAdd, Matrix.det_updateRow_sum, smul_eq_mul]
  have hsub : A.updateRow a (S l) = S.submatrix (Function.update (⇑e0) a l) id := by
    ext i k
    by_cases h : i = a
    · subst h
      simp
    · simp [hAEqAdd, Matrix.updateRow_apply, h]
  have hle : v (A.updateRow a (S l)).det ≤ v A.det := by
    rw [hsub]
    by_cases hinj : Function.Injective (Function.update (⇑e0) a l)
    · exact he0 ⟨_, hinj⟩
    · obtain ⟨i, i', hii, hNeInProof⟩ := Function.not_injective_iff.mp hinj
      rw [Matrix.det_zero_of_row_eq hNeInProof (by funext k; simp [hii])]
      simp
  rw [hupd, map_mul] at hle
  have algebraMapInProof_153 : 0 < v A.det := v.pos hA
  by_contra hgt
  have hgtImpl := lt_of_not_ge hgt
  nlinarith

namespace X

lemma mulMemOfReal {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (M' : Matrix ι ι L) (S T T1 : Matrix ι κ L) (A' : Matrix κ κ L)
    (la' : ι → L) (a' : ℝ) (g : κ → ι) (hg : Function.Injective g) (hι : 1 ≤ Fintype.card ι)
    (coefficientNormInProof : ∀ l b, v (T1 l b) ≤ 1) (hT : T = T1 * A')
    (hMulEqDiagonal : M' * S = diagonal la' * M' * T)
    (hProdMemLa : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la' i) ≤ a') :
    v M'.det * v (S.submatrix g id).det ≤
      isNonarchimedeanFactorial v (Fintype.card ι) * a' * (∏ i, isUnitIffEval v M' i) * v A'.det := by
  classical
  subst hT
  let C := {j : ι // j ∉ Set.range g}
  have hinj : Function.Injective (Sum.elim g (Subtype.val : C → ι)) :=
    Function.Injective.sumElim hg Subtype.val_injective (fun a j h => j.2 ⟨a, h⟩)
  have hsurj : Function.Surjective (Sum.elim g (Subtype.val : C → ι)) := by
    intro i
    by_cases h : i ∈ Set.range g
    · obtain ⟨a, rfl⟩ := h
      exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr ⟨i, h⟩, rfl⟩
  let e : κ ⊕ C ≃ ι := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have hInlIdentity_45 : ∀ b, e (Sum.inl b) = g b := fun b => rfl
  have hInrIdentity_45 : ∀ j : C, e (Sum.inr j) = j.1 := fun j => rfl
  have hInlIdentity_44 : ∀ b, e.symm (g b) = Sum.inl b := fun b => by
    rw [Equiv.symm_apply_eq]; rfl
  have hInrIdentity_47 : ∀ j : C, e.symm j.1 = Sum.inr j := fun j => by
    rw [Equiv.symm_apply_eq]; rfl
  let E : Matrix ι C L := Matrix.of fun l j => if l = j.1 then 1 else 0
  let P : Matrix ι (κ ⊕ C) L := fromCols S E
  have hP : (P.submatrix id e.symm).det = (S.submatrix g id).det := by
    rw [← Matrix.det_submatrix_equiv_self e]
    have hAddBound_18 : (P.submatrix id e.symm).submatrix e e =
        fromBlocks (S.submatrix g id) 0 (S.submatrix Subtype.val id) (1 : Matrix C C L) := by
      ext (b | j) (b' | k)
      · simp [P, hInlIdentity_45, hInlIdentity_44]
      · have hNeInProof : g b ≠ k.1 := fun h => k.2 ⟨b, h⟩
        simp [P, E, hInlIdentity_45, hNeInProof]
      · simp [P, hInrIdentity_45]
      · simp [P, E, hInrIdentity_45, hInrIdentity_47, Matrix.one_apply]
        exact if_congr Subtype.ext_iff.symm rfl rfl
    rw [hAddBound_18, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  let inlInr_2 : Matrix ι (κ ⊕ C) L := fromCols (diagonal la' * M' * T1) (M' * E)
  let B : Matrix (κ ⊕ C) (κ ⊕ C) L := fromBlocks A' 0 0 1
  have hMLeP : M' * P = inlInr_2 * B := by
    simp only [P, inlInr_2, B, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, hMulEqDiagonal]
    simp [Matrix.mul_assoc]
  have hdetImpl : M'.det * (S.submatrix g id).det = (inlInr_2.submatrix id e.symm).det * A'.det := by
    have h1 : M' * P.submatrix id e.symm = (M' * P).submatrix id e.symm := by
      ext i c
      simp [Matrix.mul_apply]
    have h2 : (inlInr_2 * B).submatrix id e.symm =
        inlInr_2.submatrix id e.symm * B.submatrix e.symm e.symm :=
      Matrix.submatrix_mul inlInr_2 B id e.symm e.symm e.symm.bijective
    have h3 : (B.submatrix e.symm e.symm).det = A'.det := by
      rw [Matrix.det_submatrix_equiv_self e.symm B, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
        mul_one]
    rw [← hP, ← Matrix.det_mul, h1, hMLeP, h2, Matrix.det_mul, h3]
  have hentry : ∀ i c, v (inlInr_2.submatrix id e.symm i c) ≤
      (if c ∈ Set.range g then v (la' i) * coeffEqSupport v (Fintype.card ι) else 1) * isUnitIffEval v M' i := by
    intro i c
    by_cases hc : c ∈ Set.range g
    · rw [if_pos hc]
      obtain ⟨b, rfl⟩ := hc
      have hvalImpl : inlInr_2.submatrix id e.symm i (g b) = la' i * (M' * T1) i b := by
        simp [inlInr_2, hInlIdentity_44, Matrix.mul_assoc, Matrix.diagonal_mul]
      rw [hvalImpl, map_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (v.nonneg _)
      have hs := sumLeCard_4 v Finset.univ (fun l => M' i l * T1 l b) (isUnitIffEval v M' i)
        (valueNonneg_64 v M' i) (by
          intro l _
          rw [map_mul]
          calc v (M' i l) * v (T1 l b) ≤ isUnitIffEval v M' i * 1 :=
                mul_le_mul (leCiSupOfLeLeRflLe v M' i l) (coefficientNormInProof l b) (v.nonneg _) (valueNonneg_64 v M' i)
            _ = isUnitIffEval v M' i := mul_one _)
      simpa [Matrix.mul_apply, Finset.card_univ] using hs
    · rw [if_neg hc, one_mul]
      have hvalImpl : inlInr_2.submatrix id e.symm i c = M' i c := by
        have h' := hInrIdentity_47 ⟨c, hc⟩
        simp [inlInr_2, E, h', Matrix.mul_apply]
      rw [hvalImpl]
      exact leCiSupOfLeLeRflLe v M' i c
  have hEquivPerm_2 : ∀ σ : Equiv.Perm ι,
      (Finset.univ.filter (fun i => σ i ∈ Set.range g)).card = Fintype.card κ := by
    intro σ
    have hmapImpl : Finset.univ.filter (fun i => σ i ∈ Set.range g) =
        (Finset.univ.map ⟨g, hg⟩).map σ.symm.toEmbedding := by
      ext i
      simp
    rw [hmapImpl, Finset.card_map, Finset.card_map, Finset.card_univ]
  have hSubtypeDistinct : 0 ≤ a' :=
    le_trans (Finset.prod_nonneg fun i _ => v.nonneg _) (hProdMemLa _ (hEquivPerm_2 1))
  have hc1 := oneBound_157 v hι
  have hProdEqProdNonneg : 0 ≤ ∏ i, isUnitIffEval v M' i := Finset.prod_nonneg fun i _ => valueNonneg_64 v M' i
  have hCardEqPowNonneg : 0 ≤ coeffEqSupport v (Fintype.card ι) ^ Fintype.card κ := pow_nonneg (by linarith) _
  have hprodImpl : ∀ σ : Equiv.Perm ι, ∏ i, v (inlInr_2.submatrix id e.symm i (σ i)) ≤
      a' * coeffEqSupport v (Fintype.card ι) ^ Fintype.card κ * ∏ i, isUnitIffEval v M' i := by
    intro σ
    calc ∏ i, v (inlInr_2.submatrix id e.symm i (σ i))
        ≤ ∏ i, (if σ i ∈ Set.range g then v (la' i) * coeffEqSupport v (Fintype.card ι) else 1) *
            isUnitIffEval v M' i :=
          Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hentry i (σ i))
      _ = (∏ i ∈ Finset.univ.filter (fun i => σ i ∈ Set.range g), v (la' i)) *
            coeffEqSupport v (Fintype.card ι) ^ Fintype.card κ * ∏ i, isUnitIffEval v M' i := by
          rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_mul_distrib,
            Finset.prod_const, hEquivPerm_2 σ]
      _ ≤ a' * coeffEqSupport v (Fintype.card ι) ^ Fintype.card κ * ∏ i, isUnitIffEval v M' i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hProdMemLa _ (hEquivPerm_2 σ)) hCardEqPowNonneg) hProdEqProdNonneg
  have hB0 : 0 ≤ a' * coeffEqSupport v (Fintype.card ι) ^ Fintype.card κ * ∏ i, isUnitIffEval v M' i :=
    mul_nonneg (mul_nonneg hSubtypeDistinct hCardEqPowNonneg) hProdEqProdNonneg
  have hDetBoundIdentity := detBound_4 v (inlInr_2.submatrix id e.symm) _ hB0 hprodImpl
  have hk : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have hpowImpl : coeffEqSupport v (Fintype.card ι) ^ Fintype.card κ ≤
      coeffEqSupport v (Fintype.card ι) ^ Fintype.card ι := pow_le_pow_right₀ hc1 hk
  have hf1 := oneBound_157 v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (Fintype.card ι)))
  have hbound : v (inlInr_2.submatrix id e.symm).det ≤ isNonarchimedeanFactorial v (Fintype.card ι) * a' * ∏ i, isUnitIffEval v M' i := by
    rw [factorialIdentity_7]
    calc v (inlInr_2.submatrix id e.symm).det
        ≤ coeffEqSupport v (Fintype.card ι).factorial *
            (a' * coeffEqSupport v (Fintype.card ι) ^ Fintype.card κ * ∏ i, isUnitIffEval v M' i) := hDetBoundIdentity
      _ ≤ coeffEqSupport v (Fintype.card ι).factorial *
            (a' * coeffEqSupport v (Fintype.card ι) ^ Fintype.card ι * ∏ i, isUnitIffEval v M' i) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowImpl hSubtypeDistinct) hProdEqProdNonneg
      _ = _ := by ring
  calc v M'.det * v (S.submatrix g id).det = v (inlInr_2.submatrix id e.symm).det * v A'.det := by
        rw [← map_mul, ← map_mul, hdetImpl]
    _ ≤ isNonarchimedeanFactorial v (Fintype.card ι) * a' * (∏ i, isUnitIffEval v M' i) * v A'.det :=
        mul_le_mul_of_nonneg_right hbound (v.nonneg _)

end X

theorem logLeSubmodule {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (M M' : Matrix ι ι L) (S T : Matrix ι κ L)
    (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (hS : LinearIndependent L (fun a : κ => fun l : ι => S l a))
    (hT : LinearIndependent L (fun a : κ => fun l : ι => T l a))
    (la la' : ι → L) (submoduleFrame_2 : M * S = diagonal la * M * T)
    (hMulEqDiagonal : M' * S = diagonal la' * M' * T) (a a' : ℝ) (ha : 0 < a)
    (hk : 1 ≤ Fintype.card κ)
    (hla : ∀ I : Finset ι, I.card = Fintype.card κ → a ≤ ∏ i ∈ I, v (la i))
    (hProdMemLa : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la' i) ≤ a') :
    Real.log a - Real.log a' ≤
      X.submoduleInProof_43 v M + X.submoduleInProof_43 v M' + 2 * Real.log (X.isNonarchimedeanFactorial v (Fintype.card ι)) := by
  classical
  obtain ⟨g, hg, hA, hS1⟩ := injectiveNeSubmatrix v S hS
  obtain ⟨g', hg', hA', coefficientNormInProof⟩ := injectiveNeSubmatrix v T hT
  have algebraMapInProof_174 : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have hι : 1 ≤ Fintype.card ι := le_trans hk algebraMapInProof_174
  have hSeq : S = (S * (S.submatrix g id)⁻¹) * S.submatrix g id := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
  have hTeqImpl : T = (T * (T.submatrix g' id)⁻¹) * T.submatrix g' id := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA'), Matrix.mul_one]
  have hLamNeZero : ∀ i, la i ≠ 0 := by
    intro i hi
    obtain ⟨J, hJImpl, hJcImpl⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i)
      (n := Fintype.card κ - 1) (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega)
    have hIMemRange : i ∉ J := fun h => by simpa using hJImpl h
    have hc : (insert i J).card = Fintype.card κ := by
      rw [Finset.card_insert_of_notMem hIMemRange, hJcImpl]; omega
    have h := hla _ hc
    rw [Finset.prod_insert hIMemRange, hi, map_zero, zero_mul] at h
    linarith
  have H1 := X.mulMemOfReal v M' S T (T * (T.submatrix g' id)⁻¹) (T.submatrix g' id) la' a' g hg hι
    coefficientNormInProof hTeqImpl hMulEqDiagonal hProdMemLa
  have hLogLePow_14 : M * T = diagonal la⁻¹ * M * S := by
    have hd : diagonal la⁻¹ * diagonal la = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      simp [hLamNeZero i]
    rw [Matrix.mul_assoc, submoduleFrame_2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, Matrix.one_mul]
  have hProdEqBy_6 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la⁻¹ i) ≤ a⁻¹ := by
    intro I hI
    have hinv : ∏ i ∈ I, v (la⁻¹ i) = (∏ i ∈ I, v (la i))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      simp [map_inv₀]
    rw [hinv]
    exact inv_anti₀ ha (hla I hI)
  have H2 := X.mulMemOfReal v M T S (S * (S.submatrix g id)⁻¹) (S.submatrix g id) la⁻¹ a⁻¹ g' hg' hι
    hS1 hSeq hLogLePow_14 hProdEqBy_6
  have algebraMapInProof_153 := v.pos hA
  have hPosIdentity_18 := v.pos hA'
  have hExpIdentity_5 := v.pos hM
  have hPosIdentity_10 := v.pos hM'
  have hP : 0 < ∏ i, X.isUnitIffEval v M i := Finset.prod_pos fun i _ => X.valuePos_140 v M hM i
  have hP' : 0 < ∏ i, X.isUnitIffEval v M' i :=
    Finset.prod_pos fun i _ => X.valuePos_140 v M' hM' i
  have hka := X.valuePos_247 v hι
  have hK2 : 0 < X.isNonarchimedeanFactorial v (Fintype.card ι) ^ 2 := pow_pos hka 2
  have hQ1Impl : 0 < X.isNonarchimedeanFactorial v (Fintype.card ι) ^ 2 * a⁻¹ := mul_pos hK2 (inv_pos.mpr ha)
  have hQ2Impl : 0 < X.isNonarchimedeanFactorial v (Fintype.card ι) ^ 2 * a⁻¹ * ∏ i, X.isUnitIffEval v M i := mul_pos hQ1Impl hP
  have hQ : 0 < X.isNonarchimedeanFactorial v (Fintype.card ι) ^ 2 * a⁻¹ * (∏ i, X.isUnitIffEval v M i) * ∏ i, X.isUnitIffEval v M' i :=
    mul_pos hQ2Impl hP'
  have key : (v M.det * v M'.det) * (v (S.submatrix g id).det * v (T.submatrix g' id).det) ≤
      (a' * (X.isNonarchimedeanFactorial v (Fintype.card ι) ^ 2 * a⁻¹ * (∏ i, X.isUnitIffEval v M i) * ∏ i, X.isUnitIffEval v M' i)) *
        (v (S.submatrix g id).det * v (T.submatrix g' id).det) := by
    have h := mul_le_mul H1 H2 (mul_nonneg (v.nonneg _) (v.nonneg _))
      (le_trans (mul_nonneg (v.nonneg _) (v.nonneg _)) H1)
    calc (v M.det * v M'.det) * (v (S.submatrix g id).det * v (T.submatrix g' id).det)
        = (v M'.det * v (S.submatrix g id).det) * (v M.det * v (T.submatrix g' id).det) := by
          ring
      _ ≤ _ := h
      _ = _ := by ring
  have key2Impl := le_of_mul_le_mul_right key (mul_pos algebraMapInProof_153 hPosIdentity_18)
  have hlhs : 0 < v M.det * v M'.det := mul_pos hExpIdentity_5 hPosIdentity_10
  have ha' : 0 < a' := by
    by_contra h
    have h' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hQ.le
    linarith
  have differentiableOnEqExp := Real.log_le_log hlhs key2Impl
  rw [Real.log_mul hExpIdentity_5.ne' hPosIdentity_10.ne', Real.log_mul ha'.ne' hQ.ne', Real.log_mul hQ2Impl.ne' hP'.ne',
    Real.log_mul hQ1Impl.ne' hP.ne', Real.log_mul hK2.ne' (inv_pos.mpr ha).ne', Real.log_pow,
    Real.log_inv, Real.log_prod (fun i _ => (X.valuePos_140 v M hM i).ne'),
    Real.log_prod (fun i _ => (X.valuePos_140 v M' hM' i).ne')] at differentiableOnEqExp
  unfold X.submoduleInProof_43
  push_cast at differentiableOnEqExp
  linarith

end ProjectiveLineDynamics
