module
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

namespace Arithmetic.EffectiveAlgebra.DotProductSelfEqZeroColApplyTheory

open Matrix Finset
open scoped Nat

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]

def castSuccEqLast (S : Finset C) {α : Type} [Zero α] (y : S → α) : C → α :=
  fun c => if h : c ∈ S then y ⟨c, h⟩ else 0

omit [Fintype C] in
theorem subalgebraIdentity (S : Finset C) {α : Type} [Zero α] (y : S → α) (c : S) : castSuccEqLast S y c = y c := by
  simp [castSuccEqLast]

omit [Fintype C] in
theorem valueEqZero_1469 (S : Finset C) {α : Type} [Zero α] (y : S → α) {c : C} (hc : c ∉ S) :
    castSuccEqLast S y c = 0 := by
  simp [castSuccEqLast, hc]

def matrixInProof_905 {α : Type} (M : Matrix R C α) (S : Finset C) : Matrix R S α := M.submatrix id Subtype.val

omit [Fintype R] in
theorem matrixIdentity_1179 {α : Type} [CommRing α] (M : Matrix R C α) (S : Finset C) (y : S → α) :
    M *ᵥ castSuccEqLast S y = matrixInProof_905 M S *ᵥ y := by
  funext r
  simp only [mulVec, dotProduct, matrixInProof_905, submatrix_apply, id]
  calc ∑ c, M r c * castSuccEqLast S y c = ∑ c ∈ S, M r c * castSuccEqLast S y c :=
        (Finset.sum_subset (Finset.subset_univ S) fun c _ hc => by
          simp [valueEqZero_1469 S y hc]).symm
    _ = ∑ c : S, M r c * castSuccEqLast S y c := (Finset.sum_coe_sort S _).symm
    _ = ∑ c : S, M r c * y c := by simp [subalgebraIdentity]

def Indep (M : Matrix R C ℤ) (S : Finset C) : Prop :=
  ∀ a : C → ℤ, (∀ c ∉ S, a c = 0) → M *ᵥ a = 0 → a = 0

omit [Fintype R] in
theorem indepNotMem (M : Matrix R C ℤ) : ∃ S, Indep M S ∧ ∀ j ∉ S, ¬ Indep M (insert j S) := by
  classical
  have hNeInProof : ((Finset.univ : Finset (Finset C)).filter (Indep M)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha _ => funext fun c => ha c
        (Finset.notMem_empty c)⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card hNeInProof
  refine ⟨S, (Finset.mem_filter.mp hS).2, fun j hj hind => ?_⟩
  have := hmax (insert j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩)
  rw [Finset.card_insert_of_notMem hj] at this
  omega

omit [Fintype R] in
theorem monicEqZero {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S) {j : C}
    (hj : ¬ Indep M (insert j S)) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ w : S → ℤ, e • (M *ᵥ Pi.single j 1) = matrixInProof_905 M S *ᵥ w := by
  simp only [Indep, not_forall] at hj
  obtain ⟨a, ha, hMLtA, hNeInProof⟩ := hj
  set a' := Function.update a j 0 with updateInProof_22
  have ha' : ∀ c ∉ S, a' c = 0 := by
    intro c hc
    by_cases hcj : c = j
    · subst hcj; simp [a']
    · simp only [a', Function.update_of_ne hcj]
      exact ha c (by simp [hcj, hc])
  have hsplit : a = a j • Pi.single j 1 + a' := by
    funext c
    by_cases hcj : c = j
    · subst hcj; simp [a']
    · simp [a', hcj]
  refine ⟨a j, fun h0 => hNeInProof ?_, fun c => -a' c, ?_⟩
  · rw [hsplit, h0, zero_smul, zero_add] at hMLtA ⊢
    exact hS a' ha' hMLtA
  · have fIdentity : castSuccEqLast S (fun c : S => -a' c) = -a' := by
      funext c
      by_cases hc : c ∈ S
      · simp [castSuccEqLast, hc]
      · simp [castSuccEqLast, hc, ha' c hc]
    rw [← matrixIdentity_1179, fIdentity, mulVec_neg, eq_neg_iff_add_eq_zero, ← mulVec_smul, ← mulVec_add, ←
        hsplit, hMLtA]

omit [Fintype R] [Fintype C] in
theorem singleIdentity_99 (S : Finset C) {j : C} (hj : j ∈ S) :
    castSuccEqLast S (Pi.single (⟨j, hj⟩ : S) (1 : ℤ)) = Pi.single j 1 := by
  funext c
  by_cases hc : c ∈ S
  · by_cases hcj : c = j
    · subst hcj; simp [castSuccEqLast, hc]
    · simp [castSuccEqLast, hc, hcj, Subtype.ext_iff]
  · have hcj : c ≠ j := fun h => hc (h ▸ hj)
    simp [castSuccEqLast, hc, hcj]

omit [Fintype R] in
theorem singleEqMatrix_6 {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S)
    (hmax : ∀ j ∉ S, ¬ Indep M (insert j S)) (j : C) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ w : S → ℤ, e • (M *ᵥ Pi.single j 1) = matrixInProof_905 M S *ᵥ w := by
  by_cases hj : j ∈ S
  · refine ⟨1, one_ne_zero, Pi.single ⟨j, hj⟩ 1, ?_⟩
    rw [one_smul, ← matrixIdentity_1179, singleIdentity_99 S hj]
  · exact monicEqZero hS (hmax j hj)

def cardEqT (M : Matrix R C ℤ) (S : Finset C) : Matrix S S ℤ := (matrixInProof_905 M S)ᵀ * matrixInProof_905 M S

theorem detNeZero_33 {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S) : (cardEqT M S).det ≠ 0 :=
    by
  classical
  intro h0
  obtain ⟨y, hy, indepInProof_45⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hy
  have hAlgebraicNumbersDivisibility : matrixInProof_905 M S *ᵥ y = 0 := by
    have h2 : (matrixInProof_905 M S *ᵥ y) ⬝ᵥ (matrixInProof_905 M S *ᵥ y) = 0 := by
      calc (matrixInProof_905 M S *ᵥ y) ⬝ᵥ (matrixInProof_905 M S *ᵥ y) = y ⬝ᵥ ((matrixInProof_905 M S)ᵀ *ᵥ (matrixInProof_905 M S *ᵥ y)) := by
            rw [dotProduct_mulVec y (matrixInProof_905 M S)ᵀ, vecMul_transpose]
        _ = y ⬝ᵥ (cardEqT M S *ᵥ y) := by rw [cardEqT, mulVec_mulVec]
        _ = 0 := by rw [indepInProof_45, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp h2
  have h3 := hS (castSuccEqLast S y) (fun c hc => valueEqZero_1469 S y hc)
    (by rw [matrixIdentity_1179]; exact hAlgebraicNumbersDivisibility)
  funext c
  simpa [subalgebraIdentity] using congrFun h3 c

def matrixIdentity_53 (M : Matrix R C ℤ) (S : Finset C) (j : C) : C → ℤ :=
  (cardEqT M S).det • Pi.single j 1 -
    castSuccEqLast S ((cardEqT M S).adjugate *ᵥ ((matrixInProof_905 M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1)))

theorem matrixIdentityEqZero_4 {M : Matrix R C ℤ} {S : Finset C} {j : C} {e : ℤ} (he : e ≠ 0) {w : S → ℤ}
    (hw : e • (M *ᵥ Pi.single j 1) = matrixInProof_905 M S *ᵥ w) : M *ᵥ matrixIdentity_53 M S j = 0 := by
  have h : e • (M *ᵥ matrixIdentity_53 M S j) = 0 := by
    calc e • (M *ᵥ matrixIdentity_53 M S j)
        = (cardEqT M S).det • (e • (M *ᵥ Pi.single j 1)) - matrixInProof_905 M S *ᵥ ((cardEqT M S).adjugate *ᵥ
            ((matrixInProof_905 M S)ᵀ *ᵥ (e • (M *ᵥ Pi.single j 1)))) := by
          simp only [matrixIdentity_53, mulVec_sub, mulVec_smul, matrixIdentity_1179, smul_sub]
          rw [smul_comm]
      _ = (cardEqT M S).det • (matrixInProof_905 M S *ᵥ w) - matrixInProof_905 M S *ᵥ (((cardEqT M S).adjugate * cardEqT M S) *ᵥ
          w) := by
          rw [hw, cardEqT, mulVec_mulVec w (matrixInProof_905 M S)ᵀ (matrixInProof_905 M S),
            mulVec_mulVec w ((matrixInProof_905 M S)ᵀ * matrixInProof_905 M S).adjugate ((matrixInProof_905 M S)ᵀ * matrixInProof_905 M S)]
      _ = 0 := by rw [adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, sub_self]
  exact (smul_eq_zero.mp h).resolve_left he

theorem rangeIdentity_14 {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S)
    (hmax : ∀ j ∉ S, ¬ Indep M (insert j S)) (Λ : Type) [CommRing Λ]
    (hd : IsUnit (((cardEqT M S).det : ℤ) : Λ)) (x : C → Λ) (hx : M.map (Int.castRingHom Λ) *ᵥ x = 0) :
    ∃ a : C → Λ, x = ∑ j, a j • fun c => (matrixIdentity_53 M S j c : Λ) := by
  classical
  set f := Int.castRingHom Λ
  set d := (cardEqT M S).det
  set b : C → Λ := fun j => if j ∈ S then 0 else x j
  set y : C → Λ := (d : Λ) • x - ∑ j, b j • fun c => (matrixIdentity_53 M S j c : Λ) with hydef
  have hoff : ∀ c ∉ S, y c = 0 := by
    intro c hc
    have hcrImpl : ∀ j, (matrixIdentity_53 M S j c : Λ) = if j = c then (d : Λ) else 0 := by
      intro j
      simp only [matrixIdentity_53, Pi.sub_apply, Pi.smul_apply, valueEqZero_1469 _ _ hc, sub_zero,
          smul_eq_mul,
        Pi.single_apply]
      by_cases hjc : j = c
      · subst hjc; simp [d]
      · simp [hjc, Ne.symm hjc]
    simp only [hydef, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hcrImpl, mul_ite,
        mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, b, hc, ite_false]
    ring
  have hMulVecEqZero : M.map f *ᵥ y = 0 := by
    have hvImpl : ∀ j, M.map f *ᵥ (fun c => (matrixIdentity_53 M S j c : Λ)) = 0 := by
      intro j
      funext r
      have := RingHom.map_mulVec f M (matrixIdentity_53 M S j) r
      obtain ⟨e, he, w, hw⟩ := singleEqMatrix_6 hS hmax j
      rw [matrixIdentityEqZero_4 he hw] at this
      simpa [f, Function.comp_def] using this.symm
    rw [hydef, mulVec_sub, mulVec_smul, hx, smul_zero, mulVec_sum]
    simp [mulVec_smul, hvImpl]
  have hyS : y = castSuccEqLast S (fun c : S => y c) := by
    funext c
    by_cases hc : c ∈ S
    · simp [castSuccEqLast, hc]
    · rw [hoff c hc, valueEqZero_1469 _ _ hc]
  have hP : matrixInProof_905 (M.map f) S *ᵥ (fun c : S => y c) = 0 := by rw [← matrixIdentity_1179, ← hyS, hMulVecEqZero]
  have hG : (cardEqT M S).map f = (matrixInProof_905 (M.map f) S)ᵀ * matrixInProof_905 (M.map f) S := by
    rw [cardEqT, Matrix.map_mul, transpose_map]; rfl
  have hdetImpl : ((cardEqT M S).map f).det = f d := by rw [RingHom.map_det]; rfl
  have hy0 : (fun c : S => y c) = 0 := by
    have h1 : ((cardEqT M S).map f).adjugate *ᵥ (((cardEqT M S).map f) *ᵥ (fun c : S => y c)) = 0 := by
      rw [hG, ← mulVec_mulVec, hP, mulVec_zero, mulVec_zero]
    rw [mulVec_mulVec, adjugate_mul, hdetImpl, smul_mulVec, one_mulVec] at h1
    have hfd : IsUnit (f d) := by simpa [f] using hd
    exact hfd.smul_eq_zero.mp h1
  have hy : y = 0 := by
    rw [hyS, hy0]
    funext c
    simp [castSuccEqLast]
  obtain ⟨u, hu⟩ := hd
  refine ⟨fun j => (↑u⁻¹ : Λ) * b j, ?_⟩
  have hxd : (d : Λ) • x = ∑ j, b j • fun c => (matrixIdentity_53 M S j c : Λ) := by
    rw [← sub_eq_zero, ← hydef]; exact hy
  calc x = (↑u⁻¹ : Λ) • ((d : Λ) • x) := by rw [smul_smul, ← hu, Units.inv_mul, one_smul]
    _ = _ := by rw [hxd, Finset.smul_sum]; simp [smul_smul]

def bound (R C : Type) [Fintype R] [Fintype C] (H : ℤ) : ℤ :=
  ((Fintype.card C + 1)! : ℤ) * ((Fintype.card R : ℤ) * (H * H) + 1) ^ (Fintype.card C + 1)

omit [DecidableEq C] in
theorem sumLeCard_15 {T : Type} [Fintype T] (f g : T → ℤ) {a b : ℤ} (hf : ∀ t, |f t| ≤ a)
    (hg : ∀ t, |g t| ≤ b) : |∑ t, f t * g t| ≤ Fintype.card T * (a * b) := by
  calc |∑ t, f t * g t| ≤ ∑ t, |f t * g t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : T, a * b := Finset.sum_le_sum fun t _ => by
        rw [abs_mul]; exact mul_le_mul (hf t) (hg t) (abs_nonneg _) ((abs_nonneg _).trans (hf t))
    _ = _ := by simp

theorem detBound_15 {M : Matrix R C ℤ} {H : ℤ} (hM : ∀ r c, |M r c| ≤ H) (S : Finset C) :
    |(cardEqT M S).det| ≤ bound R C H ∧ ∀ j c, |matrixIdentity_53 M S j c| ≤ bound R C H := by
  classical
  set Y : ℤ := (Fintype.card R : ℤ) * (H * H) + 1 with hY
  have hHahnSeriesIdentity : 1 ≤ Y := by
    have h1 := mul_self_nonneg H
    have h2 : (0 : ℤ) ≤ Fintype.card R := by positivity
    nlinarith
  have transvectionInProof_6 : ∀ i j, |cardEqT M S i j| ≤ Y := by
    intro i j
    have := sumLeCard_15 (fun r => M r i) (fun r => M r j) (fun r => hM r i) (fun r => hM r j)
    simp only [cardEqT, mul_apply, transpose_apply, matrixInProof_905, submatrix_apply, id]
    linarith
  set s := S.card with hs
  set A : ℤ := (s ! : ℤ) * Y ^ s with hA
  have hA0Impl : 0 ≤ A := by positivity
  have hdetImpl : |(cardEqT M S).det| ≤ A := by
    have := det_le (abv := AbsoluteValue.abs) transvectionInProof_6
    simpa [A, nsmul_eq_mul] using this
  have hadj : ∀ i k, |(cardEqT M S).adjugate i k| ≤ A := by
    intro i k
    have he : ∀ a b, |(cardEqT M S).updateRow k (Pi.single i 1) a b| ≤ Y := by
      intro a b
      rw [updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs <;> simp <;> linarith
      · exact transvectionInProof_6 a b
    have := det_le (abv := AbsoluteValue.abs) he
    rw [adjugate_apply]
    simpa [A, nsmul_eq_mul] using this
  have hq : ∀ j (c : S), |((matrixInProof_905 M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1)) c| ≤ Y := by
    intro j c
    have := sumLeCard_15 (fun r => M r c) (fun r => M r j) (fun r => hM r c) (fun r => hM r j)
    rw [mulVec_single_one]
    simp only [mulVec, dotProduct, transpose_apply, matrixInProof_905, submatrix_apply, id, Matrix.col_apply]
    linarith
  have hu : ∀ j (c : S),
      |((cardEqT M S).adjugate *ᵥ ((matrixInProof_905 M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1))) c| ≤ s * (A * Y) := by
    intro j c
    simpa [mulVec, dotProduct] using sumLeCard_15 _ _ (fun k => hadj c k) (fun k => hq j k)
  have fIdentity : ∀ (y : S → ℤ) (c : C), (∀ k, |y k| ≤ s * (A * Y)) → |castSuccEqLast S y c| ≤ s * (A * Y) := by
    intro y c hy
    by_cases hc : c ∈ S
    · simpa [castSuccEqLast, hc] using hy ⟨c, hc⟩
    · rw [valueEqZero_1469 _ _ hc, abs_zero]; positivity
  have hcrImpl : ∀ j c, |matrixIdentity_53 M S j c| ≤ A + s * (A * Y) := by
    intro j c
    simp only [matrixIdentity_53, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : |(cardEqT M S).det * (Pi.single j (1 : ℤ) : C → ℤ) c| ≤ A := by
      have h0 : |((Pi.single j (1 : ℤ) : C → ℤ) c)| ≤ 1 := by
        rw [Pi.single_apply]; split_ifs <;> simp
      rw [abs_mul]
      nlinarith [abs_nonneg ((cardEqT M S).det), abs_nonneg ((Pi.single j (1 : ℤ) : C → ℤ) c)]
    exact (abs_sub _ _).trans (add_le_add h1 (fIdentity _ c (hu j)))
  have hsn : s ≤ Fintype.card C := by
    rw [hs]; exact Finset.card_le_univ S
  have hkeyImpl : A + s * (A * Y) ≤ bound R C H := by
    have h1 : A + s * (A * Y) ≤ ((s + 1)! : ℤ) * Y ^ (s + 1) := by
      have : ((s + 1)! : ℤ) * Y ^ (s + 1) = (s + 1) * (A * Y) := by
        rw [hA, Nat.factorial_succ, pow_succ]; push_cast; ring
      rw [this]
      nlinarith [mul_nonneg hA0Impl (sub_nonneg.mpr hHahnSeriesIdentity)]
    have h2 : ((s + 1)! : ℤ) * Y ^ (s + 1) ≤ bound R C H := by
      unfold bound
      rw [← hY]
      apply mul_le_mul
      · exact_mod_cast Nat.factorial_le (by omega)
      · exact pow_le_pow_right₀ hHahnSeriesIdentity (by omega)
      · positivity
      · positivity
    linarith
  have hsA : 0 ≤ (s : ℤ) * (A * Y) := by positivity
  exact ⟨hdetImpl.trans (by linarith), fun j c => (hcrImpl j c).trans hkeyImpl⟩

omit [DecidableEq C] in
theorem sumIdentity_329 (M : Matrix R C ℤ) {H : ℤ} (hM : ∀ r c, |M r c| ≤ H) :
    ∃ (d : ℤ) (v : C → C → ℤ), d ≠ 0 ∧ |d| ≤ bound R C H ∧ (∀ j c, |v j c| ≤ bound R C H) ∧
      (∀ j, M *ᵥ v j = 0) ∧ ∀ (Λ : Type) [CommRing Λ], IsUnit ((d : ℤ) : Λ) → ∀ x : C → Λ,
        M.map (Int.castRingHom Λ) *ᵥ x = 0 → ∃ a : C → Λ, x = ∑ j, a j • fun c => (v j c : Λ) := by
  classical
  obtain ⟨S, hS, hmax⟩ := indepNotMem M
  obtain ⟨hd, hvImpl⟩ := detBound_15 hM S
  refine ⟨(cardEqT M S).det, matrixIdentity_53 M S, detNeZero_33 hS, hd, hvImpl, fun j => ?_,
    fun Λ _ hu x hx => rangeIdentity_14 hS hmax Λ hu x hx⟩
  obtain ⟨e, he, w, hw⟩ := singleEqMatrix_6 hS hmax j
  exact matrixIdentityEqZero_4 he hw


end Arithmetic.EffectiveAlgebra.DotProductSelfEqZeroColApplyTheory
