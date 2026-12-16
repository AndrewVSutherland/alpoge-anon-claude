module

public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition4

@[expose] public section

namespace Corollaries

open Matrix

private def mvPolynomialInProof_675 {α : Type} [CommRing α] {R : ℕ} {ι : Type} [DecidableEq ι]
    (A : Matrix (Fin R) ι α) {m : ℕ} (f : Fin m → Fin R) (g : Fin (m + 1) → ι) : ι → α :=
  fun x => ∑ t : Fin (m + 1),
    if g t = x then (-1) ^ (t : ℕ) * (A.submatrix f (g ∘ t.succAbove)).det else 0

private theorem mvPolynomialSubmatrix {α : Type} [CommRing α] {R : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : Matrix (Fin R) ι α) {m : ℕ} (f : Fin m → Fin R)
    (g : Fin (m + 1) → ι) (i : Fin R) :
    (A *ᵥ mvPolynomialInProof_675 A f g) i = (A.submatrix (Fin.cons i f : Fin (m + 1) → Fin R) g).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [mulVec, dotProduct, mvPolynomialInProof_675, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hc : (Fin.cons i f : Fin (m + 1) → Fin R) ∘ Fin.succ = f :=
    funext fun u => Fin.cons_succ _ _ _
  rw [Matrix.submatrix_submatrix, hc]
  simp only [Matrix.submatrix_apply, Fin.cons_zero]
  ring

private theorem submatrixIdentity_37 {α : Type} [CommRing α] {R : ℕ} {ι : Type} [DecidableEq ι]
    (A : Matrix (Fin R) ι α) {m : ℕ} (f : Fin m → Fin R) (g : Fin m → ι) (k x : ι)
    (hx : x ∉ Set.range g) :
    mvPolynomialInProof_675 A f (Fin.cons k g : Fin (m + 1) → ι) x =
      if k = x then (A.submatrix f g).det else 0 := by
  have hNeInProof : ∀ u : Fin m, ¬ g u = x := fun u h => hx ⟨u, h⟩
  have hc : (Fin.cons k g : Fin (m + 1) → ι) ∘ Fin.succ = g :=
    funext fun u => Fin.cons_succ _ _ _
  simp only [mvPolynomialInProof_675, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hNeInProof, ite_false,
    Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hc, Fin.val_zero, pow_zero, one_mul]

private theorem submatrixDet_4 {R : ℕ} {ι : Type} (A : Matrix (Fin R) ι ℤ) {m : ℕ}
    (f : Fin m → Fin R) (g : Fin m → ι) :
    ((A.submatrix f g).det : ℚ) = ((A.map (Int.cast : ℤ → ℚ)).submatrix f g).det := by
  rw [Int.cast_det, Matrix.submatrix_map]

private theorem mvPolynomialCast_4 {R : ℕ} {ι : Type} [DecidableEq ι] (A : Matrix (Fin R) ι ℤ)
    {m : ℕ} (f : Fin m → Fin R) (g : Fin (m + 1) → ι) :
    (fun x => ((mvPolynomialInProof_675 A f g x : ℤ) : ℚ)) = mvPolynomialInProof_675 (A.map (Int.cast : ℤ → ℚ)) f g := by
  funext x
  simp only [mvPolynomialInProof_675, Int.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, submatrixDet_4]
  · exact Int.cast_zero

private theorem factorialLePow_25 (n : ℕ) : (n + 1).factorial ≤ (n + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (by omega) _))

private theorem detLeCard_5 {m : ℕ} (N : Matrix (Fin m) (Fin m) ℤ) (H : ℝ)
    (hN : ∀ i j, |(N i j : ℝ)| ≤ H) : |(N.det : ℝ)| ≤ m.factorial * H ^ m := by
  have h := Matrix.det_le (A := N.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs) (x := H)
    (fun i j => by simpa using hN i j)
  rw [Fintype.card_fin, nsmul_eq_mul] at h
  rw [Int.cast_det]
  simpa using h

private theorem mvPolynomialHterm {R : ℕ} {ι : Type} [DecidableEq ι] (A : Matrix (Fin R) ι ℤ)
    (H : ℝ) (hH : 1 ≤ H) (hA : ∀ i k, |(A i k : ℝ)| ≤ H) {m : ℕ} (hm : m ≤ R)
    (f : Fin m → Fin R) (g : Fin (m + 1) → ι) (x : ι) :
    |((mvPolynomialInProof_675 A f g x : ℤ) : ℝ)| ≤ ((R + 1) * H) ^ R := by
  have htermImpl : ∀ t : Fin (m + 1), |(((if g t = x then
      (-1) ^ (t : ℕ) * (A.submatrix f (g ∘ t.succAbove)).det else 0 : ℤ)) : ℝ)| ≤
        m.factorial * H ^ m := by
    intro t
    split_ifs
    · rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul]
      exact detLeCard_5 _ H fun i j => hA _ _
    · rw [Int.cast_zero, abs_zero]
      positivity
  have hfac : ((m + 1).factorial : ℝ) ≤ ((R : ℝ) + 1) ^ R := by
    have h2 : (m + 1) ^ m ≤ (R + 1) ^ R :=
      (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) hm)
    exact_mod_cast (factorialLePow_25 m).trans h2
  simp only [mvPolynomialInProof_675, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun t _ => htermImpl t).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc]
  have hMvPolynomialEval_2 : ((m + 1 : ℕ) : ℝ) * m.factorial = ((m + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hMvPolynomialEval_2]
  exact mul_le_mul hfac (pow_le_pow_right₀ hH hm) (by positivity) (by positivity)

theorem subalgebraCast_4 : MatrixCastCondition_5 := by
  intro R ι _ _ A H hH hA
  classical
  set subalgebraInProof_20 := A.map (Int.cast : ℤ → ℚ) with hALeAdd
  refine ⟨(Finset.univ.image fun p : Σ m : Fin (R + 1), (Fin m → Fin R) × (Fin (m + 1) → ι) =>
      mvPolynomialInProof_675 A p.2.1 p.2.2).filter (fun v => A *ᵥ v = 0), ?_, ?_⟩
  · intro v hvImpl
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hvImpl
    obtain ⟨⟨⟨⟨m, hm⟩, f, g⟩, rfl⟩, hv0Impl⟩ := hvImpl
    exact ⟨hv0Impl, fun k => mvPolynomialHterm A H hH hA (by omega) f g k⟩
  · intro b hb
    have hPle : ∀ m, (∃ (f : Fin m → Fin R) (g : Fin m → ι), (subalgebraInProof_20.submatrix f g).det ≠ 0) →
        m ≤ R := by
      rintro m ⟨f, g, h⟩
      have hf : Function.Injective f := by
        intro a c hac
        by_contra hNeInProof
        exact h (Matrix.det_zero_of_row_eq hNeInProof (by funext j; simp [hac]))
      simpa using Fintype.card_le_of_injective f hf
    obtain ⟨r, ⟨f, g, hδ⟩, hmax⟩ : ∃ r, (∃ (f : Fin r → Fin R) (g : Fin r → ι),
        (subalgebraInProof_20.submatrix f g).det ≠ 0) ∧
        ∀ (f : Fin (r + 1) → Fin R) (g : Fin (r + 1) → ι), (subalgebraInProof_20.submatrix f g).det = 0 := by
      by_contra hcon
      push Not at hcon
      have hallImpl : ∀ m, ∃ (f : Fin m → Fin R) (g : Fin m → ι), (subalgebraInProof_20.submatrix f g).det ≠ 0 := by
        intro m
        induction m with
        | zero => exact ⟨Fin.elim0, Fin.elim0, by simp⟩
        | succ n ih => exact hcon n ih
      have := hPle (R + 1) (hallImpl (R + 1))
      omega
    have hr : r ≤ R := hPle r ⟨f, g, hδ⟩
    have hg : Function.Injective g := by
      intro a c hac
      by_contra hNeInProof
      exact hδ (Matrix.det_zero_of_column_eq hNeInProof fun i => by simp [hac])
    set δ := (subalgebraInProof_20.submatrix f g).det with hAddIdentity_8
    set w : ι → ι → ℚ := fun k => mvPolynomialInProof_675 subalgebraInProof_20 f (Fin.cons k g : Fin (r + 1) → ι) with hw
    have hSubalgebraIdentity_47 : ∀ k, subalgebraInProof_20 *ᵥ w k = 0 := by
      intro k
      funext i
      rw [hw, mvPolynomialSubmatrix, Pi.zero_apply]
      exact hmax _ _
    have hws : ∀ k, w k ∈ (fun v : ι → ℤ => fun k => (v k : ℚ)) ''
        ((((Finset.univ.image fun p : Σ m : Fin (R + 1), (Fin m → Fin R) × (Fin (m + 1) → ι) =>
          mvPolynomialInProof_675 A p.2.1 p.2.2).filter (fun v => A *ᵥ v = 0)) : Finset (ι → ℤ)) :
            Set (ι → ℤ)) := by
      intro k
      refine ⟨mvPolynomialInProof_675 A f (Fin.cons k g : Fin (r + 1) → ι), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨⟨⟨r, by omega⟩, f, Fin.cons k g⟩, Finset.mem_univ _, rfl⟩,
          ?_⟩
        funext i
        rw [mvPolynomialSubmatrix, Pi.zero_apply]
        exact Int.cast_eq_zero.mp ((submatrixDet_4 A _ _).trans (hmax _ _))
      · exact mvPolynomialCast_4 A f _
    set d : ι → ℚ := δ • b - ∑ k, b k • w k with hd
    have hSubalgebraIdentity_56 : subalgebraInProof_20 *ᵥ d = 0 := by
      rw [hd, Matrix.mulVec_sub, Matrix.mulVec_smul, hb, smul_zero, Matrix.mulVec_sum, zero_sub,
        neg_eq_zero]
      exact Finset.sum_eq_zero fun k _ => by rw [Matrix.mulVec_smul, hSubalgebraIdentity_47, smul_zero]
    have hRange_2 : ∀ x, x ∉ Set.range g → d x = 0 := by
      intro x hx
      simp only [hd, hw, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        submatrixIdentity_37 _ _ _ _ _ hx, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    have torsionPoints : d ∘ g = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero hδ
      funext i
      have h1 := congrFun hSubalgebraIdentity_56 (f i)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 ⊢
      rw [← h1]
      have hmapImpl := Finset.sum_map Finset.univ ⟨g, hg⟩ (fun x => subalgebraInProof_20 (f i) x * d x)
      simp only [Function.Embedding.coeFn_mk] at hmapImpl
      simp only [Matrix.submatrix_apply, Function.comp_apply]
      rw [← hmapImpl]
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      rw [hRange_2 x ?_, mul_zero]
      rintro ⟨u, rfl⟩
      exact hx (Finset.mem_map_of_mem _ (Finset.mem_univ u))
    have hd0Impl : d = 0 := by
      funext x
      by_cases hx : x ∈ Set.range g
      · obtain ⟨u, rfl⟩ := hx
        exact congrFun torsionPoints u
      · exact hRange_2 x hx
    have hsum : δ • b = ∑ k, b k • w k := by
      rw [hd] at hd0Impl
      exact sub_eq_zero.mp hd0Impl
    have hb' : b = δ⁻¹ • ∑ k, b k • w k := by
      rw [← hsum, smul_smul, inv_mul_cancel₀ hδ, one_smul]
    rw [hb']
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (hws k)))

end Corollaries
