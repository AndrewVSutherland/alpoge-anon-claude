module

public import P.DiophantineApplications.RationalDistanceSets.CorollariesCondition4
public import P.DiophantineApplications.RationalDistanceSets.MulHeightEqExp

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open NumberField Module Real AbcStatement Height Corollaries.CharZeroTrdegCondition Corollaries.IsSquareCosphericalTheory

variable {K : Type} [Field K] [NumberField K] {M : ℕ}

private lemma subLeAdd_23 (x y : K) : ht (x - y) ≤ ht x + ht y + 1 :=
  (subLeLog x y).trans (by linarith [log_two_lt_d9])

private lemma sumLePow_31 (f : Fin M → K) :
    ∑ p : Fin M × Fin M, ht (f p.1 - f p.2) ≤ 2 * M * encardInProof f + M ^ 2 := by
  calc ∑ p : Fin M × Fin M, ht (f p.1 - f p.2)
      ≤ ∑ p : Fin M × Fin M, (ht (f p.1) + ht (f p.2) + 1) :=
        Finset.sum_le_sum fun p _ ↦ subLeAdd_23 _ _
    _ = 2 * M * encardInProof f + M ^ 2 := by
        simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          encardInProof, ← Finset.mul_sum]
        ring

private lemma sumLePow_33 (e e' : Fin M → K) :
    ∑ j, ht (elimInProof_61 e e' j) ≤
      (2 * M + 1) * (encardInProof e + encardInProof e') + 2 * M ^ 2 := by
  simp only [elimInProof_61, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h := sumLePow_31 e
  have h' := sumLePow_31 e'
  simp only [encardInProof] at h h' ⊢
  linarith

private lemma sumLeAdd_9 (e : Fin M → K) (x : K) :
    ∑ l, ht (finrankIdentityDep e x l) ≤ (M + 1) * ht x + encardInProof e + M := by
  simp only [finrankIdentityDep, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton]
  calc ht x + ∑ a, ht (x - e a) ≤ ht x + ∑ a, (ht x + ht (e a) + 1) := by
        gcongr with a
        exact subLeAdd_23 _ _
    _ = (M + 1) * ht x + encardInProof e + M := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, encardInProof]
        ring

private lemma logNonneg : 0 ≤ log |(discr K : ℝ)| :=
  log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

theorem heLeAddLeft : CorollariesCondition_485 := by
  intro hSLeUniv finsuppSingle_53 G M t hM hG K _ _ e e' T hK he heImpl hT
  have hGLeM : 2 * M ^ 2 + 3 * M + 2 ≤ corollariesLogCotangent M t := Nat.le_add_left _ _
  obtain ⟨x, hxTImpl, hx, hS⟩ :=
    hSLeUniv G (corollariesLogCotangent M t) M K e e' T hG hGLeM (by rw [hK]; omega) hT
  refine ⟨x, hxTImpl, hx, ?_⟩
  have hE := finsuppSingle_53 M K e e' x _ hM he heImpl hx hS
  have differentiableOnEqExp : ∀ y : K, logHeight₁ y = 2 * ht y := fun y ↦ by
    rw [ht, hK, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  simp only [differentiableOnEqExp, ← Finset.mul_sum, hK, Nat.cast_ofNat] at hE
  have hP := sumLePow_33 e e'
  have hQ := sumLeAdd_9 e x
  set S := ht x + encardInProof e + encardInProof e'
  set A := ∑ j, ht (elimInProof_61 e e' j) + ∑ l, ht (finrankIdentityDep e x l)
  set L := log |(discr K : ℝ)|
  have hL : 0 ≤ L := logNonneg
  have hS0 : 0 ≤ S := by
    have := valueNonneg_2 x
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ valueNonneg_2 (e a)
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ valueNonneg_2 (e' a)
    simp only [S, encardInProof]
    linarith
  have hA : A ≤ (2 * M + 2) * S + (2 * M ^ 2 + M) := by
    have := valueNonneg_2 x
    have : 0 ≤ encardInProof e' := Finset.sum_nonneg fun a _ ↦ valueNonneg_2 (e' a)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have hg : (corollariesLogCotangent M t : ℝ) = (2 * M + 2) * (t + 1) + (2 * M ^ 2 + 3 * M + 2) := by
    simp [corollariesLogCotangent]
  have ht1Impl : (0 : ℝ) < t + 1 := by positivity
  have hg1 : (0 : ℝ) < corollariesLogCotangent M t + 1 := by positivity
  have h1 : A / (corollariesLogCotangent M t + 1) ≤ S / (t + 1) + 1 := by
    rw [div_le_iff₀ hg1]
    have hSt : S / (t + 1) * ((2 * M + 2) * (t + 1)) = (2 * M + 2) * S := by
      field_simp
    have : S / (t + 1) * ((2 * M + 2) * (t + 1)) ≤ S / (t + 1) * (corollariesLogCotangent M t + 1) :=
      mul_le_mul_of_nonneg_left (by rw [hg]; nlinarith) (by positivity)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have h2 : L / (corollariesLogCotangent M t + 1) ≤ L / (t + 1) :=
    div_le_div_of_nonneg_left hL ht1Impl (by rw [hg]; nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
  have hsplit : 1 / ((corollariesLogCotangent M t : ℝ) + 1) * (2 * ∑ j, ht (elimInProof_61 e e' j) +
      2 * ∑ l, ht (finrankIdentityDep e x l)) = 2 * (A / (corollariesLogCotangent M t + 1)) := by
    simp only [A]; ring
  have hgoal : 1 / ((t : ℝ) + 1) * (ht x + encardInProof e + encardInProof e' + L) =
      S / (t + 1) + L / (t + 1) := by
    simp only [S]; ring
  have hFInProof : (0 : ℝ) ≤ G (corollariesLogCotangent M t) := Nat.cast_nonneg _
  have hL' : 0 ≤ L / (t + 1) := div_nonneg hL ht1Impl.le
  rw [hgoal]
  push_cast
  linarith

end Corollaries.RationalDistanceSets
