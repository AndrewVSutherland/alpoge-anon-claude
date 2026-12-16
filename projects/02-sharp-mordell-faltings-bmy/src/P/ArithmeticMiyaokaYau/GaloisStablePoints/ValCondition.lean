import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.GaloisStablePoints.LenEq
import P.ArithmeticMiyaokaYau.SlopeInequalities.MvPolynomialEqAeval

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.PluricanonicalDegree Module NumberField DynamicalSetting MvPolynomial Height ArithmeticCondition_183
open scoped Classical

theorem valCondition_15 : ValCondition_20 := by
  rintro ⟨c₀, algebraMapIdentity_3, hD⟩
  have hLamEqBy_32 : lamInProof fun p : ℕ × ℕ × ℕ × AbsInvData => Fintype.card (toLexInProof p.2.1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    fun_prop
  have hc1 : ∀ d s : ℕ, (1 : ℝ) ≤ (Fintype.card (toLexInProof s) + 1) * (2 * d + 4) := fun d s =>
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have mapMulMulNeZeroEq : lamInProof fun p : ℕ × ℕ × ℕ × AbsInvData => inlEqOne (p.2.2.2.val / ((Fintype.card (toLexInProof p.2.1) + 1) * (2 * p.1 + 4))) :=
    lamInProof.lamGt_6 (by fun_prop) ((hLamEqBy_32.ofRealIdentity_3.lamGtAdd (.const 1)).lamGtMul (by fun_prop)) fun p => hc1 p.1 p.2.1
  refine ⟨fun p => c₀ (Fintype.card (toLexInProof p.2.1), max p.1 p.2.1, p.2.2.1 + 6,
    inlEqOne (p.2.2.2.val / ((Fintype.card (toLexInProof p.2.1) + 1) * (2 * p.1 + 4)))),
    algebraMapIdentity_3.comp (hLamEqBy_32.evalEqZero (lamInProof.evalEqZero (by fun_prop) (lamInProof.evalEqZero (by fun_prop) mapMulMulNeZeroEq))), fun d s A ε hε a₀ hA => ?_⟩
  have hc : (0 : ℝ) < (Fintype.card (toLexInProof s) + 1) * (2 * d + 4) := by positivity
  obtain ⟨Z, hZImpl, hZc, H⟩ := hD (toLexInProof s) (A.image (rename .inl) ∪
    Finset.univ.image (fun π : Fin s × Fin s => X (.inr (.inl π)) - (X (.inl π.1) - X (.inl π.2))) ∪
    Finset.univ.image fun τ : Fin s × Fin s × Fin s =>
      X (.inr (.inr τ)) * X (.inr (.inl (τ.1, τ.2.2))) - X (.inr (.inl (τ.1, τ.2.1)))) (max d s) _ (div_pos hε hc)
      (a₀ + 6) (fun p hp => by
        simp only [Finset.mem_union, Finset.mem_image] at hp
        rcases hp with (⟨q, hq, rfl⟩ | ⟨π, -, rfl⟩) | ⟨τ, -, rfl⟩
        · exact (PderivMonomialNatAbsNegTheory.primrecBound _ q).trans ((hA q hq).trans (Nat.le_add_right _ _))
        · refine (PderivMonomialNatAbsNegTheory.primrecBound_4 _ _).trans ((Nat.add_le_add_left (PderivMonomialNatAbsNegTheory.primrecBound_4 _ _) _).trans ?_)
          rw [PderivMonomialNatAbsNegTheory.primrecIdentity, PderivMonomialNatAbsNegTheory.primrecIdentity, PderivMonomialNatAbsNegTheory.primrecIdentity]
          omega
        · refine (PderivMonomialNatAbsNegTheory.primrecBound_4 _ _).trans ((Nat.add_le_add_right (PderivMonomialNatAbsNegTheory.primrecBound_2 _ _) _).trans ?_)
          rw [PderivMonomialNatAbsNegTheory.primrecIdentity]
          omega)
  refine ⟨Z, hZImpl, hZc, fun E _ _ b hd hb hb0Impl => ?_⟩
  have hdfImpl := aevalNeZero_11 b hb
  obtain ⟨r, U, h1, h2, h3, h4, h5⟩ := H E (mvPolynomialEqAeval b) (hd.trans (le_max_left _ _)) (by
    rintro (i | π | τ)
    exacts [hb0Impl i, hdfImpl π, div_ne_zero (hdfImpl _) (hdfImpl _)])
  have e1 : ∀ a (π : Fin s × Fin s), π.1 ≠ π.2 →
      mvPolynomialInProof_3 b (fun i => U a (.inl i)) π = U a (.inr (.inl π)) / mvPolynomialEqAeval b (.inr (.inl π)) := fun a π hπ => by
    have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ π))))
      (by simp [mvPolynomialEqAeval, aevalDistinct, hπ])
    change matrixIdentity_10 _ _ _ = 0 at this
    rw [matrixIdentityIdentity_12, matrixIdentityIdentity_12, matrixIdentityIdentity_20, matrixIdentityIdentity_20, matrixIdentityIdentity_20, sub_eq_zero] at this
    simp [mvPolynomialInProof_3, this, mvPolynomialEqAeval, aevalDistinct, hπ]
  have e0 : ∀ a (π : Fin s × Fin s), π.1 = π.2 → mvPolynomialInProof_3 b (fun i => U a (.inl i)) π = 0 := fun a π hπ => by
    simp [mvPolynomialInProof_3, hπ]
  have e2 : ∀ a i j l, j ≠ i → l ≠ i → mvPolynomialInProof_3 b (fun i => U a (.inl i)) (i, j) - mvPolynomialInProof_3 b (fun i => U a (.inl i)) (i, l) =
      U a (.inr (.inr (i, j, l))) / mvPolynomialEqAeval b (.inr (.inr (i, j, l))) := fun a i j l hj hl => by
    have := h1 a _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j, l))))
      (by simp [mvPolynomialEqAeval, hdfImpl])
    change matrixIdentity_10 _ _ _ = 0 at this
    rw [matrixIdentityIdentity_12, matrixIdentityEqAeval, matrixIdentityIdentity_20, matrixIdentityIdentity_20, matrixIdentityIdentity_20, sub_eq_zero, aeval_X, aeval_X] at this
    rw [e1 a (i, j) hj.symm, e1 a (i, l) hl.symm, ← this]
    have := hdfImpl (i, j)
    have := hdfImpl (i, l)
    simp only [mvPolynomialEqAeval, Sum.elim_inr, Sum.elim_inl]
    field_simp
    ring
  refine ⟨r, fun a i => U a (.inl i), ⟨fun a p hp h => ?_, fun n hn T => ?_⟩, fun φ i j h a => h3 φ (.inl i) (.inl j) h a,
    fun v a => ?_, fun w p hp hw => ?_⟩
  · have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
      (by rw [aeval_rename]; exact h)
    change matrixIdentity_10 _ _ _ = 0 at this
    rwa [matrixIdentityIdentity_16] at this
  · exact h2 n (hn.trans (le_max_right _ _)) (.inl ∘ T)
  · have h0 : 0 ≤ ∑ i, logHeight₁ (b i) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have h6Impl : ∀ l, v (U a l / mvPolynomialEqAeval b l) ≤ Real.exp (ε * (∑ i, logHeight₁ (b i) + 1)) := fun l => by
      refine (h4 v a l).trans (Real.exp_le_exp.2 ?_)
      have := Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => iioLePow b d hd l
      rw [nsmul_eq_mul, Finset.card_univ] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc]
      refine mul_le_mul_of_nonneg_left (this.trans ?_) hε.le
      have : (0 : ℝ) ≤ (2 * d + 4) * (∑ i, logHeight₁ (b i) + 1) := by positivity
      nlinarith
    refine ⟨fun i => h6Impl (.inl i), fun π => ?_⟩
    by_cases hπ : π.1 = π.2
    · rw [e0 a π hπ, map_zero]; positivity
    · rw [e1 a π hπ]; exact h6Impl _
  · obtain ⟨ρ, hρ, h6Impl⟩ := h5 ⟨p, hp⟩
    clear H h1 h2 h3 h4 h5
    choose c hc1 hc2Impl hc3 using h6Impl w hw
    have hvImpl : IsNonarchimedean w.1 := w.add_le
    have h7 : ∀ a, w.1 (p * ρ a) ≤ 1 := fun a => mulLeOne_4 w.1 hvImpl p hp hw (ρ a) (hρ a)
    have h8Impl := fun a l => mulLeMax w.1 hvImpl hw (h7 a) (hc3 l a)
    have h9Impl : ∀ a i, w.1 (p * U a (.inl i)) = w.1 (p * (U a (.inl i) / mvPolynomialEqAeval b (.inl i))) * w.1 (b i) := fun a i => by
      rw [← map_mul, mul_assoc]
      exact congrArg (fun y => w.1 (p * y)) (div_mul_cancel₀ _ (hb0Impl i)).symm
    refine ⟨⟨fun a => ρ a, fun π => if π.1 = π.2 then 0 else c (.inr (.inl π)), h7, fun π => ?_, fun a π => ?_⟩,
      fun a i => ?_, fun a i hi => ?_, fun a i j l hj hl h => ?_⟩
    · dsimp only
      split_ifs
      exacts [by simp, hc1 _]
    · dsimp only
      split_ifs with hπ
      · rw [e0 a π hπ]; simp
      · rw [e1 a π hπ]; exact hc3 _ a
    · exact (h9Impl a i).trans_le (mul_le_of_le_one_left (w.1.nonneg _) ((h8Impl a _).1 (hc1 _)))
    · refine (h9Impl a i).trans_lt ?_
      rw [show w.1 (b i) = 1 from hi, mul_one]
      exact (h8Impl a _).2 (hc2Impl (.inl i) hi)
    · rw [e2 a i j l hj hl]
      refine (h8Impl a _).2 (hc2Impl _ ?_)
      have := hdfImpl (i, l)
      simp only [aevalDistinct, hl.symm, if_false] at this
      simp only [mvPolynomialEqAeval, Sum.elim_inr, aevalDistinct, hj.symm, hl.symm, if_false, map_div₀, h]
      exact div_self (w.pos_iff.2 this).ne'

end Arithmetic.EffectiveFormImpl
