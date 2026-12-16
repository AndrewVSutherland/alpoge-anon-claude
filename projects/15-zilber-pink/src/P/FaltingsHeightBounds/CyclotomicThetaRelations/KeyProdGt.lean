module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Matrix

variable {g M : ℕ}

private def cexpInProof (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
  Complex.exp (Real.pi * Complex.I * (u ⬝ᵥ τ *ᵥ u) +
    2 * Real.pi * Complex.I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M))

private lemma cexpIdentity_2 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) : expInProof_2 M τ z c = ∑' n, cexpInProof M τ z c n :=
  rfl

private lemma prodGt_14 {α : Type*} (k : ℕ) :
    ∀ (f : Fin k → α → ℂ) (a : Fin k → ℂ), (∀ i, Summable fun x => ‖f i x‖) →
      (∀ i, HasSum (f i) (a i)) →
      Summable (fun n : Fin k → α => ‖∏ i, f i (n i)‖) ∧
        HasSum (fun n : Fin k → α => ∏ i, f i (n i)) (∏ i, a i) := by
  induction k with
  | zero =>
    intro f a _ _
    exact ⟨Summable.of_finite, by simp⟩
  | succ k ih =>
    intro f a hs ha
    obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) (fun i => a i.succ) (fun i => hs _) (fun i => ha _)
    let F : α → ℂ := f 0
    let G : (Fin k → α) → ℂ := fun n => ∏ i, f i.succ (n i)
    let e : α × (Fin k → α) ≃ (Fin (k + 1) → α) := Fin.consEquiv fun _ => α
    have hfunImpl : ((fun n : Fin (k + 1) → α => ∏ i, f i (n i)) ∘ e) = fun p => F p.1 * G p.2 := by
      funext p
      simp [e, F, G, Fin.prod_univ_succ]
    have hG : Summable fun n => ‖G n‖ := h1
    have hMvPolynomialEqZero : HasSum G (∏ i : Fin k, a i.succ) := h2
    refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      have h3 : Summable fun p : α × (Fin k → α) => ‖F p.1 * G p.2‖ := (hs 0).mul_norm hG
      refine h3.congr fun p => ?_
      rw [Function.comp_apply]
      exact congrArg norm (congrFun hfunImpl p).symm
    · rw [← e.hasSum_iff, hfunImpl, Fin.prod_univ_succ]
      exact (ha 0).mul hMvPolynomialEqZero (summable_mul_of_summable_norm (hs 0) hG)

private lemma prodGt_40 {ι α : Type*} [Fintype ι] (f : ι → α → ℂ) (a : ι → ℂ)
    (hs : ∀ i, Summable fun x => ‖f i x‖)
    (ha : ∀ i, HasSum (f i) (a i)) :
    Summable (fun n : ι → α => ‖∏ i, f i (n i)‖) ∧
      HasSum (fun n : ι → α => ∏ i, f i (n i)) (∏ i, a i) := by
  let e := Fintype.equivFin ι
  obtain ⟨h1, h2⟩ := prodGt_14 (Fintype.card ι) (fun j => f (e.symm j))
    (fun j => a (e.symm j)) (fun j => hs _) (fun j => ha _)
  let E : (Fin (Fintype.card ι) → α) ≃ (ι → α) := Equiv.arrowCongr e.symm (Equiv.refl α)
  have key : ∀ n, ∏ i, f i (E n i) = ∏ j, f (e.symm j) (n j) := by
    intro n
    rw [← e.symm.prod_comp]
    simp [E]
  refine ⟨?_, ?_⟩
  · rw [← E.summable_iff]
    exact h1.congr fun n => by simp only [Function.comp_apply, key]
  · rw [← E.hasSum_iff, ← e.symm.prod_comp]
    convert h2 using 1
    funext n
    exact key n

private lemma summableGtExp_25 {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (s : ℝ) :
    Summable fun k : ℤ => Real.exp (-a * ((k : ℝ) + s) ^ 2 + C * |(k : ℝ) + s|) := by
  have hpi := Real.pi_pos
  have hb := (summable_pow_mul_jacobiTheta₂_term_bound ((2 * a * |s| + C) / (2 * Real.pi))
    (T := a / Real.pi) (by positivity) 0).mul_left (Real.exp (C * |s|))
  refine hb.of_nonneg_of_le (fun k => (Real.exp_pos _).le) fun k => ?_
  rw [pow_zero, one_mul, ← Real.exp_add, Real.exp_le_exp]
  have e1 : -Real.pi * (a / Real.pi * (k : ℝ) ^ 2 -
      2 * ((2 * a * |s| + C) / (2 * Real.pi)) * |(k : ℝ)|) =
      -(a * (k : ℝ) ^ 2) + (2 * a * |s| + C) * |(k : ℝ)| := by
    field_simp
    ring
  have h1 : |(k : ℝ) + s| ≤ |(k : ℝ)| + |s| := abs_add_le _ _
  have h2 : -(|(k : ℝ)| * |s|) ≤ k * s := by
    rw [← abs_mul]
    exact neg_abs_le _
  rw [Int.cast_abs, e1]
  nlinarith [mul_le_mul_of_nonneg_left h1 hC, mul_le_mul_of_nonneg_left h2 ha.le,
    mul_nonneg ha.le (sq_nonneg s)]

private lemma sumBound_120 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin g → ℝ, c * ∑ j, v j ^ 2 ≤ v ⬝ᵥ Y *ᵥ v := by
  have hQ : ∀ (t : ℝ) (v : Fin g → ℝ), (t • v) ⬝ᵥ Y *ᵥ (t • v) = t ^ 2 * (v ⬝ᵥ Y *ᵥ v) := by
    intro t v
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hcont : Continuous fun v : Fin g → ℝ => v ⬝ᵥ Y *ᵥ v := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hsq : ∀ v : Fin g → ℝ, ∑ j, v j ^ 2 ≤ (g + 1) * ‖v‖ ^ 2 := by
    intro v
    calc ∑ j, v j ^ 2 ≤ ∑ _j : Fin g, ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs, ← Real.norm_eq_abs]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
      _ = g * ‖v‖ ^ 2 := by simp
      _ ≤ (g + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hmem : ∀ v : Fin g → ℝ, v ≠ 0 → ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    intro v hvImpl
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr hvImpl).ne']
  by_cases hs : (Metric.sphere (0 : Fin g → ℝ) 1).Nonempty
  · obtain ⟨w, hw, hminImpl⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn hs
      hcont.continuousOn
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hw
    have hpos : 0 < w ⬝ᵥ Y *ᵥ w := hY.dotProduct_mulVec_pos hw0
    refine ⟨(w ⬝ᵥ Y *ᵥ w) / (g + 1), by positivity, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hvImpl
    · simp
    have hValuationLeOne : 0 < ‖v‖ := norm_pos_iff.mpr hvImpl
    have hle := isMinOn_iff.mp hminImpl _ (hmem v hvImpl)
    have hv' : v ⬝ᵥ Y *ᵥ v = ‖v‖ ^ 2 * ((‖v‖⁻¹ • v) ⬝ᵥ Y *ᵥ (‖v‖⁻¹ • v)) := by
      rw [hQ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hValuationLeOne.ne', one_pow, one_mul]
    calc (w ⬝ᵥ Y *ᵥ w) / (g + 1) * ∑ j, v j ^ 2
        ≤ (w ⬝ᵥ Y *ᵥ w) / (g + 1) * ((g + 1) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq v) (by positivity)
      _ = ‖v‖ ^ 2 * (w ⬝ᵥ Y *ᵥ w) := by field_simp
      _ ≤ ‖v‖ ^ 2 * ((‖v‖⁻¹ • v) ⬝ᵥ Y *ᵥ (‖v‖⁻¹ • v)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = v ⬝ᵥ Y *ᵥ v := hv'.symm
  · refine ⟨1, one_pos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hvImpl
    · simp
    · exact absurd ⟨_, hmem v hvImpl⟩ hs

private lemma normLeExp_2 {τ : Matrix (Fin g) (Fin g) ℂ} {c₀ : ℝ}
    (hc₀ : ∀ v : Fin g → ℝ, c₀ * ∑ j, v j ^ 2 ≤ v ⬝ᵥ τ.map Complex.im *ᵥ v) (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) :
    ‖cexpInProof M τ z c n‖ ≤ ∏ j, Real.exp (-(Real.pi * c₀) * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2
      + 2 * Real.pi * |(z j).im| * |(n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M|) := by
  set algebraMapInProof_10 : Fin g → ℝ := fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = fun j => ((algebraMapInProof_10 j : ℝ) : ℂ) := by
    funext j
    simp [algebraMapInProof_10]
  have hQ : ((fun j => ((algebraMapInProof_10 j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((algebraMapInProof_10 j : ℝ) : ℂ)).im =
      algebraMapInProof_10 ⬝ᵥ τ.map Complex.im *ᵥ algebraMapInProof_10 := by
    simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  have hL : ((fun j => ((algebraMapInProof_10 j : ℝ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M).im =
      ∑ j, algebraMapInProof_10 j * (z j).im := by
    simp [dotProduct, Complex.im_sum]
  rw [← Real.exp_sum]
  simp only [cexpInProof]
  rw [hu, Complex.norm_exp, Real.exp_le_exp]
  have hreImpl : ∀ Q L : ℂ, (Real.pi * Complex.I * Q + 2 * Real.pi * Complex.I * L).re =
      -(Real.pi * Q.im) - 2 * Real.pi * L.im := by
    intro Q L
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hreImpl, hQ, hL]
  have h1 : -(∑ j, algebraMapInProof_10 j * (z j).im) ≤ ∑ j, |(z j).im| * |algebraMapInProof_10 j| := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← abs_mul, mul_comm]
    exact neg_le_abs _
  have hR : ∑ j, (-(Real.pi * c₀) * algebraMapInProof_10 j ^ 2 + 2 * Real.pi * |(z j).im| * |algebraMapInProof_10 j|) =
      -(Real.pi * c₀) * ∑ j, algebraMapInProof_10 j ^ 2 + 2 * Real.pi * ∑ j, |(z j).im| * |algebraMapInProof_10 j| := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hR]
  nlinarith [mul_le_mul_of_nonneg_left (hc₀ algebraMapInProof_10) Real.pi_pos.le,
    mul_le_mul_of_nonneg_left h1 Real.pi_pos.le]

private lemma expGt_8 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (z : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M) : Summable fun n => ‖cexpInProof M τ z c n‖ := by
  obtain ⟨c₀, hc₀, hb⟩ := sumBound_120 hτ.2
  let f : Fin g → ℤ → ℂ := fun j k => (Real.exp (-(Real.pi * c₀) *
    ((k : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 +
      2 * Real.pi * |(z j).im| * |(k : ℝ) + ((c.1 j : ℕ) : ℝ) / M|) : ℂ)
  have hf : ∀ j, Summable fun k => ‖f j k‖ := by
    intro j
    simp only [f, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact summableGtExp_25 (by positivity) (by positivity) _
  have hprodImpl := (prodGt_14 g f (fun j => ∑' k, f j k) hf fun j => (hf j).of_norm.hasSum).1
  refine hprodImpl.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  refine (normLeExp_2 hb z c n).trans (le_of_eq ?_)
  simp only [f, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma elimEqCexp {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ}
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s : ArithmeticAbelianHeightsCarrier m) :
    elimInProof_34 M τ z s.1 =
      ∑' n, cexpInProof M τ (if s.1.isRight then z else 0) (elimInProof_41 s) n := by
  obtain ⟨x, i⟩ := s
  cases x with
  | inl c => rfl
  | inr c => rfl

private lemma cexpEqExpElim {m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ}
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (n : ArithmeticAbelianHeightsCarrier m → Fin g → ℤ) :
    ∏ s, cexpInProof M τ (if s.1.isRight then z else 0) (elimInProof_41 s) (n s) =
      expElim n * expInProof_31 (matrixInProof_267 n) (isRightElim n) τ z := by
  set U : ArithmeticAbelianHeightsCarrier m → Fin g → ℂ := fun s j => ((elimInProof_44 n s j : ℚ) : ℂ)
  have hUe : ∀ s, (fun j => (n s j : ℂ) + (((elimInProof_41 s).1 j : ℕ) : ℂ) / M) = U s := by
    intro s
    funext j
    simp [U, elimInProof_44]
  have hA : ∀ j k, ((matrixInProof_267 n j k : ℚ) : ℂ) = ∑ s, U s j * U s k := by
    intro j k
    simp [matrixInProof_267, Matrix.sum_apply, U]
  have hvImpl : ∀ j, ((isRightElim n j : ℚ) : ℂ) = ∑ s, if s.1.isRight then U s j else 0 := by
    intro j
    simp only [isRightElim, Finset.sum_apply, U, Rat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  have hP : ((∑ s, ∑ j, elimInProof_44 n s j * (((elimInProof_41 s).2 j : ℕ) : ℚ) / M : ℚ) : ℂ) =
      ∑ s, U s ⬝ᵥ fun j => (((elimInProof_41 s).2 j : ℕ) : ℂ) / M := by
    simp [U, dotProduct, mul_div_assoc]
  have hQ : ∑ s, U s ⬝ᵥ τ *ᵥ U s = ∑ j, ∑ k, ((matrixInProof_267 n j k : ℚ) : ℂ) * τ j k := by
    simp only [hA, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by ring
  have hL : ∑ s, U s ⬝ᵥ (if s.1.isRight then z else 0) =
      ∑ j, ((isRightElim n j : ℚ) : ℂ) * z j := by
    simp only [hvImpl, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp [dotProduct]
  have hsplit : ∀ s, (U s ⬝ᵥ fun j => (if s.1.isRight then z else 0) j +
      (((elimInProof_41 s).2 j : ℕ) : ℂ) / M) = U s ⬝ᵥ (if s.1.isRight then z else 0) +
        U s ⬝ᵥ fun j => (((elimInProof_41 s).2 j : ℕ) : ℂ) / M := by
    intro s
    rw [← dotProduct_add]
    rfl
  simp only [cexpInProof, hUe]
  rw [← Complex.exp_sum, expElim, expInProof_31, ← Complex.exp_add]
  congr 1
  simp only [hsplit, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hQ, hL, hP]
  ring

private lemma evalEqProd_4 (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ)
    (p : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ) :
    eval p (monomial m 1) = ∏ s : ArithmeticAbelianHeightsCarrier m, p s.1 := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sigma]
  simp

theorem keyProdGt (g M : ℕ) : MatrixSiegelCondition_107 g M := by
  intro _ m τ z hτ
  have key := prodGt_40
    (fun s : ArithmeticAbelianHeightsCarrier m => cexpInProof M τ (if s.1.isRight then z else 0) (elimInProof_41 s))
    (fun s => elimInProof_34 M τ z s.1) (fun s => expGt_8 hτ _ _)
    fun s => by
      rw [elimEqCexp]
      exact (expGt_8 hτ _ _).of_norm.hasSum
  rw [evalEqProd_4]
  simpa only [cexpEqExpElim] using key

end Arithmetic.AbelianHeights
