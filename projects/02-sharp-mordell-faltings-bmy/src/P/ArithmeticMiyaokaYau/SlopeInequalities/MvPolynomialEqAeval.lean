import P.ArithmeticMiyaokaYau.SlopeInequalities.CoreCondition2

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting MvPolynomial Height
open scoped Classical

namespace ArithmeticCondition_183

variable {E : Type} [Field E] {ι κ : Type} [Fintype ι] [Fintype κ]

def matrixIdentity_10 (x u : ι → E) (p : MvPolynomial ι ℤ) : E := ∑ l, u l * aeval x (pderiv l p)

theorem matrixIdentityIdentity_20 (x u : ι → E) (l : ι) : matrixIdentity_10 x u (X l) = u l := by
  simp [matrixIdentity_10, pderiv_X, Pi.single_apply, apply_ite]

theorem toDegLexIdentity (x u : ι → E) (p q : MvPolynomial ι ℤ) : matrixIdentity_10 x u (p + q) = matrixIdentity_10 x u p + matrixIdentity_10 x u q := by
  simp [matrixIdentity_10, mul_add, Finset.sum_add_distrib]

theorem matrixIdentityIdentity_12 (x u : ι → E) (p q : MvPolynomial ι ℤ) : matrixIdentity_10 x u (p - q) = matrixIdentity_10 x u p - matrixIdentity_10 x u q := by
  simp [matrixIdentity_10, mul_sub, Finset.sum_sub_distrib]

theorem matrixIdentityEqAeval (x u : ι → E) (p q : MvPolynomial ι ℤ) :
    matrixIdentity_10 x u (p * q) = aeval x p * matrixIdentity_10 x u q + aeval x q * matrixIdentity_10 x u p := by
  simp only [matrixIdentity_10, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem matrixIdentityIdentity_16 (x u : ι → E) (f : κ → ι) (p : MvPolynomial κ ℤ) : matrixIdentity_10 x u (rename f p) = matrixIdentity_10 (x ∘ f) (u ∘ f) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C]; simp only [matrixIdentity_10, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq => rw [map_add, toDegLexIdentity, toDegLexIdentity, hp, hq]
  | mul_X p i hp => rw [map_mul, rename_X, matrixIdentityEqAeval, matrixIdentityEqAeval, matrixIdentityIdentity_20, matrixIdentityIdentity_20, hp, aeval_rename, aeval_X, aeval_X]; rfl

theorem mulLeOne_4 [CharZero E] (v : AbsoluteValue E ℝ) (hvImpl : IsNonarchimedean v) (p : ℕ) (hp : p.Prime) (h : v p < 1)
    (ρ : ℚ) (hρ : padicNorm p ρ ≤ p) : v (p * ρ) ≤ 1 := by
  have := Fact.mk hp
  have hi : ∀ n : ℤ, v n ≤ 1 := fun n => hvImpl.apply_intCast_le_one (by simp) (by simp) (by simp)
  have p0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have h1 : padicNorm p (p * ρ) ≤ 1 := by
    rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime, inv_mul_le_iff₀ p0, mul_one]; exact hρ
  have e : (p * ρ : E) = ((p * ρ : ℚ) : E) := by push_cast; rfl
  rw [e]
  generalize (p * ρ : ℚ) = τ at h1
  have h2 : ¬p ∣ τ.den := fun hd => by
    have h3 : ¬(p : ℤ) ∣ τ.num := fun hn => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes τ.reduced
      (Int.natCast_dvd.1 hn) hd)
    have h4 := (padicNorm.int_eq_one_iff (p := p) τ.num).2 h3
    have h5 := (padicNorm.nat_lt_one_iff (p := p) τ.den).2 hd
    rw [← Rat.mul_den_eq_num, padicNorm.mul] at h4
    have := padicNorm.nonneg (p := p) (τ.den : ℚ)
    nlinarith
  obtain ⟨a, c, hac⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 h2)
  have h6Impl : (a * p + c * τ.den : E) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → E) hac
  have h7 := hvImpl (a * p) (c * τ.den)
  rw [h6Impl, map_one, map_mul, map_mul] at h7
  have h8Impl : 1 ≤ v τ.den := by
    rcases le_max_iff.1 h7 with h9Impl | h9Impl
    · nlinarith [hi a, v.nonneg a, v.nonneg (p : E)]
    · nlinarith [hi c, v.nonneg c, v.nonneg (τ.den : E)]
  have h9Impl : (τ * τ.den : E) = τ.num := by exact_mod_cast congrArg (Rat.cast : ℚ → E) (Rat.mul_den_eq_num τ)
  have h10Impl := hi τ.num
  rw [← h9Impl, map_mul] at h10Impl
  nlinarith [v.nonneg (τ : E)]

theorem mulLeMax (v : AbsoluteValue E ℝ) (hvImpl : IsNonarchimedean v) {p ρ c y : E} (hp : v p < 1) (hρ : v (p * ρ) ≤ 1)
    (hy : v (y - c * ρ) ≤ 1) : (v c ≤ 1 → v (p * y) ≤ 1) ∧ (v c < 1 → v (p * y) < 1) := by
  have h := hvImpl (p * (y - c * ρ)) (c * (p * ρ))
  rw [show p * (y - c * ρ) + c * (p * ρ) = p * y by ring, map_mul v p (y - _), map_mul v c] at h
  have h1 : v p * v (y - c * ρ) < 1 := by nlinarith [v.nonneg p, v.nonneg (y - c * ρ)]
  have h2 : v c * v (p * ρ) ≤ v c := by nlinarith [v.nonneg c]
  exact ⟨fun hc => h.trans (max_le h1.le (h2.trans hc)), fun hc => h.trans_lt (max_lt h1 (h2.trans_lt hc))⟩

variable {s : ℕ} (b : Fin s → E)

def aevalDistinct (π : Fin s × Fin s) : E := if π.1 = π.2 then 1 else b π.1 - b π.2

abbrev toLexInProof (s : ℕ) : Type := Fin s ⊕ (Fin s × Fin s) ⊕ (Fin s × Fin s × Fin s)

def mvPolynomialEqAeval : toLexInProof s → E := Sum.elim b (Sum.elim (aevalDistinct b) fun τ => aevalDistinct b (τ.1, τ.2.1) / aevalDistinct b (τ.1, τ.2.2))

theorem aevalNeZero_11 (hb : Function.Injective b) (π : Fin s × Fin s) : aevalDistinct b π ≠ 0 := by
  unfold aevalDistinct
  split_ifs with h
  · exact one_ne_zero
  · exact sub_ne_zero.2 fun h' => h (hb h')

theorem iioLePow [NumberField E] (d : ℕ) (hd : finrank ℚ E ≤ d) (l : toLexInProof s) :
    logHeight₁ (mvPolynomialEqAeval b l) ≤ (2 * d + 4) * (∑ i, logHeight₁ (b i) + 1) := by
  have h0 : 0 ≤ ∑ i, logHeight₁ (b i) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h1 : ∀ i, logHeight₁ (b i) ≤ ∑ i, logHeight₁ (b i) := fun i =>
    Finset.single_le_sum (f := fun i => logHeight₁ (b i)) (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h2 : ∀ π, logHeight₁ (aevalDistinct b π) ≤ d + 2 * ∑ i, logHeight₁ (b i) := fun π => by
    unfold aevalDistinct
    split_ifs
    · rw [logHeight₁_one]; positivity
    · have h3 := logHeight₁_sub_le (b π.1) (b π.2)
      have h4 : (totalWeight E : ℝ) ≤ d := by rw [totalWeight_eq_finrank]; exact_mod_cast hd
      have h5 : (totalWeight E : ℝ) * Real.log 2 ≤ d * 1 :=
        mul_le_mul h4 (by linarith [Real.log_le_sub_one_of_pos two_pos]) (Real.log_nonneg one_le_two) hd0Impl
      linarith [h1 π.1, h1 π.2]
  have h6Impl := mul_nonneg hd0Impl h0
  rcases l with i | π | τ
  · have := h1 i
    simp only [mvPolynomialEqAeval, Sum.elim_inl]; nlinarith
  · have := h2 π
    simp only [mvPolynomialEqAeval, Sum.elim_inr, Sum.elim_inl]; nlinarith
  · have h7 := logHeight₁_mul_le (aevalDistinct b (τ.1, τ.2.1)) (aevalDistinct b (τ.1, τ.2.2))⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at h7
    have := h2 (τ.1, τ.2.1)
    have := h2 (τ.1, τ.2.2)
    simp only [mvPolynomialEqAeval, Sum.elim_inr]; nlinarith

end ArithmeticCondition_183

open ArithmeticCondition_183

theorem cardImage : ArithmeticCondition_183 := by
  intro hD d s A ε hε
  have hc : (0 : ℝ) < (Fintype.card (toLexInProof s) + 1) * (2 * d + 4) := by positivity
  obtain ⟨Z, hZImpl, H⟩ := hD (toLexInProof s) (A.image (rename .inl) ∪
    Finset.univ.image (fun π : Fin s × Fin s => X (.inr (.inl π)) - (X (.inl π.1) - X (.inl π.2))) ∪
    Finset.univ.image fun τ : Fin s × Fin s × Fin s =>
      X (.inr (.inr τ)) * X (.inr (.inl (τ.1, τ.2.2))) - X (.inr (.inl (τ.1, τ.2.1)))) (max d s) _ (div_pos hε hc)
  refine ⟨Z, hZImpl, fun E _ _ b hd hb hb0Impl => ?_⟩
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

end Arithmetic.Parshin.PluricanonicalDegree
