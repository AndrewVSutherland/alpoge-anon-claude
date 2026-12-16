module
public import P.FixedDegreeWittMethod.LocalValuationBounds.GeneralPosition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
open MvPolynomial Arithmetic.WittVectorMethod.Core

variable {γ ι : Type}

def finsuppComapDomain (m : γ ⊕ ι →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.comapDomain Sum.inr m (Set.injOn_of_injective Sum.inr_injective)

def inlInProof_50 [Fintype γ] (c : γ → ℤ) (m : γ ⊕ ι →₀ ℕ) : ℤ := ∏ g, c g ^ m (Sum.inl g)

def supportCoeff_2 {σ : Type} (F : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ F.support, (F.coeff m).natAbs

def supportCoeff_27 {σ : Type} (F : MvPolynomial σ ℤ) (Q : ℕ) : ℕ := 2 * Q * (supportCoeff_2 F + 1)

def totalDegreeCard_2 (γ : Type) [Fintype γ] {σ : Type} (F : MvPolynomial σ ℤ) (Q : ℕ) : ℕ :=
  2 * Q * F.totalDegree * Fintype.card γ + 1

@[simp] theorem inrIdentity_58 (m : γ ⊕ ι →₀ ℕ) (i : ι) : finsuppComapDomain m i = m (Sum.inr i) := rfl

theorem addIdentity_1207 (m m' : γ ⊕ ι →₀ ℕ) : finsuppComapDomain (m + m') = finsuppComapDomain m + finsuppComapDomain m' := by
  ext i; simp

theorem mvPolynomialEqMonomial_29 [Fintype γ] (c : γ → ℤ) (m : γ ⊕ ι →₀ ℕ) (r : ℤ) :
    polynomialAlgebraicNumbers c (X : ι → MvPolynomial ι ℤ) (monomial m r) = monomial (finsuppComapDomain m) (r * inlInProof_50 c m) := by
  classical
  induction m using Finsupp.induction generalizing r with
  | zero =>
    have h0 : finsuppComapDomain (0 : γ ⊕ ι →₀ ℕ) = 0 := by ext i; simp
    simp [polynomialAlgebraicNumbers, inlInProof_50, h0]
  | single_add a b f _ _ ih =>
    rw [show monomial (Finsupp.single a b + f) r = X a ^ b * monomial f r by
      rw [X_pow_eq_monomial, monomial_mul, one_mul], map_mul, ih, map_pow, addIdentity_1207]
    have hw : inlInProof_50 c (Finsupp.single a b + f) = inlInProof_50 c (Finsupp.single a b) * inlInProof_50 c f := by
      simp only [inlInProof_50, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [hw]
    rcases a with g | i
    · have h1 : finsuppComapDomain (Finsupp.single (Sum.inl g : γ ⊕ ι) b) = 0 := by ext i; simp
      have h2 : inlInProof_50 c (Finsupp.single (Sum.inl g : γ ⊕ ι) b) = c      g ^ b := by
        simp only [inlInProof_50, Finsupp.single_apply, Sum.inl.injEq]
        rw [Finset.prod_eq_single g (fun g' _ h => by simp [Ne.symm h]) (by simp)]
        simp
      rw [h1, h2, zero_add]
      simp only [polynomialAlgebraicNumbers, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [show ((c g : MvPolynomial ι ℤ)) ^ b = C (c g ^ b) by simp, C_mul_monomial]
      congr 1; ring
    · have h1 : finsuppComapDomain (Finsupp.single (Sum.inr i : γ ⊕ ι) b) = Finsupp.single i b := by
        ext j; simp [Finsupp.single_apply]
      have h2 : inlInProof_50 c (Finsupp.single (Sum.inr i : γ ⊕ ι) b) = 1 := by
        simp [inlInProof_50, Finsupp.single_apply]
      rw [h1, h2]
      simp only [polynomialAlgebraicNumbers, coe_eval₂Hom, eval₂_X, Sum.elim_inr]
      rw [X_pow_eq_monomial, monomial_mul]
      congr 1; ring

theorem mvPolynomialEqSupport_34 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    polynomialAlgebraicNumbers c (X : ι → MvPolynomial ι ℤ) F =
      ∑ m ∈ F.support, monomial (finsuppComapDomain m) (F.coeff m * inlInProof_50 c m) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => mvPolynomialEqMonomial_29 c m _

theorem sumBound_162 (m : γ ⊕ ι →₀ ℕ) : ((finsuppComapDomain m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  classical
  change ∑ i ∈ m.support.preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective), m (Sum.inr i) ≤
    ∑ x ∈ m.support, m x
  rw [Finset.sum_preimage']
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem sumBound_19 {σ : Type} (m : σ →₀ ℕ) (v : σ) : m v ≤ m.sum fun _ e => e := by
  by_cases h : m v = 0
  · rw [h]; exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)

theorem mvPolynomialLeTotalDegree_14 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    (polynomialAlgebraicNumbers c (X : ι → MvPolynomial ι ℤ) F).totalDegree ≤ F.totalDegree := by
  rw [mvPolynomialEqSupport_34]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((sumBound_162 m).trans (le_totalDegree hm))

theorem inlMax [Fintype γ] (c : γ → ℤ) {F : MvPolynomial (γ ⊕ ι) ℤ} {m : γ ⊕ ι →₀ ℕ}
    (hm : m ∈ F.support) :
    |(inlInProof_50 c m : ℝ)| ≤ ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree := by
  rw [inlInProof_50, Int.cast_prod, Finset.abs_prod]
  gcongr with g
  rw [Int.cast_pow, abs_pow]
  calc |(c g : ℝ)| ^ m (Sum.inl g) ≤ max 1 |(c g : ℝ)| ^ m (Sum.inl g) :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
    _ ≤ max 1 |(c g : ℝ)| ^ F.totalDegree :=
        pow_le_pow_right₀ (le_max_left _ _) ((sumBound_19 m _).trans (le_totalDegree hm))

theorem mvPolynomialCoeff_8 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) (a : ι →₀ ℕ) :
    |((polynomialAlgebraicNumbers c (X : ι → MvPolynomial ι ℤ) F).coeff a : ℝ)| ≤
      (supportCoeff_2 F : ℝ) * ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree := by
  classical
  rw [mvPolynomialEqSupport_34, coeff_sum, Int.cast_sum, supportCoeff_2, Nat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [coeff_monomial]
  split_ifs
  · rw [Int.cast_mul, abs_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left (inlMax c hm) (abs_nonneg _)
  · simp only [Int.cast_zero, abs_zero]
    positivity

theorem mvPolynomialLeSupportCoeff_10 [Fintype γ] (c : γ → ℤ) (F : MvPolynomial (γ ⊕ ι) ℤ) (a : ι →₀ ℕ) :
    intLogHeight ((polynomialAlgebraicNumbers c (X : ι → MvPolynomial ι ℤ) F).coeff a) ≤
      (supportCoeff_2 F : ℝ) + F.totalDegree * ∑ g, intLogHeight (c g) := by
  set P := ∏ g, max 1 |(c g : ℝ)| ^ F.totalDegree with hP
  have hP1 : 1 ≤ P := Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
    (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun g _ => one_le_pow₀ (le_max_left _ _)
  have hL : (0 : ℝ) ≤ supportCoeff_2 F := Nat.cast_nonneg _
  have hmax : max 1 |((polynomialAlgebraicNumbers c (X : ι → MvPolynomial ι ℤ) F).coeff a : ℝ)| ≤ (supportCoeff_2 F + 1) * P := by
    refine max_le (by nlinarith) ((mvPolynomialCoeff_8 c F a).trans ?_)
    nlinarith
  have hpos : (0 : ℝ) < supportCoeff_2 F + 1 := by linarith
  calc intLogHeight ((polynomialAlgebraicNumbers c (X : ι → MvPolynomial ι ℤ) F).coeff a)
      ≤ Real.log ((supportCoeff_2 F + 1) * P) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = Real.log (supportCoeff_2 F + 1) + F.totalDegree * ∑ g, intLogHeight (c g) := by
        rw [Real.log_mul hpos.ne' (by linarith), hP, Real.log_prod (fun g _ =>
          (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne'), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Real.log_pow, intLogHeight]
    _ ≤ (supportCoeff_2 F : ℝ) + F.totalDegree * ∑ g, intLogHeight (c g) := by
        have := Real.log_le_sub_one_of_pos hpos
        linarith

private theorem valueNonneg_15 (z : ℤ) : 0 ≤ intLogHeight z := Real.log_nonneg (le_max_left _ _)

theorem totalDegreeMvPolynomial [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ) (Q : ℕ) (J : ℝ) (c : γ → ℤ)
    (hJImpl : (supportCoeff_27 F Q : ℝ) ≤ J) (hc : ∀ g, (totalDegreeCard_2 γ F Q : ℝ) * intLogHeight (c g) ≤ J) :
    CharZeroCondition F.totalDegree Q J (polynomialAlgebraicNumbers c MvPolynomial.X F) := by
  refine ⟨mvPolynomialLeTotalDegree_14 c F, fun a => ?_⟩
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ F.totalDegree := Nat.cast_nonneg _
  have hS : (0 : ℝ) ≤ ∑ g, intLogHeight (c g) := Finset.sum_nonneg fun g _ => valueNonneg_15 _
  have hstart : 2 * Q * ((supportCoeff_2 F : ℝ) + 1) ≤ J := by
    simpa [supportCoeff_27] using hJImpl
  have hparImpl : 2 * Q * F.totalDegree * ∑ g, intLogHeight (c g) ≤ J := by
    rcases Nat.eq_zero_or_pos (Fintype.card γ) with hn | hn
    · rw [Fintype.card_eq_zero_iff] at hn
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      nlinarith
    · have hn' : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.2 hn
      have hsum : ∑ g, (2 * Q * F.totalDegree * Fintype.card γ : ℝ) * intLogHeight (c g) ≤ ∑ _g : γ, J := by
        refine Finset.sum_le_sum fun g _ => ?_
        have h1 := hc g
        simp only [totalDegreeCard_2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
        nlinarith [valueNonneg_15 (c g)]
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      nlinarith
  have h := mvPolynomialLeSupportCoeff_10 c F a
  calc (Q : ℝ) * intLogHeight ((polynomialAlgebraicNumbers c MvPolynomial.X F).coeff a)
      ≤ Q * ((supportCoeff_2 F : ℝ) + F.totalDegree * ∑ g, intLogHeight (c g)) :=
        mul_le_mul_of_nonneg_left h hQ
    _ ≤ J := by nlinarith

end Arithmetic.WittVectorMethod.Loc

theorem Arithmetic.WittVectorMethod.Loc.arithmeticSubmoduleMatrix_83 : Arithmetic.WittVectorMethod.Loc.MvPolynomialCondition_29 := fun γ _ _ F =>
  ⟨F.totalDegree, fun Q => ⟨Arithmetic.WittVectorMethod.Loc.supportCoeff_27 F Q, Arithmetic.WittVectorMethod.Loc.totalDegreeCard_2 γ F Q,
    fun J c hJImpl hc => Arithmetic.WittVectorMethod.Loc.totalDegreeMvPolynomial F Q J c hJImpl hc⟩⟩
