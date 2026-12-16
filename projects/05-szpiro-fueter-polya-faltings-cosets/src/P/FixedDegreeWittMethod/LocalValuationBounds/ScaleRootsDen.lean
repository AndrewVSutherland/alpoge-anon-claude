module
public import P.FixedDegreeWittMethod.LocalValuationBounds.GeneralPosition

@[expose] public section

namespace Arithmetic.WittVectorMethod.Loc

open NumberField Arithmetic.WittVectorMethod.Core

def l1InProof {σ : Type} (F : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ F.support, (F.coeff a).natAbs

theorem supportIdentity_38 {σ T : Type} [CommRing T] (f : MvPolynomial σ ℤ →+* T) (F : MvPolynomial σ ℤ) :
    f F = ∑ a ∈ F.support, (F.coeff a : T) * ∏ i ∈ a.support, f (MvPolynomial.X i) ^ a i := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), map_intCast,
    Finsupp.prod, map_prod]
  simp only [map_pow]

theorem isIntegralInProof_53 {L : Type} [Field L] (n : ℤ) : IsIntegral ℤ (n : L) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L n))

theorem isIntegralInProof_164 {σ L : Type} [Field L] (f : MvPolynomial σ ℤ →+* L) (δ : L) (g : ℕ)
    (F : MvPolynomial σ ℤ) (hF : F.totalDegree ≤ g) (hδ : IsIntegral ℤ δ)
    (hX : ∀ i, IsIntegral ℤ (δ * f (MvPolynomial.X i))) : IsIntegral ℤ (δ ^ g * f F) := by
  rw [supportIdentity_38, Finset.mul_sum]
  refine IsIntegral.sum _ fun a ha => ?_
  have hdegImpl : (∑ i ∈ a.support, a i) ≤ g := (MvPolynomial.le_totalDegree ha).trans hF
  have key : δ ^ g * ((F.coeff a : L) * ∏ i ∈ a.support, f (MvPolynomial.X i) ^ a i) =
      (F.coeff a : L) * δ ^ (g - ∑ i ∈ a.support, a i) *
        ∏ i ∈ a.support, (δ * f (MvPolynomial.X i)) ^ a i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    conv_lhs => rw [← Nat.sub_add_cancel hdegImpl, pow_add]
    ring
  rw [key]
  exact ((isIntegralInProof_53 _).mul (hδ.pow _)).mul (IsIntegral.prod _ fun i _ => (hX i).pow _)

theorem isIntegralInProof_60 {σ L : Type} [Field L] [NumberField L] (f : MvPolynomial σ ℤ →+* L)
    (m : Polynomial (MvPolynomial σ ℤ)) (hm : m.Monic) (s x : L) (hs : IsIntegral ℤ s)
    (hc : ∀ i, IsIntegral ℤ (s * f (m.coeff i))) (hx : m.eval₂ f x = 0) : IsIntegral ℤ (s * x) := by
  have hSubringGtMvPolynomial : (m.map f).Monic := hm.map f
  have hPdeg : (m.map f).natDegree = m.natDegree := hm.natDegree_map f
  have oneLeExpExp : Polynomial.eval₂ (RingHom.id L) (s * x) ((m.map f).scaleRoots s) = 0 := by
    have h := Polynomial.scaleRoots_eval₂_mul (p := m.map f) (RingHom.id L) x s
    rw [RingHom.id_apply] at h
    rw [h, Polynomial.eval₂_map, RingHom.id_comp, hx, mul_zero]
  have hcoeff : ∀ i, IsIntegral ℤ (((m.map f).scaleRoots s).coeff i) := by
    intro i
    rw [Polynomial.coeff_scaleRoots, hPdeg]
    rcases lt_or_ge i m.natDegree with h | h
    · obtain ⟨j, hj⟩ : ∃ j, m.natDegree - i = j + 1 := ⟨m.natDegree - i - 1, by omega⟩
      rw [hj, pow_succ', Polynomial.coeff_map, ← mul_assoc, mul_comm (f _) s]
      exact (hc i).mul (hs.pow j)
    · rw [Nat.sub_eq_zero_of_le h, pow_zero, mul_one]
      rcases h.eq_or_lt with h | h
      · rw [← h, ← hPdeg, hSubringGtMvPolynomial.coeff_natDegree]; exact isIntegral_one
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact isIntegral_zero
  have isMaximalInProof_12 : ((m.map f).scaleRoots s).Monic := (Polynomial.monic_scaleRoots_iff s).2 hSubringGtMvPolynomial
  have hlift : ((m.map f).scaleRoots s) ∈ Polynomial.lifts (algebraMap (𝓞 L) L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_, hcoeff i⟩, rfl⟩
  obtain ⟨Q, hQmap, -, hNotIdentity_2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift isMaximalInProof_12
  have h1 : IsIntegral (𝓞 L) (s * x) := ⟨Q, hNotIdentity_2, by rw [← Polynomial.eval_map, hQmap]; exact oneLeExpExp⟩
  exact isIntegral_trans (R := ℤ) (A := 𝓞 L) _ h1

theorem normLePow_71 {σ : Type} (f : MvPolynomial σ ℤ →+* ℂ) (F : MvPolynomial σ ℤ) (g : ℕ) (R : ℝ)
    (hF : F.totalDegree ≤ g) (hR : 1 ≤ R) (hX : ∀ i, ‖f (MvPolynomial.X i)‖ ≤ R) :
    ‖f F‖ ≤ l1InProof F * R ^ g := by
  have hsum : (l1InProof F : ℝ) = ∑ a ∈ F.support, |((F.coeff a : ℤ) : ℝ)| := by
    simp [l1InProof, Nat.cast_natAbs, Int.cast_abs]
  rw [supportIdentity_38, hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  have hdegImpl : (∑ i ∈ a.support, a i) ≤ g := (MvPolynomial.le_totalDegree ha).trans hF
  rw [norm_mul, norm_prod]
  have h1 : ‖((F.coeff a : ℤ) : ℂ)‖ = |((F.coeff a : ℤ) : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i ∈ a.support, ‖f (MvPolynomial.X i) ^ a i‖ ≤ ∏ i ∈ a.support, R ^ a i := by
        gcongr with i hi
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hX i) _
    _ = R ^ (∑ i ∈ a.support, a i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ R ^ g := pow_le_pow_right₀ hR hdegImpl

theorem normLeMax (z : ℂ) (r : ℕ) (μ : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hμ : ∀ i < r, ‖μ i‖ ≤ M) (h : z ^ r + ∑ i ∈ Finset.range r, μ i * z ^ i = 0) :
    ‖z‖ ≤ 1 + r * M := by
  by_cases hz : ‖z‖ ≤ 1
  · have : (0 : ℝ) ≤ r * M := by positivity
    linarith
  push_neg at hz
  have hsum : ‖z‖ ^ r ≤ ∑ i ∈ Finset.range r, M * ‖z‖ ^ i := by
    have h2 : z ^ r = -∑ i ∈ Finset.range r, μ i * z ^ i := eq_neg_of_add_eq_zero_left h
    rw [← norm_pow, h2, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hμ i (Finset.mem_range.1 hi)) (by positivity)
  cases r with
  | zero => exact absurd hsum (by simp)
  | succ r =>
    have hle : ∑ i ∈ Finset.range (r + 1), M * ‖z‖ ^ i ≤ ((r : ℝ) + 1) * (M * ‖z‖ ^ r) := by
      calc ∑ i ∈ Finset.range (r + 1), M * ‖z‖ ^ i ≤ ∑ _i ∈ Finset.range (r + 1), M * ‖z‖ ^ r :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hz.le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) hM
        _ = ((r : ℝ) + 1) * (M * ‖z‖ ^ r) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hpos : 0 < ‖z‖ ^ r := by positivity
    have h3 : ‖z‖ ^ r * ‖z‖ ≤ ‖z‖ ^ r * (((r : ℝ) + 1) * M) := by
      rw [← pow_succ]
      calc ‖z‖ ^ (r + 1) ≤ _ := hsum
        _ ≤ _ := hle
        _ = ‖z‖ ^ r * (((r : ℝ) + 1) * M) := by ring
    have h4 := le_of_mul_le_mul_left h3 hpos
    push_cast
    linarith

theorem rangeLePow_38 (s : ℕ) (b : ℕ → ℂ) (z : ℂ) (A X : ℝ) (hA : ∀ j, ‖b j‖ ≤ A) (hX : 1 ≤ X)
    (hz : ‖z‖ ≤ X) : ‖∑ j ∈ Finset.range (s + 1), b j * z ^ j‖ ≤ ((s : ℝ) + 1) * (A * X ^ s) := by
  have hA0Impl : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (s + 1), ‖b j * z ^ j‖ ≤ ∑ _j ∈ Finset.range (s + 1), A * X ^ s := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [norm_mul, norm_pow]
        have hj' : j ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        calc ‖b j‖ * ‖z‖ ^ j ≤ A * X ^ j := by gcongr; exact hA j
          _ ≤ A * X ^ s := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hj') hA0Impl
    _ = ((s : ℝ) + 1) * (A * X ^ s) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem houseLeB_7 {L : Type} [Field L] [NumberField L] {α : L} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : L →+* ℂ, ‖φ α‖ ≤ B) : house α ≤ B := by
  rw [house_eq_sup']
  have hs : (Finset.univ.sup' Finset.univ_nonempty fun φ : L →+* ℂ => ‖φ α‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => NNReal.coe_le_coe.1 (by rw [coe_nnnorm]; exact h φ)
  calc _ ≤ ((⟨B, hB⟩ : NNReal) : ℝ) := NNReal.coe_le_coe.2 hs
    _ = B := rfl

theorem expBound_189 (n : ℕ) {J : ℝ} (hJImpl : 1 ≤ J) : (n : ℝ) ≤ Real.exp J ^ n := by
  rw [← Real.exp_nat_mul]
  have h1 : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp _
  have h2 : Real.exp n ≤ Real.exp (n * J) :=
    Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  linarith

theorem numLeExp_4 (t : ℚ) (H : ℝ) (h : Height.logHeight₁ t ≤ H) :
    ((t.num.natAbs : ℕ) : ℝ) ≤ Real.exp H ∧ ((t.den : ℕ) : ℝ) ≤ Real.exp H := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max t.num.natAbs t.den : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le t.den_pos (le_max_right _ _)
  have hmax := (Real.log_le_iff_le_exp hpos).1 h
  exact ⟨le_trans (by exact_mod_cast le_max_left _ _) hmax, le_trans (by exact_mod_cast le_max_right _ _) hmax⟩

theorem numBoundInProof_5 (q : ℚ) : |(q : ℝ)| ≤ ((q.num.natAbs : ℕ) : ℝ) := by
  have h : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [Nat.cast_natAbs, Int.cast_abs, ← h, abs_mul, Nat.abs_cast]
  nlinarith [abs_nonneg (q : ℝ)]

theorem isIntegralInProof_102 {L : Type} [Field L] [CharZero L] (t : ℚ) (D : ℕ) (hD : t.den ∣ D) :
    IsIntegral ℤ ((D : L) * (t : L)) := by
  obtain ⟨e, he⟩ := hD
  have hL : (t.num : L) = (t : L) * (t.den : L) := by
    have h := congrArg (fun u : ℚ => (u : L)) (Rat.mul_den_eq_num t)
    push_cast at h
    exact h.symm
  have h2 : (D : L) * (t : L) = (((e : ℤ) * t.num : ℤ) : L) := by
    rw [he]; push_cast; rw [hL]; ring
  rw [h2]
  exact isIntegralInProof_53 _

theorem denLeExp_4 {ι : Type} [Fintype ι] (t : ι → ℚ) (k : ℕ) (J : ℝ)
    (ht : ∀ l, Height.logHeight₁ (t l) ≤ k * J) :
    ((∏ l, (t l).den : ℕ) : ℝ) ≤ Real.exp J ^ (k * Fintype.card ι) := by
  have hden : ∀ l, ((t l).den : ℝ) ≤ Real.exp J ^ k := fun l => by
    rw [← Real.exp_nat_mul]; exact (numLeExp_4 (t l) _ (ht l)).2
  rw [Nat.cast_prod, pow_mul]
  calc ∏ l, ((t l).den : ℝ) ≤ ∏ _l : ι, Real.exp J ^ k := by
        gcongr with l; exact hden l
    _ = (Real.exp J ^ k) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]

theorem isIntegralGt_2 {γ ι L : Type} [Fintype ι] [Field L] [NumberField L]
    (m a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (g : ℕ) (hm : m.Monic)
    (hgm : ∀ i, (m.coeff i).totalDegree ≤ g) (hga : ∀ i, (a.coeff i).totalDegree ≤ g)
    (c : γ → ℤ) (t : ι → ℚ) (x : L) (hx : subInProof_4 c (fun l => (t l : L)) x m = 0) :
    IsIntegral ℤ ((((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : L) *
      subInProof_4 c (fun l => (t l : L)) x a) := by
  have hδ : IsIntegral ℤ (((∏ l, (t l).den : ℕ) : L)) := by
    simpa using isIntegralInProof_53 (L := L) ((∏ l, (t l).den : ℕ) : ℤ)
  have hX : ∀ i, IsIntegral ℤ (((∏ l, (t l).den : ℕ) : L) *
      polynomialAlgebraicNumbers c (fun l => (t l : L)) (MvPolynomial.X i)) := by
    intro i
    cases i with
    | inl j =>
        simp only [polynomialAlgebraicNumbers, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl]
        simpa using isIntegralInProof_53 (L := L) (((∏ l, (t l).den : ℕ) : ℤ) * c j)
    | inr l =>
        simp only [polynomialAlgebraicNumbers, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr]
        exact isIntegralInProof_102 _ _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
  have hm' := fun i => isIntegralInProof_164 (polynomialAlgebraicNumbers c (fun l => (t l : L))) _ g (m.coeff i) (hgm i) hδ hX
  have ha' := fun j => isIntegralInProof_164 (polynomialAlgebraicNumbers c (fun l => (t l : L))) _ g (a.coeff j) (hga j) hδ hX
  have hz := isIntegralInProof_60 (polynomialAlgebraicNumbers c (fun l => (t l : L))) m hm _ x (hδ.pow g) hm' hx
  unfold subInProof_4
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj => ?_
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have key : ((((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : L) *
      (polynomialAlgebraicNumbers c (fun l => (t l : L)) (a.coeff j) * x ^ j)) =
      ((((∏ l, (t l).den : ℕ) : L) ^ g * polynomialAlgebraicNumbers c (fun l => (t l : L)) (a.coeff j)) *
        (((∏ l, (t l).den : ℕ) : L) ^ g * x) ^ j * ((∏ l, (t l).den : ℕ) : L) ^ (g * q)) := by
    rw [hq, Nat.cast_pow, show g * (j + q + 1) = g + g * j + g * q by ring, pow_add, pow_add, pow_mul,
      mul_pow]
    ring
  rw [key]
  exact ((ha' j).mul (hz.pow j)).mul (hδ.pow _)

def subringInProof_150 (n k g r s subringInProof_5 genSubgroupEquiv : ℕ) : ℕ :=
  k * n * g * (s + 1) + (s + 1 + genSubgroupEquiv + (k + 1) * g + (1 + r * subringInProof_5 + (k + 1) * g) * s)

theorem denLeExp_3 {ι : Type} [Fintype ι] (t : ι → ℚ) (k g s : ℕ) (J : ℝ)
    (ht : ∀ l, Height.logHeight₁ (t l) ≤ k * J) :
    (((∏ l, (t l).den) ^ (g * (s + 1)) : ℕ) : ℝ) ≤ Real.exp J ^ (k * Fintype.card ι * g * (s + 1)) := by
  rw [Nat.cast_pow, show k * Fintype.card ι * g * (s + 1) = k * Fintype.card ι * (g * (s + 1)) by ring,
    pow_mul (Real.exp J)]
  exact pow_le_pow_left₀ (by positivity) (denLeExp_4 t k J ht) _

theorem denLeExp_2 {γ ι L : Type} [Fintype ι] [Field L] [NumberField L]
    (m a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (k g subringInProof_5 genSubgroupEquiv : ℕ) (hm : m.Monic)
    (hgm : ∀ i, (m.coeff i).totalDegree ≤ g) (hga : ∀ i, (a.coeff i).totalDegree ≤ g)
    (hValuationIdentity_2 : ∀ i, l1InProof (m.coeff i) ≤ subringInProof_5) (hIsRatBound : ∀ i, l1InProof (a.coeff i) ≤ genSubgroupEquiv)
    (J : ℝ) (c : γ → ℤ) (t : ι → ℚ) (hJImpl : 1 ≤ J) (hc : ∀ j, intLogHeight (c j) ≤ J)
    (ht : ∀ l, Height.logHeight₁ (t l) ≤ k * J) (x : L) (hx : subInProof_4 c (fun l => (t l : L)) x m = 0)
    (φ : L →+* ℂ) :
    ‖φ ((((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : L) * subInProof_4 c (fun l => (t l : L)) x a)‖ ≤
      Real.exp J ^ subringInProof_150 (Fintype.card ι) k g m.natDegree a.natDegree subringInProof_5 genSubgroupEquiv := by
  have hE1 : 1 ≤ Real.exp J := Real.one_le_exp (by linarith)
  have hR1 : 1 ≤ Real.exp J ^ (k + 1) := one_le_pow₀ hE1
  have eqnsInProof_3 : ∀ i, ‖(φ.comp (polynomialAlgebraicNumbers c (fun l => (t l : L)))) (MvPolynomial.X i)‖ ≤ Real.exp J ^ (k + 1) := by
    intro i
    rw [RingHom.comp_apply]
    cases i with
    | inl j =>
      simp only [polynomialAlgebraicNumbers, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl, map_intCast]
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      have hpos : 0 < max 1 |((c j : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
      calc |((c j : ℤ) : ℝ)| ≤ Real.exp J :=
            (le_max_right _ _).trans ((Real.log_le_iff_le_exp hpos).1 (hc j))
        _ ≤ Real.exp J ^ (k + 1) := le_self_pow₀ hE1 (by omega)
    | inr l =>
      simp only [polynomialAlgebraicNumbers, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr, map_ratCast]
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
      calc |((t l : ℚ) : ℝ)| ≤ (((t l).num.natAbs : ℕ) : ℝ) := numBoundInProof_5 _
        _ ≤ Real.exp (k * J) := (numLeExp_4 _ _ (ht l)).1
        _ = Real.exp J ^ k := Real.exp_nat_mul J k
        _ ≤ Real.exp J ^ (k + 1) := pow_le_pow_right₀ hE1 (by omega)
  have hMb : ∀ i, ‖φ (polynomialAlgebraicNumbers c (fun l => (t l : L)) (m.coeff i))‖ ≤ subringInProof_5 * (Real.exp J ^ (k + 1)) ^ g := fun i =>
    (normLePow_71 _ (m.coeff i) g _ (hgm i) hR1 eqnsInProof_3).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hValuationIdentity_2 i) (by positivity))
  have hAb : ∀ j, ‖φ (polynomialAlgebraicNumbers c (fun l => (t l : L)) (a.coeff j))‖ ≤ genSubgroupEquiv * (Real.exp J ^ (k + 1)) ^ g := fun j =>
    (normLePow_71 _ (a.coeff j) g _ (hga j) hR1 eqnsInProof_3).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hIsRatBound j) (by positivity))
  have h0 : φ x ^ m.natDegree + ∑ i ∈ Finset.range m.natDegree,
      φ (polynomialAlgebraicNumbers c (fun l => (t l : L)) (m.coeff i)) * φ x ^ i = 0 := by
    have h := congrArg φ (show m.eval₂ (polynomialAlgebraicNumbers c (fun l => (t l : L))) x = 0 from hx)
    rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_range_succ, hm.coeff_natDegree, map_zero] at h
    simp only [map_mul, map_pow, map_one, one_mul] at h
    linear_combination h
  have oneLeExpExp := normLeMax (φ x) m.natDegree (fun i => φ (polynomialAlgebraicNumbers c (fun l => (t l : L)) (m.coeff i)))
    (subringInProof_5 * (Real.exp J ^ (k + 1)) ^ g) (by positivity) (fun i _ => hMb i) h0
  have hNatDegreeEqBy_23 : 1 ≤ 1 + (m.natDegree : ℝ) * (subringInProof_5 * (Real.exp J ^ (k + 1)) ^ g) := by
    have : 0 ≤ (m.natDegree : ℝ) * (subringInProof_5 * (Real.exp J ^ (k + 1)) ^ g) := by positivity
    linarith
  have hvalImpl : ‖φ ((((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : L) *
      subInProof_4 c (fun l => (t l : L)) x a)‖ ≤ (((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : ℝ) *
        (((a.natDegree : ℝ) + 1) * ((genSubgroupEquiv * (Real.exp J ^ (k + 1)) ^ g) *
          (1 + (m.natDegree : ℝ) * (subringInProof_5 * (Real.exp J ^ (k + 1)) ^ g)) ^ a.natDegree)) := by
    unfold subInProof_4
    rw [map_mul, map_natCast, Polynomial.eval₂_eq_sum_range, map_sum, norm_mul, Complex.norm_natCast]
    simp only [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (rangeLePow_38 _ _ _ _ _ hAb hNatDegreeEqBy_23 oneLeExpExp) (by positivity)
  have hV := denLeExp_3 t k g a.natDegree J ht
  have hs1 : (a.natDegree : ℝ) + 1 ≤ Real.exp J ^ (a.natDegree + 1) := by
    have h := expBound_189 (a.natDegree + 1) hJImpl
    push_cast at h
    exact h
  have hExpEqExpBound_2 : (genSubgroupEquiv : ℝ) ≤ Real.exp J ^ genSubgroupEquiv := expBound_189 genSubgroupEquiv hJImpl
  have hRLeG : (Real.exp J ^ (k + 1)) ^ g ≤ Real.exp J ^ ((k + 1) * g) := (pow_mul _ _ _).symm.le
  have hClosedBallMembership : 1 + (m.natDegree : ℝ) * (subringInProof_5 * (Real.exp J ^ (k + 1)) ^ g) ≤
      Real.exp J ^ (1 + m.natDegree * subringInProof_5 + (k + 1) * g) := by
    have h1 := expBound_189 (1 + m.natDegree * subringInProof_5) hJImpl
    push_cast at h1
    have hExpEqOneLePow : 1 ≤ (Real.exp J ^ (k + 1)) ^ g := one_le_pow₀ hR1
    calc 1 + (m.natDegree : ℝ) * (subringInProof_5 * (Real.exp J ^ (k + 1)) ^ g)
        ≤ (1 + (m.natDegree : ℝ) * subringInProof_5) * (Real.exp J ^ (k + 1)) ^ g := by nlinarith
      _ ≤ Real.exp J ^ (1 + m.natDegree * subringInProof_5) * Real.exp J ^ ((k + 1) * g) := by gcongr
      _ = Real.exp J ^ (1 + m.natDegree * subringInProof_5 + (k + 1) * g) := by rw [← pow_add]
  calc _ ≤ _ := hvalImpl
    _ ≤ Real.exp J ^ (k * Fintype.card ι * g * (a.natDegree + 1)) * (Real.exp J ^ (a.natDegree + 1) *
          ((Real.exp J ^ genSubgroupEquiv * Real.exp J ^ ((k + 1) * g)) *
            (Real.exp J ^ (1 + m.natDegree * subringInProof_5 + (k + 1) * g)) ^ a.natDegree)) := by gcongr
    _ = Real.exp J ^ subringInProof_150 (Fintype.card ι) k g m.natDegree a.natDegree subringInProof_5 genSubgroupEquiv := by
        unfold subringInProof_150; ring

theorem logEqIsIntegral (γ ι : Type) [Fintype γ] [Fintype ι] (m a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
    (k g subringInProof_5 genSubgroupEquiv : ℕ) (hm : m.Monic) (hgm : ∀ i, (m.coeff i).totalDegree ≤ g)
    (hga : ∀ i, (a.coeff i).totalDegree ≤ g) (hValuationIdentity_2 : ∀ i, l1InProof (m.coeff i) ≤ subringInProof_5)
    (hIsRatBound : ∀ i, l1InProof (a.coeff i) ≤ genSubgroupEquiv) (J : ℝ) (c : γ → ℤ) (t : ι → ℚ) (hJImpl : 1 ≤ J)
    (hc : ∀ j, intLogHeight (c j) ≤ J) (ht : ∀ l, Height.logHeight₁ (t l) ≤ k * J) :
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ subringInProof_150 (Fintype.card ι) k g m.natDegree a.natDegree subringInProof_5 genSubgroupEquiv * J ∧
      ∀ (L : Type) [Field L] [NumberField L] (x : L), subInProof_4 c (fun l => (t l : L)) x m = 0 →
        IsIntegral ℤ (V * subInProof_4 c (fun l => (t l : L)) x a) ∧
        house (V * subInProof_4 c (fun l => (t l : L)) x a) ≤
          Real.exp (subringInProof_150 (Fintype.card ι) k g m.natDegree a.natDegree subringInProof_5 genSubgroupEquiv * J) := by
  have hD : 0 < (∏ l, (t l).den) ^ (g * (a.natDegree + 1)) :=
    pow_pos (Finset.prod_pos fun l _ => (t l).den_pos) _
  refine ⟨(∏ l, (t l).den) ^ (g * (a.natDegree + 1)), hD, ?_, fun L _ _ x hx => ?_⟩
  · have hE1 : 1 ≤ Real.exp J := Real.one_le_exp (by linarith)
    have hpos : (0 : ℝ) < (((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : ℝ) := by exact_mod_cast hD
    have hV : (((∏ l, (t l).den) ^ (g * (a.natDegree + 1)) : ℕ) : ℝ) ≤
        Real.exp J ^ subringInProof_150 (Fintype.card ι) k g m.natDegree a.natDegree subringInProof_5 genSubgroupEquiv :=
      (denLeExp_3 t k g a.natDegree J ht).trans (pow_le_pow_right₀ hE1 (Nat.le_add_right _ _))
    calc Real.log _ ≤ Real.log (Real.exp J ^ subringInProof_150 (Fintype.card ι) k g m.natDegree a.natDegree subringInProof_5 genSubgroupEquiv) :=
          Real.log_le_log hpos hV
      _ = _ := by rw [Real.log_pow, Real.log_exp]
  · refine ⟨isIntegralGt_2 m a g hm hgm hga c t x hx, ?_⟩
    rw [Real.exp_nat_mul]
    exact houseLeB_7 (by positivity)
      fun φ => denLeExp_2 m a k g subringInProof_5 genSubgroupEquiv hm hgm hga hValuationIdentity_2 hIsRatBound J c t hJImpl hc ht x hx φ

theorem coeffLeRange_4 {σ : Type} (p : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    (p.coeff i).totalDegree ≤ (Finset.range (p.natDegree + 1)).sup fun j => (p.coeff j).totalDegree := by
  by_cases h : i ≤ p.natDegree
  · exact Finset.le_sup (f := fun j => (p.coeff j).totalDegree) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

theorem coeffLeRange {σ : Type} (p : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    l1InProof (p.coeff i) ≤ ∑ j ∈ Finset.range (p.natDegree + 1), l1InProof (p.coeff j) := by
  by_cases h : i ≤ p.natDegree
  · exact Finset.single_le_sum (f := fun j => l1InProof (p.coeff j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [l1InProof]

theorem subringCard_6 : MvPolynomialMonicCondition_4 := by
  intro γ ι _ _ m a k hm
  exact ⟨subringInProof_150 (Fintype.card ι) k
      (((Finset.range (m.natDegree + 1)).sup fun j => (m.coeff j).totalDegree) ⊔
        (Finset.range (a.natDegree + 1)).sup fun j => (a.coeff j).totalDegree)
      m.natDegree a.natDegree (∑ j ∈ Finset.range (m.natDegree + 1), l1InProof (m.coeff j))
      (∑ j ∈ Finset.range (a.natDegree + 1), l1InProof (a.coeff j)),
    fun J c t hJImpl hc ht => logEqIsIntegral γ ι m a k _ _ _ hm
      (fun i => (coeffLeRange_4 m i).trans le_sup_left)
      (fun i => (coeffLeRange_4 a i).trans le_sup_right)
      (coeffLeRange m) (coeffLeRange a) J c t hJImpl hc ht⟩

end Arithmetic.WittVectorMethod.Loc
