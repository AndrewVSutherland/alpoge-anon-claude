import P.ExplicitAbelianVarieties.ThetaConstants.IsOfFinOrderMvPowerSeries
import P.ExplicitAbelianVarieties.ThetaConstants.ReducedImOfRealMul

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixCarrier g}

private theorem prodLeExp_2 (h : (Ω.map im).PosDef) (b : FinInProof (Fin g))
    (m : List (Fin g)) (ρ : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ z : Fin g →
      ℂ, ‖z‖ ≤ ρ → ∀ l,
      ‖(m.map (mvPolynomialPolynomial_4 b l)).prod * (expInProof_3 (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ z)) * term W b l)‖ ≤ K * Real.exp
        (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨ε, hε, K, hK⟩ := expBound_24 h b (m.length + Real.pi * (2 * ρ))
  obtain ⟨K', hK'⟩ := inrBound_2 b m
  refine ⟨ε, hε, |K'| * Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * K, fun W hW z hz l => ?_⟩
  have h1 : ‖mvPolynomialPolynomial_4 b l ⬝ᵥ z‖ ≤ ρ * ∑ i, (|b.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, add_comm]
    exact mul_le_mul ((norm_le_pi_norm z i).trans hz) ((norm_add_le _ _).trans (by
      simp)) (norm_nonneg _)
      ((norm_nonneg z).trans hz)
  have h2 : ‖expInProof_3 (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ z))‖ ≤
      Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * Real.exp (Real.pi * (2 * ρ) * ∑ i,
        |(l i : ℝ)|) := by
    rw [← Real.exp_add, expIdentity_25, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_neg]
    gcongr
    refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, mul_assoc, Complex.norm_two]
    gcongr
  have h3 := (hK' l).trans (mul_le_mul_of_nonneg_right (le_abs_self K') (Real.exp_pos _).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK W hW l) (by positivity))
  rw [norm_mul, norm_mul, add_mul, Real.exp_add]
  exact (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by
    positivity)).trans_eq
    (by ring)

private theorem rootIffIdentity_2 (z : Fin g → ℂ) (b : FactorialCarrier (Fin g) M) :
    expInProof_2 M Ω z b =
    phaseInProof_2 b * ∑' l, expInProof_3 (2 * (mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ z)) * term Ω
      (explicitBounds_4 b) l := by
  rw [expInProof_2, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = mvPolynomialPolynomial_4 (explicitBounds_4 b) l := by
    funext j; simp [mvPolynomialPolynomial_4, explicitBounds_4]
  have e' : 2 * (mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ fun j =>
    z j + ((b.2 j : ℕ) : ℂ) / M) = explicitBounds_5 (explicitBounds_4 b).1 ⬝ᵥ explicitBounds_5
      (explicitBounds_4 b).2 +
      2 * (mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ z) + (fun i =>
        2 * (l i : ℂ) + (explicitBounds_4 b).1 i) ⬝ᵥ explicitBounds_5 (explicitBounds_4 b).2 := by
    simp only [dotProduct, mvPolynomialPolynomial_4, explicitBounds_5, explicitBounds_4, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [e]
  rw [phaseInProof_2, term, ← expIdentity_4, ← expIdentity_4, expInProof_3]
  congr 1
  linear_combination Real.pi * I * e'

private theorem hasDerivAtGtTerm_3 (h : (Ω.map im).PosDef) (D : Matrix (Fin g) (Fin g) ℂ)
    (z w : Fin g → ℂ)
    (b : FactorialCarrier (Fin g) M) : HasDerivAt (fun s : ℂ => expInProof_2 M (Ω + s • D) (z + s • w) b)
      (phaseInProof_2 b * (Real.pi * I * ∑' l,
        (mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ D *ᵥ mvPolynomialPolynomial_4 (explicitBounds_4 b) l + 2 *
        (mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ w)) *
        (expInProof_3 (2 * (mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ z)) * term Ω (explicitBounds_4 b) l)))
          0 := by
  obtain ⟨ε, hε, K, hK⟩ := prodLeExp_2 h (explicitBounds_4 b) [] (‖z‖ + ‖w‖)
  have e (s : ℂ) (l) :
    expInProof_3 (2 * (mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ (z + s • w))) * term (Ω + s • D)
    (explicitBounds_4 b) l =
      expInProof_3 (s * (mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ D *ᵥ mvPolynomialPolynomial_4 (explicitBounds_4 b) l + 2 *
        (mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ w))) *
        (expInProof_3 (2 * (mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ z)) * term Ω
          (explicitBounds_4 b) l) := by
    simp only [term, ← expIdentity_4, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : Fin g × Fin g, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [rootIffIdentity_2, e]
  refine (hasDerivAtGtSum_4 (lt_min one_pos (div_pos hε h0))
    (expGt_3.mul_left K) fun l s hs => ?_).const_mul _
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ h0] at hs
  rw [← e]
  simpa only [List.map_nil, List.prod_nil, one_mul] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : Fin g × Fin g => ‖D p.1 p.2‖) (fun _ _ =>
      norm_nonneg _)
      (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.2.le) (z + s • w)
    ((norm_add_le _ _).trans (by
      rw [norm_smul]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg w) hs.1.le) _)) l

private theorem derivEqInr (h : (Ω.map im).PosDef) (z : Fin g →
    ℂ) (b : FactorialCarrier (Fin g) M) (e : Bool)
    (p : arithmeticAbelianHeights g) :
      deriv (fun s : ℂ => expInProof_2 M (Ω + s • matrixInProof_67 p) z b) 0 / (2 * Real.pi * I) =
      phaseInProof_2 b * inlInrTerm e Ω z (explicitBounds_4 b) (.inr p) := by
  have form (x : Fin g → ℂ) : x ⬝ᵥ matrixInProof_67 p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
    simp [matrixInProof_67, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := (hasDerivAtGtTerm_3 h (matrixInProof_67 p) z 0 b).deriv
  simp only [form, smul_zero, add_zero, dotProduct_zero, mul_zero, mul_assoc (2 : ℂ),
    tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h1, inlInrTerm, inlInr_13]
  field_simp

theorem summableGtTerm_2 (h : (Ω.map im).PosDef) (e : Bool) (z : Fin g →
    ℂ) (b : FinInProof (Fin g)) (t : IsRightCarrier g) :
    Summable fun l =>
      ‖inlInr_13 e (mvPolynomialPolynomial_4 b l) t * (expInProof_3 (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ z)) * term Ω b l)‖ := by
  have key (m : List (Fin g)) :
      Summable fun l =>
        ‖(m.map (mvPolynomialPolynomial_4 b l)).prod * (expInProof_3 (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ z)) * term Ω b l)‖ := by
    obtain ⟨ε, hε, K, hK⟩ := prodLeExp_2 h b m ‖z‖
    exact (expGt_3.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      (hK Ω (fun _ _ => by simpa using hε.le) z le_rfl)
  rcases t with (e' | j) | p
  · by_cases q : e' = e
    · simpa only [inlInr_13, ite_eq_left q, List.map_nil, List.prod_nil] using key []
    · simpa only [inlInr_13, ite_eq_right q, zero_mul, norm_zero] using summable_zero
  · cases e
    · simp [inlInr_13]
    · simpa [inlInr_13] using key [j]
  · simpa [inlInr_13] using key [p.1.1, p.1.2]

theorem addEqExp_13 (e : Bool) (z : Fin g → ℂ) (b : FinInProof (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    inlInrTerm e Ω z (b + explicitBounds_2 l) = expInProof_3 ((l.1 ⬝ᵥ l.2 : ℤ) + explicitBounds b
      (explicitBounds_2 l)) • inlInrTerm e Ω z b := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul, inlInrTerm, inlInrTerm, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    inlInr_13 e (mvPolynomialPolynomial_4 b n) t * (expInProof_3 (2 * (mvPolynomialPolynomial_4 b n ⬝ᵥ z)) * term Ω b n)),
      ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : mvPolynomialPolynomial_4 (b + explicitBounds_2 l) n = mvPolynomialPolynomial_4 b (n + l.1) := by
    funext i; simp [mvPolynomialPolynomial_4, explicitBounds_2]; ring
  have e₂ : (fun i => 2 * (n i : ℂ) + (b + explicitBounds_2 l).1 i) ⬝ᵥ explicitBounds_5
    (b + explicitBounds_2 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + explicitBounds b (explicitBounds_2 l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + b.1 i) ⬝ᵥ explicitBounds_5 b.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, explicitBounds, explicitBounds_5, explicitBounds_2, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e₁, e₂, ← add_assoc, expIdentity_4 _ (2 * _),
    expEqOne_3, mul_one,
    add_left_comm, expIdentity_4]
  ring

theorem inlIdentity_12 (h : IsSymmPosDefCondition P.1) (b : FactorialCarrier (Fin g) M) :
    inlIsRight M P (.inl b) = phaseInProof_2 b • inlInrTerm false P.1 0 (explicitBounds_4 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [inlIsRight, elimInProof_22, inlInrTerm, inlInr_13, expInProof, rootIffIdentity_2]
  · simp [inlIsRight, elimInProof_22, inlInrTerm, inlInr_13]
  · exact derivEqInr h.2 0 b false p

theorem inrIdentity_4 (h : IsSymmPosDefCondition P.1) (b : FactorialCarrier (Fin g) M) :
    inlIsRight M P (.inr b) = phaseInProof_2 b • inlInrTerm true P.1 P.2 (explicitBounds_4 b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [inlIsRight, elimInProof_22, inlInrTerm, inlInr_13, rootIffIdentity_2]
  · have h1 := (hasDerivAtGtTerm_3 h.2 0 P.2 (Pi.single j 1) b).deriv
    simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, dotProduct_single,
      mul_one,
      mul_assoc (2 : ℂ), tsum_mul_left, ← Pi.single_smul', smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [inlIsRight, elimInProof_22, Sum.elim_inr, h1, inlInrTerm, inlInr_13, ite_true]
    field_simp
  · exact derivEqInr h.2 P.2 b true p

theorem hasDerivAtGtInr (h : IsSymmPosDefCondition P.1) (b : FactorialCarrier (Fin g) M) (w : Fin g →
    ℂ) :
    HasDerivAt (fun t : ℂ => expInProof_2 M P.1 (P.2 + t • w) b)
      (2 * Real.pi * I * ∑ j, inlIsRight M P (.inr b) (.inl (.inr j)) * w j) 0 := by
  have h1 := hasDerivAtGtTerm_3 h.2 0 P.2 w b
  simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, mul_assoc (2 : ℂ),
    tsum_mul_left] at h1
  convert h1 using 1
  have h2 := hasSum_sum (s := Finset.univ) fun j _ =>
    (summableGtTerm_2 h.2 true P.2 (explicitBounds_4 b)
      (.inl (.inr j))).of_norm.hasSum.mul_right (w j)
  have h3 : ∑' l,
    mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ w *
    (expInProof_3 (2 * (mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ P.2)) * term P.1 (explicitBounds_4 b) l) =
      ∑ j, inlInrTerm true P.1 P.2 (explicitBounds_4 b) (.inl (.inr j)) * w j := by
    refine Eq.trans (tsum_congr fun l => ?_) h2.tsum_eq
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [inlInr_13, ite_true]; ring
  simp only [h3, inrIdentity_4 h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Arithmetic.AbelianHeights QExpansionSystems

variable {g M : ℕ}

private noncomputable def finsuppEquivFunOnFinite_6 (k : ℤ) (v : Fin g → ℤ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (kindInProof v) fun i => (v i + k).natAbs ^ 2)

private theorem natAbsLeDegree (k : ℤ) (v : Fin g → ℤ) (i : Fin g) :
    (v i).natAbs ≤ (finsuppEquivFunOnFinite_6 k v).degree := by
  refine le_trans ?_ (Finsupp.le_degree (.inl s(i, i)) _)
  change _ ≤ (v i + v i).natAbs ^ 2
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

private theorem termEqAdd (e : Bool) (b : FactorialCarrier (Fin g) M) {l v : Fin g → ℤ}
    (h : ∀ i, M * mvPolynomialPolynomial_4 (explicitBounds_4 b) l i = v i) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) :
    (if e then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) *
      (expInProof_3 (2 * (mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ if e then (matrixCarrier M ξ).2 else 0)) *
        term (matrixCarrier M ξ).1 (explicitBounds_4 b) l) =
      expInProof_3 ((fun i => 2 * (l i : ℂ) + (explicitBounds_4 b).1 i) ⬝ᵥ explicitBounds_5
        (explicitBounds_4 b).2) *
        expInProof_13 (finsuppEquivFunOnFinite_6 (if e then M else 0) v) ξ := by
  have h1 : ∀ k : ℤ, ∑ s, finsuppEquivFunOnFinite_6 k v s * ξ s =
      mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ matrixInProof_94 M (ξ ∘ .inl) *ᵥ mvPolynomialPolynomial_4
        (explicitBounds_4 b) l + ∑ i, (v i + k) ^ 2 * ξ (.inr i) := fun k => by
    rw [Fintype.sum_sum_type, sumIdentity_67 h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    change (((v i + k).natAbs ^ 2 : ℕ) : ℂ) * _ = _
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
    push_cast
    rfl
  have h2 : mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ (matrixCarrier M ξ).1 *ᵥ mvPolynomialPolynomial_4
    (explicitBounds_4 b) l =
      mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ matrixInProof_94 M (ξ ∘ .inl) *ᵥ mvPolynomialPolynomial_4
        (explicitBounds_4 b) l + ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) := by
    simp only [matrixCarrier, add_mulVec, dotProduct_add, ← h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_diagonal]
    ring
  rw [term, h2, expInProof_13, expInProof_13, h1]
  cases e with
  | false =>
    simp only [expInProof_3, Bool.false_eq_true, ite_false, dotProduct_zero, ← exp_add, Int.cast_zero,
      one_mul]
    congr 1
    simp only [add_zero]
    ring
  | true =>
    have h3 : ∑ i, (v i + M : ℂ) ^ 2 * ξ (.inr i) = ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) +
        2 * (mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ (matrixCarrier M ξ).2) + ∑ s,
          finsuppEquivFunOnFinite_2 g M s * ξ s := by
      simp only [Fintype.sum_sum_type, finsuppEquivFunOnFinite_2, matrixCarrier, dotProduct, ← h,
        Finset.mul_sum,
        Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero,
          zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib, Nat.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [expInProof_3, ite_true, ← exp_add, Int.cast_natCast, h3]
    congr 1
    ring

private theorem addGtMul_7 (e : Bool) (b : FactorialCarrier (Fin g) M) (t : IsRightCarrier g)
    {c : ℂ} {A : ℕ}
    {p : (Fin g → ℤ) → ℤ} (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * inlInr_13 e x t = p v) :
    DegreeMvPowerSeriesCondition {ξ | IsSymmPosDefCondition (matrixCarrier M ξ).1} (A + 2 * g) fun ξ =>
      (if e then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) *
        (c * inlInrTerm e (matrixCarrier M ξ).1 (if e then (matrixCarrier M ξ).2 else 0)
          (explicitBounds_4 b) t) := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have hvImpl : ∀ l i, (M : ℂ) * mvPolynomialPolynomial_4 (explicitBounds_4 b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [mvPolynomialPolynomial_4, explicitBounds_4, v]
    push_cast
    field_simp
  have htermImpl : ∀ ξ l,
    p (v l) * expInProof_3 ((fun i => 2 * (l i : ℂ) + (explicitBounds_4 b).1 i) ⬝ᵥ explicitBounds_5
    (explicitBounds_4 b).2) *
      expInProof_13 (finsuppEquivFunOnFinite_6 (if e then M else 0) (v l)) ξ =
      (if e then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) *
        (c * (inlInr_13 e (mvPolynomialPolynomial_4 (explicitBounds_4 b) l) t *
        (expInProof_3 (2 * (mvPolynomialPolynomial_4 (explicitBounds_4 b) l ⬝ᵥ if e then (matrixCarrier M ξ).2 else 0)) *
          term (matrixCarrier M ξ).1 (explicitBounds_4 b) l))) := fun ξ l => by
    rw [mul_assoc, ← termEqAdd e b (hvImpl l), ← hw _ _ (hvImpl l)]
    ring
  simp only [inlInrTerm, ← tsum_mul_left, ← htermImpl]
  refine addGtSum (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((MultisetCardCondition.natAbsMvPolynomial (p (v l))).mul (.mvPowerSeries_13 (isOfFinOrderPhase b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (natAbsLeDegree _ (v l)))
  · obtain ⟨s, hs, hl⟩ := lMemS b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ natAbsLeDegree _ (v l) i⟩
  · simp only [htermImpl]
    exact ((summableGtTerm_2 hξ.2 e _ (explicitBounds_4 b) t).of_norm.mul_left _).mul_left
      _

private theorem PhaseSurjectiveRelBoundPhaseData.addGtIsRight (hM : M ≠ 0) (s : PhaseSurjectiveRelBoundPhaseData g M)
    (r : IsRightCarrier_2 g M)
    (t : IsRightCarrier g) {c : ℂ} {A : ℕ} {p : (Fin g → ℤ) → ℤ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) →
      c * inlInr_13 r.isRight x t = p v) :
    DegreeMvPowerSeriesCondition {ξ | IsSymmPosDefCondition (matrixCarrier M ξ).1} (A + 2 * g) fun ξ =>
      (if r.isRight then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) *
        (c * s.mvPolynomialIffEval (matrixCarrier M ξ) r t) := by
  have h1 : IsOfFinOrder (s.phase r) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.powEqOne r⟩
  have h2 (b : FactorialCarrier (Fin g) M) : IsOfFinOrder (phaseInProof_2 b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, powEqOne_2 b⟩
  cases r with
  | inl b =>
    refine (((addGtMul_7 false (s.left b) t hp hw).mulGt_2 (h2 (s.left b))).mulGt_2
      h1).congr
      fun ξ hξ => ?_
    simp only [mvPolynomialIffEval, Sum.map_inl, inlIdentity_12 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl,
      Bool.false_eq_true,
      ite_false]
    ring
  | inr b =>
    refine (((addGtMul_7 true (s.right b) t hp hw).mulGt_2 (h2 (s.right b))).mulGt_2
      h1).congr
      fun ξ hξ => ?_
    simp only [mvPolynomialIffEval, Sum.map_inr, inrIdentity_4 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr,
      ite_true]
    ring

theorem PhaseSurjectiveRelBoundPhaseData.mulGtIsRight (hM : M ≠ 0) (s : PhaseSurjectiveRelBoundPhaseData g M)
    (r : IsRightCarrier_2 g M) (e : Bool) :
    DegreeMvPowerSeriesCondition {ξ | IsSymmPosDefCondition (matrixCarrier M ξ).1} (2 * g) fun ξ =>
      (if r.isRight then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) * s.mvPolynomialIffEval (matrixCarrier M ξ) r
        (.inl (.inl e)) := by
  have key := s.addGtIsRight hM r (.inl (.inl e)) (c := 1) (A := 0) (p := fun _ =>
    if e = r.isRight then 1 else 0)
    (fun _ _ _ => by split_ifs <;> simp) fun _ _ _ => by simp [inlInr_13]
  simpa only [one_mul, zero_add] using key

private theorem PhaseSurjectiveRelBoundPhaseData.powGtIsRight (hM : M ≠ 0) (s : PhaseSurjectiveRelBoundPhaseData g M)
    (r : IsRightCarrier_2 g M)
    (t : IsRightCarrier g) :
      DegreeMvPowerSeriesCondition {ξ | IsSymmPosDefCondition (matrixCarrier M ξ).1} (M ^ 2 + M + 2 + 2 * g) fun ξ =>
      (if r.isRight then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) *
        (M ^ 2 * s.mvPolynomialIffEval (matrixCarrier M ξ) r t) := by
  rcases t with (e | j) | q
  · refine (s.addGtIsRight hM r _ (A := M ^ 2) (p := fun _ => if e = r.isRight then M ^ 2 else 0)
      (fun _ n _ => ?_) fun _ _ _ => by simp [inlInr_13]).mono (by omega)
    split_ifs
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self (by omega)).le
    · exact Nat.zero_le _
  · refine (s.addGtIsRight hM r _ (A := M + 1) (p := fun v => if r.isRight then M * v j else 0)
      (fun v n h => ?_) fun v x h => ?_).mono (by omega)
    · split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
        exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le ((h j).trans (Nat.le_add_right _ _))
      · exact Nat.zero_le _
    · simp only [inlInr_13]
      split_ifs
      · rw [Int.cast_mul, ← h, Int.cast_natCast]
        ring
      · simp
  · refine (s.addGtIsRight hM r _ (A := 2) (p := fun v => v q.1.1 * v q.1.2) (fun v n h => ?_)
      fun v x h => ?_).mono (by omega)
    · rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul ((h _).trans (Nat.le_add_right _ _)) ((h _).trans (Nat.le_add_right _ _))
    · simp only [inlInr_13, Int.cast_mul, ← h]
      ring

theorem PhaseSurjectiveRelBoundPhaseData.cardGtUniv (hM : M ≠ 0) (s : PhaseSurjectiveRelBoundPhaseData g M) {ι : Type}
    [Fintype ι]
    [DecidableEq ι] (f : ι → IsRightCarrier_2 g M) (u : ι → IsRightCarrier g) :
    DegreeMvPowerSeriesCondition {ξ | IsSymmPosDefCondition (matrixCarrier M ξ).1}
      (4 * (Fintype.card ι * (M ^ 2 + M + 2 + 2 * g +
      Fintype.card (Sym2 (Fin g) ⊕ Fin g)) + (Fintype.card ι).factorial + Fintype.card
        (Sym2 (Fin g) ⊕ Fin g))) fun ξ =>
      expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ ^ (4 * (Finset.univ.filter fun i =>
        (f i).isRight).card) *
        ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j =>
          s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j)).det ^ 4) := by
  have hdetImpl := DegreeMvPowerSeriesCondition.det (F := fun ξ => of fun i j =>
    (if (f i).isRight then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ
    else 1) * (M ^ 2 * s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j))) fun i j =>
      s.powGtIsRight hM (f i) (u j)
  refine (hdetImpl.pow 4).congr fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j =>
    (M : ℂ) ^ 2 * s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end ExplicitAbelianVarieties

end
