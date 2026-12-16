import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.FinsuppEquivFunOnFinite
import P.EffectiveAbelianVarieties.ThetaNullHeights.DetEqMvPolynomial

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixCarrier g}

private theorem prodLeExp_2 (h : (Ω.map im).PosDef) (b : V (Fin g)) (m : List (Fin g)) (ρ : ℝ) :
    ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ z : Fin g → ℂ, ‖z‖ ≤ ρ → ∀ l,
      ‖(m.map (mvPolynomialPolynomial_4 b l)).prod * (ex (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ z)) * term W b l)‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨ε, hε, K, hK⟩ := expBound_24 h b (m.length + Real.pi * (2 * ρ))
  obtain ⟨K', hK'⟩ := inrBound_2 b m
  refine ⟨ε, hε, |K'| * Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * K, fun W hW z hz l => ?_⟩
  have h1 : ‖mvPolynomialPolynomial_4 b l ⬝ᵥ z‖ ≤ ρ * ∑ i, (|b.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm, add_comm]
    exact mul_le_mul ((norm_le_pi_norm z i).trans hz) ((norm_add_le _ _).trans (by simp)) (norm_nonneg _)
      ((norm_nonneg z).trans hz)
  have h2 : ‖ex (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ z))‖ ≤
      Real.exp (Real.pi * (2 * ρ) * ∑ i, |b.1 i|) * Real.exp (Real.pi * (2 * ρ) * ∑ i, |(l i : ℝ)|) := by
    rw [← Real.exp_add, normEqExp_2, ← mul_add, ← Finset.sum_add_distrib, mul_assoc, ← mul_neg]
    gcongr
    refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, mul_assoc, Complex.norm_two]
    gcongr
  have h3 := (hK' l).trans (mul_le_mul_of_nonneg_right (le_abs_self K') (Real.exp_pos _).le)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK W hW l) (by positivity))
  rw [norm_mul, norm_mul, add_mul, Real.exp_add]
  exact (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (by positivity)).trans_eq
    (by ring)

private theorem rootIffIdentity_2 (z : Fin g → ℂ) (b : toLexInProof (Fin g) M) : expInProof_2 M Ω z b =
    phaseInProof_2 b * ∑' l, ex (2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ z)) * term Ω (mvPolynomialEqAeval b) l := by
  rw [expInProof_2, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l := by
    funext j; simp [mvPolynomialPolynomial_4, mvPolynomialEqAeval]
  have e' : 2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ fun j => z j + ((b.2 j : ℕ) : ℂ) / M) = ofRealIdentity (mvPolynomialEqAeval b).1 ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval b).2 +
      2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ z) + (fun i => 2 * (l i : ℂ) + (mvPolynomialEqAeval b).1 i) ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval b).2 := by
    simp only [dotProduct, mvPolynomialPolynomial_4, ofRealIdentity, mvPolynomialEqAeval, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  simp only [e]
  rw [phaseInProof_2, term, ← addEqMul_2, ← addEqMul_2, ex]
  congr 1
  linear_combination Real.pi * I * e'

private theorem hasDerivAtGtTerm_3 (h : (Ω.map im).PosDef) (D : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ)
    (b : toLexInProof (Fin g) M) : HasDerivAt (fun s : ℂ => expInProof_2 M (Ω + s • D) (z + s • w) b)
      (phaseInProof_2 b * (Real.pi * I * ∑' l, (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ D *ᵥ mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l + 2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ w)) *
        (ex (2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ z)) * term Ω (mvPolynomialEqAeval b) l))) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := prodLeExp_2 h (mvPolynomialEqAeval b) [] (‖z‖ + ‖w‖)
  have e (s : ℂ) (l) : ex (2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ (z + s • w))) * term (Ω + s • D) (mvPolynomialEqAeval b) l =
      ex (s * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ D *ᵥ mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l + 2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ w))) *
        (ex (2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ z)) * term Ω (mvPolynomialEqAeval b) l) := by
    simp only [term, ← addEqMul_2, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    congr 1
    ring
  have h0 : 0 < ∑ p : Fin g × Fin g, ‖D p.1 p.2‖ + 1 := by positivity
  simp only [rootIffIdentity_2, e]
  refine (hasDerivAtGtSum_2 (lt_min one_pos (div_pos hε h0)) (expGt.mul_left K) fun l s hs => ?_).const_mul _
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ h0] at hs
  rw [← e]
  simpa only [List.map_nil, List.prod_nil, one_mul] using hK (Ω + s • D) (fun i j => by
    have := Finset.single_le_sum (f := fun p : Fin g × Fin g => ‖D p.1 p.2‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (i, j))
    rw [Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)).trans hs.2.le) (z + s • w)
    ((norm_add_le _ _).trans (by
      rw [norm_smul]
      exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg w) hs.1.le) _)) l

private theorem derivEqInr (h : (Ω.map im).PosDef) (z : Fin g → ℂ) (b : toLexInProof (Fin g) M) (e : Bool)
    (p : arithmeticAbelianHeights g) : deriv (fun s : ℂ => expInProof_2 M (Ω + s • matrixInProof_67 p) z b) 0 / (2 * Real.pi * I) =
      phaseInProof_2 b * inlInrTerm e Ω z (mvPolynomialEqAeval b) (.inr p) := by
  have form (x : Fin g → ℂ) : x ⬝ᵥ matrixInProof_67 p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := by
    simp [matrixInProof_67, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := (hasDerivAtGtTerm_3 h (matrixInProof_67 p) z 0 b).deriv
  simp only [form, smul_zero, add_zero, dotProduct_zero, mul_zero, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [h1, inlInrTerm, inlInr_13]
  field_simp

theorem summableGtTerm_2 (h : (Ω.map im).PosDef) (e : Bool) (z : Fin g → ℂ) (b : V (Fin g)) (t : IsRightCarrier g) :
    Summable fun l => ‖inlInr_13 e (mvPolynomialPolynomial_4 b l) t * (ex (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ z)) * term Ω b l)‖ := by
  have key (m : List (Fin g)) :
      Summable fun l => ‖(m.map (mvPolynomialPolynomial_4 b l)).prod * (ex (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ z)) * term Ω b l)‖ := by
    obtain ⟨ε, hε, K, hK⟩ := prodLeExp_2 h b m ‖z‖
    exact (expGt.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _)
      (hK Ω (fun _ _ => by simpa using hε.le) z le_rfl)
  rcases t with (e' | j) | p
  · by_cases q : e' = e
    · simpa only [inlInr_13, ite_eq_left q, List.map_nil, List.prod_nil] using key []
    · simpa only [inlInr_13, ite_eq_right q, zero_mul, norm_zero] using summable_zero
  · cases e
    · simp [inlInr_13]
    · simpa [inlInr_13] using key [j]
  · simpa [inlInr_13] using key [p.1.1, p.1.2]

theorem addEqSym_6 (e : Bool) (z : Fin g → ℂ) (b : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    inlInrTerm e Ω z (b + weierstrassPIdentity l) = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym b (weierstrassPIdentity l)) • inlInrTerm e Ω z b := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul, inlInrTerm, inlInrTerm, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    inlInr_13 e (mvPolynomialPolynomial_4 b n) t * (ex (2 * (mvPolynomialPolynomial_4 b n ⬝ᵥ z)) * term Ω b n)), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e₁ : mvPolynomialPolynomial_4 (b + weierstrassPIdentity l) n = mvPolynomialPolynomial_4 b (n + l.1) := by
    funext i; simp [mvPolynomialPolynomial_4, weierstrassPIdentity]; ring
  have e₂ : (fun i => 2 * (n i : ℂ) + (b + weierstrassPIdentity l).1 i) ⬝ᵥ ofRealIdentity (b + weierstrassPIdentity l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym b (weierstrassPIdentity l)) + (fun i => 2 * ((n + l.1) i : ℂ) + b.1 i) ⬝ᵥ ofRealIdentity b.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, ofRealIdentity, weierstrassPIdentity, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e₁, e₂, ← add_assoc, addEqMul_2 _ (2 * _), mulEqOne_10, mul_one,
    add_left_comm, addEqMul_2]
  ring

theorem inlIdentity_12 (h : subringMvPolynomial P.1) (b : toLexInProof (Fin g) M) :
    inlIsRight M P (.inl b) = phaseInProof_2 b • inlInrTerm false P.1 0 (mvPolynomialEqAeval b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [inlIsRight, elimInProof_22, inlInrTerm, inlInr_13, expInProof, rootIffIdentity_2]
  · simp [inlIsRight, elimInProof_22, inlInrTerm, inlInr_13]
  · exact derivEqInr h.2 0 b false p

theorem inrIdentity_4 (h : subringMvPolynomial P.1) (b : toLexInProof (Fin g) M) :
    inlIsRight M P (.inr b) = phaseInProof_2 b • inlInrTerm true P.1 P.2 (mvPolynomialEqAeval b) := by
  funext t
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e | j) | p
  · cases e <;> simp [inlIsRight, elimInProof_22, inlInrTerm, inlInr_13, rootIffIdentity_2]
  · have h1 := (hasDerivAtGtTerm_3 h.2 0 P.2 (Pi.single j 1) b).deriv
    simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, dotProduct_single, mul_one,
      mul_assoc (2 : ℂ), tsum_mul_left, ← Pi.single_smul', smul_eq_mul] at h1
    have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [inlIsRight, elimInProof_22, Sum.elim_inr, h1, inlInrTerm, inlInr_13, ite_true]
    field_simp
  · exact derivEqInr h.2 P.2 b true p

theorem hasDerivAtGtInr (h : subringMvPolynomial P.1) (b : toLexInProof (Fin g) M) (w : Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => expInProof_2 M P.1 (P.2 + t • w) b)
      (2 * Real.pi * I * ∑ j, inlIsRight M P (.inr b) (.inl (.inr j)) * w j) 0 := by
  have h1 := hasDerivAtGtTerm_3 h.2 0 P.2 w b
  simp only [smul_zero, add_zero, zero_mulVec, dotProduct_zero, zero_add, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  convert h1 using 1
  have h2 := hasSum_sum (s := Finset.univ) fun j _ =>
    (summableGtTerm_2 h.2 true P.2 (mvPolynomialEqAeval b) (.inl (.inr j))).of_norm.hasSum.mul_right (w j)
  have h3 : ∑' l, mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ w * (ex (2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ P.2)) * term P.1 (mvPolynomialEqAeval b) l) =
      ∑ j, inlInrTerm true P.1 P.2 (mvPolynomialEqAeval b) (.inl (.inr j)) * w j := by
    refine Eq.trans (tsum_congr fun l => ?_) h2.tsum_eq
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [inlInr_13, ite_true]; ring
  simp only [h3, inrIdentity_4 h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

end ExplicitAbelianVarieties
