import P.MixedShimuraVarieties.JacobiForms.SurjectiveDenSubgroupCondition

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties

namespace ToBlocksFromBlocksTransposeNonsingTheory
variable {g : ℕ}

def boundedDegreeMvPolynomial_6 (v : idealMvPowerSeries_2 g → ℝ) : Fin g → ℂ := fun i => (v (.inl i) : ℂ)
def ofRealIdentity_2 (v : idealMvPowerSeries_2 g → ℝ) : Fin g → ℂ := fun i => (v (.inr i) : ℂ)

theorem matrixIdentity_381 (τ : Pt g) (v : idealMvPowerSeries_2 g → ℝ) : mapsToIdentity τ v = boundedDegreeMvPolynomial_6 v - τ *ᵥ ofRealIdentity_2 v := by
  funext i
  simp [mapsToIdentity, boundedDegreeMvPolynomial_6, ofRealIdentity_2, mulVec, dotProduct, fromCols, Fintype.sum_sum_type, one_apply, sub_eq_add_neg]

theorem inrFIffIdentity_2 (τ : Pt g) (v : idealMvPowerSeries_2 g → ℝ) : inrFIff τ v = ofRealIdentity_2 v ⬝ᵥ mapsToIdentity τ v := rfl

theorem mulVecDotProductGt_12 (τ : Pt g) (a : Fin g → ℝ) (i : Fin g) :
    ((τ *ᵥ fun j => (a j : ℂ)) i).re = (τ.map re *ᵥ a) i := by
  simp [mulVec, dotProduct, Complex.re_sum]

theorem mulVecDotProductGt_10 (τ : Pt g) (a : Fin g → ℝ) (i : Fin g) :
    ((τ *ᵥ fun j => (a j : ℂ)) i).im = (τ.map im *ᵥ a) i := by
  simp [mulVec, dotProduct, Complex.im_sum]

theorem isUnitDet_17 {τ : Pt g} (h : τ ∈ pNeEval g) : IsUnit (τ.map im).det :=
  isUnit_iff_ne_zero.2 h.2.det_pos.ne'

theorem surjectiveInProof_47 {τ : Pt g} (h : τ ∈ pNeEval g) : Function.Surjective (mapsToIdentity τ) := by
  intro z
  let a : Fin g → ℝ := -((τ.map im)⁻¹ *ᵥ fun i => (z i).im)
  let b : Fin g → ℝ := fun i => (z i).re + (τ.map re *ᵥ a) i
  have ha : τ.map im *ᵥ a = -fun i => (z i).im := by
    simp only [a, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (isUnitDet_17 h), one_mulVec]
  refine ⟨Sum.elim b a, ?_⟩
  funext i
  rw [matrixIdentity_381]
  have e : ofRealIdentity_2 (Sum.elim b a) = fun j => (a j : ℂ) := rfl
  apply Complex.ext
  · rw [Pi.sub_apply, sub_re, e, mulVecDotProductGt_12]
    simp [boundedDegreeMvPolynomial_6, b]
  · rw [Pi.sub_apply, sub_im, e, mulVecDotProductGt_10, ha]
    simp [boundedDegreeMvPolynomial_6]

theorem zModGt_8 (γ : matrixSymplecticGroup g ℤ) (v : idealMvPowerSeries_2 g → ℝ) :
    (fun i => ((toR (derivationInProof γ) *ᵥ v) i : ℂ)) = γ.map (Int.cast : ℤ → ℂ) *ᵥ fun i => (v i : ℂ) := by
  funext i
  simp [toR, derivationInProof, mulVec, dotProduct]

theorem castInProof_15 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = J (Fin g) ℂ := by
  simp [J, fromBlocks_map]
  ext i j
  by_cases h : i = j <;> simp [h, one_apply]

theorem mulIdentity_950 (γ : submoduleAddSubmonoid g) {A B C D : Pt g} (e : γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D) :
    Cᵀ * A - Aᵀ * C = 0 ∧ Cᵀ * B - Aᵀ * D = -1 ∧ Dᵀ * A - Bᵀ * C = 1 ∧ Dᵀ * B - Bᵀ * D = 0 := by
  have hspImpl : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := SymplecticGroup.mem_iff'.1 γ.2
  have h := congrArg (Int.castRingHom ℂ).mapMatrix hspImpl
  simp only [map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [transpose_map, e, castInProof_15, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1]; noncomm_ring
  · rw [← h2]; noncomm_ring
  · rw [← h3]; noncomm_ring
  · rw [← h4]; noncomm_ring

theorem arithmeticActionMembership_17 (h2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
  rw [(h2 g).1]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1

theorem isUnitDen_4 (h2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : IsUnit (den γ.1 τ).det :=
  isUnit_iff_ne_zero.2 (((h2 g).2.1 γ).2 τ h).1

theorem centerInvariant (h2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) :
    ((den γ.1 τ)⁻¹)ᵀ * fromCols (1 : Pt g) (-τ) =
      fromCols (1 : Pt g) (-arithmeticActionImpl γ.1 τ) * γ.1.map (Int.cast : ℤ → ℂ) := by
  have hd := isUnitDen_4 h2 γ h
  have hs : (arithmeticActionImpl γ.1 τ)ᵀ = arithmeticActionImpl γ.1 τ := (arithmeticActionMembership_17 h2 γ h).1
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D : Pt g, γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  obtain ⟨e1, e2, e3Impl, e4⟩ := mulIdentity_950 γ e
  have hden : den γ.1 τ = C * τ + D := by
    rw [den, e, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hact : arithmeticActionImpl γ.1 τ * den γ.1 τ = A * τ + B := by
    rw [arithmeticActionImpl, e, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, nonsing_inv_mul_cancel_right _ _ hd]
  rw [e]
  generalize arithmeticActionImpl γ.1 τ = t at hs hact ⊢
  generalize den γ.1 τ = d at hd hden hact ⊢
  subst hden
  have hτ : τᵀ = τ := h.1
  have hdt : IsUnit (C * τ + D)ᵀ.det := by rwa [det_transpose]
  have k1Impl : (C * τ + D)ᵀ * t = (A * τ + B)ᵀ := by rw [← hact, transpose_mul, hs]
  have q1Impl : (C * τ + D)ᵀ * (A - t * C) = 1 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, k1Impl, transpose_add, transpose_add, transpose_mul, transpose_mul]
    calc _ = τᵀ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C) := by noncomm_ring
      _ = 1 := by rw [e1, e3Impl]; simp
  have q2Impl : (C * τ + D)ᵀ * (B - t * D) = -τ := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, k1Impl, transpose_add, transpose_add, transpose_mul, transpose_mul]
    calc _ = τᵀ * (Cᵀ * B - Aᵀ * D) + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
      _ = -τ := by rw [e2, e4, hτ]; simp
  rw [fromCols_mul_fromBlocks, mul_fromCols, transpose_nonsing_inv]
  congr 1
  · rw [Matrix.mul_one, inv_eq_right_inv q1Impl]; noncomm_ring
  · rw [← q2Impl, ← Matrix.mul_assoc, nonsing_inv_mul _ hdt, Matrix.one_mul]; noncomm_ring

theorem denSubgroupEqArithmeticAction (h2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) (v : idealMvPowerSeries_2 g → ℝ) :
    denSubgroup γ.1 τ (mapsToIdentity τ v) = mapsToIdentity (arithmeticActionImpl γ.1 τ) (toR (derivationInProof γ.1) *ᵥ v) := by
  rw [denSubgroup, mapsToIdentity, mapsToIdentity, mulVec_mulVec, centerInvariant h2 γ h, ← mulVec_mulVec, ← zModGt_8]


theorem singleIdentity_9 (x y : ℂ) : eeImpl (x + y) = eeImpl x * eeImpl y := by
  rw [eeImpl, eeImpl, eeImpl, ← Complex.exp_add]; ring_nf

theorem oneIdentity_19 : eeImpl 0 = 1 := by simp [eeImpl]

theorem oneIdentity_127 (n : ℤ) : eeImpl n = 1 := by
  rw [eeImpl]; convert Complex.exp_int_mul_two_pi_mul_I n using 2; ring

theorem normEqExp_7 (w : ℂ) : ‖eeImpl w‖ = Real.exp (-2 * Real.pi * w.im) := by
  rw [eeImpl, Complex.norm_exp]; congr 1; simp [mul_re]

theorem eventuallyAllEventuallyAllFiniteGt (m : ℕ) (f : Pt g → (Fin g → ℂ) → ℂ) (τ : Pt g) (v : idealMvPowerSeries_2 g → ℝ) :
    f τ (mapsToIdentity τ v) = fIff m f τ v * eeImpl (m * inrFIff τ v) := by
  rw [fIff, mul_assoc, ← singleIdentity_9, neg_add_cancel, oneIdentity_19, mul_one]

theorem inrFIffArithmeticAction (h2 : TendstoFilterCondition) (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) (v : idealMvPowerSeries_2 g → ℝ) :
    inrFIff (arithmeticActionImpl γ.1 τ) (toR (derivationInProof γ.1) *ᵥ v) =
      mapsToIdentity τ v ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ mapsToIdentity τ v + inrFIff τ v := by
  have hd := isUnitDen_4 h2 γ h
  obtain ⟨A, B, C, D, e⟩ : ∃ A B C D : Pt g, γ.1.map (Int.cast : ℤ → ℂ) = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hden : den γ.1 τ = C * τ + D := by
    rw [den, e, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  have hA : ofRealIdentity_2 (toR (derivationInProof γ.1) *ᵥ v) = C *ᵥ boundedDegreeMvPolynomial_6 v + D *ᵥ ofRealIdentity_2 v := by
    funext j
    have := congrFun (zModGt_8 γ.1 v) (.inr j)
    rw [ofRealIdentity_2, this, e, fromBlocks_mulVec]
    rfl
  have hz : C *ᵥ boundedDegreeMvPolynomial_6 v + D *ᵥ ofRealIdentity_2 v = C *ᵥ mapsToIdentity τ v + den γ.1 τ *ᵥ ofRealIdentity_2 v := by
    rw [matrixIdentity_381, hden, mulVec_sub, add_mulVec, ← mulVec_mulVec]; abel
  rw [inrFIffIdentity_2, inrFIffIdentity_2, ← denSubgroupEqArithmeticAction h2 γ h, denSubgroup, hA, dotProduct_mulVec, vecMul_transpose, hz, mulVec_add,
    mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec, add_dotProduct, e, toBlocks_fromBlocks₂₁,
    dotProduct_comm (((den γ.1 τ)⁻¹ * C) *ᵥ mapsToIdentity τ v)]

theorem elimEqSub (v : idealMvPowerSeries_2 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    ofRealIdentity_2 (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) = ofRealIdentity_2 v - fun i => (a₀ i : ℂ) := by
  funext i; simp [ofRealIdentity_2, sub_eq_add_neg]

theorem elimEqAdd_9 (v : idealMvPowerSeries_2 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    boundedDegreeMvPolynomial_6 (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) = boundedDegreeMvPolynomial_6 v + fun i => (b₀ i : ℂ) := by
  funext i; simp [boundedDegreeMvPolynomial_6]

theorem elimEqAdd (τ : Pt g) (v : idealMvPowerSeries_2 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    mapsToIdentity τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) =
      mapsToIdentity τ v + τ *ᵥ (fun i => (a₀ i : ℂ)) + fun i => (b₀ i : ℂ) := by
  rw [matrixIdentity_381, matrixIdentity_381, elimEqSub, elimEqAdd_9, mulVec_sub]; abel

theorem inlIdentity_109 (l v : idealMvPowerSeries_2 g → ℝ) : l ⬝ᵥ J (Fin g) ℝ *ᵥ v =
    -((fun i => l (.inl i)) ⬝ᵥ fun i => v (.inr i)) + (fun i => l (.inr i)) ⬝ᵥ fun i => v (.inl i) := by
  rw [J, fromBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, Function.comp_def, Finset.sum_neg_distrib, neg_mulVec, one_mulVec]

theorem inrFIffEqElim {τ : Pt g} (hτ : τᵀ = τ) (m : ℕ) (v : idealMvPowerSeries_2 g → ℝ) (a₀ b₀ : Fin g → ℤ) :
    -((m : ℂ) * ((fun i => (a₀ i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a₀ i : ℂ)) + (2 : ℂ) • mapsToIdentity τ v))) +
      -((m : ℂ) * inrFIff τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ))) =
    (m : ℂ) * (((fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ) : ℂ) + -((m : ℂ) * inrFIff τ v) +
      ((m * ∑ i, a₀ i * b₀ i : ℤ) : ℂ) := by
  have hs : (fun i => (a₀ i : ℂ)) ⬝ᵥ (τ *ᵥ ofRealIdentity_2 v) = ofRealIdentity_2 v ⬝ᵥ (τ *ᵥ fun i => (a₀ i : ℂ)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ, dotProduct_comm]
  have hj : (((fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ) : ℂ) =
      -((fun i => (b₀ i : ℂ)) ⬝ᵥ ofRealIdentity_2 v) - (fun i => (a₀ i : ℂ)) ⬝ᵥ boundedDegreeMvPolynomial_6 v := by
    rw [inlIdentity_109]; simp [dotProduct, ofRealIdentity_2, boundedDegreeMvPolynomial_6, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hn : ((m * ∑ i, a₀ i * b₀ i : ℤ) : ℂ) = (m : ℂ) * ((fun i => (a₀ i : ℂ)) ⬝ᵥ fun i => (b₀ i : ℂ)) := by
    simp [dotProduct]
  rw [inrFIffIdentity_2, inrFIffIdentity_2, matrixIdentity_381, matrixIdentity_381, elimEqSub, elimEqAdd_9, hj, hn]
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
    dotProduct_smul, smul_eq_mul]
  linear_combination (m : ℂ) * hs - (m : ℂ) * dotProduct_comm (ofRealIdentity_2 v) (fun i => (b₀ i : ℂ))

theorem addEqMul_83 (m X Y F d : ℂ) : d * eeImpl (m * X) * F * eeImpl (-(m * (X + Y))) = d * (F * eeImpl (-(m * Y))) := by
  rw [show -(m * (X + Y)) = -(m * X) + -(m * Y) by ring, singleIdentity_9]
  have := singleIdentity_9 (m * X) (-(m * X))
  rw [add_neg_cancel, oneIdentity_19] at this
  linear_combination (-(d * F * eeImpl (-(m * Y)))) * this

theorem mulIdentity_1164 {P Q R S : ℂ} (F : ℂ) (n : ℤ) (h : P + Q = R + S + n) : eeImpl P * F * eeImpl Q = eeImpl R * (F * eeImpl S) := by
  have : eeImpl P * eeImpl Q = eeImpl R * eeImpl S := by rw [← singleIdentity_9, ← singleIdentity_9, h, singleIdentity_9 (R + S), oneIdentity_127, mul_one]
  linear_combination F * this

theorem mulIdentity_1464 {P Q R S : ℂ} (F : ℂ) (n : ℤ) (h : P + -Q = R + -S + n) : eeImpl R * F * eeImpl Q = eeImpl P * (F * eeImpl S) := by
  have : eeImpl R * eeImpl Q = eeImpl P * eeImpl S := by
    rw [← singleIdentity_9, ← singleIdentity_9, show P + S = R + Q + n by linear_combination h, singleIdentity_9 (R + Q), oneIdentity_127, mul_one]
  linear_combination F * this

theorem inrIdentity_41 (τ : Pt g) (v : idealMvPowerSeries_2 g → ℝ) :
    (fun i => (mapsToIdentity τ v i).im) = -(τ.map im *ᵥ fun j => v (.inr j)) := by
  funext i
  rw [matrixIdentity_381, Pi.sub_apply, sub_im, show ofRealIdentity_2 v = fun j => ((v (.inr j) : ℝ) : ℂ) from rfl, mulVecDotProductGt_10]
  simp [boundedDegreeMvPolynomial_6]

theorem inrFIffEqInr (τ : Pt g) (v : idealMvPowerSeries_2 g → ℝ) : (inrFIff τ v).im = (fun j => v (.inr j)) ⬝ᵥ fun i => (mapsToIdentity τ v i).im := by
  simp [inrFIffIdentity_2, ofRealIdentity_2, dotProduct, Complex.im_sum]

theorem inrFIffIdentity_4 {τ : Pt g} (h : τ ∈ pNeEval g) (v : idealMvPowerSeries_2 g → ℝ) :
    (fun i => (mapsToIdentity τ v i).im) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (fun i => (mapsToIdentity τ v i).im) = -(inrFIff τ v).im := by
  rw [inrFIffEqInr, inrIdentity_41, mulVec_neg, mulVec_mulVec, nonsing_inv_mul _ (isUnitDet_17 h), one_mulVec, neg_dotProduct,
    dotProduct_neg, neg_neg, dotProduct_neg, dotProduct_comm, neg_neg]

theorem arithmeticEqMvPolynomial (h2 : TendstoFilterCondition) (Γ : Subgroup (submoduleAddSubmonoid g)) (k m : ℕ) (f : Pt g → (Fin g → ℂ) → ℂ) :
    SubgroupDifferentiableOnMatrixFrom Γ k m f ↔ DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
      {p | Matrix.of p.1 ∈ pNeEval g} ∧ ArithmeticActionToRCondition Γ k m (fIff m f) := by
  constructor
  · intro hf
    refine ⟨hf.holo, fun γ hγ τ h v => ?_, fun τ h v l => ?_, fun γ c hc => ?_⟩
    · rw [fIff, fIff, ← denSubgroupEqArithmeticAction h2 γ h, hf.inv γ hγ τ h, inrFIffArithmeticAction h2 γ h v, addEqMul_83]
    · obtain ⟨a₀, b₀, rfl⟩ : ∃ a₀ b₀ : Fin g → ℤ, l = Sum.elim b₀ (-a₀) :=
        ⟨fun i => -l (.inr i), fun i => l (.inl i), by funext i; cases i <;> simp⟩
      rw [fIff, fIff, elimEqAdd, hf.normLeN τ h (mapsToIdentity τ v) a₀ b₀]
      exact mulIdentity_1164 _ _ (inrFIffEqElim h.1 m v a₀ b₀)
    · obtain ⟨C, hC⟩ := hf.bdd γ c hc
      refine ⟨C, fun τ h hp v => ?_⟩
      have hb := hC τ h hp (mapsToIdentity (arithmeticActionImpl γ.1 τ) v)
      rw [inrFIffIdentity_4 (arithmeticActionMembership_17 h2 γ h)] at hb
      rw [fIff, norm_mul, normEqExp_7]
      have e1 : (-((m : ℂ) * inrFIff (arithmeticActionImpl γ.1 τ) v)).im = -(m * (inrFIff (arithmeticActionImpl γ.1 τ) v).im) := by simp
      rw [e1]
      generalize (inrFIff (arithmeticActionImpl γ.1 τ) v).im = R at hb ⊢
      calc _ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m * -R) *
            Real.exp (-2 * Real.pi * -(m * R)) := mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
        _ = C * ‖(den γ.1 τ).det‖ ^ k := by
          rw [mul_assoc, ← Real.exp_add, show 2 * Real.pi * m * -R + -2 * Real.pi * -(m * R) = 0 by ring,
            Real.exp_zero, mul_one]
  · rintro ⟨hh, hi, he, hb⟩
    refine ⟨hh, fun γ hγ τ h z => ?_, fun τ h z a₀ b₀ => ?_, fun γ c hc => ?_⟩
    · obtain ⟨v, rfl⟩ := surjectiveInProof_47 h z
      rw [denSubgroupEqArithmeticAction h2 γ h v, eventuallyAllEventuallyAllFiniteGt m f (arithmeticActionImpl γ.1 τ) (toR (derivationInProof γ.1) *ᵥ v), hi γ hγ τ h v, eventuallyAllEventuallyAllFiniteGt m f τ v, inrFIffArithmeticAction h2 γ h v,
        mul_add, singleIdentity_9]
      ring
    · obtain ⟨v, rfl⟩ := surjectiveInProof_47 h z
      rw [← elimEqAdd τ v a₀ b₀, eventuallyAllEventuallyAllFiniteGt m f τ (v + fun i => ((Sum.elim b₀ (-a₀) i : ℤ) : ℝ)), he τ h v (Sum.elim b₀ (-a₀)),
        eventuallyAllEventuallyAllFiniteGt m f τ v]
      exact mulIdentity_1464 _ _ (inrFIffEqElim h.1 m v a₀ b₀)
    · obtain ⟨C, hC⟩ := hb γ c hc
      refine ⟨C, fun τ h hp z => ?_⟩
      obtain ⟨v, rfl⟩ := surjectiveInProof_47 (arithmeticActionMembership_17 h2 γ h) z
      have hvImpl := hC τ h hp v
      rw [inrFIffIdentity_4 (arithmeticActionMembership_17 h2 γ h), eventuallyAllEventuallyAllFiniteGt m f (arithmeticActionImpl γ.1 τ) v, norm_mul, normEqExp_7]
      have e1 : ((m : ℂ) * inrFIff (arithmeticActionImpl γ.1 τ) v).im = m * (inrFIff (arithmeticActionImpl γ.1 τ) v).im := by simp
      rw [e1]
      generalize (inrFIff (arithmeticActionImpl γ.1 τ) v).im = R
      refine (mul_le_mul_of_nonneg_right hvImpl (Real.exp_pos _).le).trans_eq ?_
      congr 2; ring

end ToBlocksFromBlocksTransposeNonsingTheory

theorem surjectiveInProof_11 (h2 : TendstoFilterCondition) : SurjectiveDenSubgroupCondition := fun _ =>
  ⟨fun _ h => ⟨ToBlocksFromBlocksTransposeNonsingTheory.surjectiveInProof_47 h, fun γ v => ToBlocksFromBlocksTransposeNonsingTheory.denSubgroupEqArithmeticAction h2 γ h v⟩, fun Γ k m f => ToBlocksFromBlocksTransposeNonsingTheory.arithmeticEqMvPolynomial h2 Γ k m f⟩

end OptimalSubvarieties.JacobiForms
