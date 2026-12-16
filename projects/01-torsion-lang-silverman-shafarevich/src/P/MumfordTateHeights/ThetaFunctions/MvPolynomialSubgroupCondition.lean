import Mathlib
import P.MumfordTateHeights.ThetaFunctions.DualAddSubgroup
set_option autoImplicit false

noncomputable section
namespace ThetaFunctions
open Matrix Complex

variable {ι : Type} [Fintype ι]

private lemma singleIdentity_9 (s t : ℝ) : eeImpl (s + t) = eeImpl s * eeImpl t := by
  unfold eeImpl; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma addIdentity_809 (t : ℝ) (k : ℤ) : eeImpl (t + k) = eeImpl t := by
  rw [singleIdentity_9]
  have : eeImpl k = 1 := by
    unfold eeImpl
    rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring
  rw [this, mul_one]

private lemma mulEqOne_103 (t : ℝ) : eeImpl (-t) * eeImpl t = 1 := by
  rw [← singleIdentity_9, neg_add_cancel]; unfold eeImpl; simp

private lemma subringIdentityIdentity_10 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    subringIdentity E (x + y) z = subringIdentity E x z + subringIdentity E y z := by
  simp [subringIdentity, add_dotProduct]

private lemma subringIdentityIdentity_15 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    subringIdentity E x (y + z) = subringIdentity E x y + subringIdentity E x z := by
  simp [subringIdentity, mulVec_add, dotProduct_add]

private lemma subringIdentityIdentity_218 (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    subringIdentity E (c • x) y = c * subringIdentity E x y := by
  simp [subringIdentity, smul_dotProduct]

private lemma subringIdentityIdentity_101 (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    subringIdentity E x (c • y) = c * subringIdentity E x y := by
  simp [subringIdentity, mulVec_smul, dotProduct_smul]

private lemma subringIdentityIdentity_9 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : subringIdentity E x y = -subringIdentity E y x := by
  unfold subringIdentity
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, ← transpose_map, hE,
    Matrix.map_neg _ (fun a => Int.cast_neg a), neg_mulVec, dotProduct_neg]

private lemma subringIdentityIdentity_84 (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    subringIdentity E (toSubmoduleInProof a) (toSubmoduleInProof b) = ((a ⬝ᵥ (E *ᵥ b) : ℤ) : ℝ) := by
  simp [subringIdentity, toSubmoduleInProof, dotProduct, mulVec]

private lemma toSubmoduleEqSubringIdentity_2 {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : subringInProof_7 E (toSubmoduleInProof a) θ = s • θ) (q : ι → ℝ) :
    θ (q + toSubmoduleInProof a) = s * eeImpl (-subringIdentity E (toSubmoduleInProof a) q / 2) * θ q := by
  have h := congrFun hs q
  simp only [subringInProof_7, Pi.smul_apply, smul_eq_mul] at h
  rw [neg_div]
  linear_combination eeImpl (-(subringIdentity E (toSubmoduleInProof a) q / 2)) * h - θ (q + toSubmoduleInProof a) * mulEqOne_103 (subringIdentity E (toSubmoduleInProof a) q / 2)

private lemma toSubmoduleEqSubringIdentity (hA : submoduleMatrix_10) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : intermediateFieldInProof E J θ) (μ : ι → ℤ) (p : ι → ℝ) :
    θ (p + (2 : ℝ) • toSubmoduleInProof μ) = eeImpl (-subringIdentity E (toSubmoduleInProof μ) p) * θ p := by
  have hT : subringInProof_7 E (toSubmoduleInProof μ) (subringInProof_7 E (toSubmoduleInProof μ) θ) = θ := by
    rcases hθ.mapsToIdentity μ with h | h <;> rw [h]
    · exact h
    · have : subringInProof_7 E (toSubmoduleInProof μ) (-θ) = -subringInProof_7 E (toSubmoduleInProof μ) θ := by funext x; simp [subringInProof_7]
      rw [this, h, neg_neg]
  have h1 := (hA ι E J).1 (toSubmoduleInProof μ) (toSubmoduleInProof μ) θ
  have h0 : subringIdentity E (toSubmoduleInProof μ) (toSubmoduleInProof μ) = 0 := by
    have := subringIdentityIdentity_9 hθ.mNePolynomial.equivPerm_3 (toSubmoduleInProof μ) (toSubmoduleInProof μ); linarith
  rw [hT, h0, zero_div, show eeImpl 0 = 1 by unfold eeImpl; simp, one_smul] at h1
  have h3 := congrFun h1 p
  simp only [subringInProof_7] at h3
  rw [subringIdentityIdentity_10, show (subringIdentity E (toSubmoduleInProof μ) p + subringIdentity E (toSubmoduleInProof μ) p) / 2 = subringIdentity E (toSubmoduleInProof μ) p by ring] at h3
  rw [two_smul, h3, ← mul_assoc, mulEqOne_103, one_mul]

omit [Fintype ι] in
private lemma redIdentity_9 (N : ℕ) (hN : 0 < N) (a : ι → ℤ) :
    ∃ c : ι → ℤ, ∀ i, (((polynomialIdentity N a i).val : ℕ) : ℤ) = a i + 2 * (N : ℤ) ^ 2 * c i := by
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  refine ⟨fun i => -(a i / (2 * (N : ℤ) ^ 2)), fun i => ?_⟩
  simp only [polynomialIdentity]
  rw [ZMod.val_intCast]
  push_cast
  linear_combination Int.emod_add_mul_ediv (a i) (2 * (N : ℤ) ^ 2)

private lemma subringIdentity_42 (hA : submoduleMatrix_10) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : intermediateFieldInProof E J θ) (N : ℕ) (hN : 0 < N) (a b caImpl cbImpl : ι → ℤ) :
    subringInProof_7 E (finrankIdentity N (a + (2 * (N : ℤ) ^ 2) • caImpl)) θ (finrankIdentity N (b + (2 * (N : ℤ) ^ 2) • cbImpl)) =
      subringInProof_7 E (finrankIdentity N a) θ (finrankIdentity N b) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hx : ∀ u c : ι → ℤ,
      finrankIdentity N (u + (2 * (N : ℤ) ^ 2) • c) = (N : ℝ)⁻¹ • toSubmoduleInProof u + (2 * N : ℝ) • toSubmoduleInProof c := by
    intro u c; funext i; simp [finrankIdentity, toSubmoduleInProof]; field_simp
  have hf : ∀ u : ι → ℤ, finrankIdentity N u = (N : ℝ)⁻¹ • toSubmoduleInProof u := by
    intro u; funext i; simp [finrankIdentity, toSubmoduleInProof, div_eq_inv_mul]
  set μ : ι → ℤ := fun i => N * (caImpl i + cbImpl i)
  have hμ : toSubmoduleInProof μ = (N : ℝ) • (toSubmoduleInProof caImpl + toSubmoduleInProof cbImpl) := by funext i; simp [μ, toSubmoduleInProof]
  have hargImpl : (N : ℝ)⁻¹ • toSubmoduleInProof b + (2 * N : ℝ) • toSubmoduleInProof cbImpl + ((N : ℝ)⁻¹ • toSubmoduleInProof a + (2 * N : ℝ) • toSubmoduleInProof caImpl)
      = ((N : ℝ)⁻¹ • toSubmoduleInProof b + (N : ℝ)⁻¹ • toSubmoduleInProof a) + (2 : ℝ) • toSubmoduleInProof μ := by
    rw [hμ]; funext i; simp; ring
  rw [hx, hx, hf, hf]
  simp only [subringInProof_7]
  rw [hargImpl, toSubmoduleEqSubringIdentity hA hθ, ← mul_assoc]
  congr 1
  conv_rhs => rw [← addIdentity_809 _ (a ⬝ᵥ (E *ᵥ cbImpl) + 2 * (N : ℤ) ^ 2 * (caImpl ⬝ᵥ (E *ᵥ cbImpl))
    - caImpl ⬝ᵥ (E *ᵥ a) - cbImpl ⬝ᵥ (E *ᵥ b) - cbImpl ⬝ᵥ (E *ᵥ a))]
  rw [← singleIdentity_9, hμ]
  congr 1
  simp only [subringIdentityIdentity_10, subringIdentityIdentity_15, subringIdentityIdentity_218, subringIdentityIdentity_101, subringIdentityIdentity_84]
  push_cast
  field_simp
  ring

private lemma subringEqSubringIdentity {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : subringInProof_7 E (toSubmoduleInProof a) θ = s • θ) (p y : ι → ℝ) (k : ℤ) (hk : subringIdentity E y (toSubmoduleInProof a) = k) :
    subringInProof_7 E y θ (p + toSubmoduleInProof a) = s * eeImpl (-subringIdentity E (toSubmoduleInProof a) p / 2) * subringInProof_7 E y θ p := by
  simp only [subringInProof_7]
  rw [add_right_comm, toSubmoduleEqSubringIdentity_2 hs]
  have key : eeImpl (subringIdentity E y (p + toSubmoduleInProof a) / 2) * eeImpl (-subringIdentity E (toSubmoduleInProof a) (p + y) / 2)
      = eeImpl (-subringIdentity E (toSubmoduleInProof a) p / 2) * eeImpl (subringIdentity E y p / 2) := by
    conv_rhs => rw [← singleIdentity_9, ← addIdentity_809 _ k]
    rw [← singleIdentity_9]; congr 1
    rw [subringIdentityIdentity_15, subringIdentityIdentity_15, subringIdentityIdentity_9 hE (toSubmoduleInProof a) y, hk]; ring
  linear_combination (s * θ (p + y)) * key

theorem MvPolynomialSubgroupCondition_7 : submoduleMatrix_10 → MatrixIntermediateFieldCondition := by
  intro hA ι _ _ E J θ hθ
  refine ⟨fun N hN a b => ?_, fun L p a ha => ?_, fun L N' y hN' hL hy => ?_⟩
  · obtain ⟨caImpl, hca⟩ := redIdentity_9 N hN a
    obtain ⟨cbImpl, hcb⟩ := redIdentity_9 N hN b
    have singleIdentity : (fun i => (((polynomialIdentity N a i).val : ℕ) : ℤ)) = a + (2 * (N : ℤ) ^ 2) • caImpl := by
      funext i; simp [hca i]
    have evalIdentity : (fun i => (((polynomialIdentity N b i).val : ℕ) : ℤ)) = b + (2 * (N : ℤ) ^ 2) • cbImpl := by
      funext i; simp [hcb i]
    simp only [polynomialInProof_2]
    rw [singleIdentity, evalIdentity]
    exact subringIdentity_42 hA hθ N hN a b caImpl cbImpl
  · rcases hθ.mapsToIdentity a with h | h
    · refine ⟨1 * eeImpl (-subringIdentity E (toSubmoduleInProof a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact subringEqSubringIdentity hθ.mNePolynomial.equivPerm_3 (by rw [h, one_smul]) p y k hk
    · refine ⟨-1 * eeImpl (-subringIdentity E (toSubmoduleInProof a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact subringEqSubringIdentity hθ.mNePolynomial.equivPerm_3 (by rw [h, neg_one_smul]) p y k hk
  · have hEE : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hθ.mNePolynomial.aevalIdentity
    have hR : E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ) = 1 := by
      have h := congrArg (Int.castRingHom ℝ).mapMatrix hEE
      rwa [map_mul, map_one] at h
    have hz : ∀ j, ∃ z : ℤ, subringIdentity E y (toSubmoduleInProof (N' • Pi.single j 1)) = z := fun j => hy _ (hL _)
    choose z hz using hz
    have hvImpl : (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ)) = toSubmoduleInProof z := by
      funext j
      have hs : toSubmoduleInProof (N' • Pi.single j 1 : ι → ℤ) = (N' : ℝ) • Pi.single j 1 := by
        funext i; simp [toSubmoduleInProof, Pi.single_apply]
      rw [Pi.smul_apply, smul_eq_mul]
      simp only [toSubmoduleInProof] at hz ⊢
      rw [← hz j]
      change _ = subringIdentity E y (toSubmoduleInProof (N' • Pi.single j 1 : ι → ℤ))
      rw [hs, subringIdentityIdentity_101]
      unfold subringIdentity
      rw [dotProduct_mulVec, dotProduct_single, mul_one]
    refine ⟨vecMul z E⁻¹, ?_⟩
    have hy' : (N' : ℝ) • y = toSubmoduleInProof (vecMul z E⁻¹) := by
      calc (N' : ℝ) • y
          = (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [hR, vecMul_one]
        _ = vecMul ((N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ))) ((E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [← vecMul_vecMul, smul_vecMul]
        _ = toSubmoduleInProof (vecMul z E⁻¹) := by
            rw [hvImpl]; funext k; simp [toSubmoduleInProof, vecMul, dotProduct]
    have hNLeM : (N' : ℝ) ≠ 0 := by positivity
    funext i
    have := congrFun hy' i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [finrankIdentity]
    rw [← show (toSubmoduleInProof (vecMul z E⁻¹)) i = ((vecMul z E⁻¹ i : ℤ) : ℝ) from rfl, ← this]
    field_simp

end ThetaFunctions
