module
public import P.FaltingsHeightBounds.UniformThetaLevel.LcmCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix MvPolynomial ThetaEmbeddingBounds

private lemma mvPolynomialIdentity_5 {σ : Type*} {G : MvPolynomial σ ℂ} {k : ℕ}
    (hG : G.IsHomogeneous k) (κ : ℂ) (v : σ → ℂ) :
    eval (κ • v) G = κ ^ k * eval v G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private lemma mulIdentity_318 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℕ)
    (p q : Fin g → ℤ) :
    toAffinePoint_3 τ (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) =
      (c : ℂ) • toAffinePoint_3 τ p q := by
  unfold toAffinePoint_3
  have hp : (fun j => (((c : ℤ) * p j : ℤ) : ℂ)) = (c : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp
  have hq : (fun j => (((c : ℤ) * q j : ℤ) : ℂ)) = (c : ℂ) • fun j => (q j : ℂ) := by
    funext j; simp
  rw [hp, hq, Matrix.mulVec_smul, smul_add]

private lemma elimCexpIdentity {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) {m c : ℕ}
    (hc : 0 < c) (p q : Fin g → ℤ) :
    elimCexp τ m p q =
      elimCexp τ (m * c) (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) := by
  unfold elimCexp
  rw [mulIdentity_318, smul_smul]
  congr 1
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

private lemma hdenseTwoPos_2 (hV : MatrixSiegelCondition_3) {k : ℕ → ℕ}
    {m : ℕ → ℕ → ℕ → ℕ} (hk : MatrixSiegelCondition_45 k) (hm : MatrixMvPolynomialCondition_8 m)
    {g M : ℕ} (hM : 0 < M) (hmM : m g 2 (k g) ∣ M) : MatrixSiegelCondition_138 g M := by
  intro τ τ' hτ hτ' hprop z
  have hCutEqMin := (hk g).2
  have hdenseImpl := (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).2
  obtain ⟨c, rfl⟩ := hmM
  have hc : 0 < c := Nat.pos_of_mul_pos_left hM
  have hy := hV g 2 τ z two_pos (dvd_refl 2) hτ
  obtain ⟨z', κ, hz'⟩ := hCutEqMin τ' hτ' (expInProof_9 2 τ z) hy fun G hG hvan => by
    refine hdenseImpl τ G hτ hG (fun p q => ?_) z
    rw [elimCexpIdentity τ hc p q]
    obtain ⟨μ, hμ, heq⟩ := hprop (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j)
    have h0 := hvan (elimCexp τ' (m g 2 (k g) * c) (fun j => (c : ℤ) * p j)
      fun j => (c : ℤ) * q j)
    rw [heq, mvPolynomialIdentity_5 hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hμ)
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hy (by simpa using hz')
  exact ⟨z', κ⁻¹, inv_ne_zero hκ, by rw [hz', smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

private lemma hpropHF (hB : MatrixIsSymmCondition_2)
    (liftInProof_39 : MatrixSiegelCondition_13) (hInj : MatrixSiegelCondition_9)
    (hJImpl : MatrixSiegelCondition_51) {g M : ℕ} (dvdRefl : MatrixSiegelCondition_138 g M)
    (hM : 0 < M) (h2 : 2 ∣ M) : MatrixSiegelCondition_112 g M := by
  intro τ τ' hτ hτ' hprop
  have isOfFinAddOrderInProof_6 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 hprop
  obtain ⟨R, b, hF'⟩ := liftInProof_39 g τ τ' hτ hτ' (dvdRefl τ τ' hτ hτ' isOfFinAddOrderInProof_6)
  have hlab : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ elimCexp τ M p q + b =
      elimCexp τ' M p q + ((2 : ℕ) : ℂ) • toAffinePoint_3 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (elimCexp τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := isOfFinAddOrderInProof_6 p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact hJImpl g M τ τ' R b hM h2 hτ hτ' hF' hlab

theorem hpropDvdTrans : ArithmeticAbelianHeightsCondition_113 := by
  intro hB hV liftInProof_39 hInj hJImpl hC k m K hk hm hK g M hM hMulLtN hKM τ₁ τ₂ h₁ h₂ hprop z
  have hMBound_9 : 2 ∣ M := dvd_trans (dvd_mul_right 2 _) hMulLtN
  have hmM : m g 2 (k g) ∣ M := dvd_trans (dvd_mul_left _ 2) hMulLtN
  have hExpSymNonneg := hpropHF hB liftInProof_39 hInj hJImpl
    (hdenseTwoPos_2 hV hk hm hM hmM) hM hMBound_9
  obtain ⟨γ, hγ, hcong, hτ⟩ := hExpSymNonneg τ₁ τ₂ h₁ h₂ hprop
  obtain ⟨ε, hInfinitePlace, mvPolynomialEval_45⟩ := (hK g 2 le_rfl).2 M hM hKM hMBound_9 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := mvPolynomialEval_45 τ₁ h₁
  obtain ⟨κ, hκ, hExpIdentity_8⟩ := hprop
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', hValuationIff, hNeInProof⟩ := hC g M τ₁ c hM hMBound_9 h₁
    have e₁ := congrFun hExpIdentity_8 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [expInProof, Pi.smul_apply, smul_eq_mul] at e₁ hNeInProof
    rw [hInfinitePlace c c' hValuationIff]
    apply mul_right_cancel₀ hNeInProof
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [expInProof_9, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end Arithmetic.AbelianHeights
