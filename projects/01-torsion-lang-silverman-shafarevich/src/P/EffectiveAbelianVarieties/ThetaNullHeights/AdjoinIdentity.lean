import P.EffectiveAbelianVarieties.ThetaNullHeights.LiftConditionLiftCondition
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.ExpLeDet

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open ExplicitAbelianVarieties ThetaCharacteristics.K Matrix Complex Arithmetic.V.EffectiveForm

def factorialInProof_145 (g : ℕ) : ℕ := 2 * ExplicitAbelianVarieties.factorialInProof g + 64 * g ^ 3

namespace ArithmeticAbelianHeightsCondition_416

variable {g : ℕ}

def adjoinIdentity_2 {N : ℕ} (b : CharZeroDerivationRankGermData g N) : EvenCarrier g (2 * N) :=
  ⟨(fun i => ⟨2 * b.1 i, by have := (b.1 i).isLt; omega⟩, fun i => ⟨2 * b.2 i, by have := (b.2 i).isLt; omega⟩),
    fun i => ⟨even_two_mul _, even_two_mul _⟩⟩

theorem prodCexpIdentity_5 {N : ℕ} (s : Multiset (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (b : CharZeroDerivationRankGermData g N) : prodCexp s (2 * N) Ω z (adjoinIdentity_2 b).1 = prodCexp s N Ω z b := by
  simp [prodCexp, adjoinIdentity_2, mul_div_mul_left]

theorem cexpIdentity_42 (Ω : Matrix (Fin g) (Fin g) ℂ) (s u : Fin g → ℝ) :
    hermiteInProof_5 Ω s u = cexpInProof Ω (ofRealIdentity s) u := by
  rw [hermiteInProof_5, cexpInProof, ex]
  congr 1
  have e : ofRealIdentity u = fun j => (u j : ℂ) := rfl
  rw [e]
  ring

theorem prodCexpIdentity_6 {N : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : toLexInProof (Fin g) N) (j : Fin g) :
    hermiteInProof_4 Ω (mvPolynomialEqAeval b) (fun x => (x j : ℂ)) = ex (-(ofRealIdentity (mvPolynomialEqAeval b).1 ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval b).2)) * prodCexp {j} N Ω 0 b := by
  rw [hermiteInProof_4, hermiteInProof_3, prodCexp, prodCexp_2]
  congr 1
  refine tsum_congr fun n => ?_
  have hu : (fun i => (mvPolynomialEqAeval b).1 i + ((1 : ℕ) : ℝ) * (n i : ℝ)) = fun i => (n i : ℝ) + ((b.1 i : ℕ) : ℝ) / N := by
    funext i
    simp only [mvPolynomialEqAeval, Nat.cast_one, one_mul]
    ring
  have hz : (fun i => (0 : Fin g → ℂ) i + ((b.2 i : ℕ) : ℂ) / N) = ofRealIdentity (mvPolynomialEqAeval b).2 := by
    funext i
    simp [mvPolynomialEqAeval, ofRealIdentity]
  rw [hu, hz, cexpIdentity_42]
  congr 1
  simp [prodInProof]

theorem normEqOne_52 (a b : Fin g → ℝ) : ‖ex (-(ofRealIdentity a ⬝ᵥ ofRealIdentity b))‖ = 1 := by
  have : ofRealIdentity a ⬝ᵥ ofRealIdentity b = ((a ⬝ᵥ b : ℝ) : ℂ) := by simp [dotProduct, ofRealIdentity]
  rw [this, ex, Complex.norm_exp]
  simp

theorem expLeDet_2 {Ω : Matrix (Fin g) (Fin g) ℂ} {N : ℕ} (h : MatrixIsSymmHermiteHermiteData Ω) (hN : ExplicitAbelianVarieties.factorialInProof g ≤ N) :
    ∃ I : Fin g → toLexInProof (Fin g) N, 1 / 2 * (1 / N : ℝ) ^ g *
      Real.exp (-(4 * Real.pi * g * g ^ 2 / N ^ 2 * ExplicitAbelianVarieties.hermiteInProof Ω)) ≤
        ‖(of fun k j => hermiteInProof_4 Ω (mvPolynomialEqAeval (I k)) fun x => (x j : ℂ)).det‖ := by
  have N₂ : 2 ≤ N := le_trans (by
    have := (g + 2).factorial_pos
    have : 0 < 2 ^ g := by positivity
    rw [ExplicitAbelianVarieties.factorialInProof, pow_add]
    nlinarith) hN
  have := NeZero.mk (show N ≠ 0 by omega)
  have N₃ : (2 : ℝ) ≤ N := by exact_mod_cast N₂
  have N₀ : (0 : ℝ) < N := by linarith
  let m : Fin g → Fin g → ℤ := fun k => Pi.single k 1
  let v : Fin g → Fin g → ℝ := fun k i => (m k i : ℝ) / N
  have hvImpl : ∀ k i, |v k i| ≤ 2 / N := fun k i => by
    simp only [v, m, Pi.single_apply]
    rw [abs_div, abs_of_pos N₀]
    gcongr
    split_ifs <;> norm_num
  have hp : ∀ j : Fin g, ExpCondition fun x : Fin g → ℝ => (x j : ℂ) := fun j => elimGt_6 (some j)
  choose c hc hc' using fun k => expConditionEqAdd (NeZero.ne N) 0 (m k)
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at hc'
  let A : Matrix (toLexInProof (Fin g) N) (Fin g) ℂ := of fun b j => hermiteInProof_4 Ω (mvPolynomialEqAeval b) fun x => (x j : ℂ)
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Fin g → toLexInProof (Fin g) N => ‖(A.submatrix I id).det‖
  let γ := fun k => hermiteInProof_5 Ω 0 (v k)
  have γ₀ : ∀ k, γ k ≠ 0 := fun k => valueNeZero_7 _
  let B : Matrix (Fin g) (Fin g) ℂ := of fun k j => (of c * A) k j / γ k
  let S : Matrix (Fin g) (Fin g) ℂ := of fun k j => (v k j : ℂ)
  have hS : ‖S.det‖ = (1 / N) ^ g := by
    have e : S = (1 / (N : ℂ)) • (1 : Matrix (Fin g) (Fin g) ℂ) := by
      ext k j
      rcases eq_or_ne k j with rfl | hkj
      · simp [S, v, m]
      · simp [S, v, m, hkj, hkj.symm, Matrix.one_apply, Pi.single_apply]
    rw [e, det_smul, det_one, mul_one, norm_pow, Fintype.card_fin]
    simp
  have hB := detLeCard_7 (A := S) (B := B) (δ := Real.exp (-((g + 2) * N))) (fun k j => by
      have := (hvImpl k j).trans ((div_le_one N₀).2 N₃)
      simpa [S, Complex.norm_real] using this)
    (fun k j => by
      have e := h.normLeExp_4 hN (hvImpl k) (hp j) 0
      rw [← hc' k Ω _ _ h.aevalEqZero_3 (hp j)] at e
      simp only [B, S, A, of_apply, mul_apply]
      rwa [div_sub' (γ₀ k), norm_div, div_le_iff₀ (norm_pos_iff.2 (γ₀ k)), mul_comm (γ k)])
    (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  simp only [Fintype.card_fin] at hB
  have hB' : 1 / 2 * (1 / N : ℝ) ^ g ≤ ‖B.det‖ := by
    have e₁ := factorialLeOne hN
    have hUnivGtGood_2 : (0 : ℝ) < N ^ g := pow_pos N₀ g
    have f₁ : (g.factorial : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ g)
    have f₂ : (2 : ℝ) ^ g ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ g)
    have f₃ : (g : ℝ) ≤ g + 1 := by linarith
    have hδ : 0 ≤ Real.exp (-((g + 2) * N)) := (Real.exp_pos _).le
    have f₄ : (g.factorial : ℝ) * (g * 2 ^ g * Real.exp (-((g + 2) * N))) ≤
        (g + 1).factorial * ((g + 1) * 2 ^ (g + 1) * Real.exp (-((g + 2) * N))) := by gcongr
    have f₅ : (g.factorial : ℝ) * (g * 2 ^ g * Real.exp (-((g + 2) * N))) ≤ 1 / 2 * (1 / N : ℝ) ^ g := by
      rw [_root_.one_div_pow, mul_one_div, le_div_iff₀ hUnivGtGood_2]
      nlinarith [mul_le_mul_of_nonneg_right f₄ hUnivGtGood_2.le]
    have e₂ := norm_sub_norm_le S.det B.det
    rw [norm_sub_rev, hS] at e₂
    linarith
  have hγ : Real.exp (-(4 * Real.pi * g * g ^ 2 / N ^ 2 * ExplicitAbelianVarieties.hermiteInProof Ω)) ≤ ‖∏ k, γ k‖ := by
    simp only [norm_prod, γ, normEqExp_3, ← Real.exp_sum, Real.exp_le_exp]
    refine le_trans ?_ (Finset.sum_le_sum fun k _ =>
      neg_le_neg (mul_le_mul_of_nonneg_left (h.powBoundInProof_148 (hvImpl k)) Real.pi_pos.le))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have e : (of c * A).det = (∏ k, γ k) * B.det := by
    rw [← det_mul_column]
    congr 1
    ext k j
    simp only [B, of_apply, mul_div_cancel₀ _ (γ₀ k)]
  have le := detLeR (of c) A hc hI (norm_nonneg _)
  rw [e, norm_mul, mul_comm] at le
  exact ⟨I, (mul_le_mul hB' hγ (Real.exp_pos _).le (norm_nonneg _)).trans le⟩

theorem detEqMatrixDet {N : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (I : Fin g → toLexInProof (Fin g) N) :
    ‖(of fun k j => hermiteInProof_4 Ω (mvPolynomialEqAeval (I k)) fun x => (x j : ℂ)).det‖ = ‖matrixDet_5 N Ω I‖ := by
  have e : (of fun k j => hermiteInProof_4 Ω (mvPolynomialEqAeval (I k)) fun x => (x j : ℂ)) =
      of fun k j => ex (-(ofRealIdentity (mvPolynomialEqAeval (I k)).1 ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval (I k)).2)) * (of fun k j => prodCexp {j} N Ω 0 (I k)) k j := by
    ext k j
    simp only [of_apply, prodCexpIdentity_6]
  rw [e, det_mul_column, norm_mul, norm_prod, matrixDet_5]
  simp [normEqOne_52]

end ArithmeticAbelianHeightsCondition_416

theorem factorialLePow_8 {G : ℕ → ℕ} (h : ValuationCondition G) (g : ℕ) : factorialInProof_145 g ≤ G^[50] g := by
  have h0 : g ≤ G^[2] g := h.bLePow 2 g
  have h4 : 4 ≤ G^[2] g := le_trans (by norm_num) (h.powBoundInProof_7 g)
  have hMDivisibility : 64 ≤ G^[2] g := le_trans (by norm_num) (h.powBoundInProof_7 g)
  have a₁ : g + 4 ≤ G^[3] g := h.add_memInProof h0 h4
  have a₂ : 2 ^ (g + 4) ≤ G^[4] g := h.powLeExp a₁
  have b₁ : g + 2 ≤ G^[3] g := h.add_memInProof h0 (le_trans (by norm_num) h4)
  have b₂ : (g + 2).factorial ≤ G^[4] g := h.factorialLeExp b₁
  have c₁ : ExplicitAbelianVarieties.factorialInProof g ≤ G^[5] g := h.mulLeMax a₂ b₂
  have c₂ : 2 * ExplicitAbelianVarieties.factorialInProof g ≤ G^[6] g := h.mulLeMax (h.up (le_trans (by norm_num) h4) (by norm_num)) c₁
  have d₁ : g ^ 3 ≤ G^[3] g := h.derivIdealSheafIterate_pow_le h0 (le_trans (by norm_num) h4)
  have d₂ : 64 * g ^ 3 ≤ G^[4] g := h.mulLeMax (h.up hMDivisibility (by norm_num)) d₁
  have e₁ : factorialInProof_145 g ≤ G^[7] g := h.add_memInProof c₂ (h.up d₂ (by norm_num))
  exact h.up e₁ (by norm_num)

open ArithmeticAbelianHeightsCondition_416 in
theorem factorialInProof_136 : ArithmeticAbelianHeightsCondition_416 factorialInProof_145 := by
  intro g M hM h4
  obtain ⟨N, rfl⟩ : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have hN : ExplicitAbelianVarieties.factorialInProof g ≤ N := by
    have : 2 * ExplicitAbelianVarieties.factorialInProof g ≤ 2 * N := le_trans (Nat.le_add_right _ _) hM
    omega
  have hN₀ : (0 : ℝ) < N := by
    have : 0 < ExplicitAbelianVarieties.factorialInProof g := by unfold ExplicitAbelianVarieties.factorialInProof; positivity
    exact_mod_cast (show 0 < N by omega)
  refine ⟨1 / 2 * (1 / N : ℝ) ^ g, by positivity, fun Ω mvPowerSeriesPderiv => ?_⟩
  obtain ⟨I, hI⟩ := expLeDet_2 mvPowerSeriesPderiv hN
  refine ⟨fun k => adjoinIdentity_2 (I k), le_trans ?_ (hI.trans_eq ?_)⟩
  · have hT : 0 ≤ ExplicitAbelianVarieties.hermiteInProof Ω := Finset.sum_nonneg fun i _ => le_trans (by norm_num) (mvPowerSeriesPderiv.addLeTop i)
    have hl : (64 : ℝ) * g ^ 3 ≤ factorialInProof_145 g := by
      unfold factorialInProof_145
      push_cast
      linarith [(by positivity : (0 : ℝ) ≤ 2 * (ExplicitAbelianVarieties.factorialInProof g : ℝ))]
    have hr : 4 * Real.pi * g * g ^ 2 / N ^ 2 ≤ (factorialInProof_145 g : ℝ) / ((2 * N : ℕ) : ℝ) ^ 2 := by
      rw [show ((2 * N : ℕ) : ℝ) = 2 * N by push_cast; ring, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (N : ℝ)),
        mul_nonneg (sub_nonneg.2 Real.pi_le_four) (mul_nonneg (pow_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) 3)
          (sq_nonneg (N : ℝ)))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    exact mul_le_mul_of_nonneg_right hr hT
  · rw [detEqMatrixDet]
    simp only [matrixDetSubtype, matrixDet_5, Function.comp_apply, prodCexpIdentity_5]

end Arithmetic.AbelianHeights.ThetaNullHeight
