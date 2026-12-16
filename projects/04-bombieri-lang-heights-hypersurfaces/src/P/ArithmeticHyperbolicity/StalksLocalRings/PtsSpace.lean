import P.ArithmeticHyperbolicity.StalksLocalRings.FormsOn
import P.ArithmeticHyperbolicity.StalksLocalRings.DerivationIdentity
import P.ArithmeticHyperbolicity.StalksLocalRings.ChartIdentity
import P.ArithmeticHyperbolicity.StalksLocalRings.MulEqAeval
import P.ArithmeticHyperbolicity.StalksLocalRings.EqnConditionGtAlgebraMap

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting
open scoped Matrix

namespace Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : Model k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem ptsSpace (extInProof_5 : ConeIsCompactCondition) (hS : UltrafilterTendstoTendstoCharZero Y₀ Y g d n b₀) (D : ModelMvPolynomialDualIsHomogeneous Y₀ Y g d b₀)
    (C₀ : Cone (Y.M + 1) n) (G : Fin C₀.count → MvPolynomial (Fin (Y.M + 1)) k)
    (hG : ∀ j, C₀.eqn j = map (algebraMap k ℂ) (G j))
    (hEvalNeZero : ∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval Y.x (G j) = 0)
    (hC₀ : MvPolynomialIsHomogeneousCondition_18 (k := k) Y.x C₀.pts) (y : Space (Y.M + 1)) (hy : y ∈ C₀.pts) :
    (∀ c, C₀.EqnCondition y (sumEqRange (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.θ i a))).rank = n + 1 ∧
    (∀ c, sumEqRange (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c = 0 →
      sumEqRange (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = 0) ∧
    (∃ c, sumEqRange (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = y ∧
      sumEqRange (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c =
        fun a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.u a))) ∧
    ((∀ V, C₀.EqnCondition y V → ∃ c, sumEqRange (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = V) ↔
      ∃ l, MvPolynomial.eval y (map (algebraMap k ℂ) (D.B l)) ≠ 0) := by
  have : CharZero k := ⟨fun a c h => by
    have := congrArg (algebraMap k ℂ) h
    simpa only [map_natCast, Nat.cast_inj] using this⟩
  obtain ⟨hy0, hcone⟩ := (hC₀ y).mp hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨A, Q, W, L, Q', hL, hQ, hσ, hθ, hu, hPolynomialGtAlgebraMap, hind⟩ := mulEqAeval_6 hS D hcone hb
  have htan : ∀ c, C₀.EqnCondition y (sumEqRange (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c) :=
    eqnConditionGtAlgebraMap C₀ G hG hEvalNeZero hcone D.isHomogeneousInProof_13 D.hAevalIdentity
  have hAlgebraMapIdentity_176 : ∀ c, sumEqRange (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c =
      y b ^ D.e • (c ᵥ* A ᵥ* W) := by
    intro c
    funext l
    simp only [sumEqRange, mvPolynomialEqAeval_23, hσ, Matrix.vecMul_vecMul, Pi.smul_apply, smul_eq_mul,
      Matrix.vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hMatrixIdentity_14 : (Matrix.of fun i a => MvPolynomial.eval y (map (algebraMap k ℂ) (D.θ i a))) =
      y b ^ (D.e + D.kf) • (A * Q) := by
    ext i a
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mvPolynomialEqAeval_23, hθ]
  have hAlgebraMapIdentity_249 : ∀ c, sumEqRange (fun i a => map (algebraMap k ℂ) (D.θ i a)) y c =
      c ᵥ* (y b ^ (D.e + D.kf) • (A * Q)) := by
    intro c
    rw [← hMatrixIdentity_14]
    funext a
    simp [sumEqRange, Matrix.vecMul, dotProduct]
  have mulLeAdd : ∀ i : Fin (n + 1),
      ∃ c, sumEqRange (fun i l => map (algebraMap k ℂ) (D.σ i l)) y c = W i := by
    intro i
    obtain ⟨c, hc⟩ := rIdentity_15 hL ((y b ^ D.e)⁻¹ • Pi.single i 1)
    refine ⟨c, ?_⟩
    rw [hAlgebraMapIdentity_176, hc, Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul]
    funext l
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  refine ⟨htan, ?_, ?_, ?_, ?_⟩
  · rw [hMatrixIdentity_14]
    exact rankEqAdd A Q hL hQ (pow_ne_zero _ hb)
  · intro c hc
    rw [hAlgebraMapIdentity_249] at hc
    have h0 := valueEqZero_516 hQ (pow_ne_zero _ hb) hc
    rw [hAlgebraMapIdentity_176, h0, Matrix.zero_vecMul, smul_zero]
  · obtain ⟨c, hc⟩ := rIdentity_15 hL ((y b ^ (D.e - 1))⁻¹ • Pi.single 0 1)
    have hs : y b ^ (D.e - 1) ≠ 0 := pow_ne_zero _ hb
    refine ⟨c, ?_, ?_⟩
    · rw [hAlgebraMapIdentity_176, hc]
      funext l
      have he : y b ^ D.e = y b ^ (D.e - 1) * y b := by
        rw [← pow_succ, Nat.sub_add_cancel D.oneBound_16]
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        hPolynomialGtAlgebraMap, he]
      field_simp
    · rw [hAlgebraMapIdentity_249, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, hc]
      funext a
      have he : y b ^ (D.e + D.kf) = y b ^ (D.e - 1) * y b ^ (D.kf + 1) := by
        rw [← pow_add]
        congr 1
        have := D.oneBound_16
        omega
      simp only [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        mvPolynomialEqAeval_23, hu, he]
      field_simp
  · obtain ⟨-, -, hclImpl⟩ := extInProof_5 _ _ C₀
    obtain ⟨-, ⟨V₀, locInl⟩, hspanImpl, -⟩ := hclImpl y hy
    have hWt : ∀ i, C₀.EqnCondition y (W i) := by
      intro i
      obtain ⟨c, hc⟩ := mulLeAdd i
      rw [← hc]
      exact htan c
    have key := sumIffLinearIndependent (T := C₀.EqnCondition y)
      ⟨_, locInl.2.1, locInl.2.2⟩ (fun B hMulLeT_2 hBi V hV => hspanImpl B ⟨hy, hMulLeT_2, hBi⟩ V hV) hWt
    simp only [mvPolynomialEqAeval_23]
    rw [← hind]
    refine Iff.trans ?_ key
    refine forall_congr' fun V => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨y b ^ D.e • (c ᵥ* A), ?_⟩
      rw [hAlgebraMapIdentity_176, ← Matrix.smul_vecMul]
      funext l
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
    · rintro ⟨r, rfl⟩
      obtain ⟨c, hc⟩ := rIdentity_15 hL ((y b ^ D.e)⁻¹ • r)
      refine ⟨c, ?_⟩
      rw [hAlgebraMapIdentity_176, hc, Matrix.smul_vecMul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb), one_smul]
      funext l
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

end Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory
