import P.AbcPolynomialMethod.TangentProximityBounds.MatrixDetCondition

section

noncomputable section

namespace ExplicitBounds.MvPolynomialPolynomialRootClsData

open _root_.MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

private def PolynomialMvPolynomialCondition_20 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ∀ (S : Type) [CommRing S] (c : γ → S)
    (x : ι → S) (Θ : S) (v : Φ → S), (∀ f, mvPolynomialInProof_13 c x dl * v f = evalMvPolynomial c x Θ
        (el f)) →
      mvPolynomialInProof_13 c x dl ^ N * aeval (elimInProof_21 c x Θ v) g = evalMvPolynomial c x Θ a

private theorem polynomialEval_5 (n : ℤ) : PolynomialMvPolynomialCondition_20 dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun _ _ _ _ _ _ _ => by
    rw [evalMvPolynomial, Polynomial.eval₂_C]; simp [mvPolynomialInProof_13]⟩

private theorem polynomialDerivation (n : (γ ⊕ ι) ⊕ Option Φ) : PolynomialMvPolynomialCondition_20 dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m),
      fun _ _ _ _ _ _ _ => by simp [elimInProof_21, evalMvPolynomial, mvPolynomialInProof_13]⟩
  · exact ⟨0, Polynomial.X, fun _ _ _ _ _ _ _ => by simp [elimInProof_21, evalMvPolynomial]⟩
  · exact ⟨1, el f, fun _ _ _ _ _ _ hvImpl => by simpa [elimInProof_21] using hvImpl f⟩

private theorem polynomialEval_8 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : PolynomialMvPolynomialCondition_20 dl el g)
    (hh : PolynomialMvPolynomialCondition_20 dl el h) : PolynomialMvPolynomialCondition_20 dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v hvImpl => ?_⟩
  have h1 := ha S c x Θ v hvImpl
  have h2 := hb S c x Θ v hvImpl
  simp only [evalMvPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, map_pow, map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

private theorem polynomialEval_4 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : PolynomialMvPolynomialCondition_20 dl el g)
    (hh : PolynomialMvPolynomialCondition_20 dl el h) : PolynomialMvPolynomialCondition_20 dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v hvImpl => ?_⟩
  have h1 := ha S c x Θ v hvImpl
  have h2 := hb S c x Θ v hvImpl
  simp only [evalMvPolynomial, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

private theorem mvPolynomialInductionOn_5 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : PolynomialMvPolynomialCondition_20 dl el g :=
  g.induction_on (polynomialEval_5 dl el) (fun _ _ => polynomialEval_8 dl el)
    fun _ n hp => polynomialEval_4 dl el hp (polynomialDerivation dl el n)

private theorem convRhsPolynomialEq {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : evalMvPolynomial c x Θ W = 0) :
    evalMvPolynomial c x Θ (a %ₘ W) = evalMvPolynomial c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [evalMvPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

private theorem valueEqZero_354 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, mvPolynomialInProof_13 c x (r.coeff k) = 0) :
    evalMvPolynomial c x Θ r = 0 := by
  have hmapImpl : r.map (mvPolynomialInProof_13 c x) = 0 := Polynomial.ext fun k => by simp [hr k]
  rw [evalMvPolynomial, ← Polynomial.eval_map, hmapImpl, Polynomial.eval_zero]

theorem unfoldHunit : MvPolynomialPolynomialCondition := by
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW hminImpl hValuePos_4 hvImpl hrel hunit hΘ hv' g hg
  rw [evalEqZero_4, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := mvPolynomialInductionOn_5 dl el g
  have hK := ha K c x ϑ v hvImpl
  rw [hg, mul_zero, ← convRhsPolynomialEq c x ϑ a W hValuePos_4] at hK
  have hcoefImpl := hminImpl (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hK.symm
  have hr := valueEqZero_354 c' x' Θ _ fun k => hrel _ (hcoefImpl k)
  rw [convRhsPolynomialEq c' x' Θ a W hΘ, ← ha S c' x' Θ v' hv'] at hr
  exact (hunit.pow N).mul_right_eq_zero.mp hr

end ExplicitBounds.MvPolynomialPolynomialRootClsData
