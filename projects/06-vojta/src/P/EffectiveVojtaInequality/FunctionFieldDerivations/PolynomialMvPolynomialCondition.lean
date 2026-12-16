module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArgConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.MvPolynomialPolynomialRootClsData
open MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

def PolynomialMvPolynomialCondition_20 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, derivationInProof_2 c x dl * v f = evalDerivation c x Θ (el f)) →
      derivationInProof_2 c x dl ^ N * aeval (elimInProof_21 c x Θ v) g = evalDerivation c x Θ a

theorem polynomialEval_5 (n : ℤ) : PolynomialMvPolynomialCondition_20 dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [evalDerivation, Polynomial.eval₂_C]; simp [derivationInProof_2]⟩

theorem polynomialDerivation (n : (γ ⊕ ι) ⊕ Option Φ) : PolynomialMvPolynomialCondition_20 dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [elimInProof_21, evalDerivation, derivationInProof_2]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [elimInProof_21, evalDerivation]⟩
  · exact ⟨1, el f, fun S _ c x Θ v hvImpl => by simpa [elimInProof_21] using hvImpl f⟩

theorem polynomialEval_8 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : PolynomialMvPolynomialCondition_20 dl el g) (hh : PolynomialMvPolynomialCondition_20 dl el h) :
    PolynomialMvPolynomialCondition_20 dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v hvImpl => ?_⟩
  have h1 := ha S c x Θ v hvImpl
  have h2 := hb S c x Θ v hvImpl
  simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem polynomialEval_4 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : PolynomialMvPolynomialCondition_20 dl el g) (hh : PolynomialMvPolynomialCondition_20 dl el h) :
    PolynomialMvPolynomialCondition_20 dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v hvImpl => ?_⟩
  have h1 := ha S c x Θ v hvImpl
  have h2 := hb S c x Θ v hvImpl
  simp only [evalDerivation, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem mvPolynomialInductionOn_5 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : PolynomialMvPolynomialCondition_20 dl el g :=
  MvPolynomial.induction_on g (polynomialEval_5 dl el) (fun _ _ => polynomialEval_8 dl el)
    (fun _ n hp => polynomialEval_4 dl el hp (polynomialDerivation dl el n))

theorem convRhsPolynomialEq {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : evalDerivation c x Θ W = 0) :
    evalDerivation c x Θ (a %ₘ W) = evalDerivation c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

theorem valueEqZero_354 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, derivationInProof_2 c x (r.coeff k) = 0) : evalDerivation c x Θ r = 0 := by
  have hmapImpl : r.map (derivationInProof_2 c x) = 0 := Polynomial.ext fun k => by simp [Polynomial.coeff_map, hr k]
  rw [evalDerivation, ← Polynomial.eval_map, hmapImpl, Polynomial.eval_zero]

theorem unfoldHunit : MvPolynomialPolynomialCondition := by
  unfold MvPolynomialPolynomialCondition AevalCondition_2
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW hminImpl hValuePos_4 hvImpl hrel hunit hΘ hv' g hg
  rw [evalEqZero_4, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := mvPolynomialInductionOn_5 dl el g
  have hK := ha K c x ϑ v hvImpl
  have hS := ha S c' x' Θ v' hv'
  rw [hg, mul_zero] at hK
  have hr : evalDerivation c x ϑ (a %ₘ W) = 0 := (convRhsPolynomialEq c x ϑ a W hValuePos_4).trans hK.symm
  have hcoefImpl := hminImpl (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hr
  have hr' : evalDerivation c' x' Θ (a %ₘ W) = 0 := valueEqZero_354 c' x' Θ _ fun k => hrel _ (hcoefImpl k)
  rw [convRhsPolynomialEq c' x' Θ a W hΘ, ← hS] at hr'
  exact ((hunit.pow N).mul_right_eq_zero).mp hr'

end Arithmetic.V.MvPolynomialPolynomialRootClsData
