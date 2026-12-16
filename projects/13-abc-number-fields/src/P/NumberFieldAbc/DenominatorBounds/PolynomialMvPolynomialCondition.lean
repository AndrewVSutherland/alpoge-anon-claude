import P.AbcPolynomialMethod.WittCoordinatePolynomials.AevalConditionIsUnitCondition

section

noncomputable section
namespace Arithmetic.V.MvPolynomialPolynomialRootClsData
open MvPolynomial
open Arithmetic.WittVectorMethod.Core (ModelInProof)

def evalEqZero_4 {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def elimInProof_21 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def DegreeEvalDerivationCondition {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → evalDerivation c x ϑ a = 0 → ∀ k, derivationInProof_2 c x (a.coeff k) = 0

def CharZeroIntermediateFieldCondition_8 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
      ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    AevalCondition_2 (evalEqZero_4 c) c' → ∀ f, derivationInProof_2 c x f = 0 → derivationInProof_2 c' x' f = 0

def MvPolynomialPolynomialCondition : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S]
    (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
  (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → DegreeEvalDerivationCondition c x ϑ W →
  evalDerivation c x ϑ W = 0 → (∀ f, derivationInProof_2 c x dl * v f = evalDerivation c x ϑ (el f)) →
  (∀ f, derivationInProof_2 c x f = 0 → derivationInProof_2 c' x' f = 0) → IsUnit (derivationInProof_2 c' x' dl) → evalDerivation c' x' Θ W = 0 →
  (∀ f, derivationInProof_2 c' x' dl * v' f = evalDerivation c' x' Θ (el f)) →
    AevalCondition_2 (evalEqZero_4 (elimInProof_21 c x ϑ v)) (elimInProof_21 c' x' Θ v')

end Arithmetic.V.MvPolynomialPolynomialRootClsData

end

end

section

noncomputable section
namespace Arithmetic.V.MvPolynomialPolynomialRootClsData
open MvPolynomial

theorem fEqG_13 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A}
    (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

def mvPolynomialInProof_371 (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι
    (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

theorem derivationEqMvPolynomial_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 c x f = (mvPolynomialInProof_371 γ ι f).eval₂
        (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
  have h : derivationInProof_2 c x = (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
      (mvPolynomialInProof_371 γ ι).toRingHom := by
    apply fEqG_13
    intro i
    cases i <;> simp [derivationInProof_2, mvPolynomialInProof_371]
  exact RingHom.congr_fun h f

theorem unfoldMvPolynomial : CharZeroIntermediateFieldCondition_8 := by
  unfold CharZeroIntermediateFieldCondition_8
  intro K _ _ κ γ ι c x hc hx S _ c' x' hsatImpl f hf
  set F := mvPolynomialInProof_371 γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom =
      (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
    apply fEqG_13
    intro g
    simp [φ]
  have h0 : aeval x (map φ.toRingHom F) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, hF, ← derivationEqMvPolynomial_2]
    exact hf
  have hmapImpl : map φ.toRingHom F = 0 := algebraicIndependent_iff.mp hx _ h0
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := by
    intro m
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      have := congrArg (fun p => p.coeff m) hmapImpl
      simpa [coeff_map] using this
    have h2 := RingHom.congr_fun hcomp (F.coeff m)
    rw [RingHom.comp_apply, h1, map_zero] at h2
    exact h2.symm
  rw [derivationEqMvPolynomial_2, eval₂_eq_eval_map, ← hF]
  have hzeroImpl : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    rw [coeff_map]
    simpa using hsatImpl _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [hzeroImpl, map_zero]

end Arithmetic.V.MvPolynomialPolynomialRootClsData

end

end

section

noncomputable section
namespace Arithmetic.V.MvPolynomialPolynomialRootClsData
open MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

def PolynomialMvPolynomialCondition_20 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, derivationInProof_2 c x dl * v f = evalDerivation c x Θ (el f)) →
      derivationInProof_2 c x dl ^ N * aeval (elimInProof_21 c x Θ v) g = evalDerivation c x Θ a

theorem polynomialEval_5 (n : ℤ) : PolynomialMvPolynomialCondition_20 dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [evalDerivation, Polynomial.eval₂_C]; simp [derivationInProof_2]⟩

theorem polynomialDerivation (n : (γ ⊕ ι) ⊕ Option Φ) : PolynomialMvPolynomialCondition_20 dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [elimInProof_21, evalDerivation, derivationInProof_2]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [elimInProof_21, evalDerivation]⟩
  · exact ⟨1, el f, fun S _ c x Θ v hvImpl => by simpa [elimInProof_21] using hvImpl f⟩

theorem polynomialEval_8 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : PolynomialMvPolynomialCondition_20 dl el g)
    (hh : PolynomialMvPolynomialCondition_20 dl el h) :
    PolynomialMvPolynomialCondition_20 dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v hvImpl => ?_⟩
  have h1 := ha S c x Θ v hvImpl
  have h2 := hb S c x Θ v hvImpl
  simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem polynomialEval_4 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : PolynomialMvPolynomialCondition_20 dl el g)
    (hh : PolynomialMvPolynomialCondition_20 dl el h) :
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
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, derivationInProof_2 c x (r.coeff k) = 0) :
        evalDerivation c x Θ r = 0 := by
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

end

end
