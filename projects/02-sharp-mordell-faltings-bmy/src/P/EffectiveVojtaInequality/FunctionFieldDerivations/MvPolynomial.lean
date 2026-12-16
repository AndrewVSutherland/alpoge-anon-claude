module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArgConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.MvPolynomialPolynomialRootClsData
open MvPolynomial

theorem fEqG_13 {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

def mvPolynomialInProof_371 (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

theorem derivationEqMvPolynomial_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 c x f = (mvPolynomialInProof_371 γ ι f).eval₂ (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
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
  have hcomp : (algebraMap κ K).comp φ.toRingHom = (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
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
