import P.ShafarevichVarieties.ComputableSearch.RingsPatchesGlobalData
import P.ShafarevichVarieties.EffectiveDefinability.MorNotForallNot
import P.ShafarevichVarieties.ComputableSearch.LieLeNorm
set_option autoImplicit false

namespace SmoothHypersurfaces.EffectiveFormImpl.LatticeSubmoduleCondition
open EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory
variable (K : SchemeBranchSmoothCurveIntegralData) {Γ : EncArrTopEncData} {p : Γ.α → ℕ}
include K
theorem fderivIdentity {F : Γ.α → ℂ} (h : matrixInProof_24 Γ F) : matrixInProof_24 Γ fun a => (F a)⁻¹ := by
  have f : matrixInProof_24 (Γ.comapIffValuation_3 fun _ => Unit) fun z => F z.1 := idealMvPolynomial_4 K (sigmaInProof K Γ fun _ => Unit) h
  have s : matrixInProof_24 (Γ.comapIffValuation_3 fun _ => Unit) fun z => z.2 () := (polynomialInProof K (valueEqZero_36 K Γ fun _ => Unit) (supportEqUpdate _ ()) :)
  exact continuousAtGt (tautoIffDefGt K (eq K (evalGtIdentity K f s) (linearIndependentIff K _)) (analyticAtGtPolynomial K (eq K f (tendstoAtTop K _)) (eq K s (tendstoAtTop K _)))) fun z => lieLeNorm (z.2 ()) (F z.1)
theorem evalLePow {F G : Γ.α → ℂ} (h : matrixInProof_24 Γ F) (h' : matrixInProof_24 Γ G) : matrixInProof_24 Γ fun a => F a / G a := matrixInProof_199 (evalGtIdentity K h (fderivIdentity K h')) fun a => div_eq_mul_inv (F a) (G a)
theorem ofRealIdentity_3 {n : Γ.α → ℕ} (h : PrimrecPredEncCondition Γ n) : matrixInProof_24 Γ fun a => ((n a : ℤ) : ℂ) := K.matrixGtCoeff.2.1 Γ (fun a => (n a : ℤ)) (K.num.1 Γ n n h h).2.2.1
theorem valuationBound_4 (hp : PrimrecPredEncCondition Γ p) {u : ∀ a, Fin (p a) → ℂ} (h : MatrixMvPolynomialCondition Γ u) : matrixInProof_24 Γ fun a => (Matrix.vandermonde (u a)).det := by
  have w := sigmaInProof_2 K Γ fun a => Fin (p a) × Fin (p a)
  obtain ⟨d1, d2⟩ := ((K.mulEqPow_2 (Γ.ixImpl fun a => Fin (p a) × Fin (p a)) (fun z => Fin (p z.1)) (fun z => Fin (p z.1)) fun _ => 0).2.2.2.2.1 fun z => z.2).1
    (morMatrixGt K Γ fun a => Fin (p a) × Fin (p a))
  have a1 : matrixInProof_24 (Γ.ixImpl fun a => Fin (p a) × Fin (p a)) fun z => u z.1 z.2.2 - u z.1 z.2.1 := (injectiveIdentity K (pAImpl K w h d2) (pAImpl K w h d1) :)
  have a2 : MatrixPderivGtNotAndCases (Γ.ixImpl fun a => Fin (p a) × Fin (p a)) fun z => (z.2.1 : ℕ) + 1 ≤ z.2.2 := (normLeHouse K (addGt_3 K (natStarIdentityGt K d1) (supportEqUpdate _ 1)) (natStarIdentityGt K d2) :)
  have a3 : matrixInProof_24 (Γ.ixImpl fun a => Fin (p a) × Fin (p a)) fun z => if (z.2.1 : ℕ) + 1 ≤ z.2.2 then u z.1 z.2.2 - u z.1 z.2.1 else 1 :=
    (K.matrixGtCoeff.1 _ _ _ a1 (linearIndependentIff K _)).2.2.2.2.2 (fun z => (z.2.1 : ℕ) + 1 ≤ z.2.2) a2
  exact matrixInProof_199 (degreeOfEqMinpoly K (submoduleZMod_12 K (fractionRingSubring K hp) (fractionRingSubring K hp)) a3) fun a => vandermondeEqProd (u a)
theorem det (hp : PrimrecPredEncCondition Γ p) {M : ∀ a, Fin (p a) × Fin (p a) → ℂ} (h : MatrixMvPolynomialCondition Γ M) : matrixInProof_24 Γ fun a => (Matrix.of fun i j => M a (i, j)).det := by
  have w := sigmaInProof_2 K Γ fun a => Fin (p a) → Fin (p a)
  have w' := sigmaInProof_2 K (Γ.ixImpl fun a => Fin (p a) → Fin (p a)) fun s => Fin (p s.1)
  have i := morMatrixGt K (Γ.ixImpl fun a => Fin (p a) → Fin (p a)) fun s => Fin (p s.1)
  have d : Dt ((Γ.ixImpl fun a => Fin (p a) → Fin (p a)).ixImpl fun s => Fin (p s.1)) (ι := fun r => Fin (p r.1.1)) fun r => r.1.2 r.2 :=
    (K.mulEqPow_2 ((Γ.ixImpl fun a => Fin (p a) → Fin (p a)).ixImpl fun s => Fin (p s.1)) (fun r => Fin (p r.1.1)) (fun r => Fin (p r.1.1)) fun r => p r.1.1).2.2.2.2.2.1
      (fun r => r.1.2) (fun r => r.2) (sumInProof K w' (morMatrixGt K Γ fun a => Fin (p a) → Fin (p a)) :) i
  have d' : Dt ((Γ.ixImpl fun a => Fin (p a) → Fin (p a)).ixImpl fun s => Fin (p s.1)) (ι := fun r => Fin (p r.1.1) × Fin (p r.1.1)) fun r => (r.2, r.1.2 r.2) := derivationSubmodule K i d
  have m : EncPrimrecCondition Γ ((Γ.ixImpl fun a => Fin (p a) → Fin (p a)).ixImpl fun s => Fin (p s.1)) fun r => r.1.1 := matrixInProof_8 K w w'
  have hp' : PrimrecPredEncCondition (Γ.ixImpl fun a => Fin (p a) → Fin (p a)) fun s => p s.1 := (sumInProof K w hp :)
  have p0 := pAImpl K m h (v := fun r => (r.2, r.1.2 r.2)) d'
  have a1 : matrixInProof_24 (Γ.ixImpl fun a => Fin (p a) → Fin (p a)) fun s => ∏ j, M s.1 (j, s.2 j) := (degreeOfEqMinpoly K (fractionRingSubring K hp') p0 :)
  have a2 : matrixInProof_24 (Γ.ixImpl fun a => Fin (p a) → Fin (p a)) fun s => (Matrix.vandermonde fun j => (((s.2 j : ℕ) : ℤ) : ℂ)).det :=
    valuationBound_4 K (Γ := Γ.ixImpl fun a => Fin (p a) → Fin (p a)) (p := fun s => p s.1) hp' (u := fun s j => (((s.2 j : ℕ) : ℤ) : ℂ)) (ofRealIdentity_3 K (natStarIdentityGt K d) :)
  have a3 : matrixInProof_24 Γ fun a => (Matrix.vandermonde fun j : Fin (p a) => (((j : ℕ) : ℤ) : ℂ)).det :=
    valuationBound_4 K hp (u := fun a j => (((j : ℕ) : ℤ) : ℂ)) (ofRealIdentity_3 K (natStarIdentityGt K (morMatrixGt K Γ fun a => Fin (p a))) :)
  have t : PrimrecPrimrecRelCondition Γ fun a => Fin (p a) → Fin (p a) := ((K.mulEqPow_2 Γ (fun a => Fin (p a)) (fun a => Fin (p a)) p).2.2.1 (fractionRingSubring K hp)).2.1 hp
  exact matrixInProof_199 (evalLePow K (smImpl K t (evalGtIdentity K a1 a2)) a3) fun a => vandermondeGtDet (M a)
end SmoothHypersurfaces.EffectiveFormImpl.LatticeSubmoduleCondition

open EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory in
theorem SmoothHypersurfaces.EffectiveFormImpl.smoothHypersurfacesEffectiveForm_5 : SchemeBranchSmoothCurveIntegralData → SmoothHypersurfaces.EffectiveFormImpl.GroundNumberFieldCondition_2 := fun K =>
  ⟨fun _ _ _ h h' => ⟨tautoIffDefGt K h h', integrableGtNorm K h h'⟩, fun _ _ _ h h' => ⟨LatticeSubmoduleCondition.fderivIdentity K h, LatticeSubmoduleCondition.evalLePow K h h'⟩,
    fun _ _ _ _ t => ⟨fun _ h => (intermediateFieldEqTrdeg K t h :), fun _ h => (normIdentity_5 K t h :)⟩, fun _ _ _ hp h => LatticeSubmoduleCondition.det K hp h⟩
