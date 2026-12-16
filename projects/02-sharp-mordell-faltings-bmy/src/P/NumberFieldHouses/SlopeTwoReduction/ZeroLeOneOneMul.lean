import P.NumberFieldHouses.SlopeTwoReduction.PrimeMvPolynomialCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeWittVectorCondition_16

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem subfieldIdentity {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (ψ : S →ₐ[K] S')
    (r : Pt p κ S) (G : idealMvPowerSeries K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n) (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem subfieldIdentityWittVectorGt (h₂ : PrimeCondition_12) (f : ι → ι') (e : κ → κ') (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n))
    (r' : Pt p κ' (idealMvPowerSeries K fun _ : ι' => n)) (hr : ∀ i, r' (e i) = WittVector.map (renameElimInr K n f).toRingHom (r i))
    (G : idealMvPowerSeries K fun _ : κ => n) :
    renameElimInr K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (renameElimInr K n e G) := by
  rw [h₂ p K (idealMvPowerSeries K fun _ : ι' => n) κ κ' n e r' G, subfieldIdentity]
  have hreImpl : (fun i => r' (e i)) = fun i => WittVector.map (renameElimInr K n f).toRingHom (r i) := funext hr
  rw [hreImpl]

end PrimeWittVectorCondition_16

open PrimeWittVectorCondition_16 in
theorem zeroLeOneOneMul (h₁ : PrimeSubmoduleDepCondition_2) (h₂ : PrimeCondition_12) : PrimeWittVectorCondition_16 := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨logSc, hLe⟩ := hG
  refine ⟨renameElimInr K n e G, ⟨?_, ?_⟩, (subfieldIdentityWittVectorGt h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, logSc, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, hLe, rfl⟩
    rw [one_mul] at h
    have hmono : submoduleDep p (fun _ : κ' => n) K 1 (k : ℝ) ≤ submoduleDep p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold submoduleDep
      exact restrictSupport_mono K fun a (ha : asIdealEqP p 1 a ≤ (k : ℝ)) => ha.trans (by exact_mod_cast hk)
    exact hmono h

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
