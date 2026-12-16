module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Derivation

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open Module MvPolynomial

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {carrierInProof_17 : Type}
  {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} {ω : MvPolynomialHomogeneousIsData_2 ρ} {Z : IsAlgClosedCharZeroCondition_2 k r}

namespace IsAlgClosedCharZeroCondition_2

private theorem rangeIdentity_23 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.natDegreeIdentity ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K)
    (y : Z.K) : X y = ∑ p, Z.natDegreeIdentity ω (I₀ p) X * δ p y := by
  simpa using congrArg (fun D : Derivation ℚ Z.K Z.K => D y) (xEqSum δ hδ X)

private theorem rangeIdentity_13 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.natDegreeIdentity ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (X : Derivation ℚ Z.K Z.K) :
    Z.natDegreeIdentity ω a X = ∑ p, Z.natDegreeIdentity ω (I₀ p) X * Z.natDegreeIdentity ω a (δ p) := by
  have h := congrArg (Z.derivationInProof_27 ω a) (xEqSum δ hδ X)
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, derivationIdentity_43] using h

theorem valueEqZero_508 {deg : carrierInProof_17 → ℕ} (relsInProof : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.ClosedImpl) (aevalInProof_85 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.natDegreeIdentity ω (I₀ i) (δ p) = if i = p then 1 else 0) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (hspanImpl : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.natDegreeIdentity ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s)
    (hkill : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.natDegreeIdentity ω a (δ q)) = 0) →
      ∀ s p, ∑ l, u l * δ l (e s p) = 0)
    (P : Fin m → Fin ω.g) (V : Fin m → Derivation ℚ Z.K Z.K)
    (hV : ∀ j a q, V j (Z.natDegreeIdentity ω a (δ q)) = 0)
    (hIntermediateFieldIdentity : ∀ i j, Z.natDegreeIdentity ω (P i) (V j) = if i = j then 1 else 0) :
    (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.natDegreeIdentity ω a (V j)) = 0 := by
  have hu : ∀ j a q, ∑ p, Z.natDegreeIdentity ω (I₀ p) (V j) * δ p (Z.natDegreeIdentity ω a (δ q)) = 0 := fun j a q => by
    rw [← rangeIdentity_23 δ hδ, hV]
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin m) (Fin m) Z.K, ∀ s j, γ s j = Z.natDegreeIdentity ω (I₀ (σ s)) (V j) :=
    ⟨Matrix.of fun s j => Z.natDegreeIdentity ω (I₀ (σ s)) (V j), fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ :
      ∃ H : Matrix (Fin m) (Fin m) Z.K, ∀ i s, H i s = ∑ p, e s p * Z.natDegreeIdentity ω (P i) (δ p) :=
    ⟨Matrix.of fun i s => ∑ p, e s p * Z.natDegreeIdentity ω (P i) (δ p), fun _ _ => rfl⟩
  have hSumIdentity_9 : ∀ j p, Z.natDegreeIdentity ω (I₀ p) (V j) = ∑ s, γ s j * e s p := fun j p => by
    have h := congrFun (hspanImpl _ (hu j)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [hγ] using h
  have hCoeffIdentity_16 : H * γ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hIntermediateFieldIdentity i j, rangeIdentity_13 δ hδ (P i) (V j)]
    simp only [hH, hSumIdentity_9, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hVEqNatDegree : ∀ c s p, V c (e s p) = 0 := fun c s p => by
    rw [rangeIdentity_23 δ hδ]
    exact hkill _ (hu c) s p
  have hInfLeLeftIdentity : ∀ c i s, V c (H i s) = 0 := fun c i s => by
    simp [hH, Derivation.leibniz, hVEqNatDegree, hV]
  have hMulVecIdentity_2 : ∀ c s j, V c (γ s j) = 0 :=
    fun c s j => valueEqZero_332 (V c) (mul_eq_one_comm.mp hCoeffIdentity_16) (hInfLeLeftIdentity c) s j
  have hDerivation_3 : ∀ i j a, V i (Z.natDegreeIdentity ω a (V j)) = 0 := fun i j a => by
    rw [rangeIdentity_13 δ hδ a (V j)]
    simp [hSumIdentity_9, Finset.sum_mul, Derivation.leibniz, hMulVecIdentity_2, hVEqNatDegree, hV]
  refine ⟨fun i j => ?_, hDerivation_3⟩
  rw [xEqSum δ hδ ⁅V i, V j⁆]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← (degAeval k r carrierInProof_17 ρ deg relsInProof ω Z aevalInProof_85).2.2 hω (I₀ p) (V i) (V j), hDerivation_3, hDerivation_3,
    sub_zero, zero_smul]

end IsAlgClosedCharZeroCondition_2

end Corollaries.GeneratedCotangent
