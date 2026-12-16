module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.DegAeval
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.RegAt
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Submodule

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open Module MvPolynomial

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {carrierInProof_17 : Type}
  {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k} (ω : MvPolynomialHomogeneousIsData_2 ρ) (Z : IsAlgClosedCharZeroCondition_2 k r)

namespace IsAlgClosedCharZeroCondition_2

def derivationInProof_27 (a : Fin ω.g) : Derivation ℚ Z.K Z.K →ₗ[Z.K] Z.K where
  toFun := Z.natDegreeIdentity ω a
  map_add' δ δ' := by
    simp only [natDegreeIdentity, Derivation.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c δ := by
    simp only [natDegreeIdentity, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

@[simp]
theorem derivationIdentity_43 (a : Fin ω.g) (δ : Derivation ℚ Z.K Z.K) :
    Z.derivationInProof_27 ω a δ = Z.natDegreeIdentity ω a δ := rfl

variable {ω Z}

theorem xEqSum {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.natDegreeIdentity ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K) :
    X = ∑ p, Z.natDegreeIdentity ω (I₀ p) X • δ p := by
  have hrepr : ∀ p, Z.natDegreeIdentity ω (I₀ p) X = δ.repr X p := by
    intro p
    conv_lhs => rw [← δ.sum_repr X]
    rw [← derivationIdentity_43, map_sum]
    simp only [map_smul, derivationIdentity_43, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [hrepr]
  exact (δ.sum_repr X).symm

theorem valueEqZero_517 {deg : carrierInProof_17 → ℕ} (relsInProof : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.ClosedImpl) (aevalInProof_85 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.natDegreeIdentity ω (I₀ i) (δ p) = if i = p then 1 else 0) (p q : Fin Z.n) :
    ⁅δ p, δ q⁆ = 0 := by
  have hsymm := (degAeval k r carrierInProof_17 ρ deg relsInProof ω Z aevalInProof_85).2.2 hω
  rw [xEqSum δ hδ ⁅δ p, δ q⁆]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← hsymm]
  simp only [hδ]
  split_ifs <;> simp

theorem degAevalDegEq {deg : carrierInProof_17 → ℕ} (relsInProof : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.ClosedImpl) (aevalInProof_85 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.natDegreeIdentity ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (p q : Fin Z.n) : δ p (Z.natDegreeIdentity ω a (δ q)) = δ q (Z.natDegreeIdentity ω a (δ p)) := by
  have h := (degAeval k r carrierInProof_17 ρ deg relsInProof ω Z aevalInProof_85).2.2 hω a (δ p) (δ q)
  have h0 : Z.natDegreeIdentity ω a 0 = 0 := by simp [natDegreeIdentity]
  rw [valueEqZero_517 relsInProof hω aevalInProof_85 δ hδ p q, h0] at h
  exact sub_eq_zero.mp h

theorem matrixIdentityIff {I₀ : Fin Z.n → Fin ω.g} (δ : Fin Z.n → Derivation ℚ Z.K Z.K)
    (logHeightLeNum : ∀ I, Z.matrixIdentity_3 ω I₀ I = (Matrix.of fun i p => Z.natDegreeIdentity ω (I i) (δ p)).det)
    (hvalImpl : ∀ a p, Z.natDegreeIdentity ω a (δ p) = Z.matrixIdentity_3 ω I₀ (Function.update I₀ p a))
    (X : Derivation ℚ Z.K Z.K) :
    (∀ I, X (Z.matrixIdentity_3 ω I₀ I) = 0) ↔ ∀ a p, X (Z.natDegreeIdentity ω a (δ p)) = 0 := by
  constructor
  · intro h a p
    rw [hvalImpl]
    exact h _
  · intro h I
    rw [logHeightLeNum]
    exact detEqZero_6 X _ fun i j => by simpa using h (I i) j

theorem intermediateFieldIffMatrixIdentity (I₀ : Fin Z.n → Fin ω.g) (X : Derivation ℚ Z.K Z.K) :
    (∀ y ∈ IntermediateField.adjoin ℚ (Set.range (Z.matrixIdentity_3 ω I₀)), X y = 0) ↔
      ∀ I, X (Z.matrixIdentity_3 ω I₀ I) = 0 := by
  constructor
  · intro h I
    exact h _ (IntermediateField.subset_adjoin _ _ ⟨I, rfl⟩)
  · intro h y hy
    exact valueEqZero_287 X (by rintro _ ⟨I, rfl⟩; exact h I) hy

end IsAlgClosedCharZeroCondition_2

end Corollaries.GeneratedCotangent
