module
public import P.NumberFieldHouses.CandidateOrderBounds.MaxCandidateOrder
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms
open ArithmeticProofFramework MvPolynomial NumberField

namespace NumberFieldPrimeCondition_26

variable {p : ℕ} [Fact p.Prime]

theorem isUnitZMod_4 {n : ℤ} (h : ¬ (p : ℤ) ∣ n) :
    IsUnit ((n : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hc : WittVector.constantCoeff ((n : WittVector p (ResidueGeometry.PrimeFieldClosure p))) = (n : ResidueGeometry.PrimeFieldClosure p) :=
    map_intCast _ _
  rw [WittVector.constantCoeff_apply] at hc
  rw [hc]
  intro h0
  exact h ((CharP.intCast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p n).1 h0)

theorem isUnitInProof_68 {R : Type} [CommRing R] {d : ℕ}
    (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))) {x : R} {N : ℤ}
    (hx : ∏ i, σ i x = (N : WittVector p (ResidueGeometry.PrimeFieldClosure p))) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) :
    IsUnit (σ i x) :=
  isUnit_of_dvd_unit (hx ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (isUnitZMod_4 hN)

theorem rangeCoeffIdentity_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : rangeCoeff (map f G) 0 1 = f (rangeCoeff G 0 1) := by
  rw [rangeCoeff, rangeCoeff, eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

theorem polynomialIdentity_24 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : polynomialInProof_7 (map f G) = Polynomial.map f (polynomialInProof_7 G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [polynomialInProof_7]
  | add a b ha hb =>
    simp only [polynomialInProof_7] at ha hb ⊢
    rw [map_add, map_add, map_add, ha, hb, Polynomial.map_add]
  | mul_X a n ha =>
    simp only [polynomialInProof_7] at ha ⊢
    rw [map_mul, map_mul, map_mul, ha, Polynomial.map_mul, map_X, aeval_X, aeval_X]
    congr 1
    fin_cases n <;> simp

end NumberFieldPrimeCondition_26

theorem primePrimeIffPrimeInt_2 : NumberFieldPrimeCondition_26 := by
  intro hR F _ _ p _ d q σ hσ G s₀ n₀ M Δ wittVectorSubfield_16 u w hq hG hΔ hrootsInProof_8 hp
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  simp only [hpr.dvd_mul, not_or] at hp
  obtain ⟨⟨⟨hs, hn⟩, hM⟩, hN⟩ := hp
  have hIsUnitEqWittVector : ∀ i, IsUnit (σ i Δ) := NumberFieldPrimeCondition_26.isUnitInProof_68 σ (hσ Δ) hN
  have hlead : ∀ i, IsUnit (σ i (rangeCoeff G 0 1)) := fun i => by
    have h := hIsUnitEqWittVector i
    rw [hΔ, map_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have weierstrassCurve_32 : ∀ i, IsUnit (σ i wittVectorSubfield_16) := fun i => by
    have h := hIsUnitEqWittVector i
    rw [hΔ, map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hroots := fun i => hR p q (map (σ i) G) hq (hG.map _)
    (by rw [NumberFieldPrimeCondition_26.rangeCoeffIdentity_5]; exact hlead i) (σ i wittVectorSubfield_16) (u.map (σ i)) (w.map (σ i)) (weierstrassCurve_32 i)
    (by rw [NumberFieldPrimeCondition_26.polynomialIdentity_24, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hrootsInProof_8, Polynomial.map_C])
  choose θ hθ hAevalEqZero_5 using hroots
  refine ⟨⟨fun i => σ i (rangeCoeff G 0 1), θ, fun _ => ![(s₀ : WittVector p (ResidueGeometry.PrimeFieldClosure p)), n₀, M], hlead, hθ,
    ?_⟩, fun i => ?_, fun i => rfl⟩
  · intro i c
    fin_cases c
    · exact NumberFieldPrimeCondition_26.isUnitZMod_4 hs
    · exact NumberFieldPrimeCondition_26.isUnitZMod_4 hn
    · exact NumberFieldPrimeCondition_26.isUnitZMod_4 hM
  · rw [LocalResolutionData.natDegreeIdentity]
    dsimp only
    rw [← NumberFieldPrimeCondition_26.rangeCoeffIdentity_5]
    exact (hAevalEqZero_5 i).symm

end Arithmetic.BinaryForms
