import Mathlib
import P.TranscendenceValuations.FunctionFieldHeights.NotDvdMulOfDvdLeftDvdMulOfDvdRight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial FunctionFieldHeights
noncomputable section

open Classical in
def isLocalRingResidueField_4 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (a : Ω) : IsLocalRing.ResidueField W :=
  if h : a ∈ W then IsLocalRing.residue W ⟨a, h⟩ else 0

def AlgebraMapCondition_27 {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier) (W : ValuationSubring Ω) {Ω' : Type}
    [Field Ω'] [Algebra (ratFuncAlgebraicClosure V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω') : Prop :=
  ∀ a : AlgebraicClosureCarrier, a ∈ V → algebraMap AlgebraicClosureCarrier Ω a ∈ W ∧ φ (isLocalRingResidueField_4 W (algebraMap AlgebraicClosureCarrier Ω a)) = algebraMap (ratFuncAlgebraicClosure V) Ω' (isLocalRingResidue V a)

def MvPolynomialCoeffCondition_6 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier) (W : ValuationSubring Ω)
    (u : S.ι → Ω) : Prop :=
  (∀ i, u i ∈ W) ∧ ∀ P : MvPolynomial S.ι AlgebraicClosureCarrier, (∀ m, P.coeff m ∈ V) → (W.valuation (aeval u P) < 1 ↔ mvPolynomialInProof_256 V P ∈ idealMvPolynomial_8 S V)

theorem isLocalRingIdentity_9 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) {a : Ω} (h : a ∈ W) :
    isLocalRingResidueField_4 W a = IsLocalRing.residue W ⟨a, h⟩ := by
  simp [isLocalRingResidueField_4, h]

theorem aevalIdentity_434 {σ Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier) (W : ValuationSubring Ω) {Ω' : Type}
    [Field Ω'] [Algebra (ratFuncAlgebraicClosure V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω') (hφ : AlgebraMapCondition_27 V W φ) (u : σ → Ω)
    (hu : ∀ i, u i ∈ W) (P : MvPolynomial σ AlgebraicClosureCarrier) (hP : ∀ m, P.coeff m ∈ V) :
    φ (isLocalRingResidueField_4 W (aeval u P)) = aeval (fun i => φ (isLocalRingResidueField_4 W (u i))) (mvPolynomialInProof_256 V P) := by
  classical
  have hc : ∀ m, algebraMap AlgebraicClosureCarrier Ω (P.coeff m) ∈ W := fun m => (hφ _ (hP m)).1
  let x : W := ∑ m ∈ P.support,
    (⟨algebraMap AlgebraicClosureCarrier Ω (P.coeff m), hc m⟩ : W) * ∏ i ∈ m.support, (⟨u i, hu i⟩ : W) ^ m i
  have hx : (x : Ω) = aeval u P := by
    rw [aeval_def, eval₂_eq]
    rw [← W.subtype_apply x, map_sum]
    simp only [W.subtype_apply, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
  have hres : isLocalRingResidueField_4 W (aeval u P) = IsLocalRing.residue W x := by
    rw [← hx]
    exact isLocalRingIdentity_9 W x.2
  rw [hres, mvPolynomialInProof_256, map_sum]
  simp only [map_sum, map_mul, map_prod, map_pow, aeval_monomial, Finsupp.prod]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← isLocalRingIdentity_9 W (hc m), (hφ _ (hP m)).2]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [isLocalRingIdentity_9 W (hu i)]

theorem coeffIdentity_372 {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (P : MvPolynomial σ AlgebraicClosureCarrier)
    (m : σ →₀ ℕ) : (mvPolynomialInProof_256 V P).coeff m = isLocalRingResidue V (P.coeff m) := by
  classical
  simp only [mvPolynomialInProof_256, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm]
    simp only [isLocalRingResidue, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem coeffEqQ_2 {σ : Type} (V : ValuationSubring AlgebraicClosureCarrier) (Q : MvPolynomial σ (ratFuncAlgebraicClosure V)) :
    ∃ P : MvPolynomial σ AlgebraicClosureCarrier, (∀ m, P.coeff m ∈ V) ∧ mvPolynomialInProof_256 V P = Q := by
  obtain ⟨P₀, hP₀⟩ := map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective Q
  refine ⟨map V.subtype P₀, fun m => ?_, ?_⟩
  · rw [coeff_map]
    exact (P₀.coeff m).2
  · ext m
    rw [coeffIdentity_372, coeff_map, ← hP₀, coeff_map]
    simp only [isLocalRingResidue, ValuationSubring.subtype_apply, SetLike.coe_mem, ↓reduceDIte]

theorem generalPositionGt_3 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (V : ValuationSubring AlgebraicClosureCarrier) (h : ValuationSubringCoefCoeffCoefData S V)
    (W : ValuationSubring Ω) {Ω' : Type} [Field Ω'] [Algebra (ratFuncAlgebraicClosure V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω')
    (hφ : AlgebraMapCondition_27 V W φ) (u : S.ι → Ω) (hu : MvPolynomialCoeffCondition_6 S V W u) : (twoLePrime S V h).GeneralPositionImpl (fun i => φ (isLocalRingResidueField_4 W (u i))) := by
  obtain ⟨hElimInrIdentity, hiff⟩ := hu
  have key : ∀ Q, aeval (fun i : S.ι => φ (isLocalRingResidueField_4 W (u i))) Q = 0 ↔ Q ∈ idealMvPolynomial_8 S V := by
    intro Q
    obtain ⟨P, hIntermediateFieldIdentity, rfl⟩ := coeffEqQ_2 V Q
    have hmem : aeval u P ∈ W := by
      rw [aeval_def]
      exact eval₂_mem (fun m _ => (hφ _ (hIntermediateFieldIdentity m)).1) hElimInrIdentity
    rw [← hiff P hIntermediateFieldIdentity, ← aevalIdentity_434 V W φ hφ u hElimInrIdentity P hIntermediateFieldIdentity, map_eq_zero_iff φ φ.injective]
    simp only [isLocalRingResidueField_4, hmem, ↓reduceDIte]
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  ext Q
  exact key Q

