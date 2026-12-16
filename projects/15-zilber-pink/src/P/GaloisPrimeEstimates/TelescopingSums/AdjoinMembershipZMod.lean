module
public import P.GaloisReductionEstimates.RationalPointHeights.LogLeZMod
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.GaloisPrimeEstimates.TelescopingSums.ZModEqComb
public import P.GaloisPrimeEstimates.TelescopingSums.DistLeAdd
public import P.GaloisPrimeEstimates.TelescopingSums.ExpIdentityGtMatrix
public import P.GaloisPrimeEstimates.TelescopingSums.ExpIdentityGt
public import P.GaloisPrimeEstimates.TelescopingSums.MatrixConditionEqSubmoduleMatrix
public import P.GaloisPrimeEstimates.TelescopingSums.DistLeSqrt
public import P.GaloisReductionEstimates.UniformModularVariables.SpanUnivIdentity
public import P.GaloisPrimeEstimates.TelescopingSums.RpowNonnegConditionMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {adjoinMembership : κ → ℕ} [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership]

namespace AdjoinMembershipNeZeroScData

def adjoinMembershipZMod (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership) (X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership) : w.W.M.F :=
  (w.spanUniv_2 (fun i : κ × Fin D.N => D.adjoinMembership_3 i.1) (fun i o => zModQ (adjoinMembership i.1) (X i o)) ⊞₂
      (w.spanUniv_2 (fun i : κ × Fin D.N => D.JB i.1) X ⊞₂ entropyFiltration w.W (fun o i => zMod_18 (adjoinMembership i.1) (D.v' i.1) (X i o)))) ⊞₂
    entropyFiltration w.W (fun o i => zModExpIdentity_2 w.m0 (D.M i.1) D.v₁ (adjoinMembership i.1) (X i o))

end AdjoinMembershipNeZeroScData

open Classical in
theorem AdjoinMembershipNeZeroScData.matrixConditionEqSubmoduleMatrix_2 (hH : NeZeroMeasurableConditionCondition L) (hR : PrimesCardCondition L) (cardCondition_63 : CardCondition_12 L) :
    ∃ cG : ℕ, ∀ {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {adjoinMembership : κ → ℕ}
      [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership] (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership), cG ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c →
    ∀ X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership, IsUniformLocal (fun o i => X i o) →
    ∃ (ŷ subringMvPolynomial : w.W.M.F) (carrierInProof : Type) (_ : Fintype carrierInProof) (Z : MixedSampleSpace → carrierInProof),
      IsUniformLocal (fun o => ((fun i => X i o), Z o)) ∧
      IsPolarToInvariants ŷ ∧ ŷ.firstMoment = 0 ∧ IsFixedByStabilizer (fun o i => X i o) ŷ ∧
      dist (D.adjoinMembershipZMod X) ŷ ≤ (D.scInProof.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N) ∧
      IsPolarToInvariants subringMvPolynomial ∧ subringMvPolynomial.firstMoment = 0 ∧ IsFixedByStabilizer Z subringMvPolynomial ∧
      w.IsHomogeneousSubalgebraCondition subringMvPolynomial (D.scInProof.T ^ cG) (D.g.β * D.scInProof.T ^ cG) (D.scInProof.T ^ 20)⁻¹ ∧
      (∀ p ∈ D.Ps, (w.surjectiveIffValuation p).b (ŷ ⊞₂ subringMvPolynomial) ((D.ν X).n p) ≤
        ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.TopGoodCutEqnData i.1)) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.scInProof.T) ∧
      conePairing (ŷ ⊞₂ subringMvPolynomial) (D.IsAlgebraicCoeffCondition X) ≤ ∑ i : κ × Fin D.N, Real.log (Nat.card (D.TopGoodCutEqnData i.1)) +
        Fintype.card κ * D.N / D.scInProof.T ∧
      radius (ŷ ⊞₂ subringMvPolynomial) ^ 2 ≤ D.scInProof.T ^ 9 := by
  obtain ⟨mvPolynomialBound, hC⟩ := TilesIsGaloisTheory.expIdentityGt_3 cardCondition_63
  obtain ⟨cF, hF⟩ := TilesIsGaloisTheory.expIdentityGtMatrix hH hR
  obtain ⟨subringInProof_20, hJImpl⟩ := TilesIsGaloisTheory.zModEqComb hH (max (max mvPolynomialBound cF) 20)
  refine ⟨max (max subringInProof_20 (4 * max (max mvPolynomialBound cF) 20 + 4)) (max mvPolynomialBound cF), ?_⟩
  intro w c c₁ k κ _ _ adjoinMembership _ powIdentityMembership _ D rangeConst hk hc X hX
  set a := max (max mvPolynomialBound cF) 20 with mvPowerSeriesSlice
  have hcJ : subringInProof_20 ≤ c₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) rangeConst
  have ha4 : 4 * a + 4 ≤ c₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) rangeConst
  have hcCImpl : mvPolynomialBound ≤ c₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) rangeConst
  have hcF : cF ≤ c₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) rangeConst
  have hLeMaxRightIdentity_23 : 20 ≤ a := le_max_right _ _
  have matrixIdentity_56 : mvPolynomialBound ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have haF : cF ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
  haveI := TilesIsGaloisTheory.neZeroInProof_2 D
  obtain ⟨s, s₁, sU, hs, h₁, hU⟩ := TilesIsGaloisTheory.existsDualConditionCoefficientNorm D a hLeMaxRightIdentity_23 ha4 hk
  have hs' := hs
  obtain ⟨-, hsn, -, hsY, hsTImpl, -, -, constantZeroNumberField, hSMemR⟩ := hs'
  have hsn' : s.n = D.sc.n := hsn.trans D.dualCondition_2.2.1
  have hDualConditionIdentity : s.Y = D.sc.Y := hsY.trans D.dualCondition_2.2.2.2.1
  have hUe : sU.e = s.T ^ 2 * s.e := hU.2.2.2.2.2.2.1
  obtain ⟨adjoinMembership_3, JB, adjoinMembership_35, J, hJA, hJB⟩ := hJImpl D hcJ hk hc s s₁ hs h₁
  have submoduleZMod_127 := TilesIsGaloisTheory.distLeAdd_25 D hLeMaxRightIdentity_23 hs h₁ hU adjoinMembership_3 JB adjoinMembership_35 J
  have hArtinLSeriesIdentity_3 := PairMemDomUpperData.distLeSqrt_2 (w := w) s s₁ D.g D.σ (fun i : κ × Fin D.N => D.finiteTypeEqSpec i.1)
    (fun i => D.iA i.1) (fun i => D.tA i.1) (m0 := w.m0) (v₁ := D.v₁) (q := powIdentityMembership) (M := fun i => D.M i.1)
    (v' := fun i => D.v' i.1) (adjoinMembership := fun i => adjoinMembership i.1)
    (fun i => by rw [D.hAdjoinMembershipEqProd i.1]; simp only [AdjoinMembershipNeZeroScData.M, AdjoinMembershipNeZeroScData.N₀]; ring) (fun i => D.hAdjoinMembershipIdentity i.1)
    (fun i => adjoinMembership_3 i.1) (fun i => JB i.1) (fun i => J i.1) (ρ := 50 * s.e + 50 * sU.e)
    (fun i Y hY => submoduleZMod_127 i.1 Y hY) X hX
  obtain ⟨carrierInProof, hCarrierBound, Z, subringMvPolynomial, hXZ, naturalInProof_41, overIndep_2, hCsubN, hValuationIdentity_2, modMonomialInProof, hSn, hSA, hSb⟩ :=
    hC D hcCImpl hk hc s hsn' hDualConditionIdentity hsTImpl (PairMemDomUpperData.RpowNonnegCondition.mono w matrixIdentity_56 hSMemR) J X hX
  have hHsnIdentity := hF D hcF hk hc s hsn' hDualConditionIdentity hsTImpl (PairMemDomUpperData.RpowNonnegCondition.mono w haF hSMemR) J X hX
  obtain ⟨minpolyInProof_4, hymImpl, nonnegativeGt, hynImpl⟩ := TilesIsGaloisTheory.matrixConditionEqSubmoduleMatrix D (by omega) hk hsTImpl J X hX
  have hswap := PairMemDomUpperData.spanUnivIdentity_4 w (fun i : κ × Fin D.N => J i.1) (TilesIsGaloisTheory.submoduleExpIdentity_11 D X)
    (fun i o => D.toNNRealInProof_11 X i o) Z subringMvPolynomial naturalInProof_41 overIndep_2 ⟨hCsubN, modMonomialInProof⟩
  have hTBound_2 : (100 : ℝ) ≤ D.scInProof.T := D.scInProof.tEqLeSelfPowLe
  have hρ : 50 * s.e + 50 * sU.e ≤ (D.scInProof.T ^ 5)⁻¹ := by
    rw [hUe, constantZeroNumberField, hsTImpl]
    have hEqInProof_37 : 0 < D.scInProof.T ^ a := by positivity
    have hpowImpl : D.scInProof.T ^ 8 ≤ D.scInProof.T ^ a := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (50 + 50 * D.scInProof.T ^ 2) * D.scInProof.T ^ 5 ≤ D.scInProof.T ^ 8 := by
      have : 50 + 50 * D.scInProof.T ^ 2 ≤ D.scInProof.T ^ 3 := by nlinarith
      calc (50 + 50 * D.scInProof.T ^ 2) * D.scInProof.T ^ 5 ≤ D.scInProof.T ^ 3 * D.scInProof.T ^ 5 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = D.scInProof.T ^ 8 := by ring
    rw [show 50 * (D.scInProof.T ^ a)⁻¹ + 50 * (D.scInProof.T ^ 2 * (D.scInProof.T ^ a)⁻¹) =
        (50 + 50 * D.scInProof.T ^ 2) / D.scInProof.T ^ a by ring, div_le_iff₀ hEqInProof_37, inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    linarith
  refine ⟨w.spanUniv_8 (fun i : κ × Fin D.N => J i.1) (TilesIsGaloisTheory.submoduleExpIdentity_11 D X) ⊞₂
      entropyFiltration w.W (fun o i => D.toNNRealInProof_11 X i o), subringMvPolynomial, carrierInProof, hCarrierBound, Z, hXZ, minpolyInProof_4, hymImpl, nonnegativeGt, ?_, hCsubN, hValuationIdentity_2, modMonomialInProof,
      hSA _ (le_trans (le_max_left _ _) (le_max_right _ _)), ?_, ?_, ?_⟩
  · have e1 : D.adjoinMembershipZMod X = (w.spanUniv_2 (fun i : κ × Fin D.N => adjoinMembership_3 i.1) (fun i o => zModQ (adjoinMembership i.1) (X i o)) ⊞₂
          (w.spanUniv_2 (fun i : κ × Fin D.N => JB i.1) X ⊞₂ entropyFiltration w.W (fun o i => zMod_18 (adjoinMembership i.1) (D.v' i.1) (X i o)))) ⊞₂
        entropyFiltration w.W (fun o i => zModExpIdentity_2 w.m0 (D.M i.1) D.v₁ (adjoinMembership i.1) (X i o)) := by
      simp only [AdjoinMembershipNeZeroScData.adjoinMembershipZMod, PairMemDomUpperData.spanUniv_2, hJA, hJB]
    rw [e1]
    refine hArtinLSeriesIdentity_3.trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
  · intro p hp
    rw [hswap]
    exact hSb p hp
  · rw [hswap]
    have h := PairMemDomUpperData.matrixLeLog_2 w (fun i : κ × Fin D.N => J i.1) (TilesIsGaloisTheory.submoduleExpIdentity_11 D X)
      (fun i o => D.toNNRealInProof_11 X i o) Z subringMvPolynomial naturalInProof_41 overIndep_2 ⟨hCsubN, modMonomialInProof⟩ D.N₀ (θ := 1 / s.T) hHsnIdentity
    clear hC hF hJImpl submoduleZMod_127 hArtinLSeriesIdentity_3
    rw [hsTImpl] at h
    refine (le_of_eq rfl).trans (h.trans (le_of_eq ?_))
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  · rw [hswap, PairMemDomUpperData.spanUnivIdentity_5 w (fun i : κ × Fin D.N => J i.1) (TilesIsGaloisTheory.submoduleExpIdentity_11 D X)
      (fun i o => D.toNNRealInProof_11 X i o) Z subringMvPolynomial naturalInProof_41 overIndep_2 ⟨hCsubN, modMonomialInProof⟩]
    have h0 := valueNonneg subringMvPolynomial
    have h8Impl : radius subringMvPolynomial ^ 2 ≤ D.scInProof.T ^ 8 := by
      calc radius subringMvPolynomial ^ 2 ≤ (D.scInProof.T ^ 4) ^ 2 := pow_le_pow_left₀ h0 hSn 2
        _ = D.scInProof.T ^ 8 := by ring
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
