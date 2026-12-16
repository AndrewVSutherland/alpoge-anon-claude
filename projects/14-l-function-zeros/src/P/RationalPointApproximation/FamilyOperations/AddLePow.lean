module
public import P.RationalPointApproximation.FamilyOperations.DistBound
public import P.RationalPointApproximation.FamilyOperations.DistLeAdd
public import P.RationalPointApproximation.FamilyOperations.NNRealMatrix
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.RationalPointApproximation.FamilyOperations.SupportMonomialAppDataGt
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.DetNeZeroOnePoint
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero
import P.RationalPointApproximation.StepIntegrals.LastCases
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.HFLeSupTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.PrimeNeZeroLamSideData

theorem matrixBound_124 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hBZ : IsUniformLocal (pairVariables B Z))
    (D D₁ : BinaryForms.Data w.A.M K) (hCastSuccIdentity : ∀ u, D.g u = zMod_9 (ν u)) (hCastSuccEqZMod : ∀ u, D₁.g u = zMod_9 (ν u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, IsFixedByStabilizer Z (P u)) (hQ : ∀ u, IsFixedByStabilizer B (Q u)) {δ₀ : ℝ} {δ₁ : Fin K → ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (submoduleMatrix_215 : IsFixedByStabilizer Z c) (hc0 : c.firstMoment = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ entropyFiltration w.A.toGaussianGeometry B) (c ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ≤ ε) :
    conePairing (D₁.saturatedFiltration.fiber ((s : ℚ), 1)) x ≤ conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) c +
      radius x * ((∑ u, δ₁ u + 14 * K)) + radius c * (K * (δ₀ + 2)) +
      (radius (D₁.saturatedFiltration.fiber ((s : ℚ), 1)) + ((∑ u, δ₁ u + 14 * K))) * ε := by
  classical
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have hε0 : 0 ≤ ε := le_trans dist_nonneg hε
  have hB : IsUniformLocal B := IsUniformLocal.comp hBZ (FamilyOperations.toFunInvFunMap_2 (Γ := Γ) (Φ := Δ))
  have hind : Indep B Z := IsUniformLocal.pEqZero hBZ
  choose tendstoGtAtTop hr0 using fun u => DistCommMeasureTheoryTheory.distBound_102 w (P u)
  choose r1 hr1 using fun u => DistCommMeasureTheoryTheory.distBound_102 w (Q u)
  set R₀ : ℕ := Finset.univ.sup tendstoGtAtTop with hR₀
  set R₁ : ℕ := Finset.univ.sup r1 with hR₁
  have ha : ∀ u, dist (P u) (BinaryForms.roundedTruncation R₀ (P u)) ≤ 2 := fun u =>
    hr0 u R₀ (Finset.le_sup (Finset.mem_univ u))
  have hb : ∀ u, dist (Q u) (BinaryForms.roundedTruncation R₁ (Q u)) ≤ 2 := fun u =>
    hr1 u R₁ (Finset.le_sup (Finset.mem_univ u))
  set a : Fin K → w.A.M.F := fun u => BinaryForms.roundedTruncation R₀ (P u) with hAEqAdd_2
  set b : Fin K → w.A.M.F := fun u => BinaryForms.roundedTruncation R₁ (Q u) with hBEqMatrix
  have hia : ∀ u, BinaryForms.IsIntegerStepWithin (a u) R₀ := fun u => BinaryForms.rangeStepIdentity R₀ _
  have hib : ∀ u, BinaryForms.IsIntegerStepWithin (b u) R₁ := fun u => BinaryForms.rangeStepIdentity R₁ _
  have hSupportMonomialIdentity_9 : ∀ u, BinaryForms.IsIntegerStepWithin (b u ⊞₂ a u) (R₁ + R₀) := fun u => BinaryForms.IsIntegerStepWithin.box (hib u) (hia u)
  have hfaImpl : ∀ u, IsFixedByStabilizer Z (a u) := fun u => submoduleMatrixSupportMonomial_2 (hP u) R₀
  have hfb : ∀ u, IsFixedByStabilizer B (b u) := fun u => submoduleMatrixSupportMonomial_2 (hQ u) R₁
  have hptImpl : FamilyOperations.GcdCondition ν (s, 1) := ⟨by simp, fun v => by simpa using sub_ne_zero.2 (hs v)⟩
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have haddImpl : dist ((FamilyOperations.dataInProof hν (fun u => b u ⊞₂ a u) (R₁ + R₀) hSupportMonomialIdentity_9).saturatedFiltration.fiber ((s : ℚ), 1))
      ((FamilyOperations.dataInProof hν b R₁ hib).saturatedFiltration.fiber ((s : ℚ), 1) ⊞₂ (FamilyOperations.dataInProof hν a R₀ hia).saturatedFiltration.fiber ((s : ℚ), 1)) ≤
        10 * K := by
    simpa using FamilyOperations.distLeMul_21 hν hptImpl hBZ hib hia hSupportMonomialIdentity_9 hfb hfaImpl
  set F₁ := D₁.saturatedFiltration.fiber ((s : ℚ), 1) with hF₁
  set F := D.saturatedFiltration.fiber ((s : ℚ), 1) with hF
  set F₂ := (FamilyOperations.dataInProof hν (fun u => b u ⊞₂ a u) (R₁ + R₀) hSupportMonomialIdentity_9).saturatedFiltration.fiber ((s : ℚ), 1) with hF₂
  set F' := (FamilyOperations.dataInProof hν b R₁ hib).saturatedFiltration.fiber ((s : ℚ), 1) with hF'
  set F₀ := (FamilyOperations.dataInProof hν a R₀ hia).saturatedFiltration.fiber ((s : ℚ), 1) with hF₀
  set y := entropyFiltration w.A.toGaussianGeometry B with hy
  have h12 : dist F₁ F₂ ≤ ∑ u, δ₁ u + 4 * K := by
    have hd := BinaryForms.distBound_11 D₁ (FamilyOperations.dataInProof hν (fun u => b u ⊞₂ a u) (R₁ + R₀) hSupportMonomialIdentity_9)
      (by rw [dataEqZMod]; funext u; exact hCastSuccEqZMod u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((FamilyOperations.dataInProof hν (fun u => b u ⊞₂ a u) (R₁ + R₀) hSupportMonomialIdentity_9).z u) ≤ δ₁ u + 4 := by
      intro u
      show dist (D₁.z u) (b u ⊞₂ a u) ≤ δ₁ u + 4
      have e1 := dist_triangle (D₁.z u) (P u ⊞₂ Q u) (b u ⊞₂ a u)
      have e2 := RadialMetricAction.distBound (P u) (Q u) (a u) (b u)
      rw [RadialMetricAction.boxMidIdentityEq (b u) (a u)] at e1 ⊢
      linarith [h1 u, ha u, hb u]
    calc dist F₁ F₂ ≤ _ := hd
      _ ≤ ∑ u : Fin K, (δ₁ u + 4) := Finset.sum_le_sum fun u _ => hl u
      _ = ∑ u, δ₁ u + 4 * K := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h0F : dist F₀ F ≤ K * (δ₀ + 2) := by
    have hd := BinaryForms.distBound_11 (FamilyOperations.dataInProof hν a R₀ hia) D
      (by rw [dataEqZMod]; funext u; exact (hCastSuccIdentity u).symm) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist ((FamilyOperations.dataInProof hν a R₀ hia).z u) (D.z u) ≤ δ₀ + 2 := by
      intro u
      show dist (a u) (D.z u) ≤ δ₀ + 2
      have e1 := dist_triangle (a u) (P u) (D.z u)
      have e2 := dist_comm (a u) (P u)
      have e3Impl := dist_comm (P u) (D.z u)
      linarith [h0 u, ha u]
    calc dist F₀ F ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₀ + 2) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₀ + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set z₂ := F' ⊞₂ F₀ with hz₂
  have hz : dist F₁ z₂ ≤ (∑ u, δ₁ u + 14 * K) := by
    linarith [dist_triangle F₁ F₂ z₂]
  have hSubmoduleMatrixIdentity_14 : IsFixedByStabilizer B F' := submoduleMatrixData hν b R₁ hib hfb hp0
  have hSubmoduleMatrixIdentity_18 : IsFixedByStabilizer Z F₀ := submoduleMatrixData hν a R₀ hia hfaImpl hp0
  have hy0 : y.firstMoment = 0 := by simpa using ArtinLSeries.FamImpl.valueEqZero_61 (w := w) 1 B hB
  have hfy : IsFixedByStabilizer B y := by simpa using ArtinLSeries.FamImpl.submoduleMatrix_53 (w := w) 1 B hB
  have hN := distIdentity_2 (W := w.A.toGaussianGeometry) hind (x := F'.shiftByNegFirstMoment) (x' := y) (y := F₀.shiftByNegFirstMoment) (y' := c)
    (matrixCondition_2 (L2Filtration.valueEqZero_13 hm F')) (matrixCondition_2 hy0)
    (matrixCondition_2 (by rw [L2Filtration.addIdentity, L2Filtration.valueEqZero_13 hm, hy0]; ring)) (submoduleMatrix_106 hSubmoduleMatrixIdentity_14) hfy (submoduleMatrix_106 hSubmoduleMatrixIdentity_18) submoduleMatrix_215
  have hctr : (F' ⊞₂ F₀).shiftByNegFirstMoment = F'.shiftByNegFirstMoment ⊞₂ F₀.shiftByNegFirstMoment := by
    show (F' ⊞₂ F₀).shift (-(F' ⊞₂ F₀).firstMoment) = F'.shift (-F'.firstMoment) ⊞₂ F₀.shift (-F₀.firstMoment)
    rw [L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq F' (F₀.shift _), L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq F₀ F',
      L2Filtration.natAbsIdentity, L2Filtration.addIdentity]
    congr 1
    ring
  have hTsumEqZeroAdd : (y ⊞₂ c).firstMoment = 0 := by rw [L2Filtration.addIdentity, hy0, hc0]; ring
  have h4 : conePairing z₂ (c ⊞₂ y) = conePairing F₀ c + conePairing F' y := by
    have e1 : conePairing z₂ (c ⊞₂ y) = conePairing z₂.shiftByNegFirstMoment (y ⊞₂ c) := by
      rw [RadialMetricAction.boxMidIdentityEq c y]
      show conePairing z₂ (y ⊞₂ c) = conePairing (z₂.shift (-z₂.firstMoment)) (y ⊞₂ c)
      rw [L2Filtration.matrixIdentity_33, hTsumEqZeroAdd]; ring
    have e2 : conePairing F'.shiftByNegFirstMoment y = conePairing F' y := by
      show conePairing (F'.shift (-F'.firstMoment)) y = conePairing F' y
      rw [L2Filtration.matrixIdentity_33, hy0]; ring
    have e3Impl : conePairing F₀.shiftByNegFirstMoment c = conePairing F₀ c := by
      show conePairing (F₀.shift (-F₀.firstMoment)) c = conePairing F₀ c
      rw [L2Filtration.matrixIdentity_33, hc0]; ring
    rw [e1, hz₂, hctr, hN.2.1, e2, e3Impl]; ring
  have h5 : conePairing F' y + conePairing F₀ y ≤ conePairing z₂ y := by
    have e := RadialMetricAction.matrixBound y F' F₀
    rw [RadialMetricAction.matrixIdentity y F', RadialMetricAction.matrixIdentity y F₀, RadialMetricAction.matrixIdentity y] at e
    exact e
  have h6Impl : conePairing F₀ y = 0 := (matrixIdentity_19 (W := w.A.toGaussianGeometry) hind.symm hSubmoduleMatrixIdentity_18).2
  have h2 := RadialMetricAction.matrixBound z₂ x y
  have h3 : conePairing z₂ (x ⊞₂ y) ≤ conePairing z₂ (c ⊞₂ y) + radius z₂ * ε := by
    have e := RadialMetricAction.matrixLeDist_2 z₂ (x ⊞₂ y) (c ⊞₂ y)
    have e' := mul_le_mul_of_nonneg_left hε (valueNonneg z₂)
    linarith [le_abs_self (conePairing z₂ (x ⊞₂ y) - conePairing z₂ (c ⊞₂ y))]
  have h1Impl : conePairing F₁ x ≤ conePairing z₂ x + radius x * ((∑ u, δ₁ u + 14 * K)) := by
    have e := RadialMetricAction.matrixLeDist_2 x F₁ z₂
    rw [RadialMetricAction.matrixIdentity x F₁, RadialMetricAction.matrixIdentity x z₂] at e
    have e' := mul_le_mul_of_nonneg_left hz (valueNonneg x)
    linarith [le_abs_self (conePairing F₁ x - conePairing z₂ x)]
  have h7 : conePairing F₀ c ≤ conePairing F c + radius c * (K * (δ₀ + 2)) := by
    have e := RadialMetricAction.matrixLeDist_2 c F₀ F
    rw [RadialMetricAction.matrixIdentity c F₀, RadialMetricAction.matrixIdentity c F] at e
    have e' := mul_le_mul_of_nonneg_left h0F (valueNonneg c)
    linarith [le_abs_self (conePairing F₀ c - conePairing F c)]
  have h8Impl : radius z₂ ≤ radius F₁ + ((∑ u, δ₁ u + 14 * K)) := by
    have e := MvPolynomialReflMoveIntegerCases.distBound_15 z₂ F₁
    rw [dist_comm] at e
    linarith
  have h9Impl := mul_le_mul_of_nonneg_right h8Impl hε0
  linarith


theorem addLePow_74 {k K a ε σ' T e₀ M Θ c casesZero hLamEqLamSubmodule S sM D : ℝ}
    (hk : 1 ≤ k) (hK0 : 0 ≤ K) (hK : K ≤ k + 1) (ha0 : 0 ≤ a) (haTImpl : a ≤ T) (ha : a ≤ 2 * (sM * Θ))
    (hA1 : sM * Θ ≤ M * Θ ^ 2) (hA2 : sM * Θ ≤ sM * Θ ^ 2) (hPowNonneg_2 : 0 ≤ M * Θ ^ 2) (hPowNonneg_3 : 0 ≤ sM * Θ ^ 2)
    (hc : 200 ≤ c) (hε0 : 0 ≤ ε) (hSubMemPow : ε ≤ 1) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (he₀ : 0 ≤ e₀)
    (hD0 : 0 ≤ D) (frameInProof_25 : D ≤ 5) (hCasesZeroNonneg : 0 ≤ casesZero) (hnx : casesZero ≤ a + ε) (hS : S ≤ K + D * k * σ' * ε)
    (hAddBound_16 : hLamEqLamSubmodule ≤ S + 3 * k * σ' * T) :
    casesZero * (S + 14 * K) + a * (K * (e₀ + 2)) + (hLamEqLamSubmodule + (S + 14 * K)) * ε ≤
      c * Θ ^ 2 * (M * k + (k + 1) * e₀ * sM) / 2 + k * σ' * (3 * T ^ 2 * ε) := by
  have hk0Impl : 0 ≤ k := by linarith
  have algebraMapInProof_146 : 0 ≤ σ' := by linarith
  have hT0Impl : 0 ≤ T := by linarith
  have hP : 0 ≤ k * σ' * ε := by positivity
  have hK2 : K ≤ 2 * k := by linarith
  have hNorm : casesZero * (S + 14 * K) ≤ casesZero * (15 * K + D * (k * σ' * ε)) :=
    mul_le_mul_of_nonneg_left (by linarith) hCasesZeroNonneg
  have hNorm_2 : casesZero * (15 * K + D * (k * σ' * ε)) ≤ (a + ε) * (15 * K + D * (k * σ' * ε)) :=
    mul_le_mul_of_nonneg_right hnx (by positivity)
  have f1 : D * (k * σ' * ε) * a ≤ 5 * (k * σ' * ε) * T :=
    mul_le_mul (mul_le_mul_of_nonneg_right frameInProof_25 hP) haTImpl ha0 (by positivity)
  have f2 : D * (k * σ' * ε) * ε ≤ 5 * (k * σ' * ε) * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_right frameInProof_25 hP) hSubMemPow hε0 (by positivity)
  have f3Impl : K * ε ≤ 2 * k * σ' * ε := by
    have h1 : K * ε ≤ 2 * k * ε := mul_le_mul_of_nonneg_right hK2 hε0
    have h2 : 2 * k * ε * 1 ≤ 2 * k * ε * σ' := mul_le_mul_of_nonneg_left hσ (by positivity)
    linarith
  have f4 : K * a ≤ 2 * k * (2 * (sM * Θ)) := mul_le_mul hK2 ha ha0 (by positivity)
  have f5 : K * e₀ * a ≤ (k + 1) * e₀ * (2 * (sM * Θ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hK he₀) ha ha0 (by positivity)
  have pairIdentity_2 : k * (sM * Θ) ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left hA1 hk0Impl
  have valueEqZero_24 : (k + 1) * e₀ * (sM * Θ) ≤ (k + 1) * e₀ * (sM * Θ ^ 2) :=
    mul_le_mul_of_nonneg_left hA2 (by positivity)
  have subgroupRelFderivIdentity : 200 * (k * (M * Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have subgroupRelFderivIdentity_2 : 200 * ((k + 1) * e₀ * (sM * Θ ^ 2)) ≤ c * ((k + 1) * e₀ * (sM * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have mulOneMonomialIdentityGt : k * σ' * ε * (8 * T + 77) ≤ k * σ' * ε * T ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP
  have hPowEqLeTrans_20 : hLamEqLamSubmodule * ε ≤ (S + 3 * k * σ' * T) * ε := mul_le_mul_of_nonneg_right hAddBound_16 hε0
  have hAddEqValuation_2 : S * ε ≤ (K + D * k * σ' * ε) * ε := mul_le_mul_of_nonneg_right hS hε0
  have hX1 : 0 ≤ k * (M * Θ ^ 2) := mul_nonneg hk0Impl hPowNonneg_2
  have hX2 : 0 ≤ (k + 1) * e₀ * (sM * Θ ^ 2) := by positivity
  have varsX : 0 ≤ k * σ' * ε * T ^ 2 := by positivity
  linarith [hNorm, hNorm_2, f1, f2, f3Impl, f4, f5, pairIdentity_2, valueEqZero_24, subgroupRelFderivIdentity, subgroupRelFderivIdentity_2, mulOneMonomialIdentityGt, hPowEqLeTrans_20, hAddEqValuation_2]

end ArtinLSeries.BoxTileEstimates.HFLeSupTheory
