module

public import P.RationalPointApproximation.FamilyOperations.AddLePow
import P.RationalPointApproximation.FamilyOperations.DistBound
import P.RationalPointApproximation.FamilyOperations.NNRealMatrix
import P.RationalPointApproximation.FamilyOperations.PointsHy
import P.RationalPointApproximation.FamilyOperations.SupportMonomialAppDataGt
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
import P.RationalPointApproximation.FamilyOperations.DistLeMul2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.HvvDetFinTwoOfTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

namespace HvvDetFinTwoOfTheory_2

open ArtinLSeries.PrimeNeZeroLamSideData

theorem submoduleMatrix_183 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {K : ℕ} (existsIsUnitFactorial : Fin K → Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0) {Γ : Type}
    {Z : MixedSampleSpace → Γ} (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, BinaryForms.IsIntegerStepWithin (y u) R) (hZImpl : ∀ u, IsFixedByStabilizer Z (y u))
    {p : ℚ × ℚ} (hp : p ≠ 0) : IsFixedByStabilizer Z ((supportMonomialData existsIsUnitFactorial hdetImpl hap y R hy).saturatedFiltration.fiber p) := by
  intro g hg
  have e : (fun u => g • y u) = y := funext fun u => hZImpl u g hg
  have hgy : ∀ u, BinaryForms.IsIntegerStepWithin (g • y u) R := fun u => by rw [hZImpl u g hg]; exact hy u
  have h := ArtinLSeries.PairwiseActTheory.supportMonomialAppDataGt existsIsUnitFactorial hdetImpl hap g y R hy hgy hp
  have key : ∀ (y' : Fin K → w.A.M.F) (h' : ∀ u, BinaryForms.IsIntegerStepWithin (y' u) R), y' = y →
      (supportMonomialData existsIsUnitFactorial hdetImpl hap y' R h').saturatedFiltration.fiber p = (supportMonomialData existsIsUnitFactorial hdetImpl hap y R hy).saturatedFiltration.fiber p := by
    rintro y' h' rfl
    rfl
  rw [key _ hgy e] at h
  exact h.symm

theorem matrixBound_264 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {K : ℕ} (existsIsUnitFactorial : Fin K → Matrix (Fin 2) (Fin 2) ℤ)
    (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1) (hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0)
    {s : ℤ} (hoff : ∀ v, existsIsUnitFactorial v 0 0 * s + existsIsUnitFactorial v 0 1 * 1 ≠ 0) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : MixedSampleSpace → Γ}
    {Z : MixedSampleSpace → Δ} (hBZ : IsUniformLocal (pairVariables B Z))
    (D D₁ : BinaryForms.Data w.A.M K) (hCastSuccIdentity : ∀ u, D.g u = intMatrixCast ℚ (existsIsUnitFactorial u)) (hCastSuccEqZMod : ∀ u, D₁.g u = intMatrixCast ℚ (existsIsUnitFactorial u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, IsFixedByStabilizer Z (P u)) (hQ : ∀ u, IsFixedByStabilizer B (Q u)) {δ₀ : ℝ} {δ₁ : Fin K → ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (submoduleMatrix_215 : IsFixedByStabilizer Z c) (hc0 : c.firstMoment = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ entropyFiltration w.A.toGaussianGeometry B) (c ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ≤ ε) :
    conePairing (D₁.saturatedFiltration.fiber ((s : ℚ), 1)) x ≤ conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) c +
      radius x * ((∑ u, δ₁ u + 14 * (K : ℝ))) + radius c * ((K : ℝ) * (δ₀ + 2)) +
      (radius (D₁.saturatedFiltration.fiber ((s : ℚ), 1)) + ((∑ u, δ₁ u + 14 * (K : ℝ)))) * ε := by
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
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have haddImpl : dist ((supportMonomialData existsIsUnitFactorial hdetImpl hap (fun u => b u ⊞₂ a u) (R₁ + R₀) hSupportMonomialIdentity_9).saturatedFiltration.fiber ((s : ℚ), 1))
      ((supportMonomialData existsIsUnitFactorial hdetImpl hap b R₁ hib).saturatedFiltration.fiber ((s : ℚ), 1) ⊞₂ (supportMonomialData existsIsUnitFactorial hdetImpl hap a R₀ hia).saturatedFiltration.fiber ((s : ℚ), 1)) ≤
        10 * K := by
    simpa using FamilyOperations.distLeMul_76 existsIsUnitFactorial hdetImpl hap (pt := (s, 1)) ⟨by simp, hoff⟩ hBZ hib hia hSupportMonomialIdentity_9 hfb hfaImpl
  set F₁ := D₁.saturatedFiltration.fiber ((s : ℚ), 1) with hF₁
  set F := D.saturatedFiltration.fiber ((s : ℚ), 1) with hF
  set F₂ := (supportMonomialData existsIsUnitFactorial hdetImpl hap (fun u => b u ⊞₂ a u) (R₁ + R₀) hSupportMonomialIdentity_9).saturatedFiltration.fiber ((s : ℚ), 1) with hF₂
  set F' := (supportMonomialData existsIsUnitFactorial hdetImpl hap b R₁ hib).saturatedFiltration.fiber ((s : ℚ), 1) with hF'
  set F₀ := (supportMonomialData existsIsUnitFactorial hdetImpl hap a R₀ hia).saturatedFiltration.fiber ((s : ℚ), 1) with hF₀
  set y := entropyFiltration w.A.toGaussianGeometry B with hy
  have h12 : dist F₁ F₂ ≤ ∑ u, δ₁ u + 4 * K := by
    have hd := BinaryForms.distBound_11 D₁ (supportMonomialData existsIsUnitFactorial hdetImpl hap (fun u => b u ⊞₂ a u) (R₁ + R₀) hSupportMonomialIdentity_9)
      (by funext u; exact hCastSuccEqZMod u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((supportMonomialData existsIsUnitFactorial hdetImpl hap (fun u => b u ⊞₂ a u) (R₁ + R₀) hSupportMonomialIdentity_9).z u) ≤ δ₁ u + 4 := by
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
    have hd := BinaryForms.distBound_11 (supportMonomialData existsIsUnitFactorial hdetImpl hap a R₀ hia) D
      (by funext u; exact (hCastSuccIdentity u).symm) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist ((supportMonomialData existsIsUnitFactorial hdetImpl hap a R₀ hia).z u) (D.z u) ≤ δ₀ + 2 := by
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
  have hSubmoduleMatrixIdentity_14 : IsFixedByStabilizer B F' := submoduleMatrix_183 existsIsUnitFactorial hdetImpl hap b R₁ hib hfb hp0
  have hSubmoduleMatrixIdentity_18 : IsFixedByStabilizer Z F₀ := submoduleMatrix_183 existsIsUnitFactorial hdetImpl hap a R₀ hia hfaImpl hp0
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

end HvvDetFinTwoOfTheory_2

open HvvDetFinTwoOfTheory_2

theorem matrixBound_199 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hBZ : IsUniformLocal (pairVariables B Z))
    (D D₁ : BinaryForms.Data w.A.M (k + 1)) (hCastSuccIdentity : ∀ u : Fin k, D.g u.castSucc = zMod_9 (ν u))
    (hCastSuccEqZMod : ∀ u : Fin k, D₁.g u.castSucc = zMod_9 (ν u)) (hDl : D.g (Fin.last k) = BinaryForms.toZeroMatrix OnePoint.infty)
    (lastInProof_11 : D₁.g (Fin.last k) = BinaryForms.toZeroMatrix OnePoint.infty)
    (P Q : Fin (k + 1) → w.A.M.F) (hP : ∀ u, IsFixedByStabilizer Z (P u)) (hQ : ∀ u, IsFixedByStabilizer B (Q u)) {δ₀ : ℝ}
    {δ₁ : Fin (k + 1) → ℝ} (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (submoduleMatrix_215 : IsFixedByStabilizer Z c) (hc0 : c.firstMoment = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ entropyFiltration w.A.toGaussianGeometry B) (c ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ≤ ε) :
    conePairing (D₁.saturatedFiltration.fiber ((s : ℚ), 1)) x ≤ conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) c +
      radius x * (∑ u, δ₁ u + 14 * ((k + 1 : ℕ) : ℝ)) + radius c * (((k + 1 : ℕ) : ℝ) * (δ₀ + 2)) +
      (radius (D₁.saturatedFiltration.fiber ((s : ℚ), 1)) + (∑ u, δ₁ u + 14 * ((k + 1 : ℕ) : ℝ))) * ε := by
  classical
  set existsIsUnitFactorial : Fin (k + 1) → Matrix (Fin 2) (Fin 2) ℤ :=
    Fin.lastCases !![0, 1; -1, 0] (fun u => FamilyOperations.matrixInProof_13 (ν u)) with hgzImpl
  have hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [hgzImpl, Matrix.det_fin_two_of]
    | cast u => simpa [hgzImpl] using FamilyOperations.onePointNeZero (ν u)
  have hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0 := by
    intro v v' hvv'
    induction v using Fin.lastCases with
    | last =>
      induction v' using Fin.lastCases with
      | last => exact absurd rfl hvv'
      | cast u' => simp [hgzImpl, FamilyOperations.matrixInProof_13]
    | cast u =>
      induction v' using Fin.lastCases with
      | last => simp [hgzImpl, FamilyOperations.matrixInProof_13]
      | cast u' =>
        have h := FamilyOperations.pairwiseNeOnePoint hν (fun h : u = u' => hvv' (by rw [h]))
        simpa [hgzImpl] using h
  have hoff : ∀ v, existsIsUnitFactorial v 0 0 * s + existsIsUnitFactorial v 0 1 * 1 ≠ 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [hgzImpl]
    | cast u =>
      have := hs u
      simp [hgzImpl, FamilyOperations.matrixInProof_13]
      omega
  have hg : ∀ (E : BinaryForms.Data w.A.M (k + 1)), (∀ u : Fin k, E.g u.castSucc = zMod_9 (ν u)) →
      E.g (Fin.last k) = BinaryForms.toZeroMatrix OnePoint.infty → ∀ u, E.g u = intMatrixCast ℚ (existsIsUnitFactorial u) := by
    intro E hE hNormLeMul u
    induction u using Fin.lastCases with
    | last =>
      rw [hNormLeMul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hgzImpl, BinaryForms.toZeroMatrix, intMatrixCast]
    | cast u =>
      rw [hE u]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hgzImpl, FamilyOperations.matrixInProof_13, zMod_9, intMatrixCast]
  exact matrixBound_264 existsIsUnitFactorial hdetImpl hap hoff hBZ D D₁ (hg D hCastSuccIdentity hDl) (hg D₁ hCastSuccEqZMod lastInProof_11) P Q hP hQ h0 h1 x c submoduleMatrix_215 hc0 hε

end ArtinLSeries.BoxTileEstimates.HvvDetFinTwoOfTheory
