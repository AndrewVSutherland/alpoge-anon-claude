module
public import P.RationalPointApproximation.FamilyOperations.DistBound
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

namespace ArtinLSeries.PrimeNeZeroLamSideData

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem submoduleMatrixSupportMonomial_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} {Z : MixedSampleSpace → Γ} {y : w.A.M.F} (h : IsFixedByStabilizer Z y) (A : ℕ) :
    IsFixedByStabilizer Z (BinaryForms.roundedTruncation A y) := by
  intro g hg
  have e : g • y = y := h g hg
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at e ⊢
  calc w.A.toGaussianGeometry.actFiltration g (BinaryForms.roundedTruncation A y) = BinaryForms.roundedTruncation A (w.A.toGaussianGeometry.actFiltration g y) :=
        PerfectRingInfiniteTheory_2.appCone _ _ A _
    _ = BinaryForms.roundedTruncation A y := by rw [e]

theorem submoduleMatrix_106 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} {Z : MixedSampleSpace → Γ} {y : w.A.M.F} (h : IsFixedByStabilizer Z y) : IsFixedByStabilizer Z y.shiftByNegFirstMoment := by
  intro g hg
  have e : g • y = y := h g hg
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at e ⊢
  show w.A.toGaussianGeometry.actFiltration g (y.shift (-y.firstMoment)) = y.shift (-y.firstMoment)
  rw [GaussianGeometry.natAbsIdentity_3, e]

theorem dataEqZMod {w : ZeroFreeHalfPlane.PairMemDomUpperData} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν)
    (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, BinaryForms.IsIntegerStepWithin (y u) R) :
    (FamilyOperations.dataInProof hν y R hy).g = fun u => zMod_9 (ν u) := by
  funext u
  ext i j
  fin_cases i <;> fin_cases j <;> simp [FamilyOperations.dataInProof, supportMonomialData, FamilyOperations.matrixInProof_13, zMod_9, intMatrixCast]

theorem submoduleMatrixData {w : ZeroFreeHalfPlane.PairMemDomUpperData} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {Γ : Type}
    {Z : MixedSampleSpace → Γ} (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, BinaryForms.IsIntegerStepWithin (y u) R) (hZImpl : ∀ u, IsFixedByStabilizer Z (y u))
    {p : ℚ × ℚ} (hp : p ≠ 0) : IsFixedByStabilizer Z ((FamilyOperations.dataInProof hν y R hy).saturatedFiltration.fiber p) := by
  intro g hg
  have e : (fun u => g • y u) = y := funext fun u => hZImpl u g hg
  have hgy : ∀ u, BinaryForms.IsIntegerStepWithin (g • y u) R := fun u => by rw [hZImpl u g hg]; exact hy u
  have h := ArtinLSeries.PairwiseActTheory.supportMonomialAppDataGt (fun u => FamilyOperations.matrixInProof_13 (ν u)) (fun u => FamilyOperations.onePointNeZero (ν u))
    (FamilyOperations.pairwiseNeOnePoint hν) g y R hy hgy hp
  have key : ∀ (y' : Fin K → w.A.M.F) (h' : ∀ u, BinaryForms.IsIntegerStepWithin (y' u) R), y' = y →
      (supportMonomialData (fun u => FamilyOperations.matrixInProof_13 (ν u)) (fun u => FamilyOperations.onePointNeZero (ν u)) (FamilyOperations.pairwiseNeOnePoint hν) y' R h').saturatedFiltration.fiber p =
        (supportMonomialData (fun u => FamilyOperations.matrixInProof_13 (ν u)) (fun u => FamilyOperations.onePointNeZero (ν u)) (FamilyOperations.pairwiseNeOnePoint hν) y R hy).saturatedFiltration.fiber p := by
    rintro y' h' rfl
    rfl
  rw [key _ hgy e] at h
  exact h.symm

theorem towerBoundInProof_15 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hBZ : IsUniformLocal (pairVariables B Z))
    (D D₁ : BinaryForms.Data w.A.M K) (hCastSuccIdentity : ∀ u, D.g u = zMod_9 (ν u)) (hCastSuccEqZMod : ∀ u, D₁.g u = zMod_9 (ν u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, IsFixedByStabilizer Z (P u)) (hQ : ∀ u, IsFixedByStabilizer B (Q u)) {δ₀ δ₁ : ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁)
    (x c : w.A.M.F) (submoduleMatrix_215 : IsFixedByStabilizer Z c) (hc0 : c.firstMoment = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ entropyFiltration w.A.toGaussianGeometry B) (c ⊞₂ entropyFiltration w.A.toGaussianGeometry B) ≤ ε) :
    conePairing (D₁.saturatedFiltration.fiber ((s : ℚ), 1)) x ≤ conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) c +
      radius x * (K * (δ₁ + 4) + 10 * K) + radius c * (K * (δ₀ + 2)) +
      (radius (D₁.saturatedFiltration.fiber ((s : ℚ), 1)) + (K * (δ₁ + 4) + 10 * K)) * ε := by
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
  have h12 : dist F₁ F₂ ≤ K * (δ₁ + 4) := by
    have hd := BinaryForms.distBound_11 D₁ (FamilyOperations.dataInProof hν (fun u => b u ⊞₂ a u) (R₁ + R₀) hSupportMonomialIdentity_9)
      (by rw [dataEqZMod]; funext u; exact hCastSuccEqZMod u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((FamilyOperations.dataInProof hν (fun u => b u ⊞₂ a u) (R₁ + R₀) hSupportMonomialIdentity_9).z u) ≤ δ₁ + 4 := by
      intro u
      show dist (D₁.z u) (b u ⊞₂ a u) ≤ δ₁ + 4
      have e1 := dist_triangle (D₁.z u) (P u ⊞₂ Q u) (b u ⊞₂ a u)
      have e2 := RadialMetricAction.distBound (P u) (Q u) (a u) (b u)
      rw [RadialMetricAction.boxMidIdentityEq (b u) (a u)] at e1 ⊢
      linarith [h1 u, ha u, hb u]
    calc dist F₁ F₂ ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₁ + 4) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₁ + 4) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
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
  have hz : dist F₁ z₂ ≤ K * (δ₁ + 4) + 10 * K := by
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
  have h1Impl : conePairing F₁ x ≤ conePairing z₂ x + radius x * (K * (δ₁ + 4) + 10 * K) := by
    have e := RadialMetricAction.matrixLeDist_2 x F₁ z₂
    rw [RadialMetricAction.matrixIdentity x F₁, RadialMetricAction.matrixIdentity x z₂] at e
    have e' := mul_le_mul_of_nonneg_left hz (valueNonneg x)
    linarith [le_abs_self (conePairing F₁ x - conePairing z₂ x)]
  have h7 : conePairing F₀ c ≤ conePairing F c + radius c * (K * (δ₀ + 2)) := by
    have e := RadialMetricAction.matrixLeDist_2 c F₀ F
    rw [RadialMetricAction.matrixIdentity c F₀, RadialMetricAction.matrixIdentity c F] at e
    have e' := mul_le_mul_of_nonneg_left h0F (valueNonneg c)
    linarith [le_abs_self (conePairing F₀ c - conePairing F c)]
  have h8Impl : radius z₂ ≤ radius F₁ + (K * (δ₁ + 4) + 10 * K) := by
    have e := MvPolynomialReflMoveIntegerCases.distBound_15 z₂ F₁
    rw [dist_comm] at e
    linarith
  have h9Impl := mul_le_mul_of_nonneg_right h8Impl hε0
  linarith

theorem sumBound_89 {A : ArithmeticGaussianGeometry} {k : ℕ} (D : BinaryForms.Data A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    radius (D.saturatedFiltration.fiber p) ≤ ∑ v, radius (D.z v) := by
  let D' : BinaryForms.Data A.M k :=
    { g := D.g, det := D.det, pairwise_point_ne := D.pairwise_point_ne, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => ResidueGeometry.ExpectSumCommExpectConstTheory.ceilNonpos }
  have hCardLeR : D'.sumR = 0 := by simp [BinaryForms.Data.sumR, D']
  have hm : totalRank (A.M.Sub Unit) = 1 := ResidueGeometry.subEqOne A
  have hctr : radius (D'.saturatedFiltration.fiber p).shiftByNegFirstMoment ≤ 0 := by
    have h := IsCoprimePadicValIntTheory.rBound_2 (D'.onePointInfty hp)
    rwa [hCardLeR, Nat.cast_zero] at h
  have spanUniv_33 : (D'.saturatedFiltration.fiber p).firstMoment = 0 := by
    rw [D'.sumIdentity_3 hp]
    simp [D', L2Filtration.valueEqZero_6]
  have hsq := L2Filtration.powIdentity_3 hm (D'.saturatedFiltration.fiber p)
  have h0 : radius (D'.saturatedFiltration.fiber p) = 0 := by
    have hc0 : radius (D'.saturatedFiltration.fiber p).shiftByNegFirstMoment = 0 := le_antisymm hctr (valueNonneg _)
    rw [hc0, spanUniv_33] at hsq
    have h2 : radius (D'.saturatedFiltration.fiber p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := BinaryForms.distBound_11 D D' rfl p hp
  calc radius (D.saturatedFiltration.fiber p) ≤ dist (D.saturatedFiltration.fiber p) (D'.saturatedFiltration.fiber p) + radius (D'.saturatedFiltration.fiber p) := ResidueGeometry.InjInjectivePadicValNatData.distBound_65 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, radius (D.z v) := rfl

theorem addBound_19 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (a b : w.A.M.F) : radius (a ⊞₂ b) ≤ radius a + radius b := by
  have h := RadialMetricAction.distBound a b 0 0
  rw [RadialMetricAction.boxEqTop] at h
  exact h

theorem distBound_242 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (x c y : w.A.M.F) : radius x ≤ radius c + dist (x ⊞₂ y) (c ⊞₂ y) := by
  have h1 : radius x = dist y (x ⊞₂ y) := by rw [RadialMetricAction.boxMidIdentityEq x y, RadialMetricAction.distIdentity_4]
  have h2 : radius c = dist y (c ⊞₂ y) := by rw [RadialMetricAction.boxMidIdentityEq c y, RadialMetricAction.distIdentity_4]
  have h3 := dist_triangle y (c ⊞₂ y) (x ⊞₂ y)
  rw [dist_comm (c ⊞₂ y)] at h3
  linarith

theorem distLeAdd_63 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {x p : w.A.M.F} {A : ℕ} (hp : StepCondition p (A : ℝ)) {e : ℝ}
    (h : dist x p ≤ e) : dist (BinaryForms.roundedTruncation A x) x ≤ 2 * e + 1 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have h1 : dist (x.truncate (A : ℝ≥0)) (BinaryForms.roundedTruncation A x) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos (x.truncate (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hp' : StepCondition p ((A : ℝ≥0) : ℝ) := by simpa using hp
  have hc : p.truncate (A : ℝ≥0) = p := StepCondition.lamIdentity_2 hp'
  have h2 : dist (x.truncate (A : ℝ≥0)) p ≤ dist x p := by
    calc dist (x.truncate (A : ℝ≥0)) p = dist (x.truncate (A : ℝ≥0)) (p.truncate (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x p := by simpa using (L2Filtration.lipschitzWithGtLam (A : ℝ≥0)).dist_le_mul x p
  have h3 := dist_triangle (BinaryForms.roundedTruncation A x) (x.truncate (A : ℝ≥0)) p
  have h4 := dist_triangle (BinaryForms.roundedTruncation A x) p x
  rw [dist_comm (BinaryForms.roundedTruncation A x) (x.truncate _)] at h3
  rw [dist_comm p x] at h4
  linarith

end ArtinLSeries.PrimeNeZeroLamSideData
