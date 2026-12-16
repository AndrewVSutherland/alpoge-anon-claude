module
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZModLamLamData
public import P.LogMeasureWeights.ConePointAverages.SubmonoidEndSubfield
public import P.LogMeasureWeights.WeightFamilyBounds.SpanRangeLePow
public import P.LogMeasureWeights.InterlacedWeightRecursion.ToNNRealEqLam
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
public import P.LogMeasureWeights.ConePointAverages.MatrixEqRange
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZMod
public import P.LogMeasureWeights.ConePointAverages.DistEqFinrankZMod
public import P.LogMeasureWeights.ConePointAverages.ValuationIdentity
public import P.LogMeasureWeights.ConePointAverages.SubLeSum
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (IsSymmSubCondition : PrimePowerFiltrationSystem D)

theorem submonoidEndIdentity_13 (x y : W.M.F) :
    submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (x ⊞₂ y) = submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) x ⊞₂ submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) y := by
  have hiso : Isometry (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) : W.M.F → MonotoneCharZeroCondition p W.M) := by
    refine Isometry.of_dist_eq fun a b => ?_
    have h1 := integrableOnEqIoi (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) a) (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) b)
    have h2 := integrableOnEqIoi a b
    rw [← matrixEqPow, ← matrixEqPow, submonoidEnd.matrixIdentity_67, submonoidEnd.matrixIdentity_67, submonoidEnd.matrixIdentity_67] at h1
    rw [← matrixEqPow, ← matrixEqPow] at h2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (h1.trans h2.symm)
  exact boxMidEq hiso.lipschitz (fun a z => submonoidEnd.matrixLintegralCongrEq z a) (hiso.dist_eq x y)

theorem spanLeCard (x y : W.M.F) : radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h := distBound x y 0 0
  rw [boxEqTop] at h
  exact h

theorem powBoundInProof_790 {R P ε₁ η θ δ M : ℝ} (hR2Impl : R ^ 2 = P) (hR0Impl : 0 ≤ R) (hR : R ≤ 12 * M ^ 2) (hε0 : 0 ≤ ε₁)
    (hη : 0 ≤ η) (hAddLeOne : η + ε₁ ≤ 1) (hValuePos_26 : 0 ≤ θ) (hOneLeExp : θ ≤ 1) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) :
    (R + ε₁) ^ 2 - P + 2 * (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ +
      2 * η * (R + ε₁)) ≤ 200 * M ^ 2 * (η + ε₁) := by
  have hM0Impl : 0 ≤ M := by linarith
  have hSubMemPow : ε₁ ≤ 1 := by linarith
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hMulEqOne_2 : M ≤ M ^ 2 := by nlinarith
  have k1Impl : R * ε₁ ≤ 12 * M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hR hε0
  have k2Impl : η * R ≤ η * (12 * M ^ 2) := mul_le_mul_of_nonneg_left hR hη
  have k3 : ε₁ * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right (by linarith) hε0
  have coreInProof_29 : θ * δ ≤ θ * ε₁ := mul_le_mul_of_nonneg_left hδ hValuePos_26
  have coreInProof_33 : θ * ε₁ ≤ 1 * ε₁ := mul_le_mul_of_nonneg_right hOneLeExp hε0
  have k5 : θ * (η * M ^ 2) ≤ 1 * (η * M ^ 2) := mul_le_mul_of_nonneg_right hOneLeExp (mul_nonneg hη (sq_nonneg M))
  have k6 : θ * (M * ε₁) ≤ 1 * (M * ε₁) := mul_le_mul_of_nonneg_right hOneLeExp (mul_nonneg hM0Impl hε0)
  have frameInProof_6 : M * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hMulEqOne_2 hε0
  have frameInProof_7 : η * ε₁ ≤ η * M ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hη
  have frameInProof_21 : 1 * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hM2 hε0
  have frameInProof_36 : 1 * η ≤ M ^ 2 * η := mul_le_mul_of_nonneg_right hM2 hη
  linarith

theorem powBoundInProof_573 {t d b c c' P R ε E B : ℝ} (ht : 0 ≤ t) (h1 : d ^ 2 ≤ P) (h2 : b ^ 2 ≤ (R + ε) ^ 2)
    (h3 : t * (P - E) ≤ c' - c) (h4 : (R + ε) ^ 2 - P + 2 * E ≤ B) :
    (t * d) ^ 2 + (t * b) ^ 2 - 2 * (t * c' - t * c) ≤ t ^ 2 * B := by
  have t2 : 0 ≤ t ^ 2 := sq_nonneg t
  have r1 := mul_le_mul_of_nonneg_left h1 t2
  have r2 := mul_le_mul_of_nonneg_left h2 t2
  have addBound := mul_le_mul_of_nonneg_left h3 ht
  have zMod_4 := mul_le_mul_of_nonneg_left h4 t2
  nlinarith

theorem subLeMatrix_4 {n : ℕ} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {ε δ : ℝ}
    (β : PrimeNeZeroCondition_14 IsSymmSubCondition n E₁ E₂ A C ε δ) (I₀ : Finset MixedAlphabetIndex) (g : mixedRenamingGroup) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) :
    -eNNRealLeMetric p n A - eNNRealLeMetric p n C - δ ≤ conePairing (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (g • negCoordinateFiltration W I₀)) β.η := by
  obtain ⟨B, u, -, hu, hg⟩ := existsLocDisjoint (W := W) (I₀ := I₀) (g := g) hZImpl
  rw [hg, submonoidEndIdentity_13, matrixIdentity]
  have h1 := matrixBound β.η (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) u) (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (B.existsCharZeroIsAlgClosed W))
  have h2 := β.pos u hu
  have h3 := β.neg B
  rw [matrixIdentity] at h2 h3
  linarith

theorem toNNRealBound_2 (hw : IooCondition) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : LamValuePosKPosLamData t lam e S k i₀ n om) {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η : ℝ}
    (T : SubmoduleZModLamLamData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e k om N' ε₁ δ) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M)
    (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) (hη : 0 ≤ η) (hAddLeOne : η + ε₁ ≤ 1)
    {s : OnePoint (ZMod p)} (hs : s ∉ N') {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 submoduleZMod_135 submoduleZMod_136 s L L')
    {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ} (hZImpl : IsUniformLocal (pairVariables (pairVariables submoduleZMod_135 submoduleZMod_136) Z))
    {I₀ : Finset MixedAlphabetIndex} {G : Subgroup mixedRenamingGroup} [Fintype G] (hG : ∀ g ∈ G, moveVar g (submoduleSize I₀) = submoduleSize I₀) (w : MonotoneCharZeroCondition p W.M)
    (hz : DistSubmoduleSizeCondition I₀ η ((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z))
    (hSubmoduleSizeLeM : radius (entropyFiltration W (submoduleSize I₀)) ≤ M) (logHeightInProof_10 : radius (entropyFiltration W Z) ≤ M)
    (onePointZMod_41 : ∀ s' : OnePoint (ZMod p), eNNRealLeMetric p n (pS t lam e om n) + eNNRealLeMetric p n (lamInProof_6 t lam e om n) - 6 * η * M ^ 2 ≤
      conePairing (entropyFiltration W (submoduleSize I₀)) (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s')) {θ : ℝ≥0} (hθ : θ ≤ 1) :
    submonoidEndSubfield I₀ G s t.toNNReal w θ ((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) ≤
      submonoidEndSubfield I₀ G s t.toNNReal w θ
          ((spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') ⊞₂ entropyFiltration W Z) -
        t * conePairing T.β.η w + t * radius w * √(200 * M ^ 2 * (η + ε₁)) := by
  classical
  obtain ⟨hE, hZu, hIZ⟩ := indepIff.1 hZImpl
  have hlength : IsUniformLocal (pairVariables L L') := OnePointConeTheory.MatrixCondition_2.valuationIdentity_2 hF hE
  obtain ⟨hL₁, hL₂, cInProof_3⟩ := indepIff.1 hlength
  have ht0Impl : 0 ≤ t := by linarith
  have hNormEqLtOfLeOfLt : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0Impl
  have hM0Impl : 0 ≤ M := by linarith
  have hValuePos_26 : (0 : ℝ) ≤ θ := θ.2
  have hOneLeExp : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hε0 : 0 ≤ ε₁ := dist_nonneg.trans (T.β.hDistBound_2 s)
  have hi₀ : i₀ ≤ n := by
    have h1 := h.hNBound
    have h2 : (0 : ℝ) ≤ 1 / (2 * e) := by have := h.valuePos; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
  have hom : MeasurableCondition n om :=
    ⟨h.of_applyInProof.1, h.of_applyInProof.2.1, h.of_applyInProof.2.2.1, fun m hm => h.of_applyInProof.2.2.2 m (hi₀.trans hm)⟩
  obtain ⟨-, -, ofMulPow_3, haN⟩ := measurableConditionToNNReal_2 h
  have hcSImpl := (measurableConditionLam_2 h).2.2.1
  obtain ⟨hpS, hqS, -, -⟩ := measurableConditionLam h
  have hqp : ∀ m, ∀ μ ∈ windowRange p, lamInProof_6 t lam e om n m μ ≤ pS t lam e om n m μ ∧
      pS t lam e om n (m + 1) μ ≤ lamInProof_6 t lam e om n m μ := fun m μ hμ =>
    (lamBound_6 h m (AbsMaxSubMaxLeAbsToNNRealEqZeroTheory.valuePos_33 hμ)).1
  have hca : ∀ m, ∀ μ ∈ windowRange p, om m μ ≤ towerConstants om n m μ := fun m μ _ => by
    unfold towerConstants
    split_ifs with hm
    · exact le_self_add
    · simp [hom.2.2.2 m (not_lt.1 hm)]
  have realInProof_35 : ∀ i μ, (towerConstants om n i μ : ℝ) ≤ 4 * M ∧ (om i μ : ℝ) ≤ 4 * M ∧
      (matrixInProof_63 t lam e om n i μ : ℝ) ≤ 4 * M ∧ (subringMvPowerSeries_2 t lam e om n i μ : ℝ) ≤ 4 * M := by
    intro i μ
    have hb := lamBound_9 h i μ
    have ho := h.subringIdentityLeLam i μ
    have hB : S + n + 2 ≤ 4 * M := by linarith
    refine ⟨?_, by linarith, ?_, hb.2.2.2.2.2.2.2.1.trans hB⟩
    · unfold towerConstants
      split_ifs
      · push_cast; linarith
      · simp; linarith
    · unfold matrixInProof_63
      split_ifs
      · exact hb.2.2.2.2.2.2.1.trans hB
      · simp; linarith
  have hny : radius (spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ≤ 6 * M ^ 2 :=
    spanRangeLePow IsSymmSubCondition hw hM hn hnp ofMulPow_3 hom (fun i μ => (realInProof_35 i μ).1) (fun i μ => (realInProof_35 i μ).2.1) hlength
  have hPowLePowIffLeftIdentity : radius (spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') ≤ 6 * M ^ 2 :=
    spanRangeLePow IsSymmSubCondition hw hM hn hnp haN hcSImpl (fun i μ => (realInProof_35 i μ).2.2.1) (fun i μ => (realInProof_35 i μ).2.2.2) hlength
  have hSubmoduleMatrixIdentity_41 : ∀ {a : ℕ → ℝ → ℝ≥0}, MeasurableCondition n a → IsFixedByStabilizer L (spanRange IsSymmSubCondition n a L) := fun ha =>
    ((IsSymmSubCondition.coneMatrixCondition hL₁).2 _ (coneSpanRange IsSymmSubCondition ha)).2
  have hSubmoduleMatrixIdentity_26 : ∀ {a : ℕ → ℝ → ℝ≥0}, MeasurableCondition n a → IsFixedByStabilizer L' (spanRange IsSymmSubCondition n a L') := fun ha =>
    ((IsSymmSubCondition.coneMatrixCondition hL₂).2 _ (coneSpanRange IsSymmSubCondition ha)).2
  have hsum : IsPolarToInvariants (spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L) := by
    rw [← addEqCastAdd IsSymmSubCondition ofMulPow_3 haN hL₁]
    exact (spanRange_4 IsSymmSubCondition (MeasurableSetConeTheory.measurableCondition_9 ofMulPow_3 haN)).isCentered _ hL₁
  obtain ⟨hd, -, -⟩ := distIdentity_2 cInProof_3 ((spanRange_4 IsSymmSubCondition ofMulPow_3).isCentered _ hL₁) ((spanRange_4 IsSymmSubCondition haN).isCentered _ hL₁) hsum
    (hSubmoduleMatrixIdentity_41 ofMulPow_3) (hSubmoduleMatrixIdentity_41 haN) (hSubmoduleMatrixIdentity_26 hom) (hSubmoduleMatrixIdentity_26 hcSImpl)
  have hdc : ∀ {a b : ℕ → ℝ → ℝ≥0}, MeasurableCondition n a → MeasurableCondition n b → finrankZMod p n a b = finrankZMod p n b a := fun ha hb => by
    rw [← distEqFinrankZMod IsSymmSubCondition ha hb hL₁, ← distEqFinrankZMod IsSymmSubCondition hb ha hL₁, dist_comm]
  obtain ⟨logInProof_154, hp2, hq2Impl⟩ := AeOfAllMinLtIffTheory.mvPolynomialEqLam (p := p) hw h
  have hD : dist (spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') (spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') ^ 2 = (cardEqT p n (pS t lam e om n) (pS t lam e om n) + cardEqT p n (lamInProof_6 t lam e om n) (lamInProof_6 t lam e om n)) := by
    rw [hd, distEqFinrankZMod IsSymmSubCondition ofMulPow_3 haN hL₁, distEqFinrankZMod IsSymmSubCondition hom hcSImpl hL₂, hp2, hq2Impl, hdc hcSImpl hom, hdc haN ofMulPow_3]
    ring
  obtain ⟨s', hs'⟩ : ∃ v : OnePoint (ZMod p), v ≠ s := by
    by_cases hvImpl : s = OnePoint.infty
    · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hvImpl]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, fun h => hvImpl h.symm⟩
  have logHeightLeNum : onePointEmbedding (K := PrimeFieldClosure p) p s ≠ onePointEmbedding (K := PrimeFieldClosure p) p s' := fun h =>
    hs' ((onePointEmbedding (K := PrimeFieldClosure p) p).injective h).symm
  have hX2 : radius (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') ^ 2 = (cardEqT p n (pS t lam e om n) (pS t lam e om n) + cardEqT p n (lamInProof_6 t lam e om n) (lamInProof_6 t lam e om n)) := by
    rw [← matrixEqPow, matrixEqAdd_2 IsSymmSubCondition hpS hpS hqS hqS (fun m μ hμ => (hqp m μ hμ).1) (fun m μ hμ => (hqp m μ hμ).1) hE s']
  have hR : radius (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') ≤ 12 * M ^ 2 := by
    have h1 : dist (spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') (spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') ≤ radius (spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') + radius (spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') := by
      have h0 := dist_triangle (spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') 0 (spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L')
      rw [dist_comm (0 : W.M.F)] at h0
      exact h0
    have h2 : radius (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') = dist (spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') (spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') :=
      (pow_left_inj₀ (valueNonneg _) dist_nonneg two_ne_zero).1 (hX2.trans hD.symm)
    linarith
  have hFDivisibility : IsPolarToInvariants (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') ∧ IsFixedByStabilizer (pairVariables submoduleZMod_135 submoduleZMod_136) (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') := MvPolynomialPolynomialConstBallData.matrixConditionSubmoduleMatrix_2 IsSymmSubCondition hpS hqS hE s'
  have hYX : conePairing (spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') = mvPolynomialInProof_139 p t lam e om n (towerConstants om n) om := by
    rw [matrixEqRange_4 IsSymmSubCondition ofMulPow_3 hom hpS hqS hca hqp hE hF hs']
    unfold mvPolynomialInProof_139
    have e2 : ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (towerConstants om n m ⊓ om m))
        (ZeroFreeHalfPlane.aevalEqRange p (pS t lam e om n m - lamInProof_6 t lam e om n m)) =
        ∑ i ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (om i)) (ZeroFreeHalfPlane.aevalEqRange p (lamInProof_19 t lam e om n i)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have h1 : towerConstants om n m ⊓ om m = om m := by
        funext μ
        simp only [Pi.inf_apply, towerConstants, if_pos (Finset.mem_range.1 hm)]
        exact inf_eq_right.2 le_self_add
      rw [h1]
      rfl
    rw [e2]
    rfl
  have hfunImpl : IsDeterminedBy L (pairVariables submoduleZMod_135 submoduleZMod_136) ∧ IsDeterminedBy L' (pairVariables submoduleZMod_135 submoduleZMod_136) := by
    rcases id hF with ⟨g, -, hL, hL', -⟩
    refine ⟨fun ω ω' hω => ?_, fun ω ω' hω => ?_⟩ <;>
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hω
      simp only [hL, hL', natDegreeNeEval, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, h1, h2]
  have hSubmoduleMatrixIdentity_4 : IsFixedByStabilizer (pairVariables submoduleZMod_135 submoduleZMod_136) (spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') :=
    (submoduleMatrixIsClosed (pairVariables submoduleZMod_135 submoduleZMod_136)).1.box _ (IsFixedByStabilizer.mono (hSubmoduleMatrixIdentity_41 ofMulPow_3) hfunImpl.1) _ (IsFixedByStabilizer.mono (hSubmoduleMatrixIdentity_26 hom) hfunImpl.2)
  have hMatrixSpanRange : conePairing ((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') = conePairing (spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') := by
    have h0 := (distIdentity_2 hIZ.symm (matrixCondition hZu.1) IndepIsDenseTheory.matrixCondition_3
      (by rw [boxEqTop]; exact matrixCondition hZu.1) (submoduleMatrix_3 hZu.1) ((submoduleMatrixIsClosed Z).1.zero) hSubmoduleMatrixIdentity_4 hFDivisibility.2).2.1
    rw [matrixEqZero, zero_add, xIdentity] at h0
    rw [boxMidIdentityEq (spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') (entropyFiltration W Z), h0]
  have hupImpl : ∀ g : G, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p s) (t.toNNReal • (((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀))) T.β.η - T.β.η.ringHomEqSupport ≤ t * (mvPolynomialInProof_139 p t lam e om n (towerConstants om n) om + (6 * M ^ 2 + M) * ε₁ - θ * ((eNNRealLeMetric p n (pS t lam e om n) + eNNRealLeMetric p n (lamInProof_6 t lam e om n)) - 6 * η * M ^ 2) + θ * M * ε₁ + 2 * η * (radius (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') + ε₁)) := by
    intro g
    have h2 := addLeMatrix p logHeightLeNum (t.toNNReal • (((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀))) 0 T.β.transNeENNReal
    rw [submonoidEnd.valueEqZero_29, boxEqTop, add_zero] at h2
    have h3 := submonoidEnd.matrixBound_5 T.β.η (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (t.toNNReal • (((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀)))) (onePointEmbedding (K := PrimeFieldClosure p) p s')
    rw [submonoidEnd.zIdentity_3, matrixIdentity (T.β.η.ringHomBound _), matrixIdentity_4, hNormEqLtOfLeOfLt] at h3
    have h4 := matrixBound_65 (hG g g.2) hz θ (y := (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s')))
    have hfX : dist (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s')) (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') ≤ ε₁ := T.β.hDistBound_2 s'
    have h5 := (abs_le.1 (matrixLeDist_2 ((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s')) (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s'))).2
    have h6Impl := (abs_le.1 (matrixLeDist_2 (entropyFiltration W (submoduleSize I₀)) (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s')) (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s'))).1
    have hnz : radius ((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) ≤ 6 * M ^ 2 + M := (spanLeCard _ _).trans (by linarith)
    have hnfImpl : radius (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s')) ≤ dist (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s')) (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') + radius (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') := dist_triangle _ _ _
    have e1 : radius ((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) * dist (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s')) (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') ≤ (6 * M ^ 2 + M) * ε₁ :=
      mul_le_mul hnz hfX dist_nonneg (by positivity)
    have e2 : radius (entropyFiltration W (submoduleSize I₀)) * dist (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s')) (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') ≤ M * ε₁ := mul_le_mul hSubmoduleSizeLeM hfX dist_nonneg hM0Impl
    have e3Impl := onePointZMod_41 s'
    rw [hMatrixSpanRange, hYX] at h5
    have e4 : conePairing (((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀)) (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s')) ≤ (mvPolynomialInProof_139 p t lam e om n (towerConstants om n) om + (6 * M ^ 2 + M) * ε₁ - θ * ((eNNRealLeMetric p n (pS t lam e om n) + eNNRealLeMetric p n (lamInProof_6 t lam e om n)) - 6 * η * M ^ 2) + θ * M * ε₁ + 2 * η * (radius (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') + ε₁)) := by
      have m1 := mul_le_mul_of_nonneg_left
        (show (eNNRealLeMetric p n (pS t lam e om n) + eNNRealLeMetric p n (lamInProof_6 t lam e om n)) - 6 * η * M ^ 2 - M * ε₁ ≤ conePairing (entropyFiltration W (submoduleSize I₀)) (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s')) by linarith) hValuePos_26
      have prodEqMul := mul_le_mul_of_nonneg_left (show radius (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s')) ≤ radius (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') + ε₁ by linarith)
        (show (0 : ℝ) ≤ 2 * η by linarith)
      linarith
    have maxLeMaxRightMap := mul_le_mul_of_nonneg_left e4 ht0Impl
    linarith
  have hlowImpl : ∀ g : G, t * (mvPolynomialInProof_139 p t lam e om n (matrixInProof_63 t lam e om n) (subringMvPowerSeries_2 t lam e om n) - ε₁) + t * θ * (-eNNRealLeMetric p n (pS t lam e om n) - eNNRealLeMetric p n (lamInProof_6 t lam e om n) - δ) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p s) (t.toNNReal • (((spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀))) T.β.η - T.β.η.ringHomEqSupport := by
    intro g
    have hr := T.mvPolynomialEqLam s hs L L' hF
    simp only [submonoidEnd.TotalDegreeTopCondition, Finset.sum_singleton] at hr
    rw [boxIdentity, boxIdentity]
    have c1 := submonoidEnd.addBound_8 T.β.η (onePointEmbedding (K := PrimeFieldClosure p) p s) (t.toNNReal • (spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') ⊞₂ t.toNNReal • entropyFiltration W Z)
      (t.toNNReal • (θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀)))
    have c2 := submonoidEnd.addBound_8 T.β.η (onePointEmbedding (K := PrimeFieldClosure p) p s) (t.toNNReal • (spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L')) (t.toNNReal • entropyFiltration W Z)
    have realInProof_45 : 0 ≤ conePairing (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (t.toNNReal • entropyFiltration W Z)) T.β.η := by
      rw [submonoidEnd.matrixLintegralCongrEq, matrixIdentity_4]
      exact mul_nonneg (NNReal.coe_nonneg _) (T.β.pos _ (IsFixedByStabilizer.impMono (submoduleMatrix_3 hZu.1) hZu.1))
    have hng : conePairing (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) (t.toNNReal • (θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀)))) T.β.η =
        t * θ * conePairing (submonoidEnd.coeffEqSupport (Frobenius.ofPerfectRing (PrimeFieldClosure p) p) ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀)) T.β.η := by
      rw [submonoidEnd.matrixLintegralCongrEq, submonoidEnd.matrixLintegralCongrEq, matrixIdentity_4, matrixIdentity_4, hNormEqLtOfLeOfLt]
      ring
    have hn := subLeMatrix_4 IsSymmSubCondition T.β I₀ (g : mixedRenamingGroup) hZu.1
    have hn' := mul_le_mul_of_nonneg_left hn (mul_nonneg ht0Impl hValuePos_26)
    linarith
  have q4Impl := powBoundInProof_790 hX2 (valueNonneg _) hR hε0 hη hAddLeOne hValuePos_26 hOneLeExp hδ hM
  have hgb : ∀ g : G, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p s) (t.toNNReal • (((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀))) w ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p s) (t.toNNReal • (((spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀))) w +
        (-(t * conePairing T.β.η w) + t * radius w * √(200 * M ^ 2 * (η + ε₁))) := by
    intro g
    have hu := hupImpl g
    have hl := hlowImpl g
    have hreImpl := submonoidEnd.matrixLeSub (t.toNNReal • T.β.η) w (onePointEmbedding (K := PrimeFieldClosure p) p s) (t.toNNReal • (((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀)))
      (t.toNNReal • (((spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀)))
    rw [submonoidEnd.mulIdentity_37, submonoidEnd.mulIdentity_37, matrixIdentity_4, valuationIdentity_3, RadialMetricAction.distIdentity, hNormEqLtOfLeOfLt] at hreImpl
    have hdd : dist (((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀)) (((spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀)) ≤ dist (spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') (spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') := by
      have a1 := distBound ((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) (θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀)) ((spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') ⊞₂ entropyFiltration W Z) (θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀))
      have a2 := distBound (spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') (entropyFiltration W Z) (spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') (entropyFiltration W Z)
      rw [dist_self, add_zero] at a1 a2
      exact a1.trans a2
    have hnb : radius T.β.η ≤ radius (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') + ε₁ := by
      have b1Impl := submonoidEnd.matrixBound_5 T.β.η T.β.η (onePointEmbedding (K := PrimeFieldClosure p) p s')
      rw [matrixEqPow, matrixEqPow] at b1Impl
      have b2Impl : radius T.β.η ≤ radius (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s')) := (pow_le_pow_iff_left₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 b1Impl
      have b3Impl : radius (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s')) ≤ dist (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s')) (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') + radius (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') := dist_triangle _ _ _
      linarith [T.β.hDistBound_2 s']
    have q1Impl : dist (((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀)) (((spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀)) ^ 2 ≤ (cardEqT p n (pS t lam e om n) (pS t lam e om n) + cardEqT p n (lamInProof_6 t lam e om n) (lamInProof_6 t lam e om n)) := hD ▸ pow_le_pow_left₀ dist_nonneg hdd 2
    have q2Impl : radius T.β.η ^ 2 ≤ (radius (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') + ε₁) ^ 2 := pow_le_pow_left₀ (valueNonneg _) hnb 2
    have hrtImpl : t * (mvPolynomialInProof_139 p t lam e om n (matrixInProof_63 t lam e om n) (subringMvPowerSeries_2 t lam e om n) - mvPolynomialInProof_139 p t lam e om n (towerConstants om n) om) = t * (cardEqT p n (pS t lam e om n) (pS t lam e om n) + cardEqT p n (lamInProof_6 t lam e om n) (lamInProof_6 t lam e om n)) := by rw [logInProof_154]
    have q3Impl : t * ((cardEqT p n (pS t lam e om n) (pS t lam e om n) + cardEqT p n (lamInProof_6 t lam e om n) (lamInProof_6 t lam e om n)) - (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ + 2 * η * (radius (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 s') + ε₁))) ≤ submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p s) (t.toNNReal • (((spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀))) T.β.η -
        submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p s) (t.toNNReal • (((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀))) T.β.η := by
      linarith
    have t2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hQ := powBoundInProof_573 ht0Impl q1Impl q2Impl q3Impl q4Impl
    have hs1 := (Real.sqrt_le_sqrt hQ).trans_eq
      (show √(t ^ 2 * (200 * M ^ 2 * (η + ε₁))) = t * √(200 * M ^ 2 * (η + ε₁)) by rw [Real.sqrt_mul t2, Real.sqrt_sq ht0Impl])
    have hs2Impl := mul_le_mul_of_nonneg_right hs1 (valueNonneg w)
    linarith
  unfold submonoidEndSubfield
  calc (𝔼 g : G, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p s) (t.toNNReal • (((spanRange IsSymmSubCondition n (towerConstants om n) L ⊞₂ spanRange IsSymmSubCondition n om L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀))) w)
      ≤ 𝔼 g : G, (submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p s) (t.toNNReal • (((spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L') ⊞₂ entropyFiltration W Z) ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀))) w +
          (-(t * conePairing T.β.η w) + t * radius w * √(200 * M ^ 2 * (η + ε₁)))) :=
        Finset.expect_le_expect fun g _ => hgb g
    _ = _ := by
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
      ring

end ZeroFreeHalfPlane
