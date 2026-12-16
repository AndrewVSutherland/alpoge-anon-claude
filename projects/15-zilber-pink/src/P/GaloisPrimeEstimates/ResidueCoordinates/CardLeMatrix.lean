module
public import P.GaloisPrimeEstimates.WitnessContexts.SpanUniv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ConeBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.PowLeMatrix
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd4
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.GaloisReductionEstimates.EquivariantFamilies.ZilberPinkHeightsIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ValueEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L}
  {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem distBound_49 {K : Type} [Field K] {W : GaussianGeometry K} {ι : Type} (l : List ι) (u v : ι → W.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

private theorem distBound_28 {K : Type} [Field K] {W : GaussianGeometry K} {ι : Type} (s : Finset ι) (u v : ι → W.M.F) :
    dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  exact distBound_49 _ _ _

private theorem matrixBound_41 {K : Type} [Field K] {W : GaussianGeometry K} {ι : Type} (l : List ι) (z : W.M.F)
    (u : ι → W.M.F) : (l.map fun i => conePairing z (u i)).sum ≤ conePairing z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (add_le_add le_rfl ih).trans (matrixBound _ _ _)

private theorem matrixBound_11 {K : Type} [Field K] {W : GaussianGeometry K} {ι : Type} (s : Finset ι) (u : ι → W.M.F)
    (z : W.M.F) : ∑ i ∈ s, conePairing (u i) z ≤ conePairing (boxSum s u) z := by
  rw [matrixIdentity]
  simp_rw [matrixIdentity (u _) z]
  unfold boxSum
  rw [← Finset.sum_map_toList]
  exact matrixBound_41 _ _ _

private theorem submoduleBound_59 {m : ℕ} (X X' : MixedSampleSpace → expIdentity w.D m) :
    eventProbability (fun o => w.submoduleInProof_5 β X o ≠ w.submoduleInProof_5 β X' o) ≤ eventProbability (fun o => X o ≠ X' o) :=
  ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o h heq => h (by simp only [PairMemDomUpperData.submoduleInProof_5]; rw [heq])

private theorem submoduleMatrix_52 {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} (Z : MixedSampleSpace → Γ) : IsFixedByStabilizer Z (0 : W.M.F) :=
  fun g _ => valueEqZero_4 g

theorem PairMemDomUpperData.distLeCard_5 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc β (q α) (a α)) (hc : w.algebraMapInProof ≤ sc.T)
    (X X' : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) {Δ : σ → Type} [∀ α, Fintype (Δ α)] (W : ∀ α, MixedSampleSpace → Δ α)
    (hΔ : ∀ α, Real.log (Fintype.card (Δ α)) ≤ sc.T) (hU : IsUniformLocal fun o α => (X α o, W α o))
    (hX' : ∀ α, IsUniformLocal (X' α)) (κ : ∀ α, Δ α → 𝓞 L) {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4)
    (hκ : ∀ α d, (Fintype.card w.D : ℝ) * univSup_2 (w.linearIndependentMemSubmodule β) (κ α d) ≤ τ₀ * q α)
    (hpr : ∀ α, eventProbability (fun o => X' α o ≠ w.submoduleSubfieldZMod β (X α) (fun o => κ α (W α o)) o) ≤ τ₀) :
    dist (w.spanUniv_2 J X' ⊞₂ entropyFiltration w.W (fun o α => W α o)) (w.spanUniv_2 J X ⊞₂ entropyFiltration w.W (fun o α => W α o)) ≤
      Fintype.card σ * (70 * sc.e + 40 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) := by
  obtain ⟨hV1, ratFunc_84⟩ := iffCardSubmoduleIndep.1 hU
  have hXLeExp : ∀ α, IsUniformLocal (X α) := fun α => (indepIff.1 (hV1 α)).1
  have hIsUnitEqBy : ∀ α, IsUniformLocal (W α) := fun α => (indepIff.1 (hV1 α)).2.1
  have indepInProof_38 : ∀ α, Indep (X α) (W α) := fun α => (indepIff.1 (hV1 α)).2.2
  have hExpBoundIdentity : ∀ α, IsUniformLocal (w.submoduleSubfieldZMod β (X α) (fun o => κ α (W α o))) := fun α =>
    (Indep.mvPolynomialDvdAeval (hXLeExp α) (indepInProof_38 α) fun d => Equiv.addRight (expIdentity_2 (w.linearIndependentMemSubmodule β) (q α) (κ α d))).1
  have hΦ : 0 ≤ binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by unfold binEntropyBound; positivity
  have dependsOnInProof_14 : MutuallyIndependent W := locLocGt ratFunc_84 fun α => Prod.snd
  have hFW : entropyFiltration w.W (fun o α => W α o) = boxSum Finset.univ fun α => entropyFiltration w.W (W α) := by
    have h := singleIdentity_15 w.W ⟨(2 : L), two_ne_zero, by norm_num⟩ dependsOnInProof_14 (fun α => (hIsUnitEqBy α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold normLeBoundedContinuousFunction
    refine spanIdentity fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, IsPolarToInvariants (entropyFiltration w.W (W α)) ∧ IsFixedByStabilizer (fun o => (X α o, W α o)) (entropyFiltration w.W (W α)) := fun α =>
    ⟨matrixCondition (hIsUnitEqBy α).1, (submoduleMatrix_3 (hIsUnitEqBy α).1).mono fun o o' h => congrArg Prod.snd h⟩
  have hJImpl : ∀ α, IsPolarToInvariants ((J α).Y (X α)) ∧ IsFixedByStabilizer (fun o => (X α o, W α o)) ((J α).Y (X α)) := fun α =>
    ⟨(J α).toNeZeroSubmoduleZModDigitsData.topInProof_2 _ (hXLeExp α), ((J α).toNeZeroSubmoduleZModDigitsData.fix _ (hXLeExp α)).mono fun o o' h => congrArg Prod.fst h⟩
  have hMatrixConditionGt : ∀ α, IsPolarToInvariants ((J α).Y (w.submoduleSubfieldZMod β (X α) (fun o => κ α (W α o)))) ∧
      IsFixedByStabilizer (fun o => (X α o, W α o)) ((J α).Y (w.submoduleSubfieldZMod β (X α) (fun o => κ α (W α o)))) := fun α =>
    ⟨(J α).toNeZeroSubmoduleZModDigitsData.topInProof_2 _ (hExpBoundIdentity α), ((J α).toNeZeroSubmoduleZModDigitsData.fix _ (hExpBoundIdentity α)).mono fun o o' h => by
      have h1 : X α o = X α o' := congrArg Prod.fst h
      have h2 : W α o = W α o' := congrArg Prod.snd h
      simp only [PairMemDomUpperData.submoduleSubfieldZMod, h1, h2]⟩
  have tendstoGtAtTop := zMod_8 (h := w.toSubmoduleMaskElimMaskData) ratFunc_84 hJImpl hF
  have r1 := zMod_8 (h := w.toSubmoduleMaskElimMaskData) ratFunc_84 hMatrixConditionGt hF
  calc dist (w.spanUniv_2 J X' ⊞₂ entropyFiltration w.W (fun o α => W α o)) (w.spanUniv_2 J X ⊞₂ entropyFiltration w.W (fun o α => W α o))
      ≤ dist (w.spanUniv_2 J X' ⊞₂ entropyFiltration w.W (fun o α => W α o))
          (w.spanUniv_2 J (fun α => w.submoduleSubfieldZMod β (X α) (fun o => κ α (W α o))) ⊞₂ entropyFiltration w.W (fun o α => W α o)) +
        dist (w.spanUniv_2 J (fun α => w.submoduleSubfieldZMod β (X α) (fun o => κ α (W α o))) ⊞₂ entropyFiltration w.W (fun o α => W α o))
          (w.spanUniv_2 J X ⊞₂ entropyFiltration w.W (fun o α => W α o)) := dist_triangle _ _ _
    _ ≤ ∑ _α : σ, (20 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) +
        ∑ _α : σ, (50 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) := by
      gcongr
      · refine (distBound _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        unfold PairMemDomUpperData.spanUniv_2
        refine (distBound_28 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        exact PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 w (J α) hc (J α) (hX' α) (hExpBoundIdentity α) isSymmInProof_32
          ((submoduleBound_59 w _ _).trans (hpr α))
      · rw [hFW]
        unfold PairMemDomUpperData.spanUniv_2
        rw [tendstoGtAtTop.1, r1.1]
        refine (distBound_28 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        have hH : H (W α) ≤ sc.G := ((logBound_3 (hIsUnitEqBy α).1).trans (hΔ α)).trans sc.maxBound
        exact PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_4 w (J α) hc (hXLeExp α) (hIsUnitEqBy α).1 (indepInProof_38 α) hH (κ α) isSymmInProof_32 (hκ α)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem PairMemDomUpperData.distLeCard_6 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc β (q α) (a α)) (hc : w.algebraMapInProof ≤ sc.T)
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X X' : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (hX : ∀ α, IsUniformLocal (X α))
    (hX' : ∀ α, IsUniformLocal (X' α)) {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4) (hpr : ∀ α, eventProbability (fun o => X α o ≠ X' α o) ≤ τ₀) :
    dist (w.spanUniv_6 J s X) (w.spanUniv_6 J s X') ≤
      Fintype.card σ * s₀ * (20 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) := by
  unfold PairMemDomUpperData.spanUniv_6
  refine (distBound_28 _ _ _).trans ?_
  have hE : 0 ≤ 20 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
    have := sc.valuePos
    unfold binEntropyBound
    positivity
  calc ∑ α, dist (s α • (J α).Y (X α)) (s α • (J α).Y (X' α))
      ≤ ∑ _α : σ, (s₀ : ℝ) * (20 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [RadialMetricAction.distIdentity]
        have h1 := PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 w (J α) hc (J α) (hX α) (hX' α) isSymmInProof_32
          ((submoduleBound_59 w _ _).trans (hpr α))
        exact mul_le_mul (NNReal.coe_le_coe.2 (hs α)) h1 dist_nonneg s₀.coe_nonneg
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem PairMemDomUpperData.cardLeMatrix_5 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc β (q α) (a α)) (hc : w.algebraMapInProof ≤ sc.T)
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (hX : ∀ α, IsUniformLocal (X α))
    (B : FamElimInrDepNilData) (hB : radius (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -(∑ α, (s α : ℝ) * rangeIoi_2 sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2) ≤
      conePairing (w.spanUniv_6 J s X) (B.existsCharZeroIsAlgClosed w.W) := by
  unfold PairMemDomUpperData.spanUniv_6
  refine le_trans ?_ (matrixBound_11 _ _ _)
  have hK : 0 ≤ 100 * sc.e * sc.T ^ 2 := by
    have := sc.valuePos
    positivity
  calc -(∑ α, (s α : ℝ) * rangeIoi_2 sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2)
      = ∑ α, ((s α : ℝ) * (-rangeIoi_2 sc.n (a α) - 100 * sc.e * sc.T ^ 2) +
          ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2)) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, mul_sub, mul_neg,
          Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ∑ α, conePairing (s α • (J α).Y (X α)) (B.existsCharZeroIsAlgClosed w.W) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [matrixIdentity_4]
        have h1 := PairMemDomUpperData.AtTopMeasureCondition.powLeMatrix_3 w (J α) hc (hX α) B hB
        have h2 : ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (NNReal.coe_le_coe.2 (hs α))) hK
        have h3 := mul_le_mul_of_nonneg_left h1 (s α).coe_nonneg
        linarith

theorem PairMemDomUpperData.cardLeMatrix_3 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc β (q α) (a α)) (hc : w.algebraMapInProof ≤ sc.T)
    (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (hX : ∀ α, IsUniformLocal (X α)) {Δ : Type} (Z : MixedSampleSpace → Δ) (hZImpl : Loc Z)
    (hH : H Z ≤ sc.T) :
    -(100 * Fintype.card σ * sc.e * sc.T) ≤ conePairing (w.spanUniv_2 J X) (entropyFiltration w.W Z) := by
  unfold PairMemDomUpperData.spanUniv_2
  refine le_trans ?_ (matrixBound_11 _ _ _)
  calc -(100 * Fintype.card σ * sc.e * sc.T) = ∑ _α : σ, -(100 * sc.e * sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun α _ => PairMemDomUpperData.AtTopMeasureCondition.mulLeMatrix w (J α) hc (hX α) hZImpl hH

theorem PairMemDomUpperData.cardLeMatrix_4 {b a c : σ → ℕ → ℝ → ℝ≥0} {hLogBound_2 qYImpl : σ → ℕ} [∀ α, NeZero (hLogBound_2 α)] [∀ α, NeZero (qYImpl α)]
    (J : ∀ α, w.AtTopMeasureCondition sc β (q α) (b α)) (hc : w.algebraMapInProof ≤ sc.T) (lab_2 : ∀ α, w.AtTopMeasureCondition sc β (hLogBound_2 α) (a α))
    (MatrixSuccCondition : ∀ α, w.AtTopMeasureCondition sc β (qYImpl α) (c α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    (X Z : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (U₀ : ∀ α, MixedSampleSpace → expIdentity w.D (hLogBound_2 α)) (Yv : ∀ α, MixedSampleSpace → expIdentity w.D (qYImpl α))
    (hU : IsUniformLocal fun o α => (Z α o, U₀ α o, Yv α o))
    (hFDivisibility : ∀ α, IsDeterminedBy (X α) (fun o => (Z α o, U₀ α o, Yv α o))) (hXY : ∀ α, IsUniformLocal (pairVariables (X α) (Yv α)))
    {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4)
    (hpr : ∀ α, eventProbability (fun o => w.submoduleInProof_5 β (X α) o ≠ w.submoduleInProof_5 β (Z α) o + w.submoduleInProof_5 β (U₀ α) o) ≤ τ₀) :
    ∑ α, (s α : ℝ) * rangeIoi sc.n (b α) (a α) -
        Fintype.card σ * s₀ * (10000 * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      conePairing (w.spanUniv_2 J X) ((w.spanUniv_6 lab_2 s U₀ ⊞₂ w.spanUniv_6 MatrixSuccCondition s Yv) ⊞₂ normLeBoundedContinuousFunction w.W Z s) := by
  haveI : w.W.IsDense := w.toSubmoduleMaskElimMaskData.toExt.isDense
  obtain ⟨coefficientNormInProof, adicAbvInProof⟩ := iffCardSubmoduleIndep.1 hU
  have hE : 0 ≤ 10000 * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) := by
    have := sc.valuePos
    unfold binEntropyBound
    positivity
  have prodMulDistribHprod : ∀ x y : w.W.M.F, IsPolarToInvariants x → IsPolarToInvariants y → IsPolarToInvariants (x ⊞₂ y) := (ZeroFreeHalfPlane.Field.Ext.isClosedMatrixCondition w.toSubmoduleMaskElimMaskData.toExt).2.1
  have hXLeExp : ∀ α, IsUniformLocal (X α) := fun α => (indepIff.1 (hXY α)).1
  have hZu : ∀ α, IsUniformLocal (Z α) := fun α => (indepIff.1 (coefficientNormInProof α)).1
  have hIndepIffIdentity_9 : ∀ α, IsUniformLocal (U₀ α) := fun α => (indepIff.1 (indepIff.1 (coefficientNormInProof α)).2.1).1
  have hIndepIffIdentity_8 : ∀ α, IsUniformLocal (Yv α) := fun α => (indepIff.1 (indepIff.1 (coefficientNormInProof α)).2.1).2.1
  have hA : ∀ α, IsPolarToInvariants (s α • (lab_2 α).Y (U₀ α)) ∧
      IsFixedByStabilizer (fun o => (Z α o, U₀ α o, Yv α o)) (s α • (lab_2 α).Y (U₀ α)) := fun α =>
    ⟨((lab_2 α).toNeZeroSubmoduleZModDigitsData.topInProof_2 _ (hIndepIffIdentity_9 α)).smul _,
      (ENNRealIsDenseTheory.submoduleMatrix_7 ((lab_2 α).toNeZeroSubmoduleZModDigitsData.fix _ (hIndepIffIdentity_9 α)) _).mono fun o o' h => congrArg (fun t => t.2.1) h⟩
  have hC : ∀ α, IsPolarToInvariants (s α • (MatrixSuccCondition α).Y (Yv α)) ∧
      IsFixedByStabilizer (fun o => (Z α o, U₀ α o, Yv α o)) (s α • (MatrixSuccCondition α).Y (Yv α)) := fun α =>
    ⟨((MatrixSuccCondition α).toNeZeroSubmoduleZModDigitsData.topInProof_2 _ (hIndepIffIdentity_8 α)).smul _,
      (ENNRealIsDenseTheory.submoduleMatrix_7 ((MatrixSuccCondition α).toNeZeroSubmoduleZModDigitsData.fix _ (hIndepIffIdentity_8 α)) _).mono fun o o' h => congrArg (fun t => t.2.2) h⟩
  have hF : ∀ α, IsPolarToInvariants (s α • entropyFiltration w.W (Z α)) ∧
      IsFixedByStabilizer (fun o => (Z α o, U₀ α o, Yv α o)) (s α • entropyFiltration w.W (Z α)) := fun α =>
    ⟨(matrixCondition (hZu α).1).smul _,
      (ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 (hZu α).1) _).mono fun o o' h => congrArg (fun t => t.1) h⟩
  have hAC : ∀ α, IsPolarToInvariants (s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • (MatrixSuccCondition α).Y (Yv α)) ∧
      IsFixedByStabilizer (fun o => (Z α o, U₀ α o, Yv α o)) (s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • (MatrixSuccCondition α).Y (Yv α)) := fun α =>
    ⟨prodMulDistribHprod _ _ (hA α).1 (hC α).1, ENNRealIsDenseTheory.submoduleMatrixGt (hA α).2 (hC α).2⟩
  have hMatrixConditionLab : ∀ α, IsPolarToInvariants ((s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • (MatrixSuccCondition α).Y (Yv α)) ⊞₂ s α • entropyFiltration w.W (Z α)) ∧
      IsFixedByStabilizer (fun o => (Z α o, U₀ α o, Yv α o))
        ((s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • (MatrixSuccCondition α).Y (Yv α)) ⊞₂ s α • entropyFiltration w.W (Z α)) := fun α =>
    ⟨prodMulDistribHprod _ _ (hAC α).1 (hF α).1, ENNRealIsDenseTheory.submoduleMatrixGt (hAC α).2 (hF α).2⟩
  have hJImpl : ∀ α, IsPolarToInvariants ((J α).Y (X α)) ∧ IsFixedByStabilizer (fun o => (Z α o, U₀ α o, Yv α o)) ((J α).Y (X α)) :=
    fun α => ⟨(J α).toNeZeroSubmoduleZModDigitsData.topInProof_2 _ (hXLeExp α), ((J α).toNeZeroSubmoduleZModDigitsData.fix _ (hXLeExp α)).mono (hFDivisibility α)⟩
  have r1 := zMod_8 (h := w.toSubmoduleMaskElimMaskData) adicAbvInProof hA hC
  have r2 := zMod_8 (h := w.toSubmoduleMaskElimMaskData) adicAbvInProof hAC hF
  have addBound := zMod_8 (h := w.toSubmoduleMaskElimMaskData) adicAbvInProof hJImpl hMatrixConditionLab
  have key : ∀ α, (s α : ℝ) * rangeIoi sc.n (b α) (a α) -
      s₀ * (10000 * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      conePairing ((J α).Y (X α)) ((s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • (MatrixSuccCondition α).Y (Yv α)) ⊞₂ s α • entropyFiltration w.W (Z α)) := by
    intro α
    obtain ⟨hZ1, hUY, submoduleSize_26⟩ := indepIff.1 (coefficientNormInProof α)
    have hFix : IsUniformLocal (pairVariables (Z α) (U₀ α)) :=
      indepIff.2 ⟨hZ1, hIndepIffIdentity_9 α, submoduleSize_26.mono (fun _ _ h => h) fun o o' h => congrArg Prod.fst h⟩
    have hg := coneBound w (J α) hc (lab_2 α) (s α) hFix (hXLeExp α) isSymmInProof_32 (hpr α)
    have linkInProof_3 : IsPolarToInvariants (s α • entropyFiltration w.W (Z α)) := (matrixCondition (hZu α).1).smul _
    have argInProof_12 : IsFixedByStabilizer (pairVariables (U₀ α) (Yv α)) (s α • (lab_2 α).Y (U₀ α)) :=
      (ENNRealIsDenseTheory.submoduleMatrix_7 ((lab_2 α).toNeZeroSubmoduleZModDigitsData.fix _ (hIndepIffIdentity_9 α)) _).mono fun o o' h => congrArg Prod.fst h
    have hCf : IsFixedByStabilizer (pairVariables (U₀ α) (Yv α)) (s α • (MatrixSuccCondition α).Y (Yv α)) :=
      (ENNRealIsDenseTheory.submoduleMatrix_7 ((MatrixSuccCondition α).toNeZeroSubmoduleZModDigitsData.fix _ (hIndepIffIdentity_8 α)) _).mono fun o o' h => congrArg Prod.snd h
    have hreImpl : (s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • (MatrixSuccCondition α).Y (Yv α)) ⊞₂ s α • entropyFiltration w.W (Z α) =
        s α • (MatrixSuccCondition α).Y (Yv α) ⊞₂ (s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • entropyFiltration w.W (Z α)) := by
      rw [boxMidIdentityEq _ (s α • entropyFiltration w.W (Z α)), boxMidIdentityEq (s α • (lab_2 α).Y (U₀ α)),
        ENNRealIsDenseTheory.indepIndepGtEq submoduleSize_26 linkInProof_3 (ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 (hZu α).1) _) hCf argInProof_12,
        boxMidIdentityEq (s α • entropyFiltration w.W (Z α))]
    have hCNImpl : IsPolarToInvariants (s α • (MatrixSuccCondition α).Y (Yv α)) := ((MatrixSuccCondition α).toNeZeroSubmoduleZModDigitsData.topInProof_2 _ (hIndepIffIdentity_8 α)).smul _
    have hC0Impl : conePairing (s α • (MatrixSuccCondition α).Y (Yv α)) ((J α).Y (X α)) = 0 := by
      have hi := LevelLift.matrixIdentity_27 (W := w.W) (indepIff.1 (hXY α)).2.2.symm (y := 0) hCNImpl
        (ENNRealIsDenseTheory.submoduleMatrix_7 ((MatrixSuccCondition α).toNeZeroSubmoduleZModDigitsData.fix _ (hIndepIffIdentity_8 α)) _) (submoduleMatrix_52 _) ((J α).toNeZeroSubmoduleZModDigitsData.fix _ (hXLeExp α))
      rwa [boxEqTop, matrixEqZero_2] at hi
    rw [hreImpl]
    have h1 := matrixBound ((J α).Y (X α)) (s α • (MatrixSuccCondition α).Y (Yv α))
      (s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • entropyFiltration w.W (Z α))
    rw [matrixIdentity _ (s α • (MatrixSuccCondition α).Y (Yv α)), hC0Impl, zero_add] at h1
    have h3 : (s α : ℝ) * (10000 * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
        s₀ * (10000 * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T)) :=
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hs α)) hE
    have h4 : (s α : ℝ) * rangeIoi sc.n (b α) (a α) -
        10000 * (s α : ℝ) * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) =
        (s α : ℝ) * rangeIoi sc.n (b α) (a α) -
          (s α : ℝ) * (10000 * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T)) := by ring
    linarith
  unfold PairMemDomUpperData.spanUniv_2 PairMemDomUpperData.spanUniv_6 normLeBoundedContinuousFunction
  rw [r1.1, r2.1, addBound.2.2]
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => key α
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
