module

public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
public import P.GaloisPrimeEstimates.ScaleParameters.ConeBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.PowLeMatrix
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.GaloisReductionEstimates.EquivariantFamilies.ZilberPinkHeightsIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

variable (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem distBound_49 {A : ArithmeticGaussianGeometry} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

private theorem distBound_28 {A : ArithmeticGaussianGeometry} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  exact distBound_49 _ _ _

private theorem matrixBound_41 {A : ArithmeticGaussianGeometry} {ι : Type} (l : List ι) (z : A.M.F) (u : ι → A.M.F) :
    (l.map fun i => conePairing z (u i)).sum ≤ conePairing z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (add_le_add le_rfl ih).trans (matrixBound _ _ _)

private theorem matrixBound_11 {A : ArithmeticGaussianGeometry} {ι : Type} (s : Finset ι) (u : ι → A.M.F) (z : A.M.F) :
    ∑ i ∈ s, conePairing (u i) z ≤ conePairing (boxSum s u) z := by
  rw [matrixIdentity]
  simp_rw [matrixIdentity (u _) z]
  unfold boxSum
  rw [← Finset.sum_map_toList]
  exact matrixBound_41 _ _ _

private theorem unfoldLe_12 {m : ℕ} (X X' : MixedSampleSpace → ZMod m) :
    eventProbability (fun ω => lieLeNorm X ω ≠ lieLeNorm X' ω) ≤ eventProbability (fun ω => X ω ≠ X' ω) :=
  ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω h heq => h (by unfold lieLeNorm; rw [heq])

private theorem submoduleMatrix_52 {A : ArithmeticGaussianGeometry} {Γ : Type} (Z : MixedSampleSpace → Γ) : IsFixedByStabilizer Z (0 : A.M.F) := fun g _ => valueEqZero_4 g

theorem PairMemDomUpperData.distLeCard_5 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (X X' : ∀ α, MixedSampleSpace → ZMod (q α))
    {Δ : σ → Type} [∀ α, Fintype (Δ α)] (W : ∀ α, MixedSampleSpace → Δ α)
    (hΔ : ∀ α, Real.log (Fintype.card (Δ α)) ≤ sc.T) (hU : IsUniformLocal fun ω α => (X α ω, W α ω))
    (hX' : ∀ α, IsUniformLocal (X' α)) (κ : ∀ α, Δ α → ℤ) {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4)
    (hκ : ∀ α d, |(κ α d : ℝ)| ≤ τ₀ * q α)
    (hpr : ∀ α, eventProbability (fun ω => X' α ω ≠ mvPolynomialPolynomial_2 (X α) (fun ω => κ α (W α ω)) ω) ≤ τ₀) :
    dist (w.spanUniv_2 J X' ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun ω α => W α ω))
        (w.spanUniv_2 J X ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun ω α => W α ω)) ≤
      Fintype.card σ * (70 * sc.e + 40 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) := by
  obtain ⟨hV1, ratFunc_84⟩ := iffCardSubmoduleIndep.1 hU
  have hXLeExp : ∀ α, IsUniformLocal (X α) := fun α => (indepIff.1 (hV1 α)).1
  have hIsUnitEqBy : ∀ α, IsUniformLocal (W α) := fun α => (indepIff.1 (hV1 α)).2.1
  have indepInProof_38 : ∀ α, Indep (X α) (W α) := fun α => (indepIff.1 (hV1 α)).2.2
  have hExpBoundIdentity : ∀ α, IsUniformLocal (mvPolynomialPolynomial_2 (X α) (fun ω => κ α (W α ω))) := fun α =>
    (Indep.mvPolynomialDvdAeval (hXLeExp α) (indepInProof_38 α) fun d => Equiv.addRight ((κ α d : ℤ) : ZMod (q α))).1
  have hΦ : 0 ≤ binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by unfold binEntropyBound; positivity
  have dependsOnInProof_14 : MutuallyIndependent W := locLocGt ratFunc_84 fun α => Prod.snd
  have hFW : entropyFiltration w.A.toGaussianGeometry (fun ω α => W α ω) = boxSum Finset.univ fun α => entropyFiltration w.A.toGaussianGeometry (W α) := by
    have h := singleIdentity_15 w.A.toGaussianGeometry ⟨(2 : ℚ), by norm_num, by norm_num⟩ dependsOnInProof_14 (fun α => (hIsUnitEqBy α).1)
      (e := id) Function.injective_id
    refine h.trans ?_
    unfold normLeBoundedContinuousFunction
    refine spanIdentity fun α _ => ?_
    simp [Finset.sum_apply, Pi.single_apply]
  have hF : ∀ α, (entropyFiltration w.A.toGaussianGeometry (W α)).firstMoment = 0 ∧
      IsFixedByStabilizer (fun ω => (X α ω, W α ω)) (entropyFiltration w.A.toGaussianGeometry (W α)) := fun α =>
    ⟨valueEqZero_44 _ (hIsUnitEqBy α).1, (submoduleMatrix_3 (hIsUnitEqBy α).1).mono fun ω ω' h => congrArg Prod.snd h⟩
  have hJImpl : ∀ α, ((J α).Y (X α)).firstMoment = 0 ∧ IsFixedByStabilizer (fun ω => (X α ω, W α ω)) ((J α).Y (X α)) := fun α =>
    ⟨(J α).toNeZeroSubmoduleZModDigitsData.mean _ (hXLeExp α), ((J α).toNeZeroSubmoduleZModDigitsData.fix _ (hXLeExp α)).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hMatrixConditionGt : ∀ α, ((J α).Y (mvPolynomialPolynomial_2 (X α) (fun ω => κ α (W α ω)))).firstMoment = 0 ∧
      IsFixedByStabilizer (fun ω => (X α ω, W α ω)) ((J α).Y (mvPolynomialPolynomial_2 (X α) (fun ω => κ α (W α ω)))) := fun α =>
    ⟨(J α).toNeZeroSubmoduleZModDigitsData.mean _ (hExpBoundIdentity α), ((J α).toNeZeroSubmoduleZModDigitsData.fix _ (hExpBoundIdentity α)).mono fun ω ω' h => by
      have h1 : X α ω = X α ω' := congrArg Prod.fst h
      have h2 : W α ω = W α ω' := congrArg Prod.snd h
      simp only [mvPolynomialPolynomial_2, h1, h2]⟩
  have tendstoGtAtTop := zMod_8 ratFunc_84 hJImpl hF
  have r1 := zMod_8 ratFunc_84 hMatrixConditionGt hF
  calc dist (w.spanUniv_2 J X' ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun ω α => W α ω))
        (w.spanUniv_2 J X ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun ω α => W α ω))
      ≤ dist (w.spanUniv_2 J X' ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun ω α => W α ω))
          (w.spanUniv_2 J (fun α => mvPolynomialPolynomial_2 (X α) (fun ω => κ α (W α ω))) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun ω α => W α ω)) +
        dist (w.spanUniv_2 J (fun α => mvPolynomialPolynomial_2 (X α) (fun ω => κ α (W α ω))) ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun ω α => W α ω))
          (w.spanUniv_2 J X ⊞₂ entropyFiltration w.A.toGaussianGeometry (fun ω α => W α ω)) := dist_triangle _ _ _
    _ ≤ ∑ _α : σ, (20 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) +
        ∑ _α : σ, (50 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) := by
      gcongr
      · refine (distBound _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        unfold PairMemDomUpperData.spanUniv_2
        refine (distBound_28 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        exact PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 w (J α) (J α) (hX' α) (hExpBoundIdentity α) isSymmInProof_32
          ((unfoldLe_12 _ _).trans (hpr α))
      · rw [hFW]
        unfold PairMemDomUpperData.spanUniv_2
        rw [tendstoGtAtTop.1, r1.1]
        refine (distBound_28 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        have hH : H (W α) ≤ sc.G := ((logBound_3 (hIsUnitEqBy α).1).trans (hΔ α)).trans sc.maxBound
        exact PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_4 w (J α) (hXLeExp α) (hIsUnitEqBy α).1 (indepInProof_38 α) hH (κ α) isSymmInProof_32 (hκ α)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem PairMemDomUpperData.distLeCard_6 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) (X X' : ∀ α, MixedSampleSpace → ZMod (q α)) (hX : ∀ α, IsUniformLocal (X α)) (hX' : ∀ α, IsUniformLocal (X' α))
    {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4) (hpr : ∀ α, eventProbability (fun ω => X α ω ≠ X' α ω) ≤ τ₀) :
    dist (w.spanUniv_6 J s X) (w.spanUniv_6 J s X') ≤ Fintype.card σ * s₀ * (20 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) := by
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
        have h1 := PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 w (J α) (J α) (hX α) (hX' α) isSymmInProof_32
          ((unfoldLe_12 _ _).trans (hpr α))
        exact mul_le_mul (NNReal.coe_le_coe.2 (hs α)) h1 dist_nonneg s₀.coe_nonneg
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem PairMemDomUpperData.cardLeMatrix_5 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) (X : ∀ α, MixedSampleSpace → ZMod (q α)) (hX : ∀ α, IsUniformLocal (X α)) (B : FamElimInrDepNilData)
    (hB : radius (B.top w.A.toGaussianGeometry) ^ 2 ≤ sc.T ^ 2) :
    -(∑ α, (s α : ℝ) * rangeIoi_2 sc.n (a α)) - Fintype.card σ * s₀ * (100 * sc.e * sc.T ^ 2) ≤
      conePairing (w.spanUniv_6 J s X) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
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
    _ ≤ ∑ α, conePairing (s α • (J α).Y (X α)) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [matrixIdentity_4]
        have h1 := PairMemDomUpperData.AtTopMeasureCondition.powLeMatrix_3 w (J α) (hX α) B hB
        have h2 : ((s α : ℝ) - s₀) * (100 * sc.e * sc.T ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (NNReal.coe_le_coe.2 (hs α))) hK
        have h3 := mul_le_mul_of_nonneg_left h1 (s α).coe_nonneg
        linarith

theorem PairMemDomUpperData.cardLeMatrix_3 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (X : ∀ α, MixedSampleSpace → ZMod (q α))
    (hX : ∀ α, IsUniformLocal (X α)) {Δ : Type} (Z : MixedSampleSpace → Δ) (hZImpl : Loc Z) (hH : H Z ≤ sc.T) :
    -(100 * Fintype.card σ * sc.e * sc.T) ≤ conePairing (w.spanUniv_2 J X) (entropyFiltration w.A.toGaussianGeometry Z) := by
  unfold PairMemDomUpperData.spanUniv_2
  refine le_trans ?_ (matrixBound_11 _ _ _)
  calc -(100 * Fintype.card σ * sc.e * sc.T) = ∑ _α : σ, -(100 * sc.e * sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun α _ => PairMemDomUpperData.AtTopMeasureCondition.mulLeMatrix w (J α) (hX α) hZImpl hH

theorem PairMemDomUpperData.cardLeMatrix_4 {b a c : σ → ℕ → ℝ → ℝ≥0} {hLogBound_2 qYImpl : σ → ℕ} [∀ α, NeZero (hLogBound_2 α)] [∀ α, NeZero (qYImpl α)]
    (J : ∀ α, w.AtTopMeasureCondition sc (q α) (b α)) (lab_2 : ∀ α, w.AtTopMeasureCondition sc (hLogBound_2 α) (a α)) (MatrixSuccCondition : ∀ α, w.AtTopMeasureCondition sc (qYImpl α) (c α))
    {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) (X Z : ∀ α, MixedSampleSpace → ZMod (q α))
    (U₀ : ∀ α, MixedSampleSpace → ZMod (hLogBound_2 α)) (Yv : ∀ α, MixedSampleSpace → ZMod (qYImpl α))
    (hU : IsUniformLocal fun ω α => (Z α ω, U₀ α ω, Yv α ω))
    (hFDivisibility : ∀ α, IsDeterminedBy (X α) (fun ω => (Z α ω, U₀ α ω, Yv α ω))) (hXY : ∀ α, IsUniformLocal (pairVariables (X α) (Yv α)))
    {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4) (hpr : ∀ α, eventProbability (fun ω => lieLeNorm (X α) ω ≠ lieLeNorm (Z α) ω + lieLeNorm (U₀ α) ω) ≤ τ₀) :
    ∑ α, (s α : ℝ) * rangeIoi sc.n (b α) (a α) -
        Fintype.card σ * s₀ * (10000 * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      conePairing (w.spanUniv_2 J X) ((w.spanUniv_6 lab_2 s U₀ ⊞₂ w.spanUniv_6 MatrixSuccCondition s Yv) ⊞₂ normLeBoundedContinuousFunction w.A.toGaussianGeometry Z s) := by
  obtain ⟨coefficientNormInProof, adicAbvInProof⟩ := iffCardSubmoduleIndep.1 hU
  have hE : 0 ≤ 10000 * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) := by
    have := sc.valuePos
    unfold binEntropyBound
    positivity
  have hXLeExp : ∀ α, IsUniformLocal (X α) := fun α => (indepIff.1 (hXY α)).1
  have hZu : ∀ α, IsUniformLocal (Z α) := fun α => (indepIff.1 (coefficientNormInProof α)).1
  have hIndepIffIdentity_9 : ∀ α, IsUniformLocal (U₀ α) := fun α => (indepIff.1 (indepIff.1 (coefficientNormInProof α)).2.1).1
  have hIndepIffIdentity_8 : ∀ α, IsUniformLocal (Yv α) := fun α => (indepIff.1 (indepIff.1 (coefficientNormInProof α)).2.1).2.1
  have hA : ∀ α, (s α • (lab_2 α).Y (U₀ α)).firstMoment = 0 ∧
      IsFixedByStabilizer (fun ω => (Z α ω, U₀ α ω, Yv α ω)) (s α • (lab_2 α).Y (U₀ α)) := fun α =>
    ⟨by rw [L2Filtration.mulIdentity_2, (lab_2 α).toNeZeroSubmoduleZModDigitsData.mean _ (hIndepIffIdentity_9 α), mul_zero],
      (ENNRealIsDenseTheory.submoduleMatrix_7 ((lab_2 α).toNeZeroSubmoduleZModDigitsData.fix _ (hIndepIffIdentity_9 α)) _).mono fun ω ω' h => congrArg (fun t => t.2.1) h⟩
  have hC : ∀ α, (s α • (MatrixSuccCondition α).Y (Yv α)).firstMoment = 0 ∧
      IsFixedByStabilizer (fun ω => (Z α ω, U₀ α ω, Yv α ω)) (s α • (MatrixSuccCondition α).Y (Yv α)) := fun α =>
    ⟨by rw [L2Filtration.mulIdentity_2, (MatrixSuccCondition α).toNeZeroSubmoduleZModDigitsData.mean _ (hIndepIffIdentity_8 α), mul_zero],
      (ENNRealIsDenseTheory.submoduleMatrix_7 ((MatrixSuccCondition α).toNeZeroSubmoduleZModDigitsData.fix _ (hIndepIffIdentity_8 α)) _).mono fun ω ω' h => congrArg (fun t => t.2.2) h⟩
  have hF : ∀ α, (s α • entropyFiltration w.A.toGaussianGeometry (Z α)).firstMoment = 0 ∧
      IsFixedByStabilizer (fun ω => (Z α ω, U₀ α ω, Yv α ω)) (s α • entropyFiltration w.A.toGaussianGeometry (Z α)) := fun α =>
    ⟨by rw [L2Filtration.mulIdentity_2, valueEqZero_44 _ (hZu α).1, mul_zero],
      (ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 (hZu α).1) _).mono fun ω ω' h => congrArg (fun t => t.1) h⟩
  have hAC : ∀ α, (s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • (MatrixSuccCondition α).Y (Yv α)).firstMoment = 0 ∧
      IsFixedByStabilizer (fun ω => (Z α ω, U₀ α ω, Yv α ω)) (s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • (MatrixSuccCondition α).Y (Yv α)) := fun α =>
    ⟨by rw [L2Filtration.addIdentity, (hA α).1, (hC α).1, add_zero], ENNRealIsDenseTheory.submoduleMatrixGt (hA α).2 (hC α).2⟩
  have hMatrixConditionLab : ∀ α, ((s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • (MatrixSuccCondition α).Y (Yv α)) ⊞₂ s α • entropyFiltration w.A.toGaussianGeometry (Z α)).firstMoment = 0 ∧
      IsFixedByStabilizer (fun ω => (Z α ω, U₀ α ω, Yv α ω))
        ((s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • (MatrixSuccCondition α).Y (Yv α)) ⊞₂ s α • entropyFiltration w.A.toGaussianGeometry (Z α)) := fun α =>
    ⟨by rw [L2Filtration.addIdentity, (hAC α).1, (hF α).1, add_zero], ENNRealIsDenseTheory.submoduleMatrixGt (hAC α).2 (hF α).2⟩
  have hJImpl : ∀ α, ((J α).Y (X α)).firstMoment = 0 ∧ IsFixedByStabilizer (fun ω => (Z α ω, U₀ α ω, Yv α ω)) ((J α).Y (X α)) :=
    fun α => ⟨(J α).toNeZeroSubmoduleZModDigitsData.mean _ (hXLeExp α), ((J α).toNeZeroSubmoduleZModDigitsData.fix _ (hXLeExp α)).mono (hFDivisibility α)⟩
  have r1 := zMod_8 adicAbvInProof hA hC
  have r2 := zMod_8 adicAbvInProof hAC hF
  have addBound := zMod_8 adicAbvInProof hJImpl hMatrixConditionLab
  have key : ∀ α, (s α : ℝ) * rangeIoi sc.n (b α) (a α) -
      s₀ * (10000 * √sc.T * (sc.e + binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T)) ≤
      conePairing ((J α).Y (X α)) ((s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • (MatrixSuccCondition α).Y (Yv α)) ⊞₂ s α • entropyFiltration w.A.toGaussianGeometry (Z α)) := by
    intro α
    obtain ⟨hZ1, hUY, submoduleSize_26⟩ := indepIff.1 (coefficientNormInProof α)
    have hFix : IsUniformLocal (pairVariables (Z α) (U₀ α)) :=
      indepIff.2 ⟨hZ1, hIndepIffIdentity_9 α, submoduleSize_26.mono (fun _ _ h => h) fun ω ω' h => congrArg Prod.fst h⟩
    have hg := coneBound w (J α) (lab_2 α) (s α) hFix (hXLeExp α) isSymmInProof_32 (hpr α)
    have linkInProof_3 : IsPolarToInvariants (s α • entropyFiltration w.A.toGaussianGeometry (Z α)) := (matrixCondition (hZu α).1).smul _
    have argInProof_12 : IsFixedByStabilizer (pairVariables (U₀ α) (Yv α)) (s α • (lab_2 α).Y (U₀ α)) :=
      (ENNRealIsDenseTheory.submoduleMatrix_7 ((lab_2 α).toNeZeroSubmoduleZModDigitsData.fix _ (hIndepIffIdentity_9 α)) _).mono fun ω ω' h => congrArg Prod.fst h
    have hCf : IsFixedByStabilizer (pairVariables (U₀ α) (Yv α)) (s α • (MatrixSuccCondition α).Y (Yv α)) :=
      (ENNRealIsDenseTheory.submoduleMatrix_7 ((MatrixSuccCondition α).toNeZeroSubmoduleZModDigitsData.fix _ (hIndepIffIdentity_8 α)) _).mono fun ω ω' h => congrArg Prod.snd h
    have hreImpl : (s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • (MatrixSuccCondition α).Y (Yv α)) ⊞₂ s α • entropyFiltration w.A.toGaussianGeometry (Z α) =
        s α • (MatrixSuccCondition α).Y (Yv α) ⊞₂ (s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • entropyFiltration w.A.toGaussianGeometry (Z α)) := by
      rw [boxMidIdentityEq _ (s α • entropyFiltration w.A.toGaussianGeometry (Z α)), boxMidIdentityEq (s α • (lab_2 α).Y (U₀ α)),
        ENNRealIsDenseTheory.indepIndepGtEq submoduleSize_26 linkInProof_3 (ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 (hZu α).1) _) hCf argInProof_12,
        boxMidIdentityEq (s α • entropyFiltration w.A.toGaussianGeometry (Z α))]
    have hCNImpl : IsPolarToInvariants (s α • (MatrixSuccCondition α).Y (Yv α)) := (matrixCondition_2 ((MatrixSuccCondition α).toNeZeroSubmoduleZModDigitsData.mean _ (hIndepIffIdentity_8 α))).smul _
    have hC0Impl : conePairing (s α • (MatrixSuccCondition α).Y (Yv α)) ((J α).Y (X α)) = 0 := by
      have hi := LevelLift.matrixIdentity_27 (W := w.A.toGaussianGeometry) (indepIff.1 (hXY α)).2.2.symm (y := 0) hCNImpl
        (ENNRealIsDenseTheory.submoduleMatrix_7 ((MatrixSuccCondition α).toNeZeroSubmoduleZModDigitsData.fix _ (hIndepIffIdentity_8 α)) _) (submoduleMatrix_52 _) ((J α).toNeZeroSubmoduleZModDigitsData.fix _ (hXLeExp α))
      rwa [boxEqTop, matrixEqZero_2] at hi
    rw [hreImpl]
    have h1 := matrixBound ((J α).Y (X α)) (s α • (MatrixSuccCondition α).Y (Yv α))
      (s α • (lab_2 α).Y (U₀ α) ⊞₂ s α • entropyFiltration w.A.toGaussianGeometry (Z α))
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

end ZeroFreeHalfPlane
