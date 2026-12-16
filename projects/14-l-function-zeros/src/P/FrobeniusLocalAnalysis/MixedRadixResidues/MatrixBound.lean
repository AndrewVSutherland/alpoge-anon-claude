module
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SurjectiveEvalDistCommTheory

theorem matrixBound_122 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} (t : Finset σ)
    (f : σ → X) (z : X) : ∑ q ∈ t, conePairing (f q) z ≤ conePairing (boxSum t f) z := by
  have key : ∀ l : List σ, (l.map fun q => conePairing (f q) z).sum ≤ conePairing ((l.map f).foldr (· ⊞₂ ·) 0) z := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have h := matrixBound z (f q) ((l.map f).foldr (· ⊞₂ ·) 0)
      rw [matrixIdentity z (f q), matrixIdentity z, matrixIdentity z] at h
      linarith
  have e : ∑ q ∈ t, conePairing (f q) z = (t.toList.map fun q => conePairing (f q) z).sum := by
    exact (Finset.sum_map_toList t _).symm
  rw [e]
  exact key t.toList

theorem expIdentityEvalAddMonoidHom_2 (E : LocalResolutionData L) {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ}
    [∀ i, NeZero (q i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (h : E.LocalResolutionDataCondition X) (i : ν) : IsUniformLocal (X i) :=
  ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.comp h (f := fun x : (∀ j, expIdentity E.w.D (q j)) => x i)
    (ArithmeticProofFramework.ResidueGeometry.cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun j => expIdentity E.w.D (q j)) i) (Function.surjective_eval i))

theorem powLeOne_10 (E : LocalResolutionData L) (k κ : ℕ) (hE : E.SubringLamCondition (k + 2 * κ + 2)) :
    E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ) ≤ 1 := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
  have he0 := E.sc.valuePos
  have hZT : E.Z ≤ E.sc.T := by
    have h1 : E.Z ≤ E.Z ^ (k + 2 * κ + 2) := le_self_pow₀ (by linarith) (by omega)
    exact le_trans h1 hE.2.1
  have h1 : E.Z ^ (k + 2 * κ) ≤ E.sc.T ^ (k + 2 * κ) := pow_le_pow_left₀ (by linarith) hZT _
  have h2 : E.sc.T ^ (k + 2 * κ + 2) ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ (by linarith) hE.1
  have h3 : E.sc.e * E.sc.T ^ E.matrixInProof_11 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  calc E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ) ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 2 * κ) := by gcongr
    _ = E.sc.e * E.sc.T ^ (k + 2 * κ + 2) := by ring
    _ ≤ E.sc.e * E.sc.T ^ E.matrixInProof_11 := by gcongr
    _ ≤ 1 := h3

theorem powLeMatrix_18 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (m : ℕ) (a : ι → MeasurableBddAboveCarrier L)
      (b : ι' → MeasurableBddAboveCarrier L) (q : ι → ℕ) (q' : ι' → ℕ) [∀ i, NeZero (q i)] [∀ j, NeZero (q' j)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (Y : ∀ j, MixedSampleSpace → expIdentity E.w.D (q' j)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (Fintype.card ι' : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) →
      (∀ j, E.MatrixPosCardBitsData m (b j) (q' j)) → E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition Y →
      -(E.Z ^ k)⁻¹ ≤ conePairing (E.spanUniv a q X) (E.spanUniv b q' Y) := by
  intro κ k
  refine ⟨k + 2 * κ + 2, ?_⟩
  intro E hE ι ι' _ _ _ _ m a b q q' _ _ X Y hι hι' hFa modelInProof_49 hX hY
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have hg : ∀ i j, -(E.sc.e * E.sc.T ^ 2) ≤ conePairing (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) (E.ℛ.fractionRingAlgebraMap (b j) (q' j) (Y j)) := by
    intro i j
    have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B m (a i) :=
      ⟨(hFa i).1, (hFa i).2.1, E.g, E.logBound, E.hMulLeB, (hFa i).2.2.2.1⟩
    have htbImpl : lamInProof E.w E.sc E.matrixInProof_11 E.B m (b j) :=
      ⟨(modelInProof_49 j).1, (modelInProof_49 j).2.1, E.g, E.logBound, E.hMulLeB, (modelInProof_49 j).2.2.2.1⟩
    exact ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.powLeMatrix_5 E.ℛ hc1 addBoundCls htbImpl (hFa i).2.2.2.2 (modelInProof_49 j).2.2.2.2
      (expIdentityEvalAddMonoidHom_2 E X hX i) (expIdentityEvalAddMonoidHom_2 E Y hY j)
  have mulLeAdd : ∀ i, -((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
      conePairing (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) (E.spanUniv b q' Y) := by
    intro i
    have h := matrixBound_122 Finset.univ (fun j => E.ℛ.fractionRingAlgebraMap (b j) (q' j) (Y j)) (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i))
    have hs : ∑ _j : ι', -(E.sc.e * E.sc.T ^ 2) ≤
        ∑ j : ι', conePairing (E.ℛ.fractionRingAlgebraMap (b j) (q' j) (Y j)) (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) :=
      Finset.sum_le_sum fun j _ => by rw [matrixIdentity]; exact hg i j
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    rw [matrixIdentity]
    show _ ≤ conePairing (boxSum Finset.univ fun j => E.ℛ.fractionRingAlgebraMap (b j) (q' j) (Y j)) _
    linarith
  have hallImpl : -((Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2))) ≤
      conePairing (E.spanUniv a q X) (E.spanUniv b q' Y) := by
    have h := matrixBound_122 Finset.univ (fun i => E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) (E.spanUniv b q' Y)
    have hs : ∑ _i : ι, -((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
        ∑ i : ι, conePairing (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) (E.spanUniv b q' Y) :=
      Finset.sum_le_sum fun i _ => mulLeAdd i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    show _ ≤ conePairing (boxSum Finset.univ fun i => E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) _
    linarith
  have finsuppSingle_53 := powLeOne_10 E k κ hE
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.valuePos; positivity
  have hPowEqPowAdd : 0 < E.Z ^ k := by positivity
  have hcc : (Fintype.card ι : ℝ) * (Fintype.card ι' : ℝ) ≤ E.Z ^ κ * E.Z ^ κ :=
    mul_le_mul hι hι' (by positivity) (by positivity)
  have hkeyImpl : (Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ (E.Z ^ k)⁻¹ := by
    have h1 : (Fintype.card ι : ℝ) * ((Fintype.card ι' : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
        E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcc hε0
    have h2 : E.Z ^ κ * E.Z ^ κ * (E.sc.e * E.sc.T ^ 2) =
        (E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 2 * κ)) / E.Z ^ k := by
      field_simp; ring
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ 1 / E.Z ^ k := div_le_div_of_nonneg_right finsuppSingle_53 hPowEqPowAdd.le
      _ = (E.Z ^ k)⁻¹ := one_div _
  linarith

theorem powLeMatrix_20 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (m : ℕ) (a : ι → MeasurableBddAboveCarrier L)
      (b : ι' → MeasurableBddAboveCarrier L) (q : ι → ℕ) (q' : ι' → ℕ) [∀ i, NeZero (q i)] [∀ j, NeZero (q' j)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (Y : ∀ j, MixedSampleSpace → expIdentity E.w.D (q' j)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (Fintype.card ι' : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) →
      (∀ j, E.MatrixPosCardBitsData m (b j) (q' j)) → E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition Y →
      -(E.Z ^ k)⁻¹ ≤ conePairing (E.S.polynomialIdentity (E.spanUniv a q X)) (E.S.polynomialIdentity (E.spanUniv b q' Y)) := by
  intro κ k
  obtain ⟨c, h⟩ := powLeMatrix_18 (L := L) κ k
  refine ⟨c, fun E hE ι ι' _ _ _ _ m a b q q' _ _ X Y hι hι' hFa modelInProof_49 hX hY => ?_⟩
  have h1 := h E hE m a b q q' X Y hι hι' hFa modelInProof_49 hX hY
  have h2 := ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.matrixBound_4 E.S.res (E.spanUniv a q X) (E.spanUniv b q' Y)
  exact le_trans h1 h2

theorem leTransAbsNonneg {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * a + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hb' : b ≤ a + δ := by linarith [(abs_le.mp h).1]
  calc |a - b| * (a + b) ≤ δ * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ δ * (2 * a + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ

theorem matrixBound_141 {X : Type*} [MetricSpace X] [RadialMetricAction X] {x y y' : X} {δ : ℝ} (h : dist y y' ≤ δ) :
    conePairing x y - δ * (radius x + 2 * radius y + δ) ≤ conePairing x y' := by
  have hn : |radius y - radius y'| ≤ δ := by
    unfold radius; exact le_trans (abs_dist_sub_le y y' 0) h
  have hd : |dist x y - dist x y'| ≤ δ := by
    rw [dist_comm x y, dist_comm x y']; exact le_trans (abs_dist_sub_le y y' x) h
  have hx : 0 ≤ radius x := dist_nonneg
  have hy : 0 ≤ radius y := dist_nonneg
  have h1 := leTransAbsNonneg hy (dist_nonneg : (0 : ℝ) ≤ dist y' 0) hn
  have h2 := leTransAbsNonneg (dist_nonneg : (0 : ℝ) ≤ dist x y) dist_nonneg hd
  have hxy : dist x y ≤ radius x + radius y := by
    unfold radius; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
  have hδ : 0 ≤ δ := le_trans dist_nonneg h
  have h2' : |dist x y ^ 2 - dist x y' ^ 2| ≤ δ * (2 * (radius x + radius y) + δ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hδ)
  unfold conePairing
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2').1
  unfold radius at e1 e2 ⊢
  nlinarith [e1, e2]

end SurjectiveEvalDistCommTheory

end ArtinLSeries.LocalResolutionData

end
