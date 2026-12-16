module

public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.WittLinearExtension.TeichmullerFibres.DiagonalTransvection
public import P.WittLinearExtension.TeichmullerFibres.UnivIdentity
public import P.WittLinearExtension.TeichmullerFibres.MatrixEqCone
public import P.WittLinearExtension.TeichmullerFibres.MatrixIdentity
public import P.WittLinearExtension.TeichmullerFibres.DefaultIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.AntitoneConstUpdateRowSelfTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : SubmoduleZModCarrier W (m + 1)} {Z : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem matrixLeCone (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hc : AntitoneCondition (m + 1) c) (hZImpl : IsUniformLocal fun ω α => Z α ω) (x : WittVectorSubfieldCarrier p) {k : ℕ} {Y : MixedSampleSpace → Fin k}
    (hY : Indep (fun ω α => Z α ω) Y) {i : Fin (r + 1)} (mulLeAdd : ∀ l, l ≠ i → c l = 0) :
    conePairing (entropyFiltration W (pairVariables (fun ω α => Z α ω) Y)) (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) ≤ coneInProof_9 p (m + 1) (gam_2 c U) := by
  classical
  obtain ⟨cp, hcp⟩ : ∃ cp : Fin (r + 1) → ℕ → ℝ≥0, ∀ l, cp l = c i := ⟨fun _ => c i, fun _ => rfl⟩
  obtain ⟨cm, hcmImpl⟩ : ∃ cm : Fin (r + 1) → ℕ → ℝ≥0, ∀ l, cm l = if l = i then 0 else c i :=
    ⟨fun l => if l = i then 0 else c i, fun _ => rfl⟩
  have hAntitoneConditionIdentity : AntitoneCondition (m + 1) cp :=
    ⟨fun l => by rw [hcp l]; exact hc.1 i, fun l j hj => by rw [hcp l]; exact hc.2 i j hj⟩
  have hAntitoneConditionEqBy : AntitoneCondition (m + 1) cm := by
    refine ⟨fun l => ?_, fun l j hj => ?_⟩
    · rw [hcmImpl l]
      split_ifs
      exacts [antitone_const, hc.1 i]
    · rw [hcmImpl l]
      split_ifs
      exacts [rfl, hc.2 i j hj]
  have hMvPolynomialEqK : evalEqZero_2 (m + 1) cp = evalEqZero_2 (m + 1) c + evalEqZero_2 (m + 1) cm := by
    funext q
    obtain ⟨l, j⟩ := q
    simp only [evalEqZero_2, Pi.add_apply, hcp, hcmImpl]
    by_cases h : l = i
    · rw [h]; simp
    · simp [h, mulLeAdd l h]
  have hZModIdentity_7 : OrthonormalCondition (matrixInProof_53 r x) :=
    ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector (by rw [matrixEqOne_9]; exact isUnit_one)
  have honeImpl : OrthonormalCondition (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) :=
    ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector (by rw [det_one]; exact isUnit_one)
  have hvImpl : matrixInProof_53 r x i i = 1 := by simp [matrixInProof_53]
  obtain ⟨hsh, hw'⟩ := UpdateRowIdemUpdateRowEqSelfTheory.matrixIdentity_578 S hξ hZImpl i (matrixInProof_53 r x i) hvImpl (evalEqZero_2 (m + 1) cp)
    (fun l j => by simp only [evalEqZero_2, hcp])
  have hrows : ∀ w₁ w₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p), OrthonormalCondition w₁ → OrthonormalCondition w₂ →
      ∀ s : Finset (Fin (r + 1)), (∀ l ∈ s, w₁ l = w₂ l) → ∀ a : Fin (r + 1) × Fin (m + 1) → ℝ≥0,
        (∀ q : Fin (r + 1) × Fin (m + 1), q.1 ∉ s → a q = 0) → ξ Z w₁ a = ξ Z w₂ a := by
    intro w₁ w₂ h₁ h₂ s hs a ha
    have hoff : ∀ q : Fin (r + 1) × Fin (m + 1), q.1 ∉ Set.range (Function.Embedding.subtype (· ∈ s)) → a q = 0 :=
      fun q hq => ha q fun hs' => hq ⟨⟨q.1, hs'⟩, rfl⟩
    have e : w₁.submatrix (Function.Embedding.subtype (· ∈ s)) id = w₂.submatrix (Function.Embedding.subtype (· ∈ s)) id := by
      funext l k
      exact congrFun (hs l.1 l.2) k
    have e₁ : ξ Z w₁ a = ξ Z (w₁.submatrix (Function.Embedding.subtype (· ∈ s)) id) fun q => a ((q.1 : Fin (r + 1)), q.2) :=
      hξ.2.sub Z w₁ (Function.Embedding.subtype (· ∈ s)) a hZImpl h₁ hoff
    have e₂ : ξ Z w₂ a = ξ Z (w₂.submatrix (Function.Embedding.subtype (· ∈ s)) id) fun q => a ((q.1 : Fin (r + 1)), q.2) :=
      hξ.2.sub Z w₂ (Function.Embedding.subtype (· ∈ s)) a hZImpl h₂ hoff
    rw [e₁, e₂, e]
  have hE1 : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)).updateRow i (matrixInProof_53 r x i)) (evalEqZero_2 (m + 1) c) =
      ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c) :=
    hrows _ _ hw' hZModIdentity_7 {i} (fun l hl => by rw [Finset.mem_singleton.1 hl, updateRow_self]) _ fun q hq => by
      have h := mulLeAdd q.1 fun h' => hq (Finset.mem_singleton.2 h')
      simp [evalEqZero_2, h]
  have hE2Impl : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)).updateRow i (matrixInProof_53 r x i)) (evalEqZero_2 (m + 1) cm) =
      ξ Z 1 (evalEqZero_2 (m + 1) cm) :=
    hrows _ _ hw' honeImpl (Finset.univ.erase i) (fun l hl => updateRow_ne (Finset.ne_of_mem_erase hl)) _ fun q hq => by
      have h : q.1 = i := by
        by_contra h'
        exact hq (Finset.mem_erase.2 ⟨h', Finset.mem_univ _⟩)
      simp [evalEqZero_2, hcmImpl, h]
  have haddImpl : ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)).updateRow i (matrixInProof_53 r x i))
      (evalEqZero_2 (m + 1) c + evalEqZero_2 (m + 1) cm) =
      ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)).updateRow i (matrixInProof_53 r x i)) (evalEqZero_2 (m + 1) c) ⊞₂
        ξ Z ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)).updateRow i (matrixInProof_53 r x i)) (evalEqZero_2 (m + 1) cm) :=
    hξ.2.add Z _ (evalEqZero_2 (m + 1) c) (evalEqZero_2 (m + 1) cm) hZImpl hw'
  have hbase : ∀ a : Fin (r + 1) × Fin (m + 1) → ℝ≥0, ξ Z 1 a = S.gramEqDet (gam U) (m + 1) Z a :=
    fun a => hξ.2.base Z a hZImpl
  have hMatrixNonneg_4 : ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c) ⊞₂ ξ Z 1 (evalEqZero_2 (m + 1) cm) =
      ZeroFreeHalfPlane.Cone.lNeCard S (m + 1) (gam_2 cp U) (fun ω α => Z α ω) := by
    rw [← hE1, ← hE2Impl, ← haddImpl, ← hMvPolynomialEqK, hsh, hbase, coneEqGam S hAntitoneConditionIdentity hU hUI hZImpl]
  have hAbsNegIdentity : ξ Z 1 (evalEqZero_2 (m + 1) cm) = ZeroFreeHalfPlane.Cone.lNeCard S (m + 1) (gam_2 cm U) (fun ω α => Z α ω) := by
    rw [hbase, coneEqGam S hAntitoneConditionEqBy hU hUI hZImpl]
  have hmp := TrueImpliesFunextIffTheory.matrixEqCone_4 S
    (fun l => MeasurableRealToNNRealCoeToNNRealTheory.measurableConditionArtinLSeries hAntitoneConditionIdentity hU hUI l) hZImpl hY
  have hmm := TrueImpliesFunextIffTheory.matrixEqCone_4 S
    (fun l => MeasurableRealToNNRealCoeToNNRealTheory.measurableConditionArtinLSeries hAntitoneConditionEqBy hU hUI l) hZImpl hY
  have prodMulDistribHprod := matrixBound (entropyFiltration W (pairVariables (fun ω α => Z α ω) Y)) (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) (ξ Z 1 (evalEqZero_2 (m + 1) cm))
  rw [hMatrixNonneg_4, hmp, hAbsNegIdentity, hmm] at prodMulDistribHprod
  have hENNRealGt : ∑ l, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p (m + 1) (gam_2 cp U l) =
      coneInProof_9 p (m + 1) (gam_2 c U) + ∑ l, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p (m + 1) (gam_2 cm U l) := by
    unfold coneInProof_9
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l = i
    · rw [h]
      have h0 : gam_2 cm U i = fun _ _ => 0 := by
        funext j μ
        simp [gam_2, hcmImpl]
      have h1 : gam_2 cp U i = gam_2 c U i := by
        funext j μ
        simp [gam_2, hcp]
      rw [h0, h1, MeasurableRealToNNRealCoeToNNRealTheory.defaultIdentity, add_zero]
    · have h0 : gam_2 c U l = fun _ _ => 0 := by
        funext j μ
        simp [gam_2, mulLeAdd l h]
      have h1 : gam_2 cp U l = gam_2 cm U l := by
        funext j μ
        simp [gam_2, hcp, hcmImpl, h]
      rw [h0, h1, MeasurableRealToNNRealCoeToNNRealTheory.defaultIdentity, zero_add]
  linarith

end ArtinLSeries.ProjectiveLineCones.AntitoneConstUpdateRowSelfTheory
