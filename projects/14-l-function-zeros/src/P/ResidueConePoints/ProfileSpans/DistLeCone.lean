module
public import P.ResidueConePoints.ProfileSpans.IntermediateFieldGt
import P.ResidueConePoints.ProfileSpans.MeasurableGe2
import P.ResidueConePoints.ProfileSpans.ConeGtMax
import P.ResidueConePoints.ProfileSpans.DistLeMatrix2
import P.ResidueConePoints.ProfileSpans.SumLeMatrix
import P.ResidueConePoints.ProfileSpans.ValuePos

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.IsSaturatedImpl

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

private theorem oneSmulGe {r n : ℕ} {x y : (MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) → W.M.F} {δ δ' : ℝ}
    (h : DistSubmoduleCondition δ x y) (hle : δ ≤ δ') : DistSubmoduleCondition δ' x y := by
  intro E E' hE
  exact (h E E' hE).trans hle

private theorem matrixEqCone_9 {σ : Type} [Fintype σ] [DecidableEq σ] (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ}
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (A α)) {E : MixedSampleSpace → σ → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n A E) (entropyFiltration W E) = ∑ α, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (A α) := by
  classical
  have hHyx : ∀ α, IsUniformLocal fun ω => E ω α := fun α => ((iffCardSubmoduleIndep (E := fun α ω => E ω α)).1 hE).1 α
  have hcoord : ∀ α, IsDeterminedBy (fun ω => E ω α) E := fun α ω ω' h => congrFun h α
  have hENNRealGt : ∀ α, conePairing (entropyFiltration W E) (ZeroFreeHalfPlane.spanRange S n (A α) fun ω => E ω α) = ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := ZeroFreeHalfPlane.Cone.existsSubmoduleIndep hE (hHyx α) (hcoord α)
    rw [leAntisymmSetoidBoundEq h₂ h₁]
    exact ZeroFreeHalfPlane.Cone.matrixIdentity_72 S (hA α) (hHyx α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, IsFixedByStabilizer E (ZeroFreeHalfPlane.spanRange S n (A α) fun ω => E ω α) :=
    fun α _ => ((ZeroFreeHalfPlane.Cone.spanRange_4 S (hA α)).eqv.aevalEqU (hHyx α)).mono (hcoord α)
  have h := (ZeroFreeHalfPlane.Cone.submoduleMatrixEqMatrix hE (fun α => ZeroFreeHalfPlane.spanRange S n (A α) fun ω => E ω α) _ hfix).2
  rw [matrixIdentity]
  show conePairing _ (boxSum Finset.univ fun α => ZeroFreeHalfPlane.spanRange S n (A α) fun ω => E ω α) = _
  rw [boxSum, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => hENNRealGt α

private theorem polynomialLeMul_6 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r - k + 1)) (j : ℕ) (μ : ℝ) :
    polynomialInProof_3 r (r - k) k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold polynomialInProof_3
  split_ifs
  · exact Nat.cast_le.mpr (by omega)
  · positivity

private theorem polynomialLeMul_5 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    centerInvariantNeNoneIffExists r k (polynomialInProof_3 r (r - k) k f) i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold centerInvariantNeNoneIffExists
  split_ifs
  · exact polynomialLeMul_6 r k f _ j μ
  · positivity

private theorem rangeSupLeMul (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    rangeSup_3 r k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold rangeSup_3
  exact Finset.sup_le fun k' _ => polynomialLeMul_5 r k' f i j μ

private theorem matrixLeMul_29 (r : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    matrixInProof_55 r f i j μ ≤ ((10 * r : ℕ) : ℝ≥0) := by
  unfold matrixInProof_55
  split_ifs
  · exact Nat.cast_le.mpr (by omega)
  · positivity

private theorem rangeSupEqPolynomial (r : ℕ) (f : ℝ → ℕ) : rangeSup_3 r 0 f = centerInvariantNeNoneIffExists r 0 (polynomialInProof_3 r (r - 0) 0 f) := by
  funext i j μ
  simp only [rangeSup_3, zero_add, Finset.range_one, Finset.sup_singleton]

private theorem rangeSupEqMax (r k : ℕ) (f : ℝ → ℕ) :
    rangeSup_3 r (k + 1) f = fun i j μ =>
      max (rangeSup_3 r k f i j μ) (centerInvariantNeNoneIffExists r (k + 1) (polynomialInProof_3 r (r - (k + 1)) (k + 1) f) i j μ) := by
  funext i j μ
  simp only [rangeSup_3]
  rw [show Finset.range (k + 1 + 1) = insert (k + 1) (Finset.range (k + 1)) by
      ext x; simp only [Finset.mem_insert, Finset.mem_range]; omega,
    Finset.sup_insert, sup_comm]

theorem distLeCone (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) {r n : ℕ} (hr : 1 ≤ r) (hpr : r < p)
    (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) {f : ℝ → ℕ} (hf : OfSupportFiniteCoeCondition p n ϖ f) {δ : ℝ} (hδ : 0 ≤ δ)
    (coneInProof_46 : ∀ k ≤ r, DistSubmoduleCondition δ (ZeroFreeHalfPlane.Cone.lNeCard S n (centerInvariantNeNoneIffExists r k (polynomialInProof_3 r (r - k) k f))) (existsDetNatAbs S n ϖ r 0 f))
    (h0 : ∀ E : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n), IsUniformLocal E → radius (polynomialIff (existsDetNatAbs S n ϖ r 0 f E)) ≤ δ)
    {E : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    dist (existsDetNatAbs S n ϖ r 0 f E) (ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_55 r f) E) ^ 2 ≤
      10 * (r + 1) * δ * (10 * r * radius (entropyFiltration W E) + radius (existsDetNatAbs S n ϖ r 0 f E) + radius (ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_55 r f) E) +
        (r + 1) * δ) := by
  have hh : Eqv (existsDetNatAbs S n ϖ r 0 f) := eqvInProof_27 (m := r) (k := 0) S hW hp hn hϖ hf
  have key : ∀ k, k ≤ r → DistSubmoduleCondition (((k : ℝ) + 1) * δ) (ZeroFreeHalfPlane.Cone.lNeCard S n (rangeSup_3 r k f)) (existsDetNatAbs S n ϖ r 0 f) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [rangeSupEqPolynomial]
      convert coneInProof_46 0 (Nat.zero_le _) using 1
      simp
    | succ k ih =>
      intro hMulNonneg
      obtain ⟨c, hc, hupImpl, hdownImpl⟩ := measurableGe_2 (r := r) hf (k := k) (by omega)
      have hmax := coneGtMax S hW (ξ₁ := rangeSup_3 r k f) (ξ₂ := centerInvariantNeNoneIffExists r (k + 1) (polynomialInProof_3 r (r - (k + 1)) (k + 1) f))
        (rangeSup_10 hf) (difPosDifNeg (polynomialInProof_13 hf)) (K := ((6 * r : ℕ) : ℝ≥0))
        (fun α i μ _ => rangeSupLeMul r k f α i μ) (fun α i μ _ => polynomialLeMul_5 r (k + 1) f α i μ)
        hc hupImpl hdownImpl hh (ih (by omega)) (coneInProof_46 (k + 1) hMulNonneg)
      rw [rangeSupEqMax]
      convert hmax using 1
      push_cast
      ring
  have hT : DistSubmoduleCondition (((r : ℝ) + 1) * δ) (ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_55 r f)) (existsDetNatAbs S n ϖ r 0 f) := by
    have hfunImpl : rangeSup_3 r r f = matrixInProof_55 r f := funext fun i => funext fun j => funext fun μ => rangeSupEqMatrix i j μ
    have := key r le_rfl
    rwa [hfunImpl] at this
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hLe_2 : 0 ≤ ((r : ℝ) + 1) * δ := by positivity
  have hAddIdentity_355 : DistSubmoduleCondition (((r : ℝ) + 1) * δ) (existsDetNatAbs S n ϖ r 0 f) fun E => ((10 * r : ℕ) : ℝ≥0) • entropyFiltration W E :=
    oneSmulGe (mulGt_29 S hW hp hn hϖ hf) hLe_2
  have h0Impl : ∀ E : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n), IsUniformLocal E → radius (polynomialIff (existsDetNatAbs S n ϖ r 0 f E)) ≤ ((r : ℝ) + 1) * δ :=
    fun E hE => (h0 E hE).trans (le_mul_of_one_le_left hδ (by linarith))
  have hmainImpl := distLeMatrix_16 S hW (b := matrixInProof_55 r f) (matrixInProof_495 hf) (K := ((10 * r : ℕ) : ℝ≥0))
    (fun α i μ _ => matrixLeMul_29 r f α i μ) hh hLe_2 hT hAddIdentity_355 h0Impl hE
  have hm : conePairing (existsDetNatAbs S n ϖ r 0 f E) (entropyFiltration W E) = conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_55 r f) E) (entropyFiltration W E) := by
    rw [matrixEqCone_5 S hW hp hn hϖ hf hE, matrixEqCone_9 S (matrixInProof_495 hf) hE, ← coneIdentity_31 (r := r) hf]
    rfl
  rw [hm, sub_self, mul_zero, zero_add] at hmainImpl
  rw [dist_comm]
  convert hmainImpl using 1
  push_cast
  ring

end ArtinLSeries.FullImpl
