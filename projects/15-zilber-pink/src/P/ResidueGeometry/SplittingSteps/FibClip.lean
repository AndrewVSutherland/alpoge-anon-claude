module

public import P.ResidueGeometry.ResidueFamilies.PolynomialIffLeLam
public import P.ResidueGeometry.ResidueFamilies.CompletionIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

section MvPolynomialPolynomialConstBallData
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem leBotIffLtCeil {z : M.F} {R : ℕ} (h : BinaryForms.IsIntegerStepWithin z R) : StepCondition z R := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨hlo, fun a ha => ?_⟩
  have hR : (R : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by
    have : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this
  rw [hc a, ← le_bot_iff, ← hhi]
  exact z.anti hR

theorem distBound_169 (hM : M.mass = 1) (R : ℕ) (z : M.F) :
    dist z (BinaryForms.roundedTruncation R z) ≤ dist z (z.truncate R) + 1 := by
  have weierstrassCurve_31 : dist (z.truncate R) (BinaryForms.roundedTruncation R z) ≤ 1 := by
    have := L2Filtration.distLeMul (θ := 0) one_pos (z.truncate R)
    rwa [show totalRank (M.Sub Unit) = 1 from hM, Real.sqrt_one, mul_one] at this
  linarith [dist_triangle z (z.truncate R) (BinaryForms.roundedTruncation R z)]

def dataInProof_5 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) :
    BinaryForms.Data M k where
  g v := BinaryForms.toZeroMatrix (c v : OnePoint K)
  det v := onePointNeZero (c v)
  pairwise_point_ne := pairwiseNeOnePoint h
  z v := BinaryForms.roundedTruncation R (z v)
  R _ := R
  int v := BinaryForms.rangeStepIdentity R (z v)

variable [Infinite K] {hM : M.mass = 1}

theorem powBoundInProof_101 (hM : M.mass = 1) {k : ℕ} (D : BinaryForms.Data M k) :
    D.saturatedFiltration.ringHomEqSupport ≤ (D.sumR : ℝ) ^ 2 / 4 := by
  have p₀ : ((1, 0) : K × K) ≠ 0 := by simp
  set N := radius (D.saturatedFiltration.fiber (1, 0))
  have hSLeUniv : ∀ p : K × K, p ≠ 0 → radius (D.saturatedFiltration.fiber p) = N := fun p hp =>
    (sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 (by rw [← D.saturatedFiltration.powIdentity_8 hp, D.saturatedFiltration.powIdentity_8 p₀])
  have hcon : ∀ v, D.saturatedFiltration.matrixLimUnder (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have hp : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun h0 => D.det v (by
      simp_all [Matrix.det_fin_two])
    refine (BinaryForms.limUnderLeMatrix (D.det v) D.saturatedFiltration _ _ (D.int v)).2.trans
      ((le_abs_self _).trans ((matrixLeMul _ _).trans ?_))
    rw [hSLeUniv _ hp]
    exact mul_le_mul_of_nonneg_right ((leBotIffLtCeil (D.int v)).filterLeB hM).1 (valueNonneg _)
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hcon v
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← BinaryForms.Data.sumR] at hsum
  have hdegImpl := D.onePointInftyEq
  rw [BinaryForms.Data.TotalDegreeTopCondition, D.saturatedFiltration.powIdentity_8 p₀] at hdegImpl
  nlinarith [sq_nonneg ((D.sumR : ℝ) - 2 * N)]

theorem toRealDistinct_2 (L : SubBoundedLatticeHomData M hM) {k : ℕ} (D : BinaryForms.Data M k) : ∃ h : L2Filtration L.S,
    (∀ s, L.evalIdentity_14 s h = D.saturatedFiltration.fiber (s, 1)) ∧ StepCondition h D.sumR ∧ L.stepSub_2 h ≠ ∞ ∧
      (L.stepSub_2 h).toReal ≤ (D.sumR : ℝ) ^ 2 / 4 := by
  obtain ⟨h, logHeightLeFinrank, torsionPoints, -⟩ := L.hn D
  have hSLeUniv : ∀ s, L.evalIdentity_14 s h = D.saturatedFiltration.fiber (s, 1) := fun s => L2Filtration.ext (funext (logHeightLeFinrank s))
  have hle : L.stepSub_2 h ≤ ENNReal.ofReal ((D.sumR : ℝ) ^ 2 / 4) :=
    torsionPoints.trans (ENNReal.ofReal_le_ofReal (powBoundInProof_101 hM D))
  refine ⟨h, hSLeUniv, ?_, (hle.trans_lt ENNReal.ofReal_lt_top).ne,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hle⟩
  rw [← L.stepConditionIff 0, hSLeUniv]
  exact leBotIffLtCeil (D.onePointInfty (by simp))
end MvPolynomialPolynomialConstBallData

theorem existsRootLam {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {hM : M.mass = 1}
    (L : SubBoundedLatticeHomData M hM) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ}
    (hk : 0 < k) (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K))
    (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ} (clip : ∀ s, dist (Φ s) ((Φ s).truncate R) ≤ τ)
    (hβ : ∀ s, dist (hZImpl p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s)
      ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : L2Filtration L.S, StepCondition χ R ∧ L.stepSub_2 χ ≠ ∞ ∧ (L.stepSub_2 χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.evalIdentity_14 (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set D := dataInProof_5 _ hc R fun v : Fin k => Φ (v : ℕ)
  have hCardLeR : (D.sumR : ℝ) = k * R := by simp [BinaryForms.Data.sumR, D, dataInProof_5]
  obtain ⟨h, hSLeUniv, hran, hfin, torsionPoints⟩ := toRealDistinct_2 L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [hCardLeR, hk'.ne'] using hran.smul (k : ℝ≥0)⁻¹
  · rw [L.mulIdentity_109]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  · rw [L.mulIdentity_109, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ hk']
    exact torsionPoints.trans_eq (by rw [hCardLeR]; ring)
  · have hlab := (distBound_19 p hc D.z (fun v => Φ (v : ℕ)) s).trans (Finset.sum_le_sum
      fun v (_ : v ∈ Finset.univ) => (dist_comm _ _).trans_le
        ((distBound_169 hM R _).trans (add_le_add_left (clip (v : ℕ)) 1)))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlab
    have hΦ : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk.ne'), one_smul]
    rw [L.evalIdentityIdentity_8, hSLeUniv, ← rangeBoundOnePointEq p hc hM D (fun _ => rfl) s, hΦ, RadialMetricAction.distIdentity,
      NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    linarith [dist_triangle (hZImpl p (fun v : Fin k => (v : ℕ)) D.z s)
      (hZImpl p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
