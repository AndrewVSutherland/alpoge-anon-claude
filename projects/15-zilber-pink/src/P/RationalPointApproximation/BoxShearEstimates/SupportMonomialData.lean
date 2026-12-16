module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OneCoordSub
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry}

theorem cDistinct_12 {K : Type} [Field K] {x y : K × K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.1 * y.2 = x.2 * y.1) : ∃ c : K, c ≠ 0 ∧ x = c • y := by
  by_cases h2 : y.2 = 0
  · have h1 : y.1 ≠ 0 := fun h1 => hy (Prod.ext h1 h2)
    have hx2 : x.2 = 0 := by
      have h' : x.2 * y.1 = 0 := by rw [← h, h2, mul_zero]
      exact (mul_eq_zero.1 h').resolve_right h1
    refine ⟨x.1 / y.1, fun hc => hx (Prod.ext ?_ hx2), Prod.ext ?_ ?_⟩
    · rcases div_eq_zero_iff.1 hc with h' | h'
      · exact h'
      · exact absurd h' h1
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [h2, mul_zero]
      exact hx2
  · refine ⟨x.2 / y.2, fun hc => hx ?_, Prod.ext ?_ ?_⟩
    · have hx2 : x.2 = 0 := by
        rcases div_eq_zero_iff.1 hc with h' | h'
        · exact h'
        · exact absurd h' h2
      have h' : x.1 * y.2 = 0 := by rw [h, hx2, zero_mul]
      exact Prod.ext ((mul_eq_zero.1 h').resolve_right h2) hx2
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h2]
      exact h
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_cancel₀ _ h2]

theorem supportMonomialNeZero {K : Type} [Field K] (s : OnePoint K) : BinaryForms.homogeneousCoords s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [BinaryForms.homogeneousCoords]
  | coe a => simp [BinaryForms.homogeneousCoords]

theorem valueNeZero_106 {K : Type} [Field K] (P : ℕ) [CharP K P] (hP : P ≠ 1) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  have h1 : (p.1 : K) = 0 := congrArg Prod.fst h
  have h2 : (p.2 : K) = 0 := congrArg Prod.snd h
  rw [CharP.intCast_eq_zero_iff K P] at h1 h2
  obtain ⟨a, b, hab⟩ := hp
  have h3 : (P : ℤ) ∣ 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 b)
  exact hP (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h3)

theorem matrixIdentity_272 {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n] (t : Matrix m n ℤ) (i : m) (j : n) :
    intMatrixCast K t i j = (t i j : K) := by
  simp [intMatrixCast]

theorem matrixEqOne_134 {K : Type} [Field K] (t : Matrix (Fin 2) (Fin 2) ℤ) (h : t.det = 1) :
    (intMatrixCast K t).det = 1 := by
  have e : intMatrixCast K t = (Int.castRingHom K).mapMatrix t := by
    ext i j
    simp [matrixIdentity_272]
  rw [e, ← RingHom.map_det, h, map_one]

def supportMonomialData {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v w => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) : BinaryForms.Data A.M k where
  g v := intMatrixCast ℚ (existsIsUnitFactorial v)
  det v := by
    rw [matrixEqOne_134 _ (hdetImpl v)]
    exact one_ne_zero
  pairwise_point_ne v w hvw := by
    simp only [matrixIdentity_272]
    exact_mod_cast sub_ne_zero.1 (hap hvw)
  z := y
  R _ := R
  int := hy

theorem natAbsEqX_2 {L : Type*} [CompleteRankLattice L] (x : L2Filtration L) : x.shift 0 = x :=
  L2Filtration.ext (funext fun a => by simp)

theorem leBotIffLtCeil {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {z : M.F} {R : ℕ} (h : BinaryForms.IsIntegerStepWithin z R) :
    StepCondition z R := by
  refine ⟨h.2.1, fun a ha => ?_⟩
  rw [h.1 a]
  refine le_antisymm ?_ bot_le
  rw [← h.2.2]
  apply z.anti
  have h1 : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have h2 : (R : ℤ) + 1 ≤ ⌈a⌉ := h1
  exact_mod_cast h2

theorem cDistinctSupportMonomialEq {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} (D : BinaryForms.Data M k) {x y : K × K}
    (hx : x ≠ 0) (hy : D.subalgebraMvPolynomial y) (h : x.1 * y.2 = x.2 * y.1) : D.saturatedFiltration.fiber x = D.ringHomBound y := by
  obtain ⟨c, hc, rfl⟩ := cDistinct_12 hx hy.1 h
  rw [BinaryForms.natAbsIdentity_4 D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [natAbsEqX_2]) (fun w hw => absurd (Set.mem_range_self w) hw) y c hc]
  simp only [Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, natAbsEqX_2]
  exact BinaryForms.Data.stepIdentityUnusedVariablesEq D hy
theorem zeroNeOneMatrix {k : ℕ} {existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v w => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2 ≠ 0) (y : Fin k → A.M.F) (R : ℕ) (hy : ∀ v, BinaryForms.IsIntegerStepWithin (y v) R) :
    (supportMonomialData existsIsUnitFactorial hdetImpl hap y R hy).subalgebraMvPolynomial (atTopElim p) := by
  refine ⟨valueNeZero_106 0 zero_ne_one hp, fun v => ?_⟩
  show intMatrixCast ℚ (existsIsUnitFactorial v) 0 0 * (p.1 : ℚ) + intMatrixCast ℚ (existsIsUnitFactorial v) 0 1 * (p.2 : ℚ) ≠ 0
  rw [matrixIdentity_272, matrixIdentity_272]
  exact_mod_cast hoff v

theorem matrixSupportMonomialGt {k : ℕ} {existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1)
    (hap : Pairwise fun v w => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial w 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, existsIsUnitFactorial v 0 0 * p.1 + existsIsUnitFactorial v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint ℚ}
    (hnd : ∀ v, (existsIsUnitFactorial v 0 0 : ℚ) * (BinaryForms.homogeneousCoords (nd v)).1 + (existsIsUnitFactorial v 0 1 : ℚ) * (BinaryForms.homogeneousCoords (nd v)).2 = 0)
    {N : Finset (OnePoint ℚ)} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hz : ∀ v, BinaryForms.IsIntegerStepWithin (z (nd v)) R) {s : OnePoint ℚ} (hs : (BinaryForms.homogeneousCoords s).1 * p.2 = (BinaryForms.homogeneousCoords s).2 * p.1) :
    onePointData N z R s = (supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz).ringHomBound (atTopElim p) := by
  rw [rangeConditionSubsetRflGt (supportMonomialData existsIsUnitFactorial hdetImpl hap (fun v => z (nd v)) R hz) N z R nd hN
    (fun v => by
      show intMatrixCast ℚ (existsIsUnitFactorial v) 0 0 * (BinaryForms.homogeneousCoords (nd v)).1 + intMatrixCast ℚ (existsIsUnitFactorial v) 0 1 * (BinaryForms.homogeneousCoords (nd v)).2 = 0
      rw [matrixIdentity_272, matrixIdentity_272]
      exact hnd v) (fun v => rfl) (fun v => le_rfl) s]
  exact cDistinctSupportMonomialEq _ (supportMonomialNeZero s) (zeroNeOneMatrix hdetImpl hap hp hoff _ R hz) hs

end ZeroFreeHalfPlane
