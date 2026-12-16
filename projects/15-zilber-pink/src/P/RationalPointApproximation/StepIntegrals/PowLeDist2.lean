module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.ResidueConePoints.ProfileLinks.IntegrableLeDoubleFactorial
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

theorem spanIdentity_110 {K : Type} [Field K] {W : GaussianGeometry K} (c : Core W) {σ : Type} (s : Finset σ)
    (u : σ → c.W'.M.F) : c.evalEqZero_2 (boxSum s u) = boxSum s fun i => c.evalEqZero_2 (u i) := by
  unfold boxSum
  generalize s.toList = l
  induction l with
  | nil => simpa using c.valueEqZero_31
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, c.coneIdentityMatrixEq, ih]

theorem distInProof_7 {K : Type} [Field K] {W : GaussianGeometry K} (c : Core W) {x : c.W'.M.F} (h : IntegrableDoubleFactorialCondition x) :
    IntegrableDoubleFactorialCondition (c.evalEqZero_2 x) := by
  intro k
  rw [(c.submoduleLocEq_2 x).1, (c.isometryDistEqEq_2 x x).2]
  exact h k

theorem powBoundInProof_658 {A T : ℝ} (hA : 0 < A) (hT : 100 ≤ T) :
    (A * T ^ 4) ^ 2 * (2 * ((100 : ℕ) : ℝ) * (A * T) ^ 2 / (A * T ^ 4) ^ 2) ^ 100 ≤ (A / T ^ 200) ^ 2 := by
  have hT0Impl : 0 < T := by linarith
  have hinImpl : 2 * ((100 : ℕ) : ℝ) * (A * T) ^ 2 / (A * T ^ 4) ^ 2 = 200 / T ^ 6 := by
    field_simp
    ring
  rw [hinImpl]
  have h2 : 200 / T ^ 6 ≤ 2 / T ^ 5 := by
    have e : 200 / T ^ 6 = (200 / T) / T ^ 5 := by field_simp
    rw [e]
    gcongr
    rw [div_le_iff₀ hT0Impl]
    linarith
  have h3 : (200 / T ^ 6) ^ 100 ≤ (2 / T ^ 5) ^ 100 := by gcongr
  have h4 : (2 : ℝ) ^ 100 ≤ T ^ 92 := by
    calc (2 : ℝ) ^ 100 ≤ 100 ^ 92 := by norm_num
      _ ≤ T ^ 92 := by gcongr
  calc (A * T ^ 4) ^ 2 * (200 / T ^ 6) ^ 100 ≤ (A * T ^ 4) ^ 2 * (2 / T ^ 5) ^ 100 := by gcongr
    _ = A ^ 2 * 2 ^ 100 / T ^ 492 := by field_simp
    _ ≤ A ^ 2 * T ^ 92 / T ^ 492 := by gcongr
    _ = (A / T ^ 200) ^ 2 := by field_simp

namespace PairMemDomUpperData
variable (w : PairMemDomUpperData)

theorem powLeDist_4 {σ : Type} [Fintype σ] [DecidableEq σ] {ω : TotalDegreeRegularCondition} {n : ℕ} {b : σ → ℕ → ℝ → ℝ≥0}
    (hb : ∀ α, MeasurableCondition n (b α)) {V : σ → MixedSampleSpace → ℤ} {ε e τ R B A T ζ : ℝ} {y : w.A.M.F} (hy : IsRat w.d y R B)
    (htrImpl : w.subringInProof_7 ω n ε e τ b V y) (hε : ε < 1)
    (hE : ∀ P ∈ ω.S, ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), IsUniformLocal (fun o α => E α o) ∧
      ∀ α, eventProbability (fun o => E α o ≠ submoduleInProof_2 _ (V α) o) ≤ τ)
    (sqrtLog_7 : ∀ P ∈ ω.S, ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), IsUniformLocal (fun o α => E α o) →
      radius (w.lNeCard P n b E) ≤ A * ζ)
    (hA : 1 ≤ A) (hT : 100 ≤ T) (hζ : 0 ≤ ζ) (hTBound_6 : ζ ≤ T) (he : 0 ≤ e) (germInProof_15 : e ≤ A) :
    ∃ z : w.A.M.F, w.A.IsFiniteStepGenerated z ∧ IsIntegerStepWithin z (⌈2 * A * T ^ 4⌉₊ + 4) ∧ w.d.D z ≤ w.d.D y ∧ |z.firstMoment| ≤ 2 ∧
      dist z y ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
  classical
  have hT0Impl : 0 < T := by linarith
  have hA0Impl : 0 < A := by linarith
  have hm1 : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  obtain ⟨P, hP, hQ⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω htrImpl hε
  obtain ⟨E, squarefreeInProof_10, hPeriodicIdentity⟩ := hE P hP
  have hm : dist (w.A.reduceFiltration P y) (w.lNeCard P n b E) ≤ e := hQ E squarefreeInProof_10 hPeriodicIdentity
  have hnm : radius (w.lNeCard P n b E) ≤ A * T :=
    (sqrtLog_7 P hP E squarefreeInProof_10).trans (mul_le_mul_of_nonneg_left hTBound_6 hA0Impl.le)
  have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
  have mkRep : w.lNeCard P n b E = (w.core P).evalEqZero_2 (Cone.lNeCard (w.sys P h7) n b fun o α => E α o) := by
    unfold PairMemDomUpperData.lNeCard Cone.lNeCard
    rw [spanIdentity_110]
    congr 1
    funext α
    simp [PairMemDomUpperData.coneImpl, h7]
  have hsub : IntegrableDoubleFactorialCondition (w.lNeCard P n b E) := by
    rw [mkRep]
    exact distInProof_7 _ fun k => Cone.integrableLeDoubleFactorial (w.sys P h7) hb squarefreeInProof_10 k
  set a : ℝ≥0 := ⟨A * T ^ 4, by positivity⟩ with mvPowerSeriesSlice
  have ha : (a : ℝ) = A * T ^ 4 := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_lt_coe, ha, NNReal.coe_zero]
    positivity
  have htail : dist (w.lNeCard P n b E) ((w.lNeCard P n b E).truncate a) ≤ A / T ^ 200 := by
    have h1 := hsub.distIdentity_15 hnm ha0 (k := 100) (by norm_num)
    rw [ha] at h1
    have h2 := powBoundInProof_658 hA0Impl hT
    have hd := dist_nonneg (x := w.lNeCard P n b E) (y := (w.lNeCard P n b E).truncate a)
    have hc : 0 ≤ A / T ^ 200 := by positivity
    nlinarith [h1.trans h2]
  have hPowEqMatrix : dist y (y.truncate a) = dist (w.A.reduceFiltration P y) ((w.A.reduceFiltration P y).truncate a) := by
    have h1 := L2Filtration.distEqMax a y
    have h2 := L2Filtration.distEqMax a (w.A.reduceFiltration P y)
    rw [ArithmeticGaussianGeometry.resIdentity_20] at h2
    have hsq : dist y (y.truncate a) ^ 2 = dist (w.A.reduceFiltration P y) ((w.A.reduceFiltration P y).truncate a) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.truncate a)
    have d2 := dist_nonneg (x := w.A.reduceFiltration P y) (y := (w.A.reduceFiltration P y).truncate a)
    apply le_antisymm <;> nlinarith
  have hSupIdentity : dist y (y.truncate a) ≤ 2 * e + A / T ^ 200 := by
    rw [hPowEqMatrix]
    have hl : dist ((w.lNeCard P n b E).truncate a) ((w.A.reduceFiltration P y).truncate a) ≤ e := by
      have := (L2Filtration.lipschitzWithGtLam a).dist_le_mul (w.lNeCard P n b E) (w.A.reduceFiltration P y)
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans (by rw [dist_comm]; exact hm)
    calc dist (w.A.reduceFiltration P y) ((w.A.reduceFiltration P y).truncate a)
        ≤ dist (w.A.reduceFiltration P y) (w.lNeCard P n b E) + dist (w.lNeCard P n b E) ((w.lNeCard P n b E).truncate a) +
            dist ((w.lNeCard P n b E).truncate a) ((w.A.reduceFiltration P y).truncate a) := dist_triangle4 _ _ _ _
      _ ≤ e + A / T ^ 200 + e := by gcongr
      _ = 2 * e + A / T ^ 200 := by ring
  have spanUniv_33 : |(y.truncate a).firstMoment| ≤ dist y (y.truncate a) := by
    have hpy := L2Filtration.distIdentity_12 hm1 (y.truncate a) y
    rw [hy.mean, sub_zero] at hpy
    have hsq : (y.truncate a).firstMoment ^ 2 ≤ dist y (y.truncate a) ^ 2 := by
      rw [dist_comm, hpy]
      nlinarith [sq_nonneg (dist (y.truncate a).shiftByNegFirstMoment y.shiftByNegFirstMoment)]
    have d1 := dist_nonneg (x := y) (y := y.truncate a)
    rw [abs_le]
    constructor <;> nlinarith
  have hctr : dist (y.truncate a).shiftByNegFirstMoment (y.truncate a) ≤ |(y.truncate a).firstMoment| := by
    have h := L2Filtration.distIdentity_12 hm1 (y.truncate a).shiftByNegFirstMoment (y.truncate a)
    rw [L2Filtration.midEq hm1, dist_self, L2Filtration.valueEqZero_13 hm1] at h
    have hsq : dist (y.truncate a).shiftByNegFirstMoment (y.truncate a) ^ 2 = |(y.truncate a).firstMoment| ^ 2 := by
      rw [h, sq_abs]
      ring
    have d1 := dist_nonneg (x := (y.truncate a).shiftByNegFirstMoment) (y := y.truncate a)
    have d2 := abs_nonneg (y.truncate a).firstMoment
    nlinarith
  have hy' : IsRat w.d y R (w.d.D y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  have hc := hy'.inlConditionLeDist w.bGt a
  have finsuppSingle_53 : A / T ^ 200 ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have hcoordEach_2 : 3 ≤ T ^ 4 := by
    have : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hR' : (a : ℝ) + |(y.truncate a).firstMoment| + 2 * 1 ≤ ((⌈2 * A * T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    have hceil := Nat.le_ceil (2 * A * T ^ 4)
    push_cast
    rw [ha]
    nlinarith [spanUniv_33, hSupIdentity]
  obtain ⟨z, hzf, hInlBoundBGt_2, hzDImpl, distMvPolynomial, hInlBoundBGt⟩ := hc.inlBound w.bGt one_pos hR'
  refine ⟨z, hzf, ⟨fun x => by simpa using hInlBoundBGt_2.1 x, by simpa using hInlBoundBGt_2.2.1,
    hInlBoundBGt_2.2.2 _ (by push_cast; linarith)⟩, hzDImpl, by simpa using hInlBoundBGt, ?_⟩
  calc dist z y ≤ dist z (y.truncate a).shiftByNegFirstMoment + dist (y.truncate a).shiftByNegFirstMoment (y.truncate a) + dist (y.truncate a) y :=
        dist_triangle4 _ _ _ _
    _ ≤ 2 * 1 + |(y.truncate a).firstMoment| + dist y (y.truncate a) := by
        rw [dist_comm (y.truncate a) y]
        gcongr
    _ ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
        have : 2 * A / T ^ 200 = 2 * (A / T ^ 200) := by ring
        rw [this]
        linarith [spanUniv_33, hSupIdentity]

end PairMemDomUpperData

end ZeroFreeHalfPlane
