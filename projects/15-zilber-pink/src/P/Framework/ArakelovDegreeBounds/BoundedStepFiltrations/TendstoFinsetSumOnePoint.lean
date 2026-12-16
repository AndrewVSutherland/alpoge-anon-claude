module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.DetNeZeroOnePoint

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

section OnePointZModCondition
variable (Λ : Frobenius K)

theorem valueNeZero_77 (f : ℕ) : Λ.Q f ≠ 0 := (Λ.starPos f).ne'
theorem addEqMul_16 (f e : ℕ) : Λ.Q (f + e) = Λ.Q e * Λ.Q f := by
  simp only [Frobenius.Q, pow_add, Nat.cast_mul, mul_comm]
theorem xIdentity_91 (f : ℕ) (x : OneCoordFiltration M) : Λ.Q f • (Λ.Q f)⁻¹ • x = x := smul_inv_smul₀ (valueNeZero_77 Λ f) x
theorem xIdentity_67 (f : ℕ) (x : OneCoordFiltration M) : (Λ.Q f)⁻¹ • Λ.Q f • x = x := inv_smul_smul₀ (valueNeZero_77 Λ f) x

theorem addIdentity_219 (f e : ℕ) (s : OnePoint K) : Λ.down (f + e) s = Λ.down f (Λ.down e s) := by
  simp [Frobenius.down, Function.iterate_add, OnePoint.map_comp]

theorem addIdentity_533 (f e : ℕ) (s : OnePoint K) : Λ.up e (Λ.down (f + e) s) = Λ.down f s := by
  rw [add_comm, addIdentity_219, Frobenius.sIdentity_5]

def onePoint_14 (f : ℕ) : OnePoint K ↪ OnePoint K := ⟨Λ.down f, Function.LeftInverse.injective (Λ.sIdentity_5
    f)⟩

def lab (f : ℕ) (x : OneCoordFiltration M) : OneCoordFiltration M := (Λ.Q f)⁻¹ • roundedTruncation (f * Λ.q ^ f) (Λ.Q f • x)

def TendstoFinsetSumCondition (f : ℕ) (w : Fin k → OneCoordFiltration M) (R : ℕ) : Prop := ∀ v, IsIntegerStepWithin (Λ.Q f • w v) R

theorem labGt_4 (f : ℕ) (y : Fin k → OneCoordFiltration M) : TendstoFinsetSumCondition Λ f (fun v => lab Λ f (y v)) (f * Λ.q ^ f) := by
  intro v
  simpa only [lab, xIdentity_91] using rangeStepIdentity (f * Λ.q ^ f) (Λ.Q f • y v)

variable {Λ} in
theorem TendstoFinsetSumCondition.lift {f R : ℕ} {w : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) (e : ℕ) : TendstoFinsetSumCondition Λ (f + e) w (Λ.q ^
    e * R) := by
  intro v
  rw [addEqMul_16, mul_smul]
  exact (h v).smul (Λ.q ^ e)

theorem distBound_122 (f : ℕ) (x : OneCoordFiltration M) : dist x (lab Λ f x) ≤ √M.mass / Λ.Q f + dist x (x.truncate f) := by
  have hQ := valueNeZero_77 Λ f
  have hc : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by rw [Frobenius.Q]; push_cast; ring
  rw [add_comm]
  refine (dist_triangle x (x.truncate f) _).trans (add_le_add le_rfl ?_)
  rw [lab, roundedTruncation, hc, L2Filtration.mulIdentity_66 hQ]
  nth_rw 1 [← inv_smul_smul₀ hQ (x.truncate f)]
  rw [RadialMetricAction.dist_smul_eq_mul, NNReal.coe_inv, div_eq_inv_mul]
  gcongr
  exact (L2Filtration.distLeMul one_pos _).trans_eq (one_mul _)

variable [Infinite K]

def existsNumberFieldFinrank (f : ℕ) (nd : Fin k ↪ OnePoint K) (w : Fin k → OneCoordFiltration M) (R : ℕ) (s : OnePoint K) : OneCoordFiltration M :=
  (Λ.Q f)⁻¹ • dualNumber_5 (nd.trans (onePoint_14 Λ f)) (fun v => Λ.Q f • w v) R (Λ.down f s)

def tendstoFinsetSum (nd : Fin k ↪ OnePoint K) (y : Fin k → OneCoordFiltration M) (s : OnePoint K) (f : ℕ) : OneCoordFiltration M :=
  existsNumberFieldFinrank Λ f nd y (f * Λ.q ^ f) s

theorem labIdentity_18 (nd : Fin k ↪ OnePoint K) (y : Fin k → OneCoordFiltration M) (s : OnePoint K) (f : ℕ) :
    tendstoFinsetSum Λ nd y s f = existsNumberFieldFinrank Λ f nd (fun v => lab Λ f (y v)) (f * Λ.q ^ f) s := by
  simp only [tendstoFinsetSum, existsNumberFieldFinrank]
  rw [← reflElimEq _ _ _ _ (existsMvPolynomialIdeal _ (fun v => Λ.Q f • lab Λ f (y v)) _) (valueEqZero_181 _ _ _)]
  · rfl
  intro v
  simpa only [existsMvPolynomialIdeal, lab, xIdentity_91] using (rangeStepIdentity _ (Λ.Q f • y v)).zIdentity

variable {Λ} in
theorem distBound_221 {f R R' : ℕ} {w w' : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) (h' : TendstoFinsetSumCondition Λ f w' R')
    (nd : Fin k ↪ OnePoint K) (s : OnePoint K) :
    dist (existsNumberFieldFinrank Λ f nd w R s) (existsNumberFieldFinrank Λ f nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  simp only [existsNumberFieldFinrank]
  rw [RadialMetricAction.dist_smul_eq_mul, NNReal.coe_inv]
  grw [distBound_121]
  apply le_of_eq
  simp only [Finset.mul_sum, (h _).zIdentity, (h' _).zIdentity, RadialMetricAction.dist_smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (NNReal.coe_ne_zero.2 (valueNeZero_77 Λ f)), one_mul]
end OnePointZModCondition

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

local notation "Λ" => Frobenius.ofPerfectRing K p

omit [Infinite K] in
theorem powIdentity_74 (f : ℕ) : (Λ).Q f = (p : ℝ≥0) ^ f := by
  simp [Frobenius.Q, Frobenius.ofPerfectRing]

omit [Infinite K] in
theorem tendstoGtAtTop_46 : Tendsto (fun f => ((Λ).Q f : ℝ)) atTop atTop := by
  simp only [powIdentity_74, NNReal.coe_pow, NNReal.coe_natCast]
  exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

omit [Infinite K] in
theorem tendstoGtLab (x : OneCoordFiltration M) : Tendsto (fun f => lab Λ f x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => (dist_comm _ _).trans_le (distBound_122 _ f x)) ?_
  simpa using (tendsto_const_nhds (x := √M.mass)).div_atTop (tendstoGtAtTop_46 (K := K) p)
    |>.add (L2Filtration.tendstoGtDist_2 x)

variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → OneCoordFiltration M) (s : OnePoint K)
variable {p}

theorem powIdentity_120 {f R : ℕ} {w : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) (e : ℕ) :
    existsNumberFieldFinrank Λ (f + e) nd w (p ^ e * R) s = existsNumberFieldFinrank Λ f nd w R s := by
  have hQ : (Λ).Q e = (p : ℝ≥0) ^ e := powIdentity_74 p e
  simp only [existsNumberFieldFinrank]
  rw [valuationBoundIdentity_21 (p := p) (e := e) (nd := nd.trans (onePoint_14 Λ f)) (y := fun v => (Λ).Q f • w v) (R := R)
      (aEqZero_2 := nd.trans (onePoint_14 Λ (f + e))) (h := fun v => (addIdentity_533 _ f e (nd v)).symm),
    addIdentity_533, addEqMul_16, ← hQ, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (valueNeZero_77 _ e),
    mul_one]
  intro v
  rw [(h v).zIdentity, addEqMul_16, mul_smul, hQ]
  exact_mod_cast ((h v).smul (p ^ e)).zIdentity

theorem distBound_205 {f f' R R' : ℕ} {w w' : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) (h' : TendstoFinsetSumCondition Λ f' w' R') :
    dist (existsNumberFieldFinrank Λ f nd w R s) (existsNumberFieldFinrank Λ f' nd w' R' s) ≤ ∑ v, dist (w v) (w' v) := by
  rw [← powIdentity_120 nd s h f', ← powIdentity_120 nd s h' f, add_comm f' f]
  exact distBound_221 (h.lift f') (add_comm f' f ▸ h'.lift f) nd s

theorem distBound_189 (f f' : ℕ) :
    dist (tendstoFinsetSum Λ nd y s f) (tendstoFinsetSum Λ nd y' s f') ≤ ∑ v, dist (lab Λ f (y v)) (lab Λ f' (y' v)) := by
  rw [labIdentity_18, labIdentity_18]
  exact distBound_205 nd s (labGt_4 _ f y) (labGt_4 _ f' y')

theorem cauchySeqInProof_5 : CauchySeq (tendstoFinsetSum Λ nd y s) := by
  have hu := tendsto_finsetSum Finset.univ fun v _ =>
    tendsto_iff_dist_tendsto_zero.1 (tendstoGtLab p (y v))
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds (a := ε / 2) (by simpa)))
  refine ⟨N, fun n hn => (distBound_189 nd y y s n N).trans_lt ?_⟩
  refine (Finset.sum_le_sum fun v _ => dist_triangle_right _ _ (y v)).trans_lt ?_
  rw [Finset.sum_add_distrib]
  linarith [hN n hn, hN N le_rfl]

variable (p) in
def haveILimUnder_2 : OneCoordFiltration M :=
  haveI : Nonempty (OneCoordFiltration M) := ⟨0⟩
  limUnder atTop (tendstoFinsetSum Λ nd y s)

variable (p) in
theorem tendstoAtTop_7 : Tendsto (tendstoFinsetSum Λ nd y s) atTop (𝓝 (haveILimUnder_2 p nd y s)) :=
  (cauchySeqInProof_5 nd y s).tendsto_limUnder

theorem distBound_231 {f R : ℕ} {w : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w R) :
    dist (haveILimUnder_2 p nd y s) (existsNumberFieldFinrank Λ f nd w R s) ≤ ∑ v, dist (y v) (w v) := by
  refine le_of_tendsto_of_tendsto' ((tendstoAtTop_7 p nd y s).dist tendsto_const_nhds)
    (tendsto_finsetSum _ fun v _ => (tendstoGtLab p (y v)).dist tendsto_const_nhds) fun g => ?_
  rw [labIdentity_18]
  exact distBound_205 nd s (labGt_4 _ g y) h

theorem distLeZeroDistBoundEq {f R : ℕ} {w : Fin k → OneCoordFiltration M} (h : TendstoFinsetSumCondition Λ f w
    R) : haveILimUnder_2 p nd w s = existsNumberFieldFinrank Λ f nd w R s :=
  dist_le_zero.1 ((distBound_231 nd w s h).trans_eq (by simp))

variable (p)

theorem distBound_157 : dist (haveILimUnder_2 p nd y s) (haveILimUnder_2 p nd y' s) ≤ ∑ v, dist (y v) (y' v) :=
  le_of_tendsto_of_tendsto' ((tendstoAtTop_7 p nd y s).dist (tendstoAtTop_7 p nd y' s))
    (tendsto_finsetSum _ fun v _ => (tendstoGtLab p (y v)).dist (tendstoGtLab p (y' v)))
    fun f => distBound_189 nd y y' s f f

theorem tendstoGt_24 {α : Type*} {l : Filter α} {w : α → Fin k → OneCoordFiltration M} {y : Fin k → OneCoordFiltration M}
    (h : ∀ v, Tendsto (w · v) l (𝓝 (y v))) : Tendsto (fun n => haveILimUnder_2 p nd (w n) s) l (𝓝 (haveILimUnder_2 p nd y
        s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => distBound_157 p nd (w n) y s) ?_
  simpa using tendsto_finsetSum Finset.univ fun v _ => tendsto_iff_dist_tendsto_zero.1 (h v)

end ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
