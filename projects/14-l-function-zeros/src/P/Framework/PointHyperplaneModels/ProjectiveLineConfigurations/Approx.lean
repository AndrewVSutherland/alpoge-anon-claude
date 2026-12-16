module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointStep
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Submodule
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.SumIdentity
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace CoeffConditionEvalEvalCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
omit [Infinite K] in
private theorem valuationBoundEqPow (f : ℕ) : (Frobenius.ofPerfectRing K p).Q f = (p : ℝ≥0) ^ f := Nat.cast_pow p f

theorem matrixIdentity_819 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : L2Filtration.IsOpposite n n')
    (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (s : OnePoint K) : conePairing (frobeniusLimit p N z s) n' = ∑ v ∈ N, conePairing (z v) n' := by
  have hh := (hn.sEqStep _).1 (onePointLab p N z s hn hk)
  have hsum : ∑ v ∈ N, conePairing (z v) n' = -∑ v ∈ N, conePairing (z v) n := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v hvImpl => by linarith [(hn.sEqStep _).1 (hk v hvImpl)]
  linarith [matrixBound_6 p N z s n, matrixBound_6 p N z s n']
theorem powIdentity_346 {N : Finset (OnePoint K)} {z : OnePoint K → M.F} {n n' : M.F} (hn : L2Filtration.IsOpposite n n')
    (hk : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps n n' (z v)) (a : ℝ≥0) (s s' : OnePoint K) :
    radius (frobeniusLimit p N z s ⊞₂ a • n') ^ 2 = radius (frobeniusLimit p N z s' ⊞₂ a • n') ^ 2 := by
  rw [powEqMatrix, powEqMatrix, matrixIdentity_2, matrixIdentity_2, matrixIdentity_819 hn hk,
    matrixIdentity_819 hn hk, sqEqSqValueNonnegEq p N z s s']

section Continuity
variable {T : Type} [TopologicalSpace T]
private theorem continuousInProof_56 {ι X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (N : Finset ι) {F : (ι → X) → Y} (h : ∀ z z', dist (F z) (F z') ≤ ∑ v ∈ N, dist (z v) (z' v)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun z => h z z₀) ?_
  simpa using tendsto_finsetSum N fun v _ =>
    ((continuous_apply v).dist continuous_const).tendsto (f := fun z : ι → X => dist (z v) (z₀ v)) z₀
theorem continuousGtPow {X : Type*} [MetricSpace X] [RadialMetricAction X] : Continuous fun x : X => radius x ^ 2 :=
  (continuous_id.dist continuous_const).pow 2
theorem continuousOnePoint_3 (N : Finset (OnePoint K)) : Continuous fun z : OnePoint K → M.F => submoduleInProof_34 p N z :=
  continuousInProof_56 N fun z z' => (submoduleInProof_52 p N z).filterLeDist (submoduleInProof_52 p N z')
theorem continuousGt_7 (s : OnePoint K) : Continuous fun ξ : MonotoneCharZeroCondition p M => ξ.ringHomBound s :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    simpa using submonoidEnd.distBound_21 ξ η s : LipschitzWith 1 fun ξ : MonotoneCharZeroCondition p M => ξ.ringHomBound s).continuous
theorem continuousGt_19 (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) : Continuous fun ξ : MonotoneCharZeroCondition p M => ξ.subInProof_12 f s c :=
  (LipschitzWith.of_dist_le_mul fun ξ η => by
    simpa using submonoidEnd.distBound_68 ξ η f s c : LipschitzWith 1 fun ξ : MonotoneCharZeroCondition p M => ξ.subInProof_12 f s c).continuous
theorem continuousOnePoint_2 (N : Finset (OnePoint K)) (s : OnePoint K) : Continuous fun z : OnePoint K → M.F => frobeniusLimit p N z s :=
  continuousInProof_56 N fun z z' => distBound_8 p N z z' s
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem continuousGtOnePoint [Algebra (ZMod p) K] {y : T → OnePoint (ZMod p) → M.F} (h : ∀ t, Continuous (y · t)) :
    Continuous fun x => onePoint_6 p (y x) := continuous_pi fun _ => h _
end Continuity

variable [Algebra (ZMod p) K]
def lhs (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) : ℝ :=
  ∑ j, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j)) ^ 2 + ∑ a, ∑ b, radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_13 z a b)) ^ 2 -
    p * (radius z₀ ^ 2 + ∑ j, ∑ a, radius (z j a) ^ 2)
def onePointValuationBound (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : M.F :=
  (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z) z j)).subInProof_12 f OnePoint.infty c
def rhs (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) : ℝ :=
  radius (frobeniusLimit p (onePoint_7 p K) (onePoint_6 p (onePointValuationBound f c z)) s ⊞₂ (p : ℝ≥0) • ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z') ^ 2
theorem onePointGt (z₀ : M.F) (j : OnePoint (ZMod p)) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 z₀ z j) := by
  refine (continuousOnePoint_3 (p := p) _).comp (continuousGtOnePoint
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t => t.elim z₀ (z j)) fun t => ?_)
  induction t using OnePoint.rec with
  | infty => exact continuous_const
  | coe a => exact (continuous_apply a).comp (continuous_apply j)
theorem onePointGt_2 (a b : ZMod p) :
    Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => submoduleInProof_34 p (onePoint_7 p K) (onePoint_13 z a b) := by
  refine (continuousOnePoint_3 (p := p) _).comp (continuousGtOnePoint
    (y := fun (z : OnePoint (ZMod p) → ZMod p → M.F) t => t.elim (z OnePoint.infty b) fun s : ZMod p => z s (a + s * b)) fun t => ?_)
  induction t using OnePoint.rec with
  | infty => exact (continuous_apply b).comp (continuous_apply _)
  | coe s => exact (continuous_apply (a + s * b)).comp (continuous_apply (s : OnePoint (ZMod p)))
theorem continuousLhs (z₀ : M.F) : Continuous (lhs (p := p) z₀) :=
  ((continuous_finsetSum _ fun j _ => continuousGtPow.comp (onePointGt z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuousGtPow.comp (onePointGt_2 a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun a _ => continuousGtPow.comp ((continuous_apply a).comp (continuous_apply j)))))
theorem continuousRhs (f : ℕ) (c : TopIntSmulSubData M) (s : OnePoint K) : Continuous (rhs (p := p) f c · s) := by
  have hj (j : OnePoint (ZMod p)) : Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => onePointValuationBound (K := K) f c z j :=
    (continuousGt_19 f OnePoint.infty c).comp (onePointGt _ j)
  have hg : Continuous fun z : OnePoint (ZMod p) → ZMod p → M.F => frobeniusLimit p (onePoint_7 p K) (onePoint_6 p (onePointValuationBound f c z)) s :=
    (continuousOnePoint_2 _ s).comp (continuousGtOnePoint (y := onePointValuationBound f c) hj)
  have := (continuousGtPow (X := OneCoordFiltration M)).comp ((continuousGt (X := OneCoordFiltration M)).comp
    (hg.prodMk (continuous_const (y := (p : ℝ≥0) • ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z'))))
  exact this
theorem rhsIdentity_2 (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s s' : OnePoint K) :
    rhs f c z s = rhs f c z s' := powIdentity_346 (c.topInProof.smul _) (fun _ _ => c.topInProof.smulStepCondition (submonoidEnd.submonoidEndComapBound _ _ _ _) _) _ s s'

section StepLogCondition
variable {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStepWithin (y t) R) (e : ℕ)
include hy
theorem powEqImage (s : OnePoint K) : frobeniusLimit p (onePoint_7 p K) (onePoint_6 p fun t => ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • y t) s =
    ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • onePointData (onePoint_7 p K) (onePoint_6 p y) R (pNeNatDegree p e s) := by
  have hQ : (Frobenius.ofPerfectRing K p).Q e ≠ 0 := (Frobenius.starPos _ e).ne'
  have h1 : frobeniusLimit p (onePoint_7 p K) (fun v => (p : ℝ≥0) ^ e • onePoint_6 p (fun t => ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • y t) v)
      (pNeNatDegree p e s) = (p : ℝ≥0) ^ e • frobeniusLimit p (onePoint_7 p K) (onePoint_6 p fun t => ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • y t) s :=
    powIdentity_16 p _ s Finset.univ e
  have h2 : (fun v => (p : ℝ≥0) ^ e • onePoint_6 p (fun t => ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • y t) v) = onePoint_6 p y := by
    funext v; simp only [onePoint_6, smul_smul, ← valuationBoundEqPow (K := K) e, mul_inv_cancel₀ hQ, one_smul]
  rw [h2, rangeConditionDataEq p (onePoint_7 p K) (onePoint_6 p y) _ fun v _ => hy _] at h1
  rw [h1, ← valuationBoundEqPow (K := K) e, smul_smul, inv_mul_cancel₀ hQ, one_smul]
theorem onePointEqValuationBound_2 : submoduleInProof_34 p (onePoint_7 p K) (onePoint_6 p fun t => ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • y t) =
    ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • (dataOfPoints (onePoint_7 p K) (onePoint_6 p y) R).saturatedFiltration.submonoidEnd_3 (Frobenius.ofPerfectRing K p) e := by
  refine submonoidEnd.submonoidEndStepEq _ _ fun s => ?_
  rw [submoduleIdentity_2, submonoidEnd.matrixMatrixIdentityEq, SaturatedFiltration.matrixTendstoNhdsUniqueEq, powEqImage hy e s]
  rfl
theorem onePointEqValuationBound : radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_6 p fun t => ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • y t)) =
    ((Frobenius.ofPerfectRing K p).Q e)⁻¹ * radius (onePointData (onePoint_7 p K) (onePoint_6 p y) R OnePoint.infty) := by
  rw [submoduleIdentity_7 p _ _ OnePoint.infty, powEqImage hy e, valuationIdentity_3]
  rfl
end StepLogCondition
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem addIdentity_1054 (Λ : Frobenius K) (i : ℕ) (x : M.F) : Λ.Q (i + 1) • x = (Λ.q : ℝ≥0) • Λ.Q i • x := by
  simp [Frobenius.Q, smul_smul, pow_succ, mul_comm]
omit [Algebra (ZMod p) K] in
theorem addIdentity_366 {Λ : Frobenius K} (ξ : submonoidEnd Λ M) (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (i : ℕ) (c' : TopIntSmulSubData M)
    (hz : c'.z = Λ.Q i • c.z) (hz' : c'.z' = Λ.Q i • c.z') : ξ.subInProof_12 (f + i) s c' = ξ.subInProof_12 f s c := by
  induction i generalizing c' with
  | zero =>
    exact ξ.submonoidEndIsomorphicEq f s c c' 0 (by simp [hz, Frobenius.Q, L2Filtration.natAbsEqX]) (by simp [hz', Frobenius.Q, L2Filtration.natAbsEqX])
  | succ i ih =>
    rw [← add_assoc, ξ.submonoidEndIsomorphicEq (f + i + 1) s ((c.smul (Λ.q ^ i)).smul Λ.q) c' 0
      (by rw [hz, addIdentity_1054, Int.cast_zero, L2Filtration.natAbsEqX]; rfl)
      (by rw [hz', addIdentity_1054, Int.cast_zero, neg_zero, L2Filtration.natAbsEqX]; rfl),
      ξ.smulIdentity_10, ih _ rfl rfl]
omit [Infinite K] [Algebra (ZMod p) K] in
private theorem xIdentity_67 (f i : ℕ) (x : M.F) :
    ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • x = ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • (Frobenius.ofPerfectRing K p).Q i • x := by
  have hi : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [smul_smul, valuationBoundEqPow, valuationBoundEqPow, valuationBoundEqPow, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ hi, mul_one]
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem onePointIdentity_36 (t : ℝ≥0) (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) :
    onePoint_12 (t • z₀) (fun j a => t • z j a) j = onePoint_6 p fun u => t • u.elim z₀ (z j) := by
  unfold onePoint_12; congr 1 with u; induction u using OnePoint.rec <;> rfl
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem onePointIdentity_42 (t : ℝ≥0) (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) :
    onePoint_13 (fun j a => t • z j a) a b = onePoint_6 p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a + s * b) := by
  unfold onePoint_13; congr 1 with u; induction u using OnePoint.rec <;> rfl
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem elimInProof_111 (P : ComputableIrreducibleCondition p M) (j t : OnePoint (ZMod p)) : IsIntegerStepWithin (t.elim P.c.z (P.z j)) P.c.R := by
  cases t using OnePoint.rec <;> first | exact P.c.int | exact P.int j _
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem elimGtAdd (P : ComputableIrreducibleCondition p M) (a b : ZMod p) (t : OnePoint (ZMod p)) :
    IsIntegerStepWithin (t.elim (P.z OnePoint.infty b) fun s => P.z s (a + s * b)) P.c.R := by
  cases t using OnePoint.rec <;> exact P.int _ _
omit [Infinite K] in
private theorem onePointIdentity_56 {f i : ℕ} {c : TopIntSmulSubData M} {P : ComputableIrreducibleCondition p M} (hz : P.c.z = (Frobenius.ofPerfectRing K p).Q i • c.z) (j) :
    onePoint_12 (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z) (fun j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • P.z j a) j =
      onePoint_6 p fun u => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • u.elim P.c.z (P.z j) := by
  rw [xIdentity_67 f i c.z, ← hz, onePointIdentity_36]
section Plane
variable {f i : ℕ} {c : TopIntSmulSubData M} {P : ComputableIrreducibleCondition p M} (hz : P.c.z = (Frobenius.ofPerfectRing K p).Q i • c.z)
  (hz' : P.c.z' = (Frobenius.ofPerfectRing K p).Q i • c.z')
include hz in
theorem lhsEqValuationBound : lhs (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z) (fun j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • P.z j a) =
    (((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * (∑ j, radius (P.onePointOnePoint j) ^ 2 + ∑ a, ∑ b, radius (P.onePointInfty_2 a b) ^ 2 -
      p * (radius P.c.z ^ 2 + ∑ j, ∑ a, radius (P.z j a) ^ 2)) := by
  have hs (j : OnePoint (ZMod p)) : radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_12 (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z)
      (fun j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • P.z j a) j)) = ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ * radius (P.onePointOnePoint j) := by
    rw [onePointIdentity_56 hz j]; exact onePointEqValuationBound (elimInProof_111 P j) (f + i)
  have ho (a b : ZMod p) : radius (submoduleInProof_34 p (onePoint_7 p K) (onePoint_13 (fun j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • P.z j a) a b)) =
      ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ * radius (P.onePointInfty_2 a b) := by
    rw [onePointIdentity_42]; exact onePointEqValuationBound (elimGtAdd P a b) (f + i)
  have h0 : radius (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z) = ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ * radius P.c.z := by
    rw [xIdentity_67 f i c.z, ← hz, valuationIdentity_3]
  unfold lhs
  simp only [hs, ho, h0, valuationIdentity_3, mul_pow, ← Finset.mul_sum]
  push_cast
  ring
include hz hz' in
theorem valuationBoundIdentity_35 (j : OnePoint (ZMod p)) : onePointValuationBound f c (fun j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • P.z j a) j =
    ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • P.H j := by
  unfold onePointValuationBound; rw [onePointIdentity_56 hz j, onePointEqValuationBound_2 (elimInProof_111 P j) (f + i),
    ← addIdentity_366 _ f OnePoint.infty c i P.c hz hz', submonoidEnd.submonoidEndComapBoundEq, SaturatedFiltration.oneNeZeroIdentity]; rfl
include hz hz' in
theorem rhsEqValuationBound (hH : ∀ j, IsIntegerStepWithin (P.H j) ((p + 1) * P.c.R)) :
    rhs f c (fun j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • P.z j a) OnePoint.infty =
      (((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ : ℝ≥0) ^ 2 * radius P.AddSubmonoidIsFormCondition ^ 2 := by
  have hc : (p : ℝ≥0) • ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z' = ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • (p : ℝ≥0) • P.c.z' := by
    rw [xIdentity_67 f i c.z', ← hz', smul_smul, smul_smul, mul_comm]
  unfold rhs; rw [funext (valuationBoundIdentity_35 (f := f) hz hz'), powEqImage hH (f + i), hc, ← boxIdentity, valuationIdentity_3, mul_pow]; rfl
end Plane

omit [Infinite K] [Algebra (ZMod p) K] in
theorem tendstoGtDist_7 (f A : ℕ) (x : M.F) : Tendsto (fun i => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ •
    roundedTruncation (p ^ (f + i) * (A + i)) ((Frobenius.ofPerfectRing K p).Q (f + i) • x)) atTop (𝓝 x) := by
  have hle (i : ℕ) : dist (((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • roundedTruncation (p ^ (f + i) * (A + i)) ((Frobenius.ofPerfectRing K p).Q (f + i) • x)) x
      ≤ ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ * √(totalRank (OneCoordSub M)) + dist (x.truncate ((A : ℝ≥0) + i)) x := by
    have hQ : (Frobenius.ofPerfectRing K p).Q (f + i) ≠ 0 := (Frobenius.starPos _ _).ne'
    have hR : ((p ^ (f + i) * (A + i) : ℕ) : ℝ≥0) = (Frobenius.ofPerfectRing K p).Q (f + i) * ((A : ℝ≥0) + i) := by
      rw [valuationBoundEqPow]
      push_cast
      ring
    rw [roundedTruncation, hR, L2Filtration.mulIdentity_66 hQ]
    set q := (Frobenius.ofPerfectRing K p).Q (f + i)
    set w := x.truncate ((A : ℝ≥0) + i)
    have hr : dist (q⁻¹ • (q • w).discretize 1 0 one_pos) w ≤ q⁻¹ * √(totalRank (OneCoordSub M)) := calc
      _ = dist (q⁻¹ • (q • w).discretize 1 0 one_pos) (q⁻¹ • q • w) := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
      _ ≤ _ := by
        rw [RadialMetricAction.distIdentity, dist_comm]
        gcongr
        exact (L2Filtration.distLeMul one_pos _).trans (one_mul _).le
    exact (dist_triangle _ w x).trans (by linarith)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have elimInProof_170 : Tendsto (fun i : ℕ => ((((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simp only [valuationBoundEqPow, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt hp).comp
      (tendsto_atTop_mono (fun i => Nat.le_add_left i f) tendsto_id))
  have hc : Tendsto (fun i : ℕ => dist (x.truncate ((A : ℝ≥0) + i)) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((L2Filtration.tendstoGeAtTop x).comp
      (tendsto_atTop_mono (fun i => le_add_self) tendsto_natCast_atTop_atTop))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) hle ?_
  simpa using (elimInProof_170.mul_const √(totalRank (OneCoordSub M))).add hc
def approx (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (i : ℕ) : ComputableIrreducibleCondition p M where
  c := ⟨(c.smul (p ^ i)).z, (c.smul (p ^ i)).z', p ^ (f + i) * (c.R + i), (c.smul (p ^ i)).topInProof,
    (c.smul (p ^ i)).int.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left i f))
      (Nat.le_add_right c.R i))⟩
  z j a := roundedTruncation (p ^ (f + i) * (c.R + i)) ((Frobenius.ofPerfectRing K p).Q (f + i) • z j a)
  int _ _ := rangeStepIdentity _ _
theorem lhsLeRhs (count : ∀ P : ComputableIrreducibleCondition p M, ∑ j, radius (P.onePointOnePoint j) ^ 2 + ∑ a, ∑ b, radius (P.onePointInfty_2 a b) ^ 2 -
      p * (radius P.c.z ^ 2 + ∑ j, ∑ a, radius (P.z j a) ^ 2) ≤ radius P.AddSubmonoidIsFormCondition ^ 2)
    (hH : ∀ (P : ComputableIrreducibleCondition p M) j, IsIntegerStepWithin (P.H j) ((p + 1) * P.c.R))
    (f : ℕ) (c : TopIntSmulSubData M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    lhs (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s := by
  have hle (i : ℕ) : lhs (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z) (fun j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • (approx f c z i).z j a)
      ≤ rhs f c (fun j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • (approx f c z i).z j a) OnePoint.infty := by
    rw [lhsEqValuationBound (P := approx f c z i) rfl, rhsEqValuationBound rfl rfl (hH _)]; exact mul_le_mul_of_nonneg_left (count _) (by positivity)
  have hw : Tendsto (fun i j a => ((Frobenius.ofPerfectRing K p).Q (f + i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendstoGtDist_7 f c.R (z j a)
  rw [rhsIdentity_2 f c z s OnePoint.infty]; exact le_of_tendsto_of_tendsto' (((continuousLhs _).tendsto z).comp hw)
    (((continuousRhs f c OnePoint.infty).tendsto z).comp hw) hle
end CoeffConditionEvalEvalCondition
end ArithmeticProofFramework.ResidueGeometry
