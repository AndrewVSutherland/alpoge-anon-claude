module

public import P.Framework.PointHyperplaneModels.CellDecompositions.AtTopMeasureCondition
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Count

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
open PointHyperplaneModel
namespace PerfectRingInftyTheory
variable (X : PointHyperplaneModel a)
def zModOnePoint_6 (i : OnePoint (ZMod p)) (r : ZMod p) : M.F := X.F (zMod_14 succSuccInjective (pointVector i) + r • e p 0)
def elimZMod_2 (y : M.F) (i : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) : M.F :=
  t.elim y (zModOnePoint_6 X i)
def elimOnePoint_2 (r r' : ZMod p) (t : OnePoint (ZMod p)) : M.F :=
  t.elim (zModOnePoint_6 X OnePoint.infty r') fun s => zModOnePoint_6 X s (r + s * r')
section OnePointZModCondition
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem powIdentityInftyEq (i r) : radius (zModOnePoint_6 X i r) = radius (X.f 0) := by
  refine X.powIdentity_12 fun h0 => ?_
  obtain rfl : r = 0 := by simpa [zModEqZero_8] using congrArg (coordFunctional p 0) h0
  rw [zero_smul, add_zero, ← map_zero (zMod_14 (p := p) succSuccInjective)] at h0
  exact valueNeZero_5 i (injectiveInProof_8 succSuccInjective h0)
theorem onePointEqZMod_4 : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
    ∀ i, elimZMod_2 X (X.f 0) i = fun t => X.F (onePointZMod_17 (pointVector i) (γ • t)) := by
  obtain ⟨γ, hinf, h0, hs⟩ := onePointEqZMod_3 (p := p)
  refine ⟨γ, hinf, fun i => funext fun t => ?_⟩
  induction t using OnePoint.rec with
  | infty => simp [elimZMod_2, hinf, onePointZMod_17]
  | coe s =>
    by_cases hs0 : s = 0
    · subst hs0; simp [elimZMod_2, zModOnePoint_6, h0, onePointZMod_17]
    · rw [hs s hs0]
      simp only [elimZMod_2, zModOnePoint_6, OnePoint.elim_some, onePointZMod_17]
      conv_rhs => rw [← X.F_smul s _ hs0]
      rw [smul_add, _root_.smul_smul, mul_inv_cancel₀ hs0, one_smul, add_comm]
theorem adjoinIdentityIdentity_8 (r r' : ZMod p) :
    elimOnePoint_2 X r r' = fun t => X.F (adjoinIdentity (e p 1 + r • e p 0) (e p 2 + r' • e p 0) t) := by
  funext t
  induction t using OnePoint.rec with
  | infty => simp [elimOnePoint_2, zModOnePoint_6, adjoinIdentity, pointVector]
  | coe s =>
    simp only [elimOnePoint_2, zModOnePoint_6, adjoinIdentity, pointVector, OnePoint.elim_some, map_add, map_smul, zModIdentity_10,
      addIdentity_72]
    congr 1
    module
theorem distIdentity_147 (y y' : M.F) (i) :
    ∑ t, dist (elimZMod_2 X y i t) (elimZMod_2 X y' i t) = dist y y' := by
  rw [Finset.sum_eq_single OnePoint.infty (fun t _ ht => ?_) (by simp)]
  · rfl
  · induction t using OnePoint.rec with
    | infty => exact absurd rfl ht
    | coe s => simp [elimZMod_2]
end OnePointZModCondition
private theorem matrixIdentity_1155 (g : eventuallyFixingGL p) : matrixInProof_54 (fun s => a.smul g (X.F (pointVector s))) = radius X.onePointInfty_3 :=
  appMatrix (fun s => X.F (pointVector s)) (a.hom g) (a.rank_hom_app g Unit)
theorem matrixIdentity_692 (g : eventuallyFixingGL p) :
    matrixInProof_54 (fun s => X.F (adjoinIdentity (g.1 (e p 0)) (g.1 (e p 1)) s)) = radius X.onePointInfty_3 := by
  rw [← matrixIdentity_1155 X g]
  congr 1 with s
  rw [X.smul_F g _ (valueNeZero_5 s), repIdentity_8, adjoinIdentityIdentity_3]
theorem matrixIdentity_677 (r r' : ZMod p) : matrixInProof_54 (elimOnePoint_2 X r r') = radius X.onePointInfty_3 := by
  obtain ⟨g, hg0, hg1⟩ := existsDerivationIdentity (u := e p 1 + r • e p 0) (w := e p 2 + r' • e p 0)
    (i := 1) (k := 2) (by simp) (by simp) (by simp) (by simp)
  rw [adjoinIdentityIdentity_8, ← hg0, ← hg1]
  exact matrixIdentity_692 X g
private theorem matrixIdentity_1107 (i : OnePoint (ZMod p)) :
    matrixInProof_54 (fun s => X.F (onePointZMod_17 (pointVector i) s)) = radius X.onePointInfty_3 := by
  obtain ⟨g, hg⟩ := existsInftyUIdentity (p := p) i
  rw [← matrixIdentity_1155 X (valuationEqOne_7 p succSuccInjective g)]
  congr 1 with s
  rw [X.smul_F _ _ (valueNeZero_5 s), ← hg, ← inftyEq_2, repIdentityZModEq]
private theorem matrixLeElimZMod (j : ℕ) (c : TopIntSmulSubData M) :
    ∑ i, matrixInProof_54 (elimZMod_2 X (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i) ^ 2 + ∑ r, ∑ r', matrixInProof_54 (elimOnePoint_2 X r r') ^ 2 -
        p * (radius (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) ^ 2 + ∑ i, ∑ r, radius (zModOnePoint_6 X i r) ^ 2) ≤
      radius (frobeniusLimitFp (fun i => (univInvFun_2 (elimZMod_2 X (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i)).subInProof_12 j
        OnePoint.infty c) OnePoint.infty ⊞₂ (p : ℝ≥0) • ((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z') ^ 2 := by
  simp only [← matrixIdentity_188, onePointMatrixEq]
  exact _root_.ArithmeticProofFramework.ResidueGeometry.finsuppEqAdd j c (zModOnePoint_6 X) OnePoint.infty
omit [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem mulDistinct_6 : (((p : ℝ≥0) / (p + 1) : ℝ≥0) : ℝ) * (p + 1) = p := by
  push_cast
  field_simp
namespace AtTopMeasureCondition
variable {X} {j : ℕ} {c : TopIntSmulSubData M} {η : ℝ} (h : AtTopMeasureCondition X j c η)
include h
theorem matrixElimZModEq (i) : radius (arithmeticAllDegreesForm_2 X j c (pointVector i)) = radius X.onePointInfty_3 := by
  rw [arithmeticAllDegreesForm_2, matrixIdentity_211, matrixIdentity_1107]
theorem subLeMatrix_8 (i) : radius X.onePointInfty_3 - η ≤ matrixInProof_54 (elimZMod_2 X (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i) := by
  obtain ⟨γ, -, hγ⟩ := onePointEqZMod_4 X
  have h1 := matrixBound_36 (elimZMod_2 X (X.f 0) i) (elimZMod_2 X (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i)
  rw [distIdentity_147, dist_comm, hγ i, matrixIdentity_216 (fun t => X.F (onePointZMod_17 (pointVector i) t)) γ,
    matrixIdentity_1107] at h1
  linarith [h.isOpenMemTarget]
theorem distBound_229 (i) :
    dist ((univInvFun_2 (elimZMod_2 X (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i)).subInProof_12 j OnePoint.infty c)
      (arithmeticAllDegreesForm_2 X j c (pointVector i)) ≤ η := by
  obtain ⟨γ, hinf, hγ⟩ := onePointEqZMod_4 X
  have e := subAppGt (K := K) (fun t => X.F (onePointZMod_17 (pointVector i) t)) j c γ OnePoint.infty
  rw [onePointIdentity_4, hinf, zModEqOnePoint, ← hγ i] at e
  rw [arithmeticAllDegreesForm_2, ← e]
  refine (submonoidEnd.distBound_68 _ _ j _ c).trans ((distBound_118 _ _).trans ?_)
  exact (distIdentity_147 X _ _ i).trans_le h.isOpenMemTarget
theorem logHeightLeBound :
    radius (frobeniusLimitFp (fun i => (univInvFun_2 (elimZMod_2 X (((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z) i)).subInProof_12 j OnePoint.infty c)
      OnePoint.infty ⊞₂ (p : ℝ≥0) • ((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z') ≤
    matrixInProof_54 (fun s => arithmeticAllDegreesForm_2 X j c (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) + (2 * p + 1) * η := by
  set q := ((Frobenius.ofPerfectRing K p).Q j)⁻¹
  set t : ℝ≥0 := (p : ℝ≥0) / (p + 1)
  set G := fun i => (univInvFun_2 (elimZMod_2 X (q • c.z) i)).subInProof_12 j OnePoint.infty c
  have htrImpl : (t : ℝ) * (p + 1) = p := mulDistinct_6
  have hk := addIdentity_201 G (c.topInProof.symm.smul q)
    (fun s => L2Filtration.IsOpposite.smulStepCondition c.topInProof.symm (submonoidEnd.submonoidEndComapBound _ j _ c).symm q) t OnePoint.infty
  rw [show ((p : ℝ≥0) + 1) * t = p from mul_div_cancel₀ _ (by positivity)] at hk
  rw [← hk]
  have hd : ∀ s, dist (G s ⊞₂ t • (q • c.z')) (arithmeticAllDegreesForm_2 X j c (pointVector s) ⊞₂ t • X.h 0) ≤
      η + t * η := fun s => by
    refine (RadialMetricAction.distBound _ _ _ _).trans (add_le_add (distBound_229 h s) ?_)
    rw [RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left h.valuationIff_2 t.2
  have hsum := Finset.sum_le_sum (s := .univ) fun s _ => hd s
  rw [onePointEqAdd] at hsum
  have hle := matrixBound_36 (fun s => G s ⊞₂ t • (q • c.z'))
    fun s => arithmeticAllDegreesForm_2 X j c (pointVector s) ⊞₂ t • X.h 0
  change matrixInProof_54 _ ≤ _
  nlinarith [h.valueNonneg_3]
theorem matrixBound_34 : matrixInProof_54 (fun s => arithmeticAllDegreesForm_2 X j c (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ≤
    (p + 1) * radius X.onePointInfty_3 + p * radius (X.f 0) := by
  have hs := Finset.sum_le_sum (s := .univ) fun s _ => by
    have hb := RadialMetricAction.distBound (arithmeticAllDegreesForm_2 X j c (pointVector s)) (((p : ℝ≥0) / (p + 1)) • X.h 0) 0 0
    rw [RadialMetricAction.boxEqTop] at hb
    change radius _ ≤ radius _ + radius _ at hb
    rwa [matrixElimZModEq h, RadialMetricAction.valuationIdentity_3, X.matrixEqMatrixEq (eventuallyGtAtTopMono 0)] at hb
  rw [onePointEqAdd] at hs
  refine (matrixLeSum_2 _).trans (hs.trans (le_of_eq ?_))
  linear_combination (radius (X.f 0)) * mulDistinct_6 (p := p)
theorem finsuppEqAdd : (p ^ 2 + p + 1) * (X.aevalIdentity_4 - p * radius (X.f 0) ^ 2) ≤
    matrixInProof_54 (fun s => arithmeticAllDegreesForm_2 X j c (pointVector s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      ((p + 1) * (2 * η * radius X.onePointInfty_3) + p * (2 * η * radius (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * radius X.onePointInfty_3 + p * radius (X.f 0)) +
        ((2 * p + 1) * η) ^ 2) := by
  set z₀ := ((Frobenius.ofPerfectRing K p).Q j)⁻¹ • c.z
  have hcountImpl := matrixLeElimZMod X j c
  have hs := Finset.sum_le_sum (s := .univ) fun i _ => (by
    nlinarith [sq_nonneg (matrixInProof_54 (elimZMod_2 X z₀ i) - radius X.onePointInfty_3),
      mul_nonneg (RadialMetricAction.valueNonneg X.onePointInfty_3) (sub_nonneg.2 (subLeMatrix_8 h i))] :
    radius X.onePointInfty_3 ^ 2 - 2 * η * radius X.onePointInfty_3 ≤ matrixInProof_54 (elimZMod_2 X z₀ i) ^ 2)
  have hz : radius z₀ ≤ radius (X.f 0) + η := by unfold radius; linarith [dist_triangle z₀ (X.f 0) 0, h.isOpenMemTarget]
  simp only [matrixIdentity_677, powIdentityInftyEq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    onePointIdentity] at hcountImpl hs
  have hz2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (RadialMetricAction.valueNonneg _) hz 2) p.cast_nonneg
  have hN2 := pow_le_pow_left₀ (RadialMetricAction.valueNonneg _) (logHeightLeBound h) 2
  have hE := mul_le_mul_of_nonneg_left (matrixBound_34 h)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * p + 1) h.valueNonneg_3)
  change _ * (radius X.onePointInfty_3 ^ 2 - _) ≤ _
  push_cast at hcountImpl hs
  nlinarith
end AtTopMeasureCondition
end PerfectRingInftyTheory
end ArithmeticProofFramework.ResidueGeometry
