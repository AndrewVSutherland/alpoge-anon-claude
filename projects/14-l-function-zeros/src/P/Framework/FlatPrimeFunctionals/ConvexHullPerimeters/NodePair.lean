module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.SubBound

@[expose] public section

open Finset Bornology MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TwoPiPosIsBoundedTheory
variable {A B C : Type}

structure PosMemMaxNodeData (pos : A → EuclideanPlane) (T : Set A) (s : ℝ → A) : Prop where
  mem : ∀ θ, s θ ∈ T
  max : ∀ θ, ∀ a ∈ T, cosSin θ (pos a) ≤ cosSin θ (pos (s θ))
  measurableGtENNReal : ∀ a, MeasurableSet {θ | s θ = a}

theorem existsPos (pos : A → EuclideanPlane) {T : Set A} (hT : T.Finite) (hNeInProof : T.Nonempty) :
    ∃ s, PosMemMaxNodeData pos T s := by
  classical
  have key (S : Finset A) (hS : S.Nonempty) : ∃ s, PosMemMaxNodeData pos (S : Set A) s := by
    refine hS.cons_induction
      (fun a => ⟨fun _ => a, fun _ => by simp, by simp, fun _ => .const _⟩) ?_
    rintro a S ha - ⟨s, hs⟩
    set P : Set ℝ := {θ | ∀ b ∈ S, cosSin θ (pos b) ≤ cosSin θ (pos a)} with hPdef
    have hP : MeasurableSet P := by
      simp only [hPdef, Set.setOf_forall]
      exact S.measurableSet_biInter fun b _ => (isClosed_le (SinCosTheory.continuousGtCosSin _)
        (SinCosTheory.continuousGtCosSin _)).measurableSet
    refine ⟨fun θ => if θ ∈ P then a else s θ, fun θ => ?_, fun θ b hb => ?_, fun c => ?_⟩
    · split_ifs <;> simp [Finset.mem_coe.1 (hs.mem θ)]
    · obtain rfl | hb := Finset.mem_cons.1 hb <;> split_ifs with hθ
      · exact le_rfl
      · simp only [hPdef, Set.mem_ofPred_eq, not_forall, not_le] at hθ
        obtain ⟨c, hc, hlt⟩ := hθ
        exact hlt.le.trans (hs.max θ c hc)
      · exact hθ b hb
      · exact hs.max θ b hb
    · simp only [ite_eq_iff]
      exact (hP.inter (.const _)).union (hP.compl.inter (hs.measurableGtENNReal c))
  simpa using key hT.toFinset (by simpa using hNeInProof)

theorem PosMemMaxNodeData.posEqCosSin {pos : A → EuclideanPlane} {T : Set A} {s : ℝ → A} (h : PosMemMaxNodeData pos T s)
    (hT : T.Finite) (θ : ℝ) :
    valueEqZero_7 (pos '' T) θ = cosSin θ (pos (s θ)) :=
  le_antisymm (SinCosTheory.cBound_4 ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩
      fun _ ⟨a, ha, e⟩ => e ▸ h.max θ a ha)
    (SinCosTheory.cosSinBound (hT.image pos).isBounded (Set.mem_image_of_mem pos (h.mem θ)) θ)

variable (node : A → B) (pos : A → EuclideanPlane) (optionInProof : A → Option C) (hMap_27 : C → B)

def heightOneSpectrumValuation_9 (i : C) : Set A := {a | node a = hMap_27 i ∧ optionInProof a ≠ some i}

def Pair : Type := {j : C × A × A // optionInProof j.2.1 = some j.1 ∧ j.2.2 ∈ heightOneSpectrumValuation_9 node optionInProof hMap_27 j.1}

variable {node optionInProof hMap_27}

namespace Pair
variable (j : Pair node optionInProof hMap_27)

def linearIndependentInProof : C := j.1.1
def submatrixEqMul : A := j.1.2.1
def nodeInProof : A := j.1.2.2

theorem linearIndependentIdentity_2 : optionInProof j.submatrixEqMul = some j.linearIndependentInProof := j.2.1
theorem nodeMembership : j.nodeInProof ∈ heightOneSpectrumValuation_9 node optionInProof hMap_27 j.linearIndependentInProof := j.2.2

theorem adjoinIntegralClosure [Finite A] [Finite C] : Finite (Pair node optionInProof hMap_27) := by
  unfold Pair; infer_instance

variable (k : B → ℝ → A) (x : C → ℝ → A)

def nodeLinearIndependent : Set ℝ := {θ | k (node j.submatrixEqMul) θ = j.submatrixEqMul ∧ x j.linearIndependentInProof θ = j.nodeInProof}

def charpolyIdentity : ℝ → ℝ := (j.nodeLinearIndependent k x).indicator fun θ => cosSin θ (pos j.submatrixEqMul) - cosSin θ (pos j.nodeInProof)

def expBound : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.charpolyIdentity pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure NodePosTopNodeData (node : A → B) (pos : A → EuclideanPlane) (optionInProof : A → Option C) (hMap_27 : C → B)
    (k : B → ℝ → A) (x : C → ℝ → A) : Prop where
  hNodeIdentity : ∀ a i, optionInProof a = some i → node a = hMap_27 i
  top : ∀ b, PosMemMaxNodeData pos {a | node a = b} (k b)
  out : ∀ i, PosMemMaxNodeData pos (heightOneSpectrumValuation_9 node optionInProof hMap_27 i) (x i)

namespace NodePosTopNodeData
variable (h : NodePosTopNodeData node pos optionInProof hMap_27 k x)
include h

theorem nodeEqLinearIndependent (j : Pair node optionInProof hMap_27) : node j.submatrixEqMul = hMap_27 j.linearIndependentInProof :=
  h.hNodeIdentity _ _ j.linearIndependentIdentity_2

theorem intervalIntegrableCharpolyIdentity (j : Pair node optionInProof hMap_27) :
    IntervalIntegrable (j.charpolyIdentity pos k x) volume 0 (2 * Real.pi) :=
  intervalIntegrable_iff.2 <| (intervalIntegrable_iff.1 <|
    ((SinCosTheory.continuousGtCosSin _).sub (SinCosTheory.continuousGtCosSin _)
      ).intervalIntegrable _ _).indicator (((h.top _).measurableGtENNReal _).inter ((h.out _).measurableGtENNReal _))

theorem logNonneg_5 (j : Pair node optionInProof hMap_27) : 0 ≤ j.expBound pos k x := by
  unfold Pair.expBound Pair.charpolyIdentity
  refine div_nonneg (intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
    Set.indicator_nonneg (fun θ hθ => ?_) θ) zero_le_two
  obtain ⟨h1, -⟩ := hθ
  have := (h.top _).max θ j.nodeInProof (j.nodeMembership.1.trans (h.nodeEqLinearIndependent j).symm)
  rw [h1] at this
  exact sub_nonneg.2 this

def pairNode {b : B} {θ : ℝ} {i : C} (hi : optionInProof (k b θ) = some i) : Pair node optionInProof hMap_27 :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem pairNodeEqCosSin {b : B} {θ : ℝ} {i : C} (hi : optionInProof (k b θ) = some i) :
    (h.pairNode hi).charpolyIdentity pos k x θ = cosSin θ (pos (k b θ)) - cosSin θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  unfold Pair.charpolyIdentity
  rw [Set.indicator_of_mem]
  · rfl
  · exact ⟨show k (node (k b θ)) θ = k b θ by rw [hb], rfl⟩

theorem charpolyIdentityEqZero {b : B} {θ : ℝ} {j : Pair node optionInProof hMap_27} (hb : node j.submatrixEqMul = b)
    (hj : ∀ hi : optionInProof (k b θ) = some j.linearIndependentInProof, j ≠ h.pairNode hi) : j.charpolyIdentity pos k x θ = 0 := by
  unfold Pair.charpolyIdentity
  refine Set.indicator_of_notMem (fun hm => ?_) _
  obtain ⟨h1, h2⟩ := hm
  rw [hb] at h1
  exact hj (by rw [h1]; exact j.linearIndependentIdentity_2) (Subtype.ext (Prod.ext rfl (Prod.ext h1.symm h2.symm)))

variable [Finite A] [Fintype (Pair node optionInProof hMap_27)]

private theorem pairEqCharpolyIdentity [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node optionInProof hMap_27 with j.linearIndependentInProof = i, j.charpolyIdentity pos k x θ =
      valueEqZero_7 (pos '' {a | node a = hMap_27 i}) θ - valueEqZero_7 (pos '' heightOneSpectrumValuation_9 node optionInProof hMap_27 i) θ := by
  rw [(h.top (hMap_27 i)).posEqCosSin (Set.toFinite _), (h.out i).posEqCosSin (Set.toFinite _)]
  by_cases hi : optionInProof (k (hMap_27 i) θ) = some i
  · rw [Finset.sum_eq_single_of_mem (s := univ.filter fun j : Pair node optionInProof hMap_27 => j.linearIndependentInProof = i)
      (h.pairNode hi) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) fun j hj hNeInProof => ?_]
    · exact h.pairNodeEqCosSin hi
    · have hc : j.linearIndependentInProof = i := (Finset.mem_filter.1 hj).2
      exact h.charpolyIdentityEqZero (hc ▸ h.nodeEqLinearIndependent j) fun hi' e =>
        hNeInProof (e.trans (Subtype.ext (by simp [pairNode, hc])))
  · rw [Finset.sum_eq_zero fun j hj => ?_, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ (And.intro ((h.top _).mem θ) hi))
        ((h.top _).max θ _ ((h.out i).mem θ).1)
    · have hc : j.linearIndependentInProof = i := (Finset.mem_filter.1 hj).2
      exact h.charpolyIdentityEqZero (hc ▸ h.nodeEqLinearIndependent j) fun hi' => absurd (hc ▸ hi') hi

theorem pairEqExpBound [DecidableEq C] (i : C) :
    ∑ j : Pair node optionInProof hMap_27 with j.linearIndependentInProof = i, j.expBound pos k x =
    sinInProof (pos '' {a | node a = hMap_27 i}) - sinInProof (pos '' heightOneSpectrumValuation_9 node optionInProof hMap_27 i) := by
  have hI : ∀ K : Set EuclideanPlane, IsBounded K → IntervalIntegrable (valueEqZero_7 K) volume 0 (2 * Real.pi) :=
    fun K hK => (continuousInProof_3 hK).intervalIntegrable _ _
  unfold Pair.expBound sinInProof
  rw [← Finset.sum_div, ← sub_div, ← intervalIntegral.integral_finsetSum
      fun j _ => h.intervalIntegrableCharpolyIdentity j, ← intervalIntegral.integral_sub
      (hI _ ((Set.toFinite _).image _).isBounded) (hI _ ((Set.toFinite _).image _).isBounded)]
  exact congrArg (· / 2) (intervalIntegral.integral_congr fun θ _ => h.pairEqCharpolyIdentity i θ)

abbrev posNode (pos : A → EuclideanPlane) (t : Pair node optionInProof hMap_27 → ℝ) (b : B) : Set EuclideanPlane :=
  pos '' {a | node a = b ∧ optionInProof a = none} ∪
    (fun j => AffineMap.lineMap (pos j.submatrixEqMul) (pos j.nodeInProof) (t j)) ''
      {j : Pair node optionInProof hMap_27 | node j.submatrixEqMul = b}

omit h in
private theorem isBoundedPosNode (t : Pair node optionInProof hMap_27 → ℝ) (b : B) :
    IsBounded (posNode pos t b) :=
  (((Set.toFinite _).image _).union ((Set.toFinite _).image _)).isBounded

private theorem posEqPair [DecidableEq B] (t : Pair node optionInProof hMap_27 → ℝ) (b : B) (θ : ℝ) :
    valueEqZero_7 (pos '' {a | node a = b}) θ - ∑ j with node (Pair.submatrixEqMul j) = b, t j * Pair.charpolyIdentity pos j k x θ ≤
      valueEqZero_7 (posNode pos t b) θ := by
  rw [(h.top b).posEqCosSin (Set.toFinite _)]
  have hkbImpl : node (k b θ) = b := (h.top b).mem θ
  rcases hc : optionInProof (k b θ) with _ | i
  · rw [Finset.sum_eq_zero fun j hj => ?_, sub_zero]
    · exact SinCosTheory.cosSinBound (isBoundedPosNode t b)
        (Set.mem_union_left _ ⟨k b θ, ⟨hkbImpl, hc⟩, rfl⟩) θ
    · rw [h.charpolyIdentityEqZero (Finset.mem_filter.1 hj).2 fun hi => absurd (hc.symm.trans hi) (by simp),
        mul_zero]
  · rw [Finset.sum_eq_single_of_mem
      (s := univ.filter fun j : Pair node optionInProof hMap_27 => node j.submatrixEqMul = b) (h.pairNode hc)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hkbImpl⟩) fun j hj hNeInProof => ?_]
    · have hy := SinCosTheory.cosSinBound (isBoundedPosNode (pos := pos) t b)
        (Set.mem_union_right _ ⟨h.pairNode hc, hkbImpl, rfl⟩) θ
      rw [h.pairNodeEqCosSin hc]
      simp only [Pair.submatrixEqMul, Pair.nodeInProof, pairNode, AffineMap.lineMap_apply_module,
        SinCosTheory.cosSinIdentity_3, SinCosTheory.cosSinIdentity_4] at hy ⊢
      linarith
    · rw [h.charpolyIdentityEqZero (Finset.mem_filter.1 hj).2 fun hi' e => hNeInProof (e.trans
        (Subtype.ext (by simp [pairNode, Option.some.inj (hi'.symm.trans hc)]))), mul_zero]

theorem natDegreeNeEval [DecidableEq B] (t : Pair node optionInProof hMap_27 → ℝ) (b : B) :
    sinInProof (pos '' {a | node a = b}) - ∑ j with node (Pair.submatrixEqMul j) = b, t j * Pair.expBound pos j k x ≤
      sinInProof (posNode pos t b) := by
  set s := univ.filter fun j : Pair node optionInProof hMap_27 => node j.submatrixEqMul = b
  have hI : ∀ j ∈ s, IntervalIntegrable (fun θ => t j * Pair.charpolyIdentity pos j k x θ) volume 0
      (2 * Real.pi) := fun j _ => (h.intervalIntegrableCharpolyIdentity j).const_mul (t j)
  have hS := IntervalIntegrable.sum s hI
  rw [Finset.sum_fn] at hS
  have hK := (continuousInProof_3 ((Set.toFinite {a | node a = b}).image pos).isBounded
    ).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have key := intervalIntegral.integral_mono_on Real.two_pi_pos.le (hK.sub hS)
    ((continuousInProof_3 (isBoundedPosNode t b)).intervalIntegrable _ _)
    fun θ _ => h.posEqPair t b θ
  rw [intervalIntegral.integral_sub hK hS, intervalIntegral.integral_finsetSum hI] at key
  simp only [intervalIntegral.integral_const_mul] at key
  unfold sinInProof Pair.expBound
  simp only [← mul_div_assoc, ← Finset.sum_div]
  linarith

end NodePosTopNodeData

end ArithmeticProofFramework.FlatRealization.TwoPiPosIsBoundedTheory
