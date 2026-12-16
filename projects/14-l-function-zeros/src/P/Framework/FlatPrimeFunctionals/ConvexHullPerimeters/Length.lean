module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ReduceOrder
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.RPosMemPointIsBoundedData
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.NodePair

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {B : Type} [Fintype B] [DecidableEq B]

structure NodePosSigmaData (B : Type) : Type 1 where
  A : Type
  C : Type
  J : Type
  [hSubsetIdentity_2 : Fintype A]
  [sigmaInProof_10 : DecidableEq A]
  [sigmaInProof_14 : Fintype C]
  [sigmaInProof_9 : DecidableEq C]
  [sigmaInProof_13 : Fintype J]
  [sigmaInProof_11 : DecidableEq J]
  node : A → B
  pos : A → EuclideanPlane
  optionInProof : A → Option C
  hMap_27 : C → B
  submatrixEqMul : J → A
  hMap_45 : J → C
  normEqCastGt : J → EuclideanPlane
  γ : J → ℝ
  pt : B → Bool

attribute [instance] NodePosSigmaData.hSubsetIdentity_2 NodePosSigmaData.sigmaInProof_10 NodePosSigmaData.sigmaInProof_14 NodePosSigmaData.sigmaInProof_9 NodePosSigmaData.sigmaInProof_13 NodePosSigmaData.sigmaInProof_11

namespace NodePosSigmaData
variable (D : NodePosSigmaData B)

def valuationIdentity_11 (b : B) : Set EuclideanPlane := reduceOrder D.node D.pos b
def nodeDist (j : D.J) : B := D.node (D.submatrixEqMul j)
def lengthInProof (j : D.J) : ℝ := dist (D.pos (D.submatrixEqMul j)) (D.normEqCastGt j)
def filterAffineMap (i : D.C) : ℝ := ∑ j with D.hMap_45 j = i, D.γ j
def filterInProof_3 (j : D.J) (t : ℝ) : EuclideanPlane := AffineMap.lineMap (D.pos (D.submatrixEqMul j)) (D.normEqCastGt j) t
def posNode (t : D.J → ℝ) (b : B) : Set EuclideanPlane :=
  D.pos '' {a | D.node a = b ∧ D.optionInProof a = none} ∪ (fun j => D.filterInProof_3 j (t j)) '' {j | D.nodeDist j = b}
def sumMemSubmodule_2 (i : D.C) : Set EuclideanPlane :=
  D.pos '' {a | D.node a = D.hMap_27 i ∧ D.optionInProof a ≠ some i} ∪ D.normEqCastGt '' {j | D.hMap_45 j = i}
def NodeCondition (a : D.A) : Prop := D.optionInProof a ≠ none ∨ D.pt (D.node a) = true

structure ValuationCondition (ε γ₀ : ℝ) : Prop where
  gEqInl : Function.Surjective D.node
  hNodeIdentity : ∀ a i, D.optionInProof a = some i → D.node a = D.hMap_27 i
  hOptionIdentity : ∀ j, D.optionInProof (D.submatrixEqMul j) = some (D.hMap_45 j)
  hFalseIdentity : ∀ i, D.pt (D.hMap_27 i) = false
  onePointIdentity_7 : ∀ b, D.pt b = true → sinInProof (D.valuationIdentity_11 b) = 0
  rMembership : ∀ j, D.normEqCastGt j ∈ convexHull ℝ (D.valuationIdentity_11 (D.nodeDist j))
  valuePos_39 : ∀ j, 0 < D.lengthInProof j
  hValueNonneg_12 : ∀ j, 0 ≤ D.γ j
  hLe_35 : ∀ i, γ₀ ≤ D.filterAffineMap i
  lin : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) → ∀ b,
    sinInProof (D.valuationIdentity_11 b) - ∑ j with D.nodeDist j = b, t j * D.γ j ≤ sinInProof (D.posNode t b)
  rem : ∀ i, sinInProof (D.sumMemSubmodule_2 i) ≤ sinInProof (D.valuationIdentity_11 (D.hMap_27 i)) - D.filterAffineMap i
  small : ∑ i, sinInProof (D.pos '' {a | D.optionInProof a = some i}) ≤ ε
  subalgebraInProof_35 : ∀ b, (∃ a, D.node a = b ∧ D.NodeCondition a) ∧
    sinInProof (D.valuationIdentity_11 b) - ε ≤ sinInProof (D.pos '' {a | D.node a = b ∧ D.NodeCondition a})

end NodePosSigmaData

section sigmaInProof_12
open TwoPiPosIsBoundedTheory
variable {K : B → Set EuclideanPlane} {ε r γ₀ : ℝ} {P : B → Finset EuclideanPlane}

private theorem metricIff (hC : RPosMemPointIsBoundedData K ε P r γ₀) (V : B → Finset EuclideanPlane) :
    ∃ optionInProof : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, optionInProof a = some i ↔ a.1 = i.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i.2 : EuclideanPlane) r := by
  classical
  have uniq : ∀ (a : Σ b, V b) (i i' : Σ b, P b),
      a.1 = i.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i.2 : EuclideanPlane) r →
      a.1 = i'.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i'.2 : EuclideanPlane) r → i = i' := by
    rintro ⟨b, v⟩ ⟨c, p, hp⟩ ⟨c', q, hq⟩ ⟨rfl, h⟩ ⟨rfl, h'⟩
    rw [Metric.mem_ball] at h h'
    by_contra hNeInProof
    have hpq : p ≠ q := fun e => hNeInProof (by subst e; rfl)
    linarith [hC.matrixInProof_15 _ p hp q hq hpq, dist_triangle_left p q (v : EuclideanPlane)]
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i.2 : EuclideanPlane) r
    then some h.choose else none, fun a i => ?_⟩
  dsimp only
  by_cases h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : EuclideanPlane) ∈ Metric.ball (i.2 : EuclideanPlane) r
  · rw [dif_pos h, Option.some_inj]
    exact ⟨fun e => (by subst e; exact h.choose_spec), fun hi => uniq a _ _ h.choose_spec hi⟩
  · rw [dif_neg h]
    exact ⟨fun e => (nomatch e), fun hi => (h ⟨i, hi⟩).elim⟩

private theorem jLeFinrank (hC : RPosMemPointIsBoundedData K ε P r γ₀) (hε : 0 < ε)
    (hK : ∀ b, Bornology.IsBounded (K b)) (V : B → Finset EuclideanPlane) (hNeInProof : ∀ b, (V b).Nonempty)
    (hIntermediateFieldIdentity : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set EuclideanPlane) ⊆ K b)
    (sinInProof_4 : ∀ b, sinInProof (K b) - γ₀ ≤ sinInProof (V b))
    (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : NodePosSigmaData B, D.ValuationCondition ε γ₀ ∧ ∀ b, D.valuationIdentity_11 b = V b := by
  classical
  obtain ⟨optionInProof, hcap⟩ := metricIff hC V
  let pos : (Σ b, V b) → EuclideanPlane := fun a => a.2
  have isLeftInProof_7 : ∀ b, pos '' {a | a.1 = b} = V b := fun b => by
    ext q
    refine ⟨?_, fun hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩⟩
    rintro ⟨⟨c, v, hvImpl⟩, rfl, rfl⟩
    exact hvImpl
  have hbdImpl : ∀ T, Bornology.IsBounded (pos '' T) := fun T => ((Set.toFinite T).image _).isBounded
  have elimNode : ∀ b, {a : Σ b, V b | a.1 = b}.Nonempty := fun b =>
    let ⟨v, hvImpl⟩ := hNeInProof b; ⟨⟨b, v, hvImpl⟩, rfl⟩
  have hRangeInclusion : ∀ b, ∀ p (hp : p ∈ P b), optionInProof ⟨b, p, hIntermediateFieldIdentity b hp⟩ ≠ none := fun b p hp => by
    rw [(hcap _ ⟨b, p, hp⟩).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩]
    exact Option.some_ne_none _
  have hSigmaIdentity_2 : ∀ i : Σ b, P b, (heightOneSpectrumValuation_9 Sigma.fst optionInProof Sigma.fst i).Nonempty := fun i => by
    obtain ⟨q, hq, hqr⟩ := hout i.1 i.2 i.2.2
    exact ⟨⟨i.1, q, hq⟩, rfl, fun h => hqr ((hcap _ _).1 h).2⟩
  choose k hk using fun b => existsPos pos (Set.toFinite _) (elimNode b)
  choose x hx using fun i => existsPos pos (Set.toFinite _) (hSigmaIdentity_2 i)
  have hM : NodePosTopNodeData Sigma.fst pos optionInProof Sigma.fst k x :=
    ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  letI : Fintype (Pair (Sigma.fst : (Σ b, V b) → B) optionInProof Sigma.fst) :=
    @Fintype.ofFinite _ Pair.adjoinIntegralClosure
  refine ⟨{
      A := (Σ b, V b), C := (Σ b, P b), J := Pair (Sigma.fst : (Σ b, V b) → B) optionInProof Sigma.fst,
      node := Sigma.fst, pos := pos, optionInProof := optionInProof, hMap_27 := Sigma.fst, submatrixEqMul := Pair.submatrixEqMul,
      hMap_45 := Pair.linearIndependentInProof, normEqCastGt := fun j => pos j.nodeInProof, γ := fun j => j.expBound pos k x,
      pt := fun b => decide (K b).Subsingleton },
    ⟨fun b => elimNode b, fun a i h => ((hcap a i).1 h).1, fun j => j.linearIndependentIdentity_2, fun i =>
      decide_eq_false fun hs => Finset.ne_empty_of_mem i.2.2 (hC.point _ hs), fun b hb => ?_,
      fun j => subset_convexHull ℝ _ ⟨j.nodeInProof, j.nodeMembership.1.trans (hM.nodeEqLinearIndependent j).symm, rfl⟩, fun j => ?_,
      fun j => hM.logNonneg_5 j, fun i => ?_, fun t _ b => hM.natDegreeNeEval t b, fun i => ?_, ?_,
      fun b => ?_⟩, fun b => isLeftInProof_7 b⟩
  · obtain ⟨v, hvImpl⟩ := hNeInProof b
    dsimp only [NodePosSigmaData.valuationIdentity_11, reduceOrder]
    rw [isLeftInProof_7, ((of_decide_eq_true hb).anti (hVK b)).eq_singleton_of_mem hvImpl, valueEqZero_55]
  · refine dist_pos.2 fun he => j.nodeMembership.2 ((hcap _ _).2 ⟨j.nodeMembership.1, ?_⟩)
    rw [← show (j.submatrixEqMul.2 : EuclideanPlane) = j.nodeInProof.2 from he]
    exact ((hcap _ _).1 j.linearIndependentIdentity_2).2
  · dsimp only [NodePosSigmaData.filterAffineMap]
    rw [hM.pairEqExpBound i, isLeftInProof_7]
    refine le_trans ?_ (sub_le_sub_left (eqEmptyOrNonemptyValueNonnegLe ?_
      ((hK i.1).subset (Set.diff_subset (t := Metric.ball (i.2 : EuclideanPlane) r)))) _)
    · linarith [sinInProof_4 i.1, hC.completionIdentity i.1 i.2 i.2.2]
    · rintro _ ⟨⟨c, v, hvImpl⟩, ⟨rfl, hc⟩, rfl⟩
      exact ⟨hVK _ hvImpl, fun hb => hc ((hcap _ _).2 ⟨rfl, hb⟩)⟩
  · dsimp only [NodePosSigmaData.sumMemSubmodule_2, NodePosSigmaData.valuationIdentity_11, NodePosSigmaData.filterAffineMap, reduceOrder]
    rw [hM.pairEqExpBound i, sub_sub_cancel]
    refine (congrArg sinInProof (Set.union_eq_left.2 ?_)).le
    rintro _ ⟨j, rfl, rfl⟩
    exact ⟨j.nodeInProof, j.nodeMembership, rfl⟩
  · refine (Finset.sum_le_sum (g := fun _ => Real.pi * r) fun i _ => ?_).trans
      (le_of_eq_of_le ?_ hC.small)
    · refine (addBound_43 (Bornology.isBounded_singleton (x := (i.2 : EuclideanPlane))) hC.r_pos.le
        ?_).trans (by rw [valueEqZero_55, zero_add])
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_sum]
  · dsimp only [NodePosSigmaData.valuationIdentity_11, reduceOrder]
    rw [isLeftInProof_7]
    by_cases hs : (K b).Subsingleton
    · obtain ⟨a, ha⟩ := elimNode b
      obtain ⟨v, hvImpl⟩ := hNeInProof b
      refine ⟨⟨a, ha, Or.inr (decide_eq_true (by subst ha; exact hs))⟩, ?_⟩
      rw [(hs.anti (hVK b)).eq_singleton_of_mem hvImpl, valueEqZero_55]
      exact le_trans (by linarith) (valueNonneg_37 (hbdImpl _))
    · obtain ⟨⟨p, hp⟩, hfull⟩ := hC.full b hs
      refine ⟨⟨⟨b, p, hIntermediateFieldIdentity b hp⟩, rfl, Or.inl (hRangeInclusion b p hp)⟩,
        le_trans ?_ (eqEmptyOrNonemptyValueNonnegLe (K := P b) (fun q hq => ?_) (hbdImpl _))⟩
      · linarith [eqEmptyOrNonemptyValueNonnegLe (hVK b) (hK b)]
      · exact ⟨⟨b, q, hIntermediateFieldIdentity b hq⟩, ⟨rfl, Or.inl (hRangeInclusion b q hq)⟩, rfl⟩

end sigmaInProof_12

theorem valuationConditionSubsetValuation (K : B → Set EuclideanPlane)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset EuclideanPlane, (∀ b, (S b : Set EuclideanPlane) ⊆ K b) →
      ∃ D : NodePosSigmaData B, D.ValuationCondition ε γ₀ ∧ ∀ b, (S b : Set EuclideanPlane) ⊆ D.valuationIdentity_11 b ∧ D.valuationIdentity_11 b ⊆ K b := by
  classical
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := TwoPiPosIsBoundedTheory.existsHadmissibleSubBound K hK' hε
  refine ⟨γ₀, hC.hValuePos_13, fun S hS => ?_⟩
  choose V hNeInProof hSV hIntermediateFieldIdentity hVK sinInProof_4 hout using hC.subLeMetric hK' S hS
  obtain ⟨D, hD, hvImpl⟩ :=
    jLeFinrank hC hε (fun b => (hK b).2.1.isBounded) V hNeInProof hIntermediateFieldIdentity hVK sinInProof_4 hout
  exact ⟨D, hD, fun b => by rw [hvImpl]; exact ⟨Finset.coe_subset.2 (hSV b), hVK b⟩⟩

end ArithmeticProofFramework.FlatRealization
