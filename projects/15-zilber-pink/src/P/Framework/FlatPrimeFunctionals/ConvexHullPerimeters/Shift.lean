module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.Polynomial
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.SchemeAt

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {D : NodePosSigmaData B} {ε γ₀ G : ℝ} {R : Set EuclideanPlane}

def elimPos (D : NodePosSigmaData B) (t : D.J → ℝ) : OptionCarrier D → EuclideanPlane :=
  Sum.elim (fun a => D.pos a) fun j => D.filterInProof_3 j (t j)

theorem reduceOrderEqPosNode (t : D.J → ℝ) (b : B) : reduceOrder (elimNode D) (elimPos D t) b = D.posNode t b := by
  ext x
  simp [reduceOrder, elimPos, elimNode, NodePosSigmaData.posNode, NodePosSigmaData.nodeDist, Sum.exists, and_assoc]

theorem posNodeEqFlat (t : D.J → ℝ) (b : B) :
    sinInProof (D.posNode t b) = Flat.Vleft fun h : {h // elimNode D h = b} => elimPos D t h := by
  rw [vleftEqRange, ← reduceOrderEqPosNode, reduceOrder, Set.image_eq_range]
  rfl

theorem surjectiveElimNode (hD : D.ValuationCondition ε γ₀) (hγ : 0 < γ₀) :
    Function.Surjective (elimNode D) := by
  intro b
  obtain ⟨a, rfl⟩ := hD.gEqInl b
  cases h : D.optionInProof a with
  | none => exact ⟨.inl ⟨a, h⟩, rfl⟩
  | some i =>
    obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero (hγ.trans_le (hD.hLe_35 i)).ne'
    exact ⟨.inr j, (hD.hNodeIdentity _ _ (hD.hOptionIdentity j)).trans (by
      rw [hD.hNodeIdentity _ _ h, (mem_filter.1 hj).2])⟩

section mem
variable (hD : D.ValuationCondition ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.valuationIdentity_11 b ⊆ R)

include hR in
theorem posMemR (a : D.A) : D.pos a ∈ R :=
  hR _ ⟨a, rfl, rfl⟩

include hD hc hR in
theorem rMembership (j : D.J) : D.normEqCastGt j ∈ R :=
  convexHull_min (hR _) hc (hD.rMembership j)

include hD hc hR in
theorem elimPosMemR (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, elimPos D (fun j => t j) h ∈ R := by
  rintro (⟨a, -⟩ | j)
  · exact posMemR hR a
  · exact hc.lineMap_mem (posMemR hR _) (rMembership hD hc hR j) (t j).2

def elimPos_5 (t : D.J → Set.Icc (0 : ℝ) 1) (h : OptionCarrier D) : R :=
  ⟨elimPos D (fun j => t j) h, elimPosMemR hD hc hR t h⟩

def integralIdentityCoeffIdentity (ψ : FamNodeData R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // elimNode D h = b} => elimPos_5 hD hc hR t h) - sinInProof (D.posNode (fun j => t j) b)

end mem

def posNode_2 (D : NodePosSigmaData B) (t : D.J → ℝ) : ℝ := ∑ b, (sinInProof (D.valuationIdentity_11 b) - sinInProof (D.posNode t b))

def shift (D : NodePosSigmaData B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (elimPos D t h) (elimPos D t' h)

theorem continuousGtShift_2 (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finset_sum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact AffineMap.lineMap_continuous.comp (continuous_apply j)

theorem posNodeShift (t t' : D.J → ℝ) (b : B) :
    |sinInProof (D.posNode t b) - sinInProof (D.posNode t' b)| ≤ Real.pi * shift D t t' := by
  have hle (h) : dist (elimPos D t h) (elimPos D t' h) ≤ shift D t t' :=
    single_le_sum (fun _ _ => dist_nonneg) (mem_univ h)
  have h0 : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg
  rw [posNodeEqFlat, posNodeEqFlat, abs_sub_le_iff]
  constructor
  · linarith [vleftBound_2 _ _ h0 fun h : {h // elimNode D h = b} => hle h.1]
  · linarith [vleftBound_2 _ _ h0 fun h : {h // elimNode D h = b} =>
      (dist_comm _ _).trans_le (hle h.1)]

theorem posNodeGt (b : B) : Continuous fun t : D.J → ℝ => sinInProof (D.posNode t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun t => posNodeShift t t' b) ?_
  simpa [shift] using ((continuousGtShift_2 (D := D) t').tendsto t').const_mul Real.pi

theorem continuousPosNode : Continuous (posNode_2 D) := by
  unfold posNode_2
  exact continuous_finset_sum _ fun b _ => continuous_const.sub (posNodeGt b)

theorem posNodeLeSum (t : D.J → ℝ) : posNode_2 D t ≤ ∑ b, sinInProof (D.valuationIdentity_11 b) := by
  unfold posNode_2
  exact Finset.sum_le_sum fun b _ => sub_le_self _ (by rw [posNodeEqFlat]; exact vleftNonneg _)

variable (F : Flat) (hD : D.ValuationCondition ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.valuationIdentity_11 b ⊆ R)

theorem valueNonneg_65 (hγ : 0 < γ₀) {ψ : FamNodeData R B G} (hψ : ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ integralIdentityCoeffIdentity hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := surjectiveElimNode hD hγ b
  have : Nonempty {h // elimNode D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.posBound_3 (F := F.toTensorValuation.comapSubmodule Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // elimNode D h = b} => elimPos_5 hD hc hR t h)
  rw [TensorValuation.comapSubmoduleIdentity_18, Flat.vleftIdentity] at h1
  rw [integralIdentityCoeffIdentity, posNodeEqFlat]
  exact sub_nonneg.2 h1

theorem elimNodeBound (hG : 0 < G) {ψ : FamNodeData R B G} (hψ : ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // elimNode D h = b} => elimPos_5 hD hc hR t' h) ≤
      (ψ.I b fun h : {h // elimNode D h = b} => elimPos_5 hD hc hR t h) +
        shift D (fun j => t j) fun j => t' j := by
  have hm := ψ.posBound_2 hG (F := F.toTensorValuation.comapSubmodule Subtype.val) (fun T y => hψ T y) b
    (fun h : {h // elimNode D h = b} => elimPos_5 hD hc hR t h) (fun h => elimPos_5 hD hc hR t' h)
  simp only [TensorValuation.comapSubmoduleIdentity_4, F.d_eq_dist] at hm
  exact hm.trans (add_le_add le_rfl ((sum_subtype (univ.filter fun h => elimNode D h = b)
    (by simp) fun h => dist (elimPos D (fun j => t j) h) (elimPos D (fun j => t' j) h)).symm.trans_le
    (sum_le_univ_sum_of_nonneg fun _ => dist_nonneg)))

theorem addEqSym (hγ : 0 < γ₀) (hG : 0 < G) (T : FamImpl B Z W V X) (y : V → R) {κ e₀ η : ℝ}
    (hκ : 0 ≤ κ) (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : FamNodeData R B G),
      IntegralIdentityLogCondition F (fun b => convexHull ℝ (D.posNode (fun j => t j) b)) ψ →
        e₀ + κ * posNode_2 D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : FamNodeData R B G),
      ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id →
        e₀ - η + κ * posNode_2 D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, integralIdentityCoeffIdentity hD hc hR ψ t b := by
  by_contra hNeInProof
  push_neg at hNeInProof
  choose existsSubalgebraIsAlgebraic hSmulDefIdentity hψs hlt using hNeInProof
  set C := e₀ + κ * ∑ b, sinInProof (D.valuationIdentity_11 b) with hCdef
  have hexc n : 0 ≤ ∑ b, integralIdentityCoeffIdentity hD hc hR (hSmulDefIdentity n) (existsSubalgebraIsAlgebraic n) b :=
    sum_nonneg fun b _ => valueNonneg_65 F hD hc hR hγ (hψs n) (existsSubalgebraIsAlgebraic n) b
  have hbdImpl (n : ℕ) : (n : ℝ) * ∑ b, integralIdentityCoeffIdentity hD hc hR (hSmulDefIdentity n) (existsSubalgebraIsAlgebraic n) b < C := by
    linarith [hlt n, (hSmulDefIdentity n).valueNonneg_3 T y, hCdef,
      mul_le_mul_of_nonneg_left (posNodeLeSum (D := D) fun j => (existsSubalgebraIsAlgebraic n j : ℝ)) hκ]
  set 𝒰 := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ψ', hlim⟩ := FamNodeData.existsLimSig hG 𝒰 hSmulDefIdentity
  obtain ⟨t', -, htsImpl⟩ := isCompact_univ.ultrafilter_le_nhds (Ultrafilter.map existsSubalgebraIsAlgebraic 𝒰) (by simp)
  have hts' : Tendsto (fun n j => (existsSubalgebraIsAlgebraic n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp htsImpl
  have h0 : shift D (fun j => (t' j : ℝ)) (fun j => t' j) = 0 := by simp [shift]
  have evalIdentity b : reduceOrder (elimNode D) (Subtype.val ∘ elimPos_5 hD hc hR t') b = D.posNode (fun j => t' j) b :=
    reduceOrderEqPosNode _ b
  have hadm := convexHullGt F hG (fun T' y' => tendsto_nhds_unique
    ((hlim _ _).congr fun n => hψs n T' y') tendsto_const_nhds) (surjectiveElimNode hD hγ)
    (elimPos_5 hD hc hR t') fun b => by
    have hf : Tendsto (fun n => (hSmulDefIdentity n).I b fun a : {a // elimNode D a = b} => elimPos_5 hD hc hR t' a)
        𝒰 (𝓝 (ψ'.I b fun a : {a // elimNode D a = b} => elimPos_5 hD hc hR t' a)) :=
      (hlim (FamImpl.famInProof_18 b _) _).div_const _
    have hg := (((tendsto_const_div_atTop_nhds_zero_nat C).mono_left (Ultrafilter.of_le _)).add
      (((posNodeGt b).tendsto _).comp hts')).add
      (((continuousGtShift_2 (D := D) fun j => (t' j : ℝ)).tendsto _).comp hts')
    rw [h0, zero_add, add_zero, ← evalIdentity] at hg
    refine le_of_tendsto_of_tendsto hf hg
      (Eventually.mono (Ultrafilter.of_le _ (eventually_ge_atTop 1)) fun n hn => ?_)
    have h2 := (single_le_sum (fun b _ => valueNonneg_65 F hD hc hR hγ (hψs n) (existsSubalgebraIsAlgebraic n) b)
      (mem_univ b)).trans ((le_div_iff₀' (Nat.cast_pos.2 hn)).2 (hbdImpl n).le)
    rw [integralIdentityCoeffIdentity] at h2
    dsimp only [Function.comp_apply]
    linarith [elimNodeBound F hD hc hR hG (hψs n) (existsSubalgebraIsAlgebraic n) t' b]
  simp only [evalIdentity] at hadm
  have := le_of_tendsto_of_tendsto' (hlim T y)
    ((((continuousPosNode.tendsto _).comp hts').const_mul κ).const_add (e₀ - η)) fun n => by
    dsimp only [Function.comp_apply]
    linarith [hlt n, mul_nonneg n.cast_nonneg (hexc n)]
  linarith [h t' ψ' hadm]

end ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory
