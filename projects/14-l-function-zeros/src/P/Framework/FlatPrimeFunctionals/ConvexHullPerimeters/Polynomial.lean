module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ReduceOrder
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.Restrict
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.PosBound
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.HequivCondition

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

def zModGtAdd (y : V → EuclideanPlane) : Set EuclideanPlane := convexHull ℝ (Set.range y)

def subsetConvexHull (y : V → EuclideanPlane) (v : V) : zModGtAdd y := ⟨y v, subset_convexHull ℝ _ ⟨v, rfl⟩⟩

def IsCompactConvexCondition (R : Set EuclideanPlane) (K : B → Set EuclideanPlane) : Prop :=
  ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b) ∧ K b ⊆ R

def IntegralIdentityLogCondition (F : Flat) {R : Set EuclideanPlane} {G : ℝ} (K : B → Set EuclideanPlane) (ψ : FamNodeData R B G) : Prop :=
  ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id ∧
    ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), (∀ a, (pos a : EuclideanPlane) ∈ K b) →
      ψ.I b pos ≤ sinInProof (K b)

def polynomialInProof_2 (F : Flat) (T : FamImpl B Z W V X) (y : V → EuclideanPlane) (K : B → Set EuclideanPlane) : ℝ :=
  sInf {r | ∃ ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y), IntegralIdentityLogCondition F K ψ ∧ r = ψ.val T (subsetConvexHull y)}

variable (F : Flat) {T : FamImpl B Z W V X} {y : V → EuclideanPlane}

theorem convexHullGt {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) {ψ : FamNodeData R B G}
    (h : ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id)
    {node : A → B} (hn : Function.Surjective node) (pos : A → R)
    (hI : ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ sinInProof (reduceOrder node (Subtype.val ∘ pos) b)) :
    IntegralIdentityLogCondition F (fun b => convexHull ℝ (reduceOrder node (Subtype.val ∘ pos) b)) ψ := by
  refine ⟨h, ?_⟩
  intro b A' _ _ q hq
  obtain ⟨a₀, ha₀⟩ := hn b
  have : Nonempty {a // node a = b} := ⟨⟨a₀, ha₀⟩⟩
  have hfin : (reduceOrder node (Subtype.val ∘ pos) b).Finite := (Set.toFinite _).image _
  have h1 := PosIsBoundedTheory.posBound_6 hG h b (hfin.isCompact_convexHull ℝ).isBounded q hq
    (fun a : {a // node a = b} => pos a) fun a => subset_convexHull ℝ _ ⟨a.1, a.2, rfl⟩
  have e : Set.range (Subtype.val ∘ fun a : {a // node a = b} => pos a) =
      reduceOrder node (Subtype.val ∘ pos) b := by
    rw [reduceOrder, Set.image_eq_range]; rfl
  rw [e, convexHullIdentity hfin.isBounded] at h1
  rw [convexHullIdentity hfin.isBounded]
  linarith [hI b]

theorem IntegralIdentityLogCondition.subtypeGt {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) {K : B → Set EuclideanPlane} {ψ : FamNodeData R B G}
    (h : IntegralIdentityLogCondition F K ψ) (h0 : T ≠ 0) (y : V → R) (node : A → B) (pos : A → R)
    (hp : ∀ a, (pos a : EuclideanPlane) ∈ K (node a)) :
    NodePolynomialCondition F.toTensorValuation T (Subtype.val ∘ y) node (Subtype.val ∘ pos) (ψ.val T y)
      fun b => sinInProof (K b) := by
  intro M _ ArithmeticActionDenCondition u θ hNeInProof
  have e := h.1 ((T.famSetoidMembership node ArithmeticActionDenCondition).fderivEqMul u θ) (Sum.elim y pos)
  rw [Function.id_comp, Sum.comp_elim] at e
  rw [← e]
  refine (ψ.famBound _ _ u θ).trans ?_
  rw [ψ.nodeIdentity hG h0 y node pos ArithmeticActionDenCondition fun b => PosIsBoundedTheory.piFinsetEqEmptyNotNonemptyIffEq hNeInProof b]
  gcongr with b
  exact h.2 b _ _ fun a => by obtain ⟨a, rfl⟩ := a; exact hp a

private theorem IntegralIdentityLogCondition.mono {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) {K K' : B → Set EuclideanPlane} {ψ : FamNodeData R B G}
    (h : IntegralIdentityLogCondition F K ψ) (hK : IsCompactConvexCondition R K) (hK' : IsCompactConvexCondition R K') (hKInclusion : ∀ b, K b ⊆ K' b) :
    IntegralIdentityLogCondition F K' ψ := by
  refine ⟨h.1, ?_⟩
  intro b A _ _ pos hp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S, hSneImpl, hSK, hS⟩ := subBound_15 (hK b).2.1.isBounded (hK b).1 hε
  have : Nonempty S := hSneImpl.to_subtype
  let q : S → R := fun s => ⟨s, (hK b).2.2.2 (hSK s.2)⟩
  have h1 := PosIsBoundedTheory.posBound_6 hG h.1 b (hK' b).2.1.isBounded pos hp q
    fun s => hKInclusion b (hSK s.2)
  have h2 := h.2 b S q fun s => hSK s.2
  have e : Set.range (Subtype.val ∘ q) = (S : Set EuclideanPlane) := by ext p; simp [q]
  rw [e] at h1
  linarith

private theorem sBound_18 {R : Set EuclideanPlane} {G : ℝ} (hG : 0 < G) (𝒰 : Ultrafilter ℕ)
    (Ψ : ℕ → FamNodeData R B G) (hΨ : ∀ i, (Ψ i).StrictDerivationCondition F.toTensorValuation Subtype.val id) {K : B → Set EuclideanPlane}
    (hI : ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → R),
      (∀ a, (pos a : EuclideanPlane) ∈ K b) → ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).I b pos ≤ sinInProof (K b) + ε)
    (y : V → R) {s : ℝ} (hs : ∀ ε > 0, ∀ᶠ i in (𝒰 : Filter ℕ), (Ψ i).val T y ≤ s + ε) :
    ∃ ψ : FamNodeData R B G, IntegralIdentityLogCondition F K ψ ∧ ψ.val T y ≤ s := by
  obtain ⟨ψ, hlim⟩ := FamNodeData.existsLimSig hG 𝒰 Ψ
  refine ⟨ψ, ⟨?_, ?_⟩, le_of_forall_pos_le_add fun ε hε => le_of_tendsto (hlim T y) (hs ε hε)⟩
  · intro V' X' _ _ _ T' y'
    exact tendsto_nhds_unique (hlim _ _) ((tendsto_congr fun i => hΨ i T' y').2 tendsto_const_nhds)
  · intro b A _ _ pos hp
    exact le_of_forall_pos_le_add fun ε hε =>
      le_of_tendsto ((hlim _ pos).div_const _) (hI b A pos hp ε hε)

private theorem addBound_258 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), 1 / ((i : ℝ) + 1) ≤ ε :=
  Nat.hyperfilter_le_atTop
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (eventually_le_nhds hε))

theorem polynomialBound_20 {K : B → Set EuclideanPlane} {ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y)} (h : IntegralIdentityLogCondition F K ψ) :
    polynomialInProof_2 F T y K ≤ ψ.val T (subsetConvexHull y) :=
  csInf_le ⟨0, by rintro _ ⟨ψ', -, rfl⟩; exact ψ'.valueNonneg_3 _ _⟩ ⟨ψ, h, rfl⟩

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
private theorem rangeNonemptyMonoGt [Nonempty V] : IsCompactConvexCondition (zModGtAdd y) fun _ : B => zModGtAdd y :=
  fun _ => ⟨(Set.range_nonempty y).mono (subset_convexHull ℝ _),
    (Set.finite_range y).isCompact_convexHull ℝ, convex_convexHull ℝ _, subset_rfl⟩

omit [DecidableEq V] in
private theorem notNonemptyIffSubsingleton (hy : 0 < Flat.Vleft y) : Nonempty V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Subsingleton.elim y fun _ => 0, vleftEqZero] at hy
    exact absurd hy (lt_irrefl 0)
  · exact hV

omit [DecidableEq V] in
private theorem subtypeLeFlat (pos : A → zModGtAdd y) : F.g (Subtype.val ∘ pos) ≤ Flat.Vleft y := by
  rw [PosIsBoundedTheory.rangeIdentity_20, vleftEqRange, ← convexHullIdentity (Set.finite_range y).isBounded]
  exact eqEmptyOrNonemptyValueNonnegLe (Set.range_subset_iff.2 fun a => (pos a).2)
    ((Set.finite_range y).isCompact_convexHull ℝ).isBounded

section
variable (h0 : T ≠ 0) (hy : 0 < Flat.Vleft y)
include h0 hy

private theorem subtypeLeNode (node : A → B) (pos : A → zModGtAdd y) {s : ℝ} {r : B → ℝ}
    (h : ∀ n : ℕ, NodePolynomialCondition F.toTensorValuation (T.finrankEqSubmodule n) y node (Subtype.val ∘ pos) (n * s) r) :
    ∃ ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y), ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id ∧
      ψ.val T (subsetConvexHull y) ≤ s ∧ ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have := notNonemptyIffSubsingleton hy
  exact nodeBound F.toTensorValuation Subtype.val hy (by intro V' _ _ p; exact subtypeLeFlat F p) h0
    (subsetConvexHull y) node pos s r h

private theorem existsFlatVleft {K : B → Set EuclideanPlane} (hK : IsCompactConvexCondition (zModGtAdd y) K) :
    ∃ ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y), IntegralIdentityLogCondition F K ψ := by
  choose c hc using fun b => (hK b).1
  let p : B → zModGtAdd y := fun b => ⟨c b, (hK b).2.2.2 (hc b)⟩
  obtain ⟨C, -, hC⟩ := PosIsBoundedTheory.existsNode F.toTensorValuation T y c
  obtain ⟨ψ, hψ, -, hI⟩ := subtypeLeNode F h0 hy id p (s := C) (r := 0) fun n => hC B id n
  refine ⟨ψ, hψ, ?_⟩
  intro b A _ _ pos hq
  have : Nonempty {a // id a = b} := ⟨⟨b, rfl⟩⟩
  have h3 := hI b
  simp only [Pi.zero_apply] at h3
  linarith [PosIsBoundedTheory.posBound_6 hy hψ b (hK b).2.1.isBounded pos hq
    (fun a : {a // id a = b} => p a) fun a => by obtain ⟨a, rfl⟩ := a; exact hc a,
    valueNonneg_37 (Set.finite_range (Subtype.val ∘ fun a : {a // id a = b} => p a)).isBounded]

theorem existsMatrixIsUnit {K : B → Set EuclideanPlane} (hK : IsCompactConvexCondition (zModGtAdd y) K) :
    ∃ ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y), IntegralIdentityLogCondition F K ψ ∧ ψ.val T (subsetConvexHull y) = polynomialInProof_2 F T y K := by
  obtain ⟨matrixInProof_953, hEvalEqZero_2⟩ := existsFlatVleft F h0 hy hK
  choose t ht hlt using fun i : ℕ => exists_lt_of_csInf_lt
    (s := {r | ∃ ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y), IntegralIdentityLogCondition F K ψ ∧ r = ψ.val T (subsetConvexHull y)})
    ⟨_, matrixInProof_953, hEvalEqZero_2, rfl⟩
    (lt_add_of_pos_right (polynomialInProof_2 F T y K) (Nat.one_div_pos_of_nat (n := i)))
  simp only [Set.mem_setOf_eq] at ht
  choose Ψ hA he using ht
  obtain ⟨ψ, hψ, hle⟩ := sBound_18 F hy (hyperfilter ℕ) Ψ (fun i => (hA i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      exact .of_forall fun i => ((hA i).2 b A pos hp).trans (le_add_of_nonneg_right hε.le))
    (subsetConvexHull y) (s := polynomialInProof_2 F T y K) fun ε hε =>
      (addBound_258 hε).mono fun i hi => by linarith [hlt i, he i]
  exact ⟨ψ, hψ, le_antisymm hle (polynomialBound_20 F hψ)⟩

theorem polynomialBound_12 {K K' : B → Set EuclideanPlane} (hK : IsCompactConvexCondition (zModGtAdd y) K) (hK' : IsCompactConvexCondition (zModGtAdd y) K')
    (h : ∀ b, K b ⊆ K' b) : polynomialInProof_2 F T y K' ≤ polynomialInProof_2 F T y K := by
  obtain ⟨ψ, hψ, e⟩ := existsMatrixIsUnit F h0 hy hK
  exact (polynomialBound_20 F (hψ.mono F hy hK hK' h)).trans_eq e

theorem polynomialDistinct_2 {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
    (T.finrankEqSubmodule ν).fderivEqMul u θ ≠ 0 ∧
    ν * (polynomialInProof_2 F T y (fun _ => zModGtAdd y) - ε) ≤ F.val (labelledTensor ((T.finrankEqSubmodule ν).fderivEqMul u θ) y) := by
  have := notNonemptyIffSubsingleton hy
  by_contra hNeInProof
  push_neg at hNeInProof
  have hReduceOrderEqRange : ∀ b, reduceOrder Prod.fst (Subtype.val ∘ fun p : B × V => subsetConvexHull y p.2) b =
      Set.range y := by
    intro b; ext q; simp [reduceOrder, subsetConvexHull]
  obtain ⟨ψ, hψ, hvalImpl, hI⟩ := subtypeLeNode F h0 hy Prod.fst (fun p : B × V => subsetConvexHull y p.2)
    (r := fun _ => Flat.Vleft y) fun n => PosIsBoundedTheory.nodeGtG F.toTensorValuation y _ _
      (by
        rw [PosIsBoundedTheory.rangeIdentity_20, vleftEqRange]
        refine eqEmptyOrNonemptyValueNonnegLe ?_ (Set.finite_range y).isBounded
        rintro _ ⟨v | p, rfl⟩
        exacts [⟨v, rfl⟩, ⟨p.2, rfl⟩])
      (PosIsBoundedTheory.polynomialLeMul F.toTensorValuation y (fun ν hν u θ hθ hc => (hNeInProof ν hν u θ hθ hc).le) n)
  have hadm := convexHullGt F hy hψ Prod.fst_surjective (fun p : B × V => subsetConvexHull y p.2)
    fun b => (hI b).trans_eq (by rw [hReduceOrderEqRange, vleftEqRange])
  simp only [hReduceOrderEqRange] at hadm
  linarith [(polynomialBound_20 F hadm : polynomialInProof_2 F T y (fun _ => zModGtAdd y) ≤ _)]

private theorem polynomialLeSum_3 {L : B → Set EuclideanPlane} (hL : IsCompactConvexCondition (zModGtAdd y) L)
    (subringInProof_43 : ℕ → B → Set EuclideanPlane) (hKs : ∀ i, IsCompactConvexCondition (zModGtAdd y) (subringInProof_43 i)) (hsub : ∀ i b, subringInProof_43 i b ⊆ L b)
    {s m : ℝ} (hs : ∀ i : ℕ, polynomialInProof_2 F T y (subringInProof_43 i) ≤ s + 1 / ((i : ℝ) + 1))
    (hm : ∀ i : ℕ, ∑ b, sinInProof (subringInProof_43 i b) ≤ m + 1 / ((i : ℝ) + 1)) :
    ∃ K, IsCompactConvexCondition (zModGtAdd y) K ∧ (∀ b, K b ⊆ L b) ∧ polynomialInProof_2 F T y K ≤ s ∧ ∑ b, sinInProof (K b) ≤ m := by
  choose K hK valuationAlgebraMap_5 using fun b => PosIsBoundedTheory.isCompactGtFilter (hyperfilter ℕ) (hL b).2.1
    (fun i => subringInProof_43 i b) fun i => (hKs i b).imp_right (And.imp_right (And.imp_right fun _ => hsub i b))
  have hallImpl := fun δ (hδ : (0 : ℝ) < δ) => Filter.eventually_all.2 fun b => valuationAlgebraMap_5 b δ hδ
  choose hSmulDefIdentity hψs incInProof_2 using fun i => existsMatrixIsUnit F h0 hy (hKs i)
  obtain ⟨ψ, hψ, hle⟩ := sBound_18 F hy (hyperfilter ℕ) hSmulDefIdentity (fun i => (hψs i).1) (K := K)
    (by
      intro b A _ _ pos hp ε hε
      obtain ⟨δ, hValueNonneg, hMvPolynomialEqMul⟩ := exists_pos_mul_lt hε (Real.pi + Fintype.card A)
      filter_upwards [hallImpl δ hValueNonneg] with i hi
      choose q hq hDLtQ using fun a => (hi b).1 _ (hp a)
      let q' : A → zModGtAdd y := fun a => ⟨q a, (hKs i b).2.2.2 (hq a)⟩
      have h1 := PosIsBoundedTheory.posBound_7 hy (hψs i).1 b pos q' hDLtQ
      have h2 := (hψs i).2 b A q' hq
      linarith [addBound_43 (hK b).2.1.isBounded hValueNonneg.le (hi b).2])
    (subsetConvexHull y) (s := s) fun ε hε => (addBound_258 hε).mono fun i hi => by
      rw [incInProof_2 i]; linarith [hs i]
  refine ⟨K, fun b => (hK b).imp_right (And.imp_right (And.imp_right (·.trans (hL b).2.2.2))),
    fun b => (hK b).2.2.2, (polynomialBound_20 F hψ).trans hle, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨δ, hValueNonneg, e⟩ := exists_pos_mul_lt hε (1 + Fintype.card B * Real.pi)
  obtain ⟨i, hi, hn⟩ := ((addBound_258 hValueNonneg).and (hallImpl δ hValueNonneg)).exists
  have := sum_le_sum fun b (_ : b ∈ univ) =>
    addBound_43 (hKs i b).2.1.isBounded hValueNonneg.le (hn b).1
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  linarith [hm i]

private theorem sumBound_104 : ∃ K : B → Set EuclideanPlane, IsCompactConvexCondition (zModGtAdd y) K ∧
    polynomialInProof_2 F T y K ≤ polynomialInProof_2 F T y (fun _ => zModGtAdd y) ∧ ∀ K' : B → Set EuclideanPlane, IsCompactConvexCondition (zModGtAdd y) K' →
      polynomialInProof_2 F T y K' ≤ polynomialInProof_2 F T y (fun _ => zModGtAdd y) → ∑ b, sinInProof (K b) ≤ ∑ b, sinInProof (K' b) := by
  have := notNonemptyIffSubsingleton hy
  let S := {t | ∃ K' : B → Set EuclideanPlane, IsCompactConvexCondition (zModGtAdd y) K' ∧
    polynomialInProof_2 F T y K' ≤ polynomialInProof_2 F T y (fun _ => zModGtAdd y) ∧ t = ∑ b, sinInProof (K' b)}
  have hbdd : BddBelow S := ⟨0, by
    rintro _ ⟨K', hK', -, rfl⟩
    exact sum_nonneg fun b _ => valueNonneg_37 (hK' b).2.1.isBounded⟩
  choose t ht hlt using fun i : ℕ => exists_lt_of_csInf_lt (s := S)
    ⟨_, _, rangeNonemptyMonoGt, le_rfl, rfl⟩ (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := i)))
  choose subringInProof_43 hKs hΦ he using ht
  obtain ⟨K, hK, -, hAdjoinBoundIdentity, hExpBound_11⟩ := polynomialLeSum_3 F h0 hy rangeNonemptyMonoGt subringInProof_43 hKs
    (fun i b => (hKs i b).2.2.2)
    (fun i => (hΦ i).trans (le_add_of_nonneg_right Nat.one_div_pos_of_nat.le))
    fun i => (he i).ge.trans (hlt i).le
  exact ⟨K, hK, hAdjoinBoundIdentity, fun K' hK' latticeInProof_18 => hExpBound_11.trans (csInf_le hbdd ⟨K', hK', latticeInProof_18, rfl⟩)⟩

theorem polynomialBound_18 : ∃ K : B → Set EuclideanPlane, IsCompactConvexCondition (zModGtAdd y) K ∧
    polynomialInProof_2 F T y K = polynomialInProof_2 F T y (fun _ => zModGtAdd y) ∧ ∀ δ > 0, ∃ θ > 0, ∀ K' : B → Set EuclideanPlane,
      IsCompactConvexCondition (zModGtAdd y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (sinInProof (K b) - sinInProof (K' b)) →
      polynomialInProof_2 F T y K + θ ≤ polynomialInProof_2 F T y K' := by
  have := notNonemptyIffSubsingleton hy
  obtain ⟨K, hK, hAdjoinBoundIdentity, hIsLeastSubsetS⟩ := sumBound_104 F h0 hy
  refine ⟨K, hK, le_antisymm hAdjoinBoundIdentity (polynomialBound_12 F h0 hy hK rangeNonemptyMonoGt fun b => (hK b).2.2.2),
    fun δ hδ => ?_⟩
  by_contra hno
  push_neg at hno
  choose subringInProof_43 hKs hsub hTotalDegreeLeS hΦs using fun i : ℕ => hno _ (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨K'', hAlgebraMapIdentity_48, -, hHrHv, hHmIdentity⟩ := polynomialLeSum_3 F h0 hy hK subringInProof_43 hKs hsub
    (m := ∑ b, sinInProof (K b) - δ) (fun i => (hΦs i).le) fun i => by
      have := hTotalDegreeLeS i
      rw [sum_sub_distrib] at this
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := i)]
  linarith [hIsLeastSubsetS K'' hAlgebraMapIdentity_48 (hHrHv.trans hAdjoinBoundIdentity)]

private theorem posLeAdd {K P : B → Set EuclideanPlane} (hK : IsCompactConvexCondition (zModGtAdd y) K) {c : B → EuclideanPlane}
    (hc : ∀ b, c b ∈ K b) {C τ η : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      NodePolynomialCondition F.toTensorValuation (T.finrankEqSubmodule n) y node (c ∘ node) (n * C) 0) (inlInProof_57 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hη : 0 < η) (hP : ∀ b, Bornology.IsBounded (P b))
    (hKP : ∀ b, PosIsBoundedTheory.restrictImpl_2 (c b) τ '' K b ⊆ P b) :
    ∃ ψ : FamNodeData (zModGtAdd y) B (Flat.Vleft y), ψ.StrictDerivationCondition F.toTensorValuation Subtype.val id ∧
      ψ.val T (subsetConvexHull y) ≤ (1 - τ) * polynomialInProof_2 F T y K + τ * C ∧
      ∀ (b : B) (A : Type) [Fintype A] [DecidableEq A] (pos : A → zModGtAdd y),
        (∀ a, (pos a : EuclideanPlane) ∈ P b) → ψ.I b pos ≤ sinInProof (P b) + η := by
  classical
  obtain ⟨matrixInProof_953, hEvalEqZero_2, e₀⟩ := existsMatrixIsUnit F h0 hy hK
  choose S hSneImpl hSK hSV using fun b => subBound_15 (hK b).2.1.isBounded (hK b).1 hη
  have hm : ∀ a : Σ b, S b, (a.2 : EuclideanPlane) ∈ K a.1 := fun a => hSK a.1 a.2.2
  have hr : ∀ b, K b ⊆ zModGtAdd y := fun b => (hK b).2.2.2
  let p : (Σ b, S b) → zModGtAdd y := fun a => ⟨PosIsBoundedTheory.restrictImpl_2 (c a.1) τ a.2,
    convex_convexHull ℝ _ (hr _ (hm a)) (hr _ (hc a.1)) (by linarith) inlInProof_57 (by ring)⟩
  obtain ⟨ψ, hψ, hvalImpl, hI⟩ := subtypeLeNode F h0 hy Sigma.fst p
    (s := (1 - τ) * polynomialInProof_2 F T y K + τ * C) (r := fun b => (1 - τ) * sinInProof (K b)) fun n => by
      intro M _ ArithmeticActionDenCondition u θ hNeInProof
      have h3 := PosIsBoundedTheory.nodeGtAdd (hEvalEqZero_2.subtypeGt F hy (PosIsBoundedTheory.valueNeZero_8 h0 n)
        (subsetConvexHull y) Sigma.fst (fun a => ⟨a.2, hr _ (hm a)⟩) hm) (hC _ Sigma.fst n) inlInProof_57 hτ1
        M ArithmeticActionDenCondition u θ hNeInProof
      simp only [matrixInProof_953.pow, e₀, Pi.zero_apply, mul_zero, add_zero] at h3
      exact h3.trans_eq (by ring)
  refine ⟨ψ, hψ, hvalImpl, ?_⟩
  intro b A _ _ q hq
  obtain ⟨s₀, hs₀⟩ := hSneImpl b
  have : Nonempty {a : Σ b, S b // a.1 = b} := ⟨⟨⟨b, s₀, hs₀⟩, rfl⟩⟩
  have h1 := PosIsBoundedTheory.posBound_6 hy hψ b (hP b) q hq
    (fun a : {a : Σ b, S b // a.1 = b} => p a) fun a => by
      obtain ⟨⟨b', s, hs⟩, rfl⟩ := a
      exact hKP b' ⟨s, hSK b' hs, rfl⟩
  have h3 := eqEmptyOrNonemptyValueNonnegLe (K := PosIsBoundedTheory.restrictImpl_2 (c b) τ '' (S b : Set EuclideanPlane)) (by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨⟨b, s, hs⟩, rfl⟩, rfl⟩)
    (Set.finite_range (Subtype.val ∘ fun a : {a : Σ b, S b // a.1 = b} => p a)).isBounded
  rw [PosIsBoundedTheory.restrictEqMul (S b).finite_toSet.isBounded (Finset.coe_nonempty.2 (hSneImpl b)) _ hτ1]
    at h3
  nlinarith [mul_le_mul_of_nonneg_left (hSV b) (sub_nonneg.2 hτ1), hI b, mul_nonneg inlInProof_57 hη.le]

private theorem polynomialBound_24 {K P : B → Set EuclideanPlane} (hK : IsCompactConvexCondition (zModGtAdd y) K) {c : B → EuclideanPlane}
    (hc : ∀ b, c b ∈ K b) {C τ : ℝ}
    (hC : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      NodePolynomialCondition F.toTensorValuation (T.finrankEqSubmodule n) y node (c ∘ node) (n * C) 0) (inlInProof_57 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hP : ∀ b, Bornology.IsBounded (P b)) (hKP : ∀ b, PosIsBoundedTheory.restrictImpl_2 (c b) τ '' K b ⊆ P b) :
    polynomialInProof_2 F T y P ≤ (1 - τ) * polynomialInProof_2 F T y K + τ * C := by
  choose Ψ hΨ hvalImpl hI using fun i : ℕ => posLeAdd F h0 hy hK hc hC inlInProof_57 hτ1
    (η := 1 / ((i : ℝ) + 1)) Nat.one_div_pos_of_nat hP hKP
  obtain ⟨ψ, hψ, hle⟩ := sBound_18 F hy (hyperfilter ℕ) Ψ hΨ (K := P)
    (by
      intro b A _ _ pos hp ε hε
      exact (addBound_258 hε).mono fun i hi => (hI i b A pos hp).trans (by linarith))
    (subsetConvexHull y) fun ε hε => .of_forall fun i => (hvalImpl i).trans (le_add_of_nonneg_right hε.le)
  exact (polynomialBound_20 F hψ).trans hle

theorem polynomialBound_21 {K : B → Set EuclideanPlane} (hK : IsCompactConvexCondition (zModGtAdd y) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : B → Finset EuclideanPlane, (∀ b, (S b).Nonempty ∧ (S b : Set EuclideanPlane) ⊆ K b) ∧
      polynomialInProof_2 F T y (fun b => convexHull ℝ (S b : Set EuclideanPlane)) ≤ polynomialInProof_2 F T y K + ε := by
  choose c hc aevalEqEvalEval using fun b =>
    PosIsBoundedTheory.restrictInclusion (hK b).1 (hK b).2.1 (hK b).2.2.1
  obtain ⟨C, hC0Impl, hC⟩ := PosIsBoundedTheory.existsNode F.toTensorValuation T y c
  have hValueNonneg_48 : 0 < C + ε := by linarith
  have inlInProof_57 : 0 < ε / (C + ε) := div_pos hε hValueNonneg_48
  have hτ1 : ε / (C + ε) ≤ 1 := (div_le_one hValueNonneg_48).2 (by linarith)
  choose S hSneImpl hSK hsub using fun b => aevalEqEvalEval b _ inlInProof_57 hτ1
  refine ⟨S, fun b => ⟨hSneImpl b, hSK b⟩, ?_⟩
  have h1 := polynomialBound_24 F h0 hy hK hc hC inlInProof_57.le hτ1
    (P := fun b => convexHull ℝ (S b : Set EuclideanPlane))
    (fun b => ((S b).finite_toSet.isCompact_convexHull ℝ).isBounded) hsub
  obtain ⟨ψ, -, e⟩ := existsMatrixIsUnit F h0 hy hK
  have mvPowerSeriesConstantCoeff_4 : 0 ≤ polynomialInProof_2 F T y K := e ▸ ψ.valueNonneg_3 _ _
  have mvPowerSeries_49 : ε / (C + ε) * C ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hValueNonneg_48]; nlinarith
  nlinarith [mul_nonneg inlInProof_57.le mvPowerSeriesConstantCoeff_4]
end

end ArithmeticProofFramework.FlatRealization
