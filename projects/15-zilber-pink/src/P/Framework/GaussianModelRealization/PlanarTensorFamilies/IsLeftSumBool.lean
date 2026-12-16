module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Isomorphic

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory
open Flat (Vleft)

def aevalMembership (L : Type) [DecidableEq L] : Finset (weierstrassCurveSubmodule L) := {.o, .z}

theorem aevalMembershipMembership {L : Type} [DecidableEq L] : weierstrassCurveSubmodule.o ∈ aevalMembership L := by
  simp [aevalMembership]

theorem PostCarrier_2.hLeVleft (H : PostCarrier_2) {h : ℝ} (hh : 0 ≤ h) (s : ℝ) :
    h ≤ Vleft fun v : aevalMembership H.L => H.surjectiveIffValuation h s v :=
  (distEqT hh).symm.le.trans
    (distLeVleft (fun v : aevalMembership H.L => H.surjectiveIffValuation h s v) ⟨.o, aevalMembershipMembership⟩ ⟨.z, by simp [aevalMembership]⟩)

theorem PostCarrier_2.vleftLeAdd_2 (H : PostCarrier_2) {h s R : ℝ} (hh : 0 ≤ h) (hs : h ≤ s) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Vleft (H.surjectiveIffValuation h s) ≤ s + Real.pi * R :=
  vleftLeAdd _ (hh.trans hs) hR fun v => by
    cases v with
    | o => exact .inl (by simpa [PostCarrier_2.surjectiveIffValuation] using hR)
    | z => exact .inr ⟨h, ⟨hh, hs⟩, rfl⟩
    | t => exact .inr ⟨s, ⟨hh.trans hs, le_rfl⟩, rfl⟩
    | hidImpl l => exact .inl (hd l)

namespace subringInProof_5
variable {H : PostCarrier_2} {K : Type} [Fintype K] {A B C : subringInProof_5 H K} (F : Flat) {h s G : ℝ}

abbrev ex (A : subringInProof_5 H K) (F : Flat) (h s G : ℝ) : ℝ := (A.recZMod h s).ex F G

theorem MeasureSubgroupEquivCondition.sumLeCard (hr : A.MeasureSubgroupEquivCondition B) (hG : 0 < G) : A.ex F h s G ≤ B.ex F h s G :=
  kroneckerMapTraceEnd.ZXCondition.sumLeCard F (hr.evalDistinct h s) hG

open Classical in
@[reducible] def aevalEqRange (A : subringInProof_5 H K) (p : A.O → A.Z → Prop) : subringInProof_5 H K :=
  { A with T := fun a b k x => if p a b then A.T a b k x else 0 }

theorem addBound_166 (A : subringInProof_5 H K) (α : A.O → ℕ) (β : A.Z → ℕ) (e : ℕ)
    (he : ∀ a b k x, A.T a b k x ≠ 0 → e ≤ α a + β b)
    (hG : 0 < G) : (A.aevalEqRange fun a b => α a + β b = e).ex F h s G ≤ A.ex F h s G := by
  let g : ∀ v, weierstrassCurveSubmodule.evalEqZero_3 A.O A.Z K H.X v → ℕ :=
    @weierstrassCurveSubmodule.rec _ (fun v => weierstrassCurveSubmodule.evalEqZero_3 A.O A.Z K H.X v → ℕ) α β (fun _ => 0) fun _ _ => 0
  have hg (x : ∀ v, weierstrassCurveSubmodule.evalEqZero_3 A.O A.Z K H.X v) : ∑ v, g v (x v) = α (x .o) + β (x .z) := by
    simp [g, weierstrassCurveSubmodule.sum_eq]
  have hd := sumIdentity_103 (A.recZMod h s) g e fun x hx => hg x ▸ he _ _ _ _ hx
  have hT : (fun x => if ∑ v, g v (x v) = e then (A.recZMod h s).T x else 0) =
      ((A.aevalEqRange fun a b => α a + β b = e).recZMod h s).T := by
    funext x
    simp only [hg]
    split_ifs <;> rfl
  rw [hT] at hd
  exact kroneckerMapTraceEnd.TotalDegreeTopCondition.sumLeCard F hd hG

def lab (A B : subringInProof_5 H K) (h s : ℝ) : ∀ v, ((A ⊞ B).recZMod h s).X v → Bool :=
  weierstrassCurveSubmodule.rec Sum.isLeft Sum.isLeft (fun _ => true) fun _ _ => true

theorem recZModAevalMembership (A B : subringInProof_5 H K) (h s : ℝ) : ((A ⊞ B).recZMod h s).ExpMulCondition_2 (aevalMembership H.L) (lab A B h s) := by
  intro x hx u hu v hvImpl
  obtain ⟨a, b, k, y, rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial x
  simp only [aevalMembership, mem_insert, mem_singleton] at hu hvImpl
  rcases a with a | a <;> rcases b with b | b <;>
    first | exact absurd rfl hx | rcases hu with rfl | rfl <;> rcases hvImpl with rfl | rfl <;> rfl

omit [Fintype K] in
theorem isLeftIdentity_6 (A B : subringInProof_5 H K) : A.MeasureSubgroupEquivCondition ((A ⊞ B).aevalEqRange fun a _ => a.isLeft = true) :=
  MeasureSubgroupEquivCondition.iteMulIteNeRightIff Sum.inl Sum.inl (fun _ _ => by simp) fun _ => le_rfl

omit [Fintype K] in
theorem isLeftIdentity_5 (A B : subringInProof_5 H K) : B.MeasureSubgroupEquivCondition ((A ⊞ B).aevalEqRange fun a _ => a.isLeft = false) :=
  MeasureSubgroupEquivCondition.iteMulIteNeRightIff Sum.inr Sum.inr (fun _ _ => by simp) fun _ => le_rfl

omit [Fintype K] in
theorem isLeftIdentity_4 (A B : subringInProof_5 H K) : ((A ⊞ B).aevalEqRange fun a _ => a.isLeft = true).MeasureSubgroupEquivCondition A := by
  classical
  refine ⟨Sum.elim (fun a a' => if a = a' then 1 else 0) 0,
    Sum.elim (fun b b' => if b = b' then 1 else 0) 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' ha <;> simp at ha
    simp [ha]

omit [Fintype K] in
theorem isLeftIdentity_3 (A B : subringInProof_5 H K) : ((A ⊞ B).aevalEqRange fun a _ => a.isLeft = false).MeasureSubgroupEquivCondition B := by
  classical
  refine ⟨Sum.elim 0 fun a a' => if a = a' then 1 else 0,
    Sum.elim 0 fun b b' => if b = b' then 1 else 0, ?_, ?_⟩
  · rintro (a | a) (b | b) k x <;> simp
  · rintro (a | a) a' ha <;> simp at ha
    simp [ha]

theorem addBound_182 (A B : subringInProof_5 H K) (hG : 0 < G) (hV : Vleft (H.surjectiveIffValuation h s) ≤ G) :
    (A ⊞ B).ex F h s G ≤ A.ex F h s G + B.ex F h s G := by
  have hs := kroneckerMapTraceEnd.hasSumGtFactorial F ((A ⊞ B).recZMod h s)
    (fun i => (((A ⊞ B).aevalEqRange fun a _ => a.isLeft = i).recZMod h s).T) hG hV
  have hT : ∑ i, (((A ⊞ B).aevalEqRange fun a _ => a.isLeft = i).recZMod h s).T = ((A ⊞ B).recZMod h s).T := by
    rw [Fintype.sum_bool]
    funext x
    cases hx : Sum.isLeft (x .o) <;> simp [hx]
  rw [hT, Fintype.sum_bool] at hs
  exact hs.trans
    (add_le_add (MeasureSubgroupEquivCondition.sumLeCard F (isLeftIdentity_4 A B) hG) (MeasureSubgroupEquivCondition.sumLeCard F (isLeftIdentity_3 A B) hG))

theorem addBound_160 (A B : subringInProof_5 H K) (hG : 0 < G) (hh : G ≤ h) :
    A.ex F h s G + B.ex F h s G ≤ (A ⊞ B).ex F h s G := by
  have hc := kroneckerMapTraceEnd.sumBound_33 F ((A ⊞ B).recZMod h s) (aevalMembership H.L) (lab A B h s) (recZModAevalMembership A B h s) aevalMembershipMembership hG
    (hh.trans (H.hLeVleft (hG.le.trans hh) s))
  rw [Fintype.sum_bool] at hc
  exact (add_le_add (MeasureSubgroupEquivCondition.sumLeCard F (isLeftIdentity_6 A B) hG)
    (MeasureSubgroupEquivCondition.sumLeCard F (isLeftIdentity_5 A B) hG)).trans hc

def Le (F : Flat) (h s G c : ℝ) (A B : subringInProof_5 H K) : Prop :=
  ∀ Z : subringInProof_5 H K, (A ⊞ Z).ex F h s G ≤ c * (B ⊞ Z).ex F h s G

variable {F} {c c' : ℝ}

theorem MeasureSubgroupEquivCondition.le (hr : A.MeasureSubgroupEquivCondition B) (hG : 0 < G) : Le F h s G 1 A B := fun Z => by
  rw [one_mul]
  exact MeasureSubgroupEquivCondition.sumLeCard F (hr.elimSumSumType Z) hG

theorem Le.trans (h₁ : Le F h s G c A B) (h₂ : Le F h s G c' B C) (hc : 0 ≤ c) :
    Le F h s G (c * c') A C := fun Z =>
  (h₁ Z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂ Z) hc)

theorem Le.mulOneInProof_2 (h₁ : Le F h s G c A B) (h₂ : B.MeasureSubgroupEquivCondition C) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c A C := fun Z =>
  (h₁ Z).trans (mul_le_mul_of_nonneg_left (MeasureSubgroupEquivCondition.sumLeCard F (h₂.elimSumSumType Z) hG) hc)

theorem MeasureSubgroupEquivCondition.oneMulZeroLeOne (h₁ : A.MeasureSubgroupEquivCondition B) (h₂ : Le F h s G c B C) (hG : 0 < G) : Le F h s G c A C :=
  fun Z => (MeasureSubgroupEquivCondition.sumLeCard F (h₁.elimSumSumType Z) hG).trans (h₂ Z)

theorem Le.elimSumSumType (h₁ : Le F h s G c A B) (C : subringInProof_5 H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (A ⊞ C) (B ⊞ C) := fun Z =>
  (MeasureSubgroupEquivCondition.sumLeCard F (equivSumAssoc A C Z) hG).trans
    ((h₁ (C ⊞ Z)).trans (mul_le_mul_of_nonneg_left (MeasureSubgroupEquivCondition.sumLeCard F (equivSumAssoc_2 B C Z) hG) hc))

theorem Le.mulOneInProof (h₁ : Le F h s G c A B) (C : subringInProof_5 H K) (hc : 0 ≤ c) (hG : 0 < G) :
    Le F h s G c (C ⊞ A) (C ⊞ B) :=
  (swapLeRfl C A).oneMulZeroLeOne ((h₁.elimSumSumType C hc hG).mulOneInProof_2 (swapLeRfl B C) hc hG) hG

end subringInProof_5
end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
