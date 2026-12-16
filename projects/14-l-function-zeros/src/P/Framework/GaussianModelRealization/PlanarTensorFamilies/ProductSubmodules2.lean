module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {A B ι κ : Type}

structure ImpCongrRightData (e : mvPolynomialMatrix A) (ψ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (ψ ω) = 1
  zero : ∀ ω x, x ≠ ψ ω → e.T ω x = 0
  wt : ∀ l x, e.wt l x = 0

def push (e : mvPolynomialMatrix B) (φ : B → A) : mvPolynomialMatrix A := { e with T := Function.extend φ e.T 0 }

open Classical in
private def insertUniv_2 (e : mvPolynomialMatrix B) (e' : mvPolynomialMatrix A) (ψ : B → ∀ l, e.X l) (ψ' : B → ∀ l, e'.X l) :
    ZModPlaceHpRecData ℚ e.X e'.X e.d e'.d where
  Z := (insert 0 (univ.image e.d ∪ univ.image e'.d) : Finset EuclideanPlane)
  place z := z
  p l := ⟨e.d l, by simp⟩
  p' l := ⟨e'.d l, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ β, (∀ l, e.d l = z → x l = ψ β l) ∧ ∀ l, e'.d l = z → x' l = ψ' β l then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun β => and_congr (forall₂_congr fun l hl => ?_)
      (forall₂_congr fun l hl => ?_)) rfl rfl
    · rw [h l (Subtype.ext hl)]
    · rw [h' l (Subtype.ext hl)]

theorem pushZXCondition {e : mvPolynomialMatrix B} {e' : mvPolynomialMatrix A} {φ : B → A} (hφ : Function.Injective φ)
    {ψ : B → ∀ l, e.X l} (he : ImpCongrRightData e ψ) (ψ' : B → ∀ l, e'.X l) (hwt : ∀ l x, e'.wt l x = 0)
    (honeImpl : ∀ β, e'.T (φ β) (ψ' β) = 1)
    (hInrIdentity : ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) →
      ∃ β, α = φ β ∧ x' = ψ' β)
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hlab : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.finsuppStrictBound ≤ e'.finsuppStrictBound) : (push e φ).ZXCondition e' := by
  classical
  have key : ∀ α x x', (∏ z, (insertUniv_2 e e' ψ ψ').A z x x') * e'.T α x' ≠ 0 →
      ∃ β, α = φ β ∧ x' = ψ' β := by
    intro α x x' h
    obtain ⟨β₀, -, hβ₀⟩ := (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul h)
      ⟨0, mem_insert_self _ _⟩ (mem_univ _))).1
    exact hInrIdentity α x' β₀ (right_ne_zero_of_mul h) hβ₀
  refine .single ⟨hd, insertUniv_2 e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · by_cases hα : ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => not_not.1 fun h =>
        hx' (by obtain ⟨β', h1, rfl⟩ := key _ x x' h; rw [hφ h1]), honeImpl, mul_one]
      simp only [push, hφ.extend_apply]
      by_cases hx : x = ψ β
      · subst hx
        rw [he.one]
        refine (prod_eq_one fun _ _ => ?_).symm
        exact if_pos ⟨β, fun _ _ => rfl, fun _ _ => rfl⟩
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        rw [he.zero β x hx]
        refine (prod_eq_zero (mem_univ ((insertUniv_2 e e' ψ ψ').p l)) ?_).symm
        simp only [insertUniv_2]
        refine if_neg ?_
        rintro ⟨β', h1, h2⟩
        exact hl ((h1 l rfl).trans (hlab l β β' h2).symm)
    · rw [show (push e φ).T α x = 0 from congrFun (Function.extend_apply' _ _ _ hα) x]
      exact (sum_eq_zero fun x' _ => not_not.1 fun h =>
        hα ((key α x x' h).imp fun _ h1 => h1.1.symm)).symm
  · simpa [mvPolynomialMatrix.supportLeUniv, push, hwt, sum_eq_zero fun l _ => he.wt l (x l)] using hw

theorem ImpCongrRightData.xIdentity_57 {e : mvPolynomialMatrix A} {ψ} (h : ImpCongrRightData e ψ) {ω x} (hx : e.T ω x ≠ 0) : x = ψ ω :=
  not_not.1 fun hNeInProof => hx (h.zero ω x hNeInProof)

theorem zXCondition_3 {e e' : mvPolynomialMatrix A} {ψ ψ'} (he : ImpCongrRightData e ψ) (heImpl : ImpCongrRightData e' ψ')
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hlab : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.finsuppStrictBound ≤ e'.finsuppStrictBound) : e.ZXCondition e' := by
  have := pushZXCondition Function.injective_id he ψ' heImpl.wt heImpl.one
    (fun α _ _ hx _ => ⟨α, rfl, heImpl.xIdentity_57 hx⟩) hd hlab hw
  rwa [push, Function.extend_id] at this

namespace ImpCongrRightData
variable {e : mvPolynomialMatrix A} {ψ : A → ∀ l, e.X l} {e' : mvPolynomialMatrix B} {ψ' : B → ∀ l, e'.X l}

theorem subInProof_9 (A : Type) [Fintype A] : ImpCongrRightData (mvPolynomialMatrix.subInProof_9 A) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ x hx => if_neg fun h => hx (funext fun _ => h), fun _ _ => rfl⟩

theorem up (h : ImpCongrRightData e ψ) (c : ℝ) : ImpCongrRightData (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
theorem matrixGeneralLinearGroup (h : ImpCongrRightData e ψ) : ImpCongrRightData e.matrixGeneralLinearGroup ψ := ⟨h.one, h.zero, h.wt⟩
theorem evalIff (h : ImpCongrRightData e ψ) (t : ℝ) : ImpCongrRightData (e.evalIff t) ψ :=
  ⟨h.one, h.zero, fun l x => (congrArg (t * ·) (h.wt l x)).trans (mul_zero t)⟩
theorem comapSubmodule (h : ImpCongrRightData e ψ) (f : B → A) : ImpCongrRightData (e.comapSubmodule f) fun β => ψ (f β) :=
  ⟨fun β => h.one (f β), fun β => h.zero (f β), h.wt⟩

theorem mul (h : ImpCongrRightData e ψ) (h' : ImpCongrRightData e' ψ') :
    ImpCongrRightData (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := (congrArg₂ (· * ·) (h.one ω.1) (h'.one ω.2)).trans (mul_one 1)
  zero ω x hx := not_not.1 fun h0 => hx <| funext fun
    | .inl l => congrFun (h.xIdentity_57 (left_ne_zero_of_mul h0)) l
    | .inr l => congrFun (h'.xIdentity_57 (right_ne_zero_of_mul h0)) l
  wt
    | .inl l, x => h.wt l x
    | .inr l, x => h'.wt l x

theorem productSubmodules {P : Type} [Fintype P] {A : P → Type} {e : ∀ p, mvPolynomialMatrix (A p)}
    {ψ : ∀ p, A p → ∀ l, (e p).X l}
    (h : ∀ p, ImpCongrRightData (e p) (ψ p)) : ImpCongrRightData (mvPolynomialMatrix.productSubmodules e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one (ω p)
  zero ω x hx := by
    obtain ⟨⟨p, l⟩, hl⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ p) ((h p).zero (ω p) _ fun hq => hl (congrFun hq l))
  wt l := (h l.1).wt l.2

end ImpCongrRightData

private theorem pushIdentity_8 (a : ι → mvPolynomialMatrix B) [Fintype ι] {φ : B → A} (hφ : Function.Injective φ)
    (i : ι) (β : B) :
    (mvPolynomialMatrix.detEqFromCols fun i => push (a i) φ).T (i, φ β) = (mvPolynomialMatrix.detEqFromCols a).T (i, β) := by
  funext z
  simp only [mvPolynomialMatrix.detEqFromCols, push, hφ.extend_apply]

private theorem pushEqZero_3 (a : ι → mvPolynomialMatrix B) [Fintype ι] {φ : B → A} {p : ι × A}
    (hp : p ∉ Set.range (Prod.map id φ)) (z) : (mvPolynomialMatrix.detEqFromCols fun i => push (a i) φ).T p z = 0 := by
  obtain ⟨i, α⟩ := p
  simp [mvPolynomialMatrix.detEqFromCols, push, Function.extend_apply' (f := φ) _ _ α fun ⟨β, h⟩ => hp ⟨(i, β), by simp [h]⟩,
    kroneckerMapTraceEnd.recInProof]

theorem adjoinIdentityEqExp_3 [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat) {φ : B → A}
    (hφ : Function.Injective φ) (s G : ℝ) (b : κ → mvPolynomialMatrix B) (a : ι → mvPolynomialMatrix B) (m : Matrix κ ι ℚ) :
    (adjoinIdentity s b a m).ex F G =
      Real.exp (s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)) / G) *
      (adjoinIdentity s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  set P' := adjoinIdentity s (fun k => push (b k) φ) (fun i => push (a i) φ) m
  have hT : P'.T = (adjoinIdentity s b a m).T := by
    funext z
    simp only [P', adjoinIdentity, kroneckerMapTraceEnd.up, integralIdentityIdentity_2]
    refine (Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => sum_eq_zero fun _ _ => mul_eq_zero_of_left (mul_eq_zero_of_right _
        (pushEqZero_3 b h _)) _) fun ⟨k, β⟩ => ?_).symm
    refine Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => mul_eq_zero_of_right _ (pushEqZero_3 a h _)) fun ⟨i, α⟩ => ?_
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (by split_ifs <;> simp_all [hφ.eq_iff])
      (congrFun (pushIdentity_8 b hφ k β) _).symm) (congrFun (pushIdentity_8 a hφ i α) _).symm
  have h : P' = ((adjoinIdentity s b a m).evalIffShift P'.T).up
      (-(s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)))) := by
    simp only [P', adjoinIdentity, kroneckerMapTraceEnd.up, kroneckerMapTraceEnd.evalIffShift, integralIdentityIdentity_2, mvPolynomialMatrix.detEqFromCols, push]
    congr 1
    ring
  rw [h, hT, kroneckerMapTraceEnd.expIdentity_8, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero,
    one_mul]
  rfl

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
