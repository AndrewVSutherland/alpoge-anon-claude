module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.InlInr
public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.LogNegMulLog

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : FilteredColumnSystem BinaryIndex ρ κ} {τ : MoveCarrier E → κ ⊕ ρ → ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem injectiveGtInlLab {r r' : ρ} {i i' : κ} {ω ω' : UniformDyadicSample I j}
    (h : inlLab s I E j r i ω = inlLab s I E j r' i' ω') :
    r = r' ∧ i = i' ∧ ω = ω' := by
  have h0 := congrFun h (.inl false)
  have h1 := congrFun h (.inl true)
  simp only [inlLab, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h0 h1
  exact ⟨h1.1, h0.1, UniformDyadicSample.injectiveCMFieldProperties h0.2⟩

theorem inlLabIdentity (r : ρ) (i : κ) (ω : UniformDyadicSample I j) :
    tendstoGtElimDistinct s I E j (inlLab s I E j r i ω) = s.v r i := by
  classical
  have key : ∀ r' i' ω', inlLab s I E j r i ω = inlLab s I E j r' i' ω' ↔
      r = r' ∧ i = i' ∧ ω = ω' :=
    fun _ _ _ => ⟨injectiveGtInlLab, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  simp [tendstoGtElimDistinct, key, ite_and]

theorem zEqInlLab {z : MoveCarrier E → MoveCarrier_2 ρ κ I j} (h : tendstoGtElimDistinct s I E j z ≠ 0) :
    ∃ r i ω, z = inlLab s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ω, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨r, i, ω, by_contra fun hz => h (if_neg hz), fun e => h (by simp [e])⟩

theorem iocEqExp : Integral (tendstoGtElimDistinct s I E j) := by
  intro z
  by_cases h : tendstoGtElimDistinct s I E j z = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨r, i, ω, rfl, -⟩ := zEqInlLab h
  exact ⟨_, inlLabIdentity r i ω⟩

def comapDistinct (r : ρ) (i : κ) : MoveCarrier E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

def evalIdentity_2 (s : FilteredColumnSystem BinaryIndex ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n → κ) (ω : Fin n → UniformDyadicSample I j)
    (v : MoveCarrier E) (k : Fin n) : MoveCarrier_2 ρ κ I j :=
  inlLab s I E j (r k) (i k) (ω k) v

structure GroundNumberFieldCondition_6 (s : FilteredColumnSystem BinaryIndex ρ κ) (τ : MoveCarrier E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) :
    Prop where
  type : ∀ v, logLeFinrank (fun a => a) (fun k => comapDistinct (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

variable {r : Fin n → ρ} {i : Fin n → κ}

omit [Fintype ρ] [Fintype κ] in
theorem evalIdentityEqComapDistinct (ω : Fin n → UniformDyadicSample I j) (v : MoveCarrier E) :
    logLeFinrank (fun a => a.1) (evalIdentity_2 s E r i ω v) = logLeFinrank (fun a => a) fun k => comapDistinct (r k) (i k) v := by
  funext l
  exact cardEquivEquivEq fun k => by rcases v with (_ | _) | _ <;> exact Iff.rfl

theorem GroundNumberFieldCondition_6.evalIdentityEqProd (h : GroundNumberFieldCondition_6 s τ r i) (ω : Fin n → UniformDyadicSample I j) :
    moveCarrier s I E j n τ (evalIdentity_2 s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) :=
  (iteEqLeftEq _ _ fun v => (evalIdentityEqComapDistinct ω v).trans (h.type v)).trans
    (prod_congr rfl fun k _ => inlLabIdentity _ _ _)

theorem GroundNumberFieldCondition_6.evalIdentityNeZero_6 (h : GroundNumberFieldCondition_6 s τ r i) (ω : Fin n → UniformDyadicSample I j) :
    moveCarrier s I E j n τ (evalIdentity_2 s E r i ω) ≠ 0 := by
  rw [h.evalIdentityEqProd]
  exact prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (h.ne k)

theorem evalIdentityIdentity_5 {z : MoveCarrier E → Fin n → MoveCarrier_2 ρ κ I j} (h : moveCarrier s I E j n τ z ≠ 0) :
    ∃ r i ω, GroundNumberFieldCondition_6 s τ r i ∧ z = evalIdentity_2 s E r i ω := by
  choose r i ω hz hvImpl using fun k =>
    zEqInlLab (prod_ne_zero_iff.1 (valueNeZero_54 h) k (mem_univ k))
  obtain rfl : z = evalIdentity_2 s E r i ω := funext fun v => funext fun k => congrFun (hz k) v
  exact ⟨r, i, ω, ⟨fun v => (evalIdentityEqComapDistinct ω v).symm.trans (finProdFinEquivEq h v), hvImpl⟩, rfl⟩

theorem existsCMFieldProperties (h : moveCarrier s I E j n τ ≠ 0) :
    ∃ (r : Fin n → ρ) (i : Fin n → κ) (_ : Fin n → UniformDyadicSample I j), GroundNumberFieldCondition_6 s τ r i := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  obtain ⟨r, i, ω, ho, -⟩ := evalIdentityIdentity_5 hz
  exact ⟨r, i, ω, ho⟩

theorem integralInProof_14 : Integral (moveCarrier s I E j n τ) := by
  intro z
  by_cases h : moveCarrier s I E j n τ z = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨r, i, ω, ho, rfl⟩ := evalIdentityIdentity_5 h
  exact ⟨_, (ho.evalIdentityEqProd ω).trans (Int.cast_prod _ _).symm⟩

omit [Fintype ρ] [Fintype κ] in
theorem GroundNumberFieldCondition_6.scalarColumnImage (h : GroundNumberFieldCondition_6 s τ r i) : logLeFinrank (fun a => a) i = inlInr_17 τ := by
  funext l
  exact (cardEquivEquivEq fun k => Sum.inl_injective.eq_iff.symm).trans (congrFun (h.type (.inl false)) _)

omit [Fintype ρ] [Fintype κ] in
theorem GroundNumberFieldCondition_6.row (h : GroundNumberFieldCondition_6 s τ r i) : logLeFinrank (fun a => a) r = inlInr_15 τ := by
  funext l
  exact (cardEquivEquivEq fun k => Sum.inr_injective.eq_iff.symm).trans (congrFun (h.type (.inl true)) _)

end ArithmeticProofFramework.FlatRealization.TypeCardLeCardOfSurjOnTheory
