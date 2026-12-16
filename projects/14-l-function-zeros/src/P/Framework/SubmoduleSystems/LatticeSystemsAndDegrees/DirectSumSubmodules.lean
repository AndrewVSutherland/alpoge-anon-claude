module
public import P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity

@[expose] public section

open Matrix
noncomputable section
namespace ArithmeticProofFramework.FromRowsMulFromColsEvalTheory
open SubmoduleSystem SubmoduleSystem.Sub
universe u

structure MatrixAttributeFromColsData (R A ι : Type) : Type 1 where
  {ν μ : Type}
  [fromColsInProof_4 : Fintype ν]
  [fromColsInProof_3 : Fintype μ]
  a : ν → A
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] MatrixAttributeFromColsData.fromColsInProof_4 MatrixAttributeFromColsData.fromColsInProof_3

namespace MatrixAttributeFromColsData
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ] {M : SubmoduleSystem.{u} R}

def eval (d : MatrixAttributeFromColsData R A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  ((Sub.pi fun j => U (d.a j)).comap (selImpl R Prod.snd) ⊓ comap d.k ⊥).map d.p

def ValuationSubringFintyCondition (d : MatrixAttributeFromColsData R A ι) : Prop := ∀ y z, ∃ x, arithmeticAction R d.k x = y ∧ arithmeticAction R d.p x = z

def gen (a : A) : MatrixAttributeFromColsData R A Unit := ⟨fun _ : Unit => a, (0 : Matrix Empty Unit R), 1⟩
def numberFieldEqOne (ι : Type) : MatrixAttributeFromColsData R A ι := ⟨(Empty.elim : Empty → A), (0 : Matrix Empty Empty R), 0⟩
open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : MatrixAttributeFromColsData R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : MatrixAttributeFromColsData R A ι) : MatrixAttributeFromColsData R A κ := ⟨d.a, d.k, t * d.p⟩
def submoduleEqTop (d d' : MatrixAttributeFromColsData R A ι) : MatrixAttributeFromColsData R A ι := ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromCols d.p d'.p⟩
def directSumSubmodules (d : MatrixAttributeFromColsData R A ι) (d' : MatrixAttributeFromColsData R A κ) : MatrixAttributeFromColsData R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
def elimFromRows (t : Matrix κ ι R) (d : MatrixAttributeFromColsData R A ι) (d' : MatrixAttributeFromColsData R A κ) : MatrixAttributeFromColsData R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
private theorem elimIff_2 {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => funext fun i => by cases i <;> simp [hf, hg]⟩

variable (U : A → M.Sub Unit)

theorem evalIffArithmeticAction {d : MatrixAttributeFromColsData R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ arithmeticAction M.W d.k x = 0 ∧ arithmeticAction M.W d.p x = y := by
  constructor
  · rintro ⟨x, ⟨hU, hk⟩, rfl⟩
    exact ⟨x, Sub.submoduleSystemIff.1 (Sub.comapSubmoduleIff_2.1 hU), Sub.subIff_3.1 hk, rfl⟩
  · rintro ⟨x, hU, hk, rfl⟩
    exact ⟨x, ⟨Sub.comapSubmoduleIff_2.2 (Sub.submoduleSystemIff.2 hU), Sub.subIff_3.2 hk⟩, rfl⟩

theorem genIdentity_9 (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  rw [evalIffArithmeticAction]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, fun _ => hy, arithmeticActionEqZero y, arithmeticActionEqEval y⟩⟩
  have one : arithmeticAction M.W (gen a).p x = x := arithmeticActionEqEval (ι := Unit) x
  rw [← e, one]
  exact hx ()

theorem evalEqBot : (numberFieldEqOne ι).eval U = ⊥ := Sub.ext fun y => by
  rw [evalIffArithmeticAction, Sub.subIff_3]
  exact ⟨fun ⟨x, _, _, e⟩ => e ▸ arithmeticActionEqZero x, fun e => ⟨0, nofun, arithmeticActionEqZero _, e ▸ arithmeticActionEqZero _⟩⟩

theorem evalIdentity_100 (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  classical
  rw [evalIffArithmeticAction, Sub.aevalMemSubmodule_3]
  refine ⟨fun ⟨x, hx, _, e⟩ => ?_, fun hy => ⟨y, hy, arithmeticActionEqZero y, arithmeticActionEqEval y⟩⟩
  rw [← e, show arithmeticAction M.W (pow a ι).p x = x from arithmeticActionEqEval x]; exact hx

theorem evalIdentity_17 (t : Matrix κ ι R) (d : MatrixAttributeFromColsData R A ι) : (d.map t).eval U = (d.eval U).map t := (Sub.hIdentity t d.p _).symm

theorem evalIdentity_23 (d d' : MatrixAttributeFromColsData R A ι) : (d.submoduleEqTop d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [evalIffArithmeticAction, Sub.addIff_3, MatrixAttributeFromColsData.submoduleEqTop, arithmeticActionEqElim_2, arithmeticActionIdentity_6, arithmeticActionEqZero, add_zero, zero_add,
    elimIff_2]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk.1, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, rfl⟩

theorem directSumSubmodulesEqEval (d : MatrixAttributeFromColsData R A ι) (d' : MatrixAttributeFromColsData R A κ) : (d.directSumSubmodules d').eval U = (d.eval U).directSum (d'.eval U) := Sub.ext fun y => by
  simp only [evalIffArithmeticAction, Sub.directSumSubmodulesIffInl, MatrixAttributeFromColsData.directSumSubmodules, arithmeticActionEqElim_2, arithmeticActionEqZero, add_zero, zero_add, elimIff_2]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk.1, rfl⟩, ⟨_, fun j => hx (.inr j), hk.2, rfl⟩⟩
  · rintro ⟨⟨x, hx, hk, e⟩, ⟨x', hx', hk', e'⟩⟩
    refine ⟨Sum.elim x x', Sum.rec hx hx', ⟨hk, hk'⟩, funext fun i => ?_⟩
    cases i
    exacts [congrFun e _, congrFun e' _]

theorem evalIdentity_123 (t : Matrix κ ι R) (d : MatrixAttributeFromColsData R A ι) (d' : MatrixAttributeFromColsData R A κ) :
    (d.elimFromRows t d').eval U = d.eval U ⊓ (d'.eval U).comap t := Sub.ext fun y => by
  simp only [Sub.iffIff, Sub.submoduleSystemIffArithmeticAction, evalIffArithmeticAction, MatrixAttributeFromColsData.elimFromRows, arithmeticActionEqElim, arithmeticActionEqElim_2, arithmeticActionIdentity_6,
    arithmeticActionEqZero, add_zero, zero_add, elimIff_2, arithmeticActionIdentity_11, arithmeticActionIdentity, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, ⟨_, fun j => hx (.inr j), hk', e.symm⟩⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, ⟨x', hx', hk', e⟩⟩
    exact ⟨Sum.elim x x', Sum.rec hx hx', ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section PlaneOcticParametrization
theorem genInProof_7 (a : A) : (gen a : MatrixAttributeFromColsData R A Unit).ValuationSubringFintyCondition := fun _ z => ⟨z, funext nofun, arithmeticActionEqEval z⟩

omit [Fintype κ] in
theorem ValuationSubringFintyCondition.map {t : Matrix κ ι R} (ht : Function.Surjective (arithmeticAction R t)) {d : MatrixAttributeFromColsData R A ι} (h : d.ValuationSubringFintyCondition) :
    (d.map t).ValuationSubringFintyCondition := fun y z => by
  obtain ⟨w, rfl⟩ := ht z
  obtain ⟨x, hx, e⟩ := h y w
  exact ⟨x, hx, (arithmeticActionIdentity t d.p x).trans (congrArg _ e)⟩

omit [Fintype ι] [Fintype κ] in
theorem ValuationSubringFintyCondition.directSumSubmodules {d : MatrixAttributeFromColsData R A ι} {d' : MatrixAttributeFromColsData R A κ} (h : d.ValuationSubringFintyCondition) (h' : d'.ValuationSubringFintyCondition) : (d.directSumSubmodules d').ValuationSubringFintyCondition := by
  unfold MatrixAttributeFromColsData.ValuationSubringFintyCondition MatrixAttributeFromColsData.directSumSubmodules
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl i)) (fun i => z (.inl i))
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inr i)) (fun i => z (.inr i))
  refine ⟨Sum.elim x x', ?_, ?_⟩ <;> funext i <;> cases i <;> simp [arithmeticActionEqElim_2, hx, hx', e, e']

theorem ValuationSubringFintyCondition.elimFromRows (t : Matrix κ ι R) {d : MatrixAttributeFromColsData R A ι} {d' : MatrixAttributeFromColsData R A κ} (h : d.ValuationSubringFintyCondition) (h' : d'.ValuationSubringFintyCondition) :
    (d.elimFromRows t d').ValuationSubringFintyCondition := by
  unfold MatrixAttributeFromColsData.ValuationSubringFintyCondition MatrixAttributeFromColsData.elimFromRows
  intro y z
  obtain ⟨x, hx, e⟩ := h (fun i => y (.inl (.inl i))) z
  obtain ⟨x', hx', e'⟩ := h' (fun i => y (.inl (.inr i))) (arithmeticAction R t z - fun i => y (.inr i))
  refine ⟨Sum.elim x x', funext fun i => ?_, ?_⟩
  · rcases i with (i | i) | i <;> simp [arithmeticActionEqElim, arithmeticActionEqElim_2, arithmeticActionIdentity_6, arithmeticActionIdentity_11, arithmeticActionIdentity, hx, hx', e, e']
  · simp [arithmeticActionIdentity_6, e]
end PlaneOcticParametrization

theorem subIdentity_9 (d : MatrixAttributeFromColsData R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.ValuationSubringFintyCondition → Function.Surjective (arithmeticAction R (fromRows k p))) ∧ ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.pi (fun j => U (a j)) ⊓ comap k ⊥).map p := by
  let e := Fintype.equivFin d.ν
  let f := Fintype.equivFin d.μ
  let E : Unit × Fin _ ≃ d.ν := (Equiv.punitProd _).trans e.symm
  refine ⟨_, _, d.a ∘ e.symm, d.k.submatrix f.symm E, d.p.submatrix id E, fun h w => ?_, fun M U => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := h (fun i => w (.inl (f i))) (fun i => w (.inr i))
    refine ⟨x ∘ E, funext fun i => ?_⟩
    rcases i with i | i <;> simp [arithmeticActionEqElim, arithmeticActionIdentity_18, Function.comp_def, hx, hx']
  · refine Sub.ext fun y => ?_
    rw [evalIffArithmeticAction, Sub.specIffTop]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      refine ⟨x ∘ E, ⟨Sub.submoduleSystemIff.2 fun j => hx _, Sub.subIff_3.2 ?_⟩, ?_⟩
      · ext i
        simp [arithmeticActionIdentity_18, Function.comp_def, hk]
      · simp [arithmeticActionIdentity_18, Function.comp_def]
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ E.symm, fun j => ?_, funext fun i => ?_, (arithmeticActionIdentity_18 d.p id E x).symm⟩
      · have := Sub.submoduleSystemIff.1 hx (e j)
        rw [Function.comp_apply, e.symm_apply_apply] at this
        exact this
      · simpa [arithmeticActionIdentity_18] using congrFun (Sub.subIff_3.1 (Sub.submoduleSystemIffArithmeticAction.1 hk)) (f i)
end MatrixAttributeFromColsData

theorem integralIdentityIdentity_21 {R : Type} [CommRing R] (N : LatticeSystem.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toSubmoduleSystem.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.logIndex ((S ⊓ comap k ⊥).map p) = N.logIndex (S.map (fromRows k p)) - N.logIndex (S.map k) := by
  classical
  have e : (S.map (fromRows k p)).comap (fromRows (0 : Matrix κ ι R) 1) = (S ⊓ comap k ⊥).map p := by
    refine Sub.ext fun y => ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨x, ⟨hx, hk⟩, e⟩ => ⟨x, hx, ?_⟩⟩
    · rw [arithmeticActionEqElim, arithmeticActionEqElim, arithmeticActionEqZero, arithmeticActionEqEval] at e
      exact ⟨x, ⟨hx, Sub.subIff_3.2 (funext fun i => congrFun e (.inl i))⟩, funext fun i => congrFun e (.inr i)⟩
    · rw [arithmeticActionEqElim, arithmeticActionEqElim, arithmeticActionEqZero, arithmeticActionEqEval, ← e, Sub.subIff_3.1 (Sub.submoduleSystemIffArithmeticAction.1 hk)]
  have key := N.integralIdentityEqDeg (fromRows (0 : Matrix κ ι R) 1) (fromCols (1 : Matrix κ κ R) 0) (fromCols (0 : Matrix ι κ R) 1)
    (fromRows (1 : Matrix κ κ R) 0) (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]; simp [fromBlocks_one])
    (by simp [fromCols_mul_fromRows]) h
  rw [e, Sub.hIdentity, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero] at key
  linarith

theorem subEqMatrix {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    FiniteMassSubmoduleSystem.rank ((S ⊓ comap k ⊥).map p : M.Sub ι) =
      FiniteMassSubmoduleSystem.rank (S.map (fromRows k p) : M.Sub _) - FiniteMassSubmoduleSystem.rank (S.map k : M.Sub κ) := by
  have e₁ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker k S
  have e₂ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (fromRows k p) S
  have e₃ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker p (S ⊓ comap k ⊥)
  have : S ⊓ comap k ⊥ ⊓ comap p ⊥ = S ⊓ comap (fromRows k p) ⊥ := Sub.ext fun x => by
    simp only [Sub.iffIff, Sub.submoduleSystemIffArithmeticAction, Sub.subIff_3, arithmeticActionEqElim, MatrixAttributeFromColsData.elimIff_2, and_assoc]
  rw [this] at e₃
  linarith

end ArithmeticProofFramework.FromRowsMulFromColsEvalTheory
