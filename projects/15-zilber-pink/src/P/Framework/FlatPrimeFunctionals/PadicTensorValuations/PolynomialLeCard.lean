module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.NodeDiteEqRight
public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.OrdPsum
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.SumEquivGt
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.Pattern
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.PosBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {EvalElimCondition Wo ordInProof_9 ordInProof_10 : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (ordInProof_9 v)] [∀ v, Fintype (ordInProof_10 v)]

theorem OrdUpdateCondition.ordInProof_3 {S : (∀ v, EvalElimCondition v × Wo v) → ℚ} {T : (∀ v, ordInProof_9 v × ordInProof_10 v) → ℚ} {ord : V → ℕ}
    {h h' : ℝ} (hS : OrdUpdateCondition S ord h) (hT : OrdUpdateCondition T ord h') : OrdUpdateCondition (ordInProof_3 S T) ord (h + h') :=
  ProdSumUnusedSectionVarsTheory.ordInProof_7 hS hT

theorem OrdUpdateCondition.ordInProof {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : OrdUpdateCondition T ord h)
    (n : ℕ) : OrdUpdateCondition (ordInProof n T) ord (n * h) :=
  ProdSumUnusedSectionVarsTheory.ordInProof_5 hT n

theorem ordInProof_2 {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} {ord : V → ℕ} (hordImpl : Function.Injective ord)
    (t : V) (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (EvalElimCondition t)] (hW : ∀ v ≠ t, Subsingleton (Wo v))
    {h : ℝ} (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) :
    OrdUpdateCondition T ord h :=
  ProdSumUnusedSectionVarsTheory.ordInProof_2 hordImpl t ht hW hh

variable {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, EvalElimCondition v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, EvalElimCondition v) × Fin R) → ℚ}

theorem integralInProof_10 (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((famInProof_12 T m R).finrankEqSubmodule ν).fderivEqMul u θ) := fun x => by
  rw [ProdSumUnusedSectionVarsTheory.sumCongrProdCommEq]
  simpa using ProdSumUnusedSectionVarsTheory.sumIdentity_71 _ hθ (G := fun _ => tensorPower ν T) (N := 1) (e := fun _ => 0)
    (fun _ w => (hT.finrankEqSubmodule ν w).imp fun n h => by simp [h]) x

theorem expBound_62 {ord : V → ℕ} {h : ℝ} (hT : OrdUpdateCondition T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) :
    |((((famInProof_12 T m R).finrankEqSubmodule ν).fderivEqMul u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  rw [ProdSumUnusedSectionVarsTheory.ordSumCongrEq]
  refine (le_of_eq (by congr!)).trans ((ProdSumUnusedSectionVarsTheory.expCard (c := (R : ℝ) ^ ν)
    (ProdSumUnusedSectionVarsTheory.ordInProof_5 hT ν) (by positivity)
    (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) hθ (fun _ => ProdSumUnusedSectionVarsTheory.sumEquivGt)
    fun s => (fun i => (x s i).1, fun i => (x s i).2)).trans ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by exact_mod_cast hR))
    (Nat.pow_le_pow_left m.le_succ _)) (by positivity)).trans_eq ?_
  rw [← mul_pow, ← Real.exp_log (pow_pos (Nat.cast_pos.2 hR) ν), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_pow]
  push_cast
  ring_nf

set_option linter.unusedVariables false in
theorem polynomialLeCard_2 (F : Flat) (y : V → EuclideanPlane) (hT : Integral T) (h0 : T ≠ 0)
    {Y : (∀ v, EvalElimCondition v × Wo v) → ℚ} (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n)
    {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (labelledTensor Y y) ≤ F.val (labelledTensor T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : LeadInlCarrier V m, Fin ν → EvalElimCondition s.1.2 × Wo s.1.2) → ℚ, Integral a ∧
        (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((famInProof_12 T m R).finrankEqSubmodule ν).fderivEqMul u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (labelledTensor a fun s => nodeInProof_2 y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (labelledTensor T y) + Flat.Vleft y * Real.log 4 - κ * η) +
            (Flat.Vleft fun s : LeadInlCarrier V m => nodeInProof_2 y s.1) *
              ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  classical
  have hE : Integral (T - Y) := fun x => (hN x).imp' (N * ·) fun n h => by simp [h]
  have hg0 := mul_nonneg (F.valueNonneg_17 y) (Real.log_nonneg one_le_two)
  set f := fun x => |(Y x : ℝ)| + |((T - Y) x : ℝ)|
  set D : ℝ := (Fintype.card ((∀ v, EvalElimCondition v) × Fin R) : ℝ) ^ m ^ Fintype.card V *
    (2 * ∑ x, f x) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨ProdSumUnusedSectionVarsTheory.evalEqMul_2 Y (T - Y)
    (fun q a v i => ((a i).1 v, u q a i v)) θ (κ * (ν * (m + 1) ^ Fintype.card V)),
    ProdSumUnusedSectionVarsTheory.integralInProof_12 _ hθ hY hE _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (ProdSumUnusedSectionVarsTheory.cardBound_96 _ hθ (fun x => single_le_sum (f := f)
      (fun _ _ => by positivity) (mem_univ x)) (sum_nonneg fun _ _ => by positivity) _ x).trans ?_
    rw [← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < D + 1), Real.rpow_natCast]
    calc _ = D ^ ν := by simp only [Fintype.card_fun, Fintype.card_fin, D]; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) ν
  · refine (ProdSumUnusedSectionVarsTheory.existsSumApplySumSubDistrib _ hθ hY (E := T - Y) hN ?_ x).imp fun n hn => by
      rw [ProdSumUnusedSectionVarsTheory.sumCongrProdCommEq, ← hn, add_sub_cancel]
    linarith [Nat.floor_le (mul_nonneg (sub_nonneg.2 hκ.2)
      (by positivity : (0 : ℝ) ≤ ν * (m + 1) ^ Fintype.card V))]
  · refine (ProdSumUnusedSectionVarsTheory.polynomialLeCard_3 _ F y hη (fun h => (hF h).trans (by linarith))
      (ProdSumUnusedSectionVarsTheory.polynomialBound_15 _ y fun h => (hF h).trans (by linarith)) ha).trans_eq ?_
    simp only [PosIsBoundedTheory.rangeIdentity_20, ← vleftEqRange, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end ArithmeticProofFramework.FlatRealization
