module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.PolynomialGNonneg

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V A : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [Fintype A]
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace SumFiberwiseProdNeZeroIffTheory

theorem aLeB_5 {a b C : ℝ}
    (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (n + 1)) : a ≤ b := by
  by_contra hab
  have ht := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul C
  obtain ⟨n, hn, hn0Impl⟩ := ((ht.eventually (gt_mem_nhds (by linarith : C * 0 < a - b))).and
    (eventually_gt_atTop 0)).exists
  simp only [Function.comp, pow_one, one_mul, add_neg_cancel_right] at hn
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast hn0Impl)] at hn
  nlinarith [h n]

theorem sumIdentity_120 {ι : Type} [Fintype ι] [DecidableEq A] (w : A → ℝ) (a : ι → A) :
    ∑ i, w (a i) = ∑ l, w l * (#{i | a i = l} : ℕ) := by
  rw [← sum_fiberwise univ a fun i => w (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl (g := fun _ => w l) (by simp +contextual), sum_const, nsmul_eq_mul, mul_comm]

def IteNeRightIffCondition {n : ℕ} (a : Fin n → A) (τ : A → ℕ) : Prop :=
  open Classical in ∀ l, #{i | a i = l} = τ l

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem unfoldGt (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ)
    (z : ∀ v, Fin n → X v) :
    zMemRange (fun _ a => a) T n τ z =
      open Classical in if ∀ v, IteNeRightIffCondition (z v) (τ v) then tensorPower n T z else 0 := by
  unfold zMemRange IteNeRightIffCondition; congr

theorem IteNeRightIffCondition.supportEqHeight {n : ℕ} {a : Fin n → A} {τ : A → ℕ} (h : IteNeRightIffCondition a τ)
    (w : A → ℝ) : ∑ i, w (a i) = ∑ l, w l * τ l := by
  classical
  exact (sumIdentity_120 w a).trans (sum_congr rfl fun l _ => by rw [← h l])

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem valueNeZero_40 {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ}
    {z : ∀ v, Fin n → X v} (h : zMemRange (fun _ a => a) T n τ z ≠ 0) :
    (∀ v, IteNeRightIffCondition (z v) (τ v)) ∧ ∀ i, T (fun v => z v i) ≠ 0 := by
  classical
  rw [unfoldGt] at h
  split_ifs at h with hc
  · exact ⟨hc, fun i => prod_ne_zero_iff.1 h i (mem_univ i)⟩
  · exact (h rfl).elim

omit [DecidableEq V] in
theorem sumIdentity_133 {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ}
    {z : ∀ v, Fin n → X v} (h : zMemRange (fun _ a => a) T n τ z ≠ 0) (wt : ∀ v, X v → ℝ) :
    ∑ v, ∑ i, wt v (z v i) = gNonneg wt τ :=
  sum_congr rfl fun v _ => ((valueNeZero_40 h).1 v).supportEqHeight (wt v)

def aevalEqRange (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ) (c : V → ℝ)
    (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, wt v (z v i) = c v then tensorPower n T z else 0

open Classical in
private theorem prodIdentityProdBooleGt {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {p : ∀ v, X v → Prop}
    {g : ∀ v, X v → Y v} (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) (x : ∀ v, X v) :
    S x = applyTensorMaps (fun v a b => if b = g v a then if p v a then 1 else 0 else 0) T x := by
  rw [prodIdentity_8, Fintype.prod_boole]
  split_ifs with hp
  · rw [one_mul, h1 x hp]
  · rw [zero_mul]; exact by_contra fun hS => hp (h0 x hS)

theorem prodBooleOneMul {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (p : ∀ v, X v → Prop)
    (g : ∀ v, X v → Y v) (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) : IsRationalTensorRestriction S T :=
  ⟨_, prodIdentityProdBooleGt h1 h0⟩

end SumFiberwiseProdNeZeroIffTheory
open SumFiberwiseProdNeZeroIffTheory

namespace GNonnegMonoGNonnegData
variable (φ : GNonnegMonoGNonnegData V)

theorem sSupLeB {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    {b : ℝ} (h : ∀ n τ, zMemRange (fun _ a => a) T n τ ≠ 0 →
      φ.val (zMemRange (fun _ a => a) T n τ) + gNonneg wt τ ≤ n * b) :
    φ.sSupInProof_2 T wt ≤ b := by
  refine aLeB_5 (C := φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun n => ?_
  obtain ⟨τ, hτ, hle⟩ := φ.coeffDistinct (fun _ a => a) wt h0 n
  linarith [h n τ hτ, mul_assoc φ.G (∑ v, (Fintype.card (X v) : ℝ)) (Real.log (n + 1))]

theorem sSupBound_9 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (p : ∀ v, X v → Prop) (g : ∀ v, X v → Y v)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) (wt : ∀ v, Y v → ℝ) :
    φ.sSupInProof_2 S (fun v a => wt v (g v a)) ≤ φ.sSupInProof_2 T wt := by
  classical
  refine φ.sSupBound (fun v a b => if b = g v a then if p v a then 1 else 0 else 0)
    (fun x => ?_) hS
    fun x z _ hA => le_of_eq (sum_congr rfl fun v _ => ?_)
  · push_cast; convert prodIdentityProdBooleGt h1 h0 x
  · have := hA v
    split_ifs at this with hb <;> first | rw [hb] | exact (this rfl).elim

theorem addLeSSup_2 {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ}
    {R : (∀ v, Z v) → ℚ} (hR : R ≠ 0) (p : ∀ v, Z v → Prop)
    (g : ∀ v, Z v → Fin n → X v)
    (h1 : ∀ z, (∀ v, p v (z v)) → R z = tensorPower n T fun v => g v (z v))
    (h0 : ∀ z, R z ≠ 0 → ∀ v, p v (z v)) {w : ℝ}
    (hw : ∀ z, R z ≠ 0 → w ≤ ∑ v, ∑ i, wt v (g v (z v) i)) :
    φ.val R + w ≤ n * φ.sSupInProof_2 T wt := by
  have h2 := φ.sSupBound_9 hR p g h1 h0 fun v a => ∑ i, wt v (a i)
  have h3 := φ.sSupBound_3 hR (wt := 0) (maxAbsoluteValue := fun v a => ∑ i, wt v (g v a i)) (c := -w)
    fun z hz => by simpa using hw z hz
  rw [φ.sSupIdentity_3 hT, ← φ.sSupIdentity_2 hR] at *
  linarith

theorem sumLeSSup {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ}
    {c : V → ℝ} (h : aevalEqRange T wt n c ≠ 0) : φ.val (aevalEqRange T wt n c) + ∑ v, c v ≤ n * φ.sSupInProof_2 T wt := by
  classical
  refine φ.addLeSSup_2 hT wt h (fun v a => ∑ i, wt v (a i) = c v) (fun _ a => a)
    (fun z hz => by simp [aevalEqRange, hz]) (fun z hz => by_contra fun hc => hz (by simp [aevalEqRange, hc]))
    fun z hz => ?_
  unfold aevalEqRange at hz
  split_ifs at hz with hc
  · simp [hc]
  · exact (hz rfl).elim

end GNonnegMonoGNonnegData
end ArithmeticProofFramework.FlatRealization
