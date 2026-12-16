module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.Matrix
public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.ComapSubmodule

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem aLeB_8 {a b C : ℝ} {n : ℕ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + C * Real.log ((m * n : ℕ) + 1)) : a ≤ b := by
  have hl : Tendsto (fun m : ℕ => Real.log ((m * n : ℕ) + 1) / m) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun m => div_nonneg (Real.log_nonneg
      (le_add_of_nonneg_left (Nat.cast_nonneg _))) m.cast_nonneg) ?_ (by
        simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop).add
            (tendsto_const_div_atTop_nhds_zero_nat (Real.log (n + 1)))))
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [← add_div, ← Real.log_mul (by positivity) (by positivity)]
    gcongr
    push_cast; nlinarith [(Nat.one_le_cast (α := ℝ)).2 hm]
  refine ge_of_tendsto (by simpa using tendsto_const_nhds.add (hl.const_mul C)) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have := h m hm; push_cast at this
  rw [← sub_le_iff_le_add', mul_div_assoc', le_div_iff₀ hm']; linarith

namespace GNonnegMonoGNonnegData
variable (φ : GNonnegMonoGNonnegData V)

theorem valueEqZero_222 (T : (∀ v, X v) → ℚ) : φ.val (tensorPower 0 T) = 0 := by
  have z {A B : V → Type} [∀ v, Fintype (A v)] [∀ v, Fintype (B v)] (U : (∀ v, A v) → ℚ)
      (W : (∀ v, B v) → ℚ) : MaxCondition (tensorPower 0 U) (tensorPower 0 W) :=
    notForallProdEqZero (fun _ _ i => i.elim0) (fun _ _ => True) (fun _ _ => by simp [tensorPower]) (by simp)
  have h0 : tensorPower 0 (tensorPower 0 T) ≠ 0 := fun h => by simpa [tensorPower] using congrFun h fun _ i => i.elim0
  have h1 : tensorPower 0 T ≠ 0 := fun h => by simpa [tensorPower] using congrFun h fun _ i => i.elim0
  have := φ.pow 0 h1
  simp only [CharP.cast_eq_zero, zero_mul] at this
  exact le_antisymm (this ▸ φ.mono (z T (tensorPower 0 T)) h1) (this ▸ φ.mono (z (tensorPower 0 T) T) h0)

theorem mulBoundInProof_107 {Λ : V → Type} {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ}
    {τ : ∀ v, Λ v → ℕ} (h : zMemRange c T n τ ≠ 0) : φ.val (zMemRange c T n τ) ≤ n * φ.val T := by
  refine (φ.mono (finProdFinEquivInProof_2 c T n τ) h).trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [valueEqZero_222]
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  refine φ.pow n fun hT => valueNeZero_54 hz ?_
  simp [hT, tensorPower, hn.ne']

def LogCondition_17 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (s C : ℝ) : Prop :=
  ∀ n τ, zMemRange (fun _ a => a) T n τ ≠ 0 →
    φ.val (zMemRange (fun _ a => a) T n τ) + gNonneg wt τ ≤ n * s + C * Real.log (n + 1)

variable {φ} {T : (∀ v, X v) → ℚ} {wt : ∀ v, X v → ℝ} {s C w : ℝ} {R : (∀ v, Y v) → ℚ} {n : ℕ}

theorem LogCondition_17.addLeCard_3 (h : φ.LogCondition_17 T wt s C)
    (hR : PolynomialCondition R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s + (C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) * Real.log (n + 1) := by
  classical
  let U (τ : ∀ v, X v → Fin (n + 1)) : (∀ v, Fin n → X v) → ℚ :=
    if w ≤ gNonneg wt fun v l => (τ v l : ℕ) then zMemRange (fun _ a => a) T n fun v l => τ v l else 0
  have hU (τ z) (hz : ¬∀ v, logLeFinrank (fun a => a) (z v) = fun l => (τ v l : ℕ)) : U τ z = 0 := by
    simp only [U]; split_ifs <;> simp [valueEqZero_70 _ _ hz]
  have hS z : (∑ τ, U τ) z = if w ≤ ∑ v, ∑ i, wt v (z v i) then tensorPower n T z else 0 := by
    have ht : ∀ v, logLeFinrank (fun a => a) (z v) = fun l => (finProdFinEquivInProof (fun _ a => a) z v l : ℕ) :=
      fun _ => rfl
    rw [sumIdentity_146 _ hU, ← sumIdentity_38 wt ht]
    simp only [U]; split_ifs <;> simp [iteEqLeftEq _ _ ht]
  obtain ⟨A, e, hA⟩ := hR.aevalEqRange (U := ∑ τ, U τ) (fun z hz => by simp [hS, hz])
    fun z hz => by simp [hS, not_le.2 hz]
  have hb := φ.sum_le U (s := n * s + C * Real.log (n + 1) - w) (fun τ hτ => by
    simp only [U] at hτ ⊢; split_ifs at hτ ⊢ with hw
    · linarith [h n _ hτ]
    · exact absurd rfl hτ) (hA.lamNeZero h0)
  rw [addEqCard] at hb
  linarith [φ.valueNonnegPolynomialLe hA h0]

theorem LogCondition_17.le (h : φ.LogCondition_17 T wt s C)
    (hR : PolynomialCondition R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * s := by
  refine aLeB_8 (n := n) (C := C + φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun m hm => ?_
  have hm := (hR.finrankEqSubmodule m).rename (fun v => (matrixInProof_137 (X v) m n).symm) (U := tensorPower (m * n) T)
    (isUnitInProof := fun z => ∑ v, ∑ i, wt v (z v i)) (fun z => by rw [← matrixIdentity_246]; simp) fun z =>
    (sum_comm.trans (sum_congr rfl fun v _ => (matrixEqSum_6 (wt v) _).symm.trans (by simp))).le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  have := h.addLeCard_3 hm (valueNeZero_8 h0 m)
  rw [φ.pow m h0] at this
  push_cast at this ⊢
  linarith

variable (φ)

theorem addDistinct_9 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    BddAbove {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ zMemRange (fun _ a => a) T n τ ≠ 0 ∧
      r = (φ.val (zMemRange (fun _ a => a) T n τ) + gNonneg wt τ) / n} := by
  refine ⟨φ.val T + ∑ v, ∑ a, |wt v a|, ?_⟩
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  rw [div_le_iff₀ (by positivity), sumIdentity_38 wt (finProdFinEquivEq hz)]
  have : ∑ v, ∑ i, wt v (z v i) ≤ ∑ v, ∑ _ : Fin n, ∑ a, |wt v a| :=
    sum_le_sum fun v _ => sum_le_sum fun i _ => (le_abs_self _).trans
      (single_le_sum (fun a _ => abs_nonneg (wt v a)) (mem_univ _))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at this
  nlinarith [φ.mulBoundInProof_107 hp]

theorem logCondition_18 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) :
    φ.LogCondition_17 T wt (φ.sSupInProof_2 T wt) 0 := by
  intro n τ hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
    simpa [sumIdentity_38 wt (finProdFinEquivEq hz)] using φ.mulBoundInProof_107 hp
  have : _ ≤ φ.sSupInProof_2 T wt := le_csSup (φ.addDistinct_9 T wt) ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)] at this
  linarith

theorem addLeMul_5 (hR : PolynomialCondition R (fun _ => w) (tensorPower n T) fun z => ∑ v, ∑ i, wt v (z v i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.sSupInProof_2 T wt :=
  (φ.logCondition_18 T wt).le hR h0

theorem addLeMul_3 (f : ∀ v, Y v → Fin n → X v) (p : ∀ v, Y v → Prop)
    (hR : ∀ x, (∀ v, p v (x v)) → R x = tensorPower n T fun v => f v (x v))
    (hR0Impl : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hw : ∀ x : ∀ v, Y v, (∀ v, p v (x v)) → w ≤ ∑ v, ∑ i, wt v (f v (x v) i)) (h0 : R ≠ 0) :
    φ.val R + w ≤ n * φ.sSupInProof_2 T wt :=
  φ.addLeMul_5 ((PolynomialCondition.reflImpl _ _).comapSubmodule f p hR hR0Impl hw) h0

theorem sBound_5 (h0 : T ≠ 0) (h : ∀ n τ, zMemRange (fun _ a => a) T n τ ≠ 0 →
    φ.val (zMemRange (fun _ a => a) T n τ) + gNonneg wt τ ≤ n * s) : φ.sSupInProof_2 T wt ≤ s := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  let z : ∀ v, Fin 1 → X v := fun v _ => x v
  refine csSup_le ⟨_, 1, fun v => logLeFinrank (fun a => a) (z v), one_pos, Function.ne_iff.2 ⟨z, ?_⟩, rfl⟩
    ?_
  · rwa [iteEqLeftEq (τ := fun v => logLeFinrank (fun a => a) (z v)) (z := z) _ _ fun _ => rfl, tensorPower,
      Fin.prod_univ_one]
  rintro _ ⟨n, τ, hn, hp, rfl⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [h n τ hp]

theorem _root_.ArithmeticProofFramework.FlatRealization.PolynomialCondition.zMemRange {Λ : V → Type} [∀ v, Fintype (Λ v)] (c : ∀ v, X v → Λ v)
    (β : ∀ v, Λ v → ℝ) {τ : ∀ v, Λ v → ℕ} {U : (∀ v, Y v) → ℚ} {isUnitInProof : (∀ v, Y v) → ℝ}
    (h : PolynomialCondition (tensorPower n T) (fun z => ∑ v, ∑ i, β v (c v (z v i))) U isUnitInProof) :
    PolynomialCondition (zMemRange c T n τ) (fun _ => gNonneg β τ) U isUnitInProof :=
  h.comapSubmodule (fun _ a => a) (fun v a => logLeFinrank (c v) a = τ v) (fun _ hx => iteEqLeftEq c T hx)
    (fun _ hx => valueEqZero_70 c T hx) fun _ hx => (sumIdentity_38 β hx).le

theorem LogCondition_17.sBound_5 {φ : GNonnegMonoGNonnegData V} (h : φ.LogCondition_17 T wt s C) (h0 : T ≠ 0) :
    φ.sSupInProof_2 T wt ≤ s :=
  φ.sBound_5 h0 fun n _ hp => h.le ((PolynomialCondition.reflImpl (tensorPower n T) _).zMemRange (fun _ a => a) wt) hp

end GNonnegMonoGNonnegData
end ArithmeticProofFramework.FlatRealization
