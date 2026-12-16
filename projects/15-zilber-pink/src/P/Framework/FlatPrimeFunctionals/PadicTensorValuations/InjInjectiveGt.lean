module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.CatIteEqLeft
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.HsNeIffTheory
open ArbitraryCatTheory
variable {V : Type} [Fintype V] [DecidableEq V] (φ : GNonnegMonoGNonnegData V)

section iteNeRightIff_2
variable {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem sSupBound_10 {S T : (∀ v, X v) → ℚ} (d : ∀ v, X v → ℕ) (e : ℕ)
    (hT : ∀ x, T x ≠ 0 → e ≤ ∑ v, d v (x v))
    (hS : ∀ x, S x = if ∑ v, d v (x v) = e then T x else 0) (h0 : S ≠ 0) (wt : ∀ v, X v → ℝ) :
    φ.sSupInProof_2 S wt ≤ φ.sSupInProof_2 T wt := by
  classical
  refine φ.sSupBound_4 (A := fun v a b => if a = b then Polynomial.X ^ d v a else 0) (e := e)
    (polynomialIff_2.2 fun x => ?_) h0 fun x z _ hA => ?_
  · rw [hS, polynomialInProof_19, sum_eq_single x (fun z _ hz => ?_) (by simp)]
    · by_cases hx : T x = 0
      · exact ⟨0, by simp [hx]⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hT x hx)
      refine ⟨Polynomial.X ^ k * Polynomial.C (T x), ?_, by cases k <;> simp [hk]⟩
      simp [Polynomial.map_pow, prod_pow_eq_pow_sum, hk, pow_add, mul_assoc]
    obtain ⟨v, hvImpl⟩ := Function.ne_iff.1 hz
    rw [prod_eq_zero (mem_univ v) (by simp [Ne.symm hvImpl]), zero_mul]
  · obtain rfl : x = z := funext fun v => of_not_not fun h => hA v (by simp [h])
    exact le_rfl

theorem sSupLeB {Λ : V → Type} [∀ v, Fintype (Λ v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (c : ∀ v, X v → Λ v) (c' : ∀ v, Y v → Λ v) (β β' : ∀ v, Λ v → ℝ)
    (h0 : S ≠ 0)
    (h : ∀ n τ, zMemRange c S n τ ≠ 0 → zMemRange c' T n τ ≠ 0 ∧
      φ.val (zMemRange c S n τ) + gNonneg β τ ≤ φ.val (zMemRange c' T n τ) + gNonneg β' τ) :
    (φ.sSupInProof_2 S fun v a => β v (c v a)) ≤ φ.sSupInProof_2 T fun v a => β' v (c' v a) := by
  refine aLeB_8 (C := φ.G * ∑ v, (Fintype.card (Λ v) : ℝ)) (n := 1) fun m _ => ?_
  obtain ⟨τ, hτ, hle⟩ := φ.coeffDistinct c β h0 m
  obtain ⟨hT, hST⟩ := h m τ hτ
  have := φ.addLeSSup c' β' T m τ hT
  rw [mul_one, mul_assoc]
  linarith

theorem powEqSub {a : ℚ} (ha : a ≠ 0)
    (h : ∀ T : (∀ v, X v) → ℚ, T ≠ 0 → φ.val (a • T) = φ.val T - 1)
    {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (k : ℕ) : φ.val (a ^ k • T) = φ.val T - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, h _ (smul_ne_zero (pow_ne_zero k ha) h0), ih]
    push_cast
    ring

end iteNeRightIff_2

section maskInProof
variable {N N' : InjInjectiveCatData V} (o : V)

theorem addIdentity_491 (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) (c : ℝ) :
    N.val φ o (fun a => w a + c) = N.val φ o w + c := by
  refine le_antisymm (InjInjectiveCatData.addBound_90 φ o h0 fun _ => le_rfl) ?_
  have := InjInjectiveCatData.addBound_90 φ o h0 (w := w) (w' := fun a => w a + c) (c := -c) fun _ => by simp
  linarith

section unit
variable {o} {M : Type} [Fintype M] {S : Finset V} (ho : o ∈ S) (m₀ : M)

omit [Fintype V] [Fintype M] in
include ho in
theorem injectiveGt_19 (N : InjInjectiveCatData V) :
    Function.Injective fun (p : N.U × M) (v : V) => (N.l p.1 v, if v ∈ S then p.2 else m₀) :=
  fun p q h => Prod.ext (N.inj (funext fun v => congrArg Prod.fst (congrFun h v)))
    (by simpa [ho] using congrArg Prod.snd (congrFun h o))

def injInjectiveGt (N : InjInjectiveCatData V) : InjInjectiveCatData V where
  U := N.U × M
  X := N.X × M
  c p := N.c p.1
  l p v := (N.l p.1 v, if v ∈ S then p.2 else m₀)
  inj := injectiveGt_19 ho m₀ N

theorem logIdentity_35 (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (injInjectiveGt ho m₀ N).val φ o (fun a => w a.1) =
    N.val φ o w + φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨u, hu⟩ := h0
  refine (InjInjectiveCatData.aevalEqC (N := N.cat (fun _ => true) ho m₀) (w := fun a : N.X × M => w a.1) φ o
    (fun p => ⟨p, Or.inl rfl⟩) (fun q => ⟨q.1, rfl⟩) (fun _ => rfl) (fun _ _ _ => Iff.rfl)
    ⟨(u, m₀), hu⟩ fun _ => rfl).trans
    ((InjInjectiveCatData.catEqLog (b := fun _ => true) φ ho m₀ (fun _ _ => rfl) ⟨u, hu⟩ w).trans ?_)
  simpa using addIdentity_491 φ o ⟨u, hu⟩ w (φ.g S * Real.log (Fintype.card M))

end unit

open Classical in
theorem mulSumMulIteLe (A : V → N'.X → N.X → ℤ) (k : N'.U → N.U → ℤ)
    (hA : ∀ u x, ∏ v, A v (x v) (N.l u v) = ∑ u', if x = N'.l u' then k u' u else 0)
    (hc : ∀ u', N'.c u' = ∑ u, k u' u * N.c u) (h0 : ∃ u, N'.c u ≠ 0) {w' : N'.X → ℝ}
    {w : N.X → ℝ} (hw : ∀ u' u, k u' u ≠ 0 → w' (N'.l u' o) ≤ w (N.l u o)) :
    N'.val φ o w' ≤ N.val φ o w := by
  unfold InjInjectiveCatData.val
  refine φ.sSupBound A (fun x => ?_) (InjInjectiveCatData.valueNeZero_31 h0) fun x z hz hA' => ?_
  · simp only [applyTensorMaps, InjInjectiveCatData.evalEqSum, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq', sum_ite_eq, mem_univ, ↓reduceIte, ← Int.cast_prod, hA, Int.cast_sum,
      Int.cast_ite, Int.cast_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u' _ => ?_
    by_cases hx : x = N'.l u' <;> simp [hx, hc]
  · obtain ⟨u, rfl⟩ := InjInjectiveCatData.zIdentity_29 hz
    have hp : ∏ v, A v (x v) (N.l u v) ≠ 0 := prod_ne_zero_iff.2 fun v _ => hA' v
    rw [hA u x] at hp
    obtain ⟨u', -, hu'⟩ := exists_ne_zero_of_sum_ne_zero hp
    obtain rfl : x = N'.l u' := of_not_not fun hx => by simp [hx] at hu'
    simpa using hw u' u (by simpa using hu')

end maskInProof
end ArithmeticProofFramework.FlatRealization.HsNeIffTheory
