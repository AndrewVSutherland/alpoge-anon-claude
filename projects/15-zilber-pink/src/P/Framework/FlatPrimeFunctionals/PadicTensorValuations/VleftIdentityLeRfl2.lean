module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.SInfIntegral
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.Congr
import P.Framework.TensorValuations.LabelledTensors.PolynomialBound
import P.Framework.TensorValuations.LabelledTensors.ExistsPolynomial
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.ComapSubmodule

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem SInfData.prodIdentity_13 {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → SInfData V) :
    ∃ w : SInfData V, ProtectedCondition w.evalEqSum (integralInProof fun i => (z i).evalEqSum) :=
  SInfDataProtectedConditionCondition.integralInProof fun i => SInfDataProtectedConditionCondition.evalEqSum (z i)

section cl
variable {F : TensorValuation P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G)
  (hG0Impl : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG hG0Impl

set_option linter.unusedSectionVars false

theorem mBound_2 (hT : Integral T) (h0 : T ≠ 0) : isAlgClosedIsLocalRing F ℓ G T y ≤ F.val (labelledTensor T y) := by
  haveI := Fact.mk hℓ
  exact ExpPolynomialCondition.mBound_2 hG0Impl (n := 1) (ExpPolynomialCondition.mono hG0Impl (ExpPolynomialCondition.finrankBound_19 hG0Impl (singleIdentity_10 T).1
    (ExpPolynomialCondition.derivativeEqHahnSeries (PadicNormCondition.mapNeZeroPowNeZero hT))) (by simp)) h0 one_pos

theorem impMonoSubset (h : MaxCondition S T) (h0 : S ≠ 0) : isAlgClosedIsLocalRing F ℓ G S y ≤ isAlgClosedIsLocalRing F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := mulPos hG0Impl (h.finrankBound.lamNeZero h0) ha
  exact (hd.finrankBound_19 hG0Impl (h.finrankEqSubmodule n)).mBound_2 hG0Impl h0 hn

theorem addBound_206 (hS : S ≠ 0) (hT : T ≠ 0) :
    isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct S T) y ≤ isAlgClosedIsLocalRing F ℓ G S y + isAlgClosedIsLocalRing F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h2 := half_pos hε
  obtain ⟨n, hn, hS', hT'⟩ := ((eventually_gt_atTop 0).and
    ((atTopInProof_18 hG0Impl hS (lt_add_of_pos_right (isAlgClosedIsLocalRing F ℓ G S y) h2)).and
    (atTopInProof_18 hG0Impl hT (lt_add_of_pos_right (isAlgClosedIsLocalRing F ℓ G T y) h2)))).exists
  have := (ExpPolynomialCondition.finrankBound_19 hG0Impl (ofIsomorphicEquiv_2 S T n).1 (hS'.kroneckerMapEqTrace hG0Impl hT')).mono hG0Impl (mul_add _ _ _).symm.le
  linarith [this.mBound_2 hG0Impl (valueNeZero_9 hS hT) hn]

theorem subringIdentity_3 (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) :
    isAlgClosedIsLocalRing F ℓ G (tensorPower n T) y = n * isAlgClosedIsLocalRing F ℓ G T y := by
  haveI := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · obtain ⟨m, hm, hd⟩ :=
      mulPos hG0Impl h0 (lt_add_of_pos_right (isAlgClosedIsLocalRing F ℓ G T y) (div_pos hε hn'))
    have := ExpPolynomialCondition.finrankBound_19 hG0Impl (S := tensorPower m (tensorPower n T)) (T := tensorPower n (tensorPower m T))
      (MaxCondition.sub' (fun _ x i j => x j i) fun _ => Finset.prod_comm) (hd.finrankEqSubmodule hG0Impl n)
    have := (this.mono hG0Impl (mul_left_comm _ _ _).le).mBound_2 hG0Impl (valueNeZero_8 h0 n) hm
    rwa [mul_add, mul_div_cancel₀ _ hn'.ne'] at this
  · obtain ⟨m, hm, hd⟩ := mulPos hG0Impl (valueNeZero_8 h0 n) ha
    have := (ExpPolynomialCondition.finrankBound_19 hG0Impl (ofIsomorphicEquiv T m n).1 hd).mulLeR hG0Impl h0
    exact le_of_mul_le_mul_left (by rw [← mul_assoc]; exact_mod_cast this) (Nat.cast_pos.2 hm)

private theorem padicValRatBound_2 (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    isAlgClosedIsLocalRing F ℓ G (c • T) y ≤ isAlgClosedIsLocalRing F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn, hd⟩ := mulPos hG0Impl h0 (lt_add_of_pos_right (isAlgClosedIsLocalRing F ℓ G T y) hε)
  have := (hd.smul hG0Impl (c ^ n)).mono hG0Impl
    (s := n * (isAlgClosedIsLocalRing F ℓ G T y + ε - padicValRat ℓ c))
    (le_of_eq (by rw [padicValRat.pow]; push_cast; ring))
  rw [show c ^ n • tensorPower n T = tensorPower n (c • T) from funext fun _ => by
    simp [tensorPower, Finset.prod_mul_distrib]] at this
  linarith [this.mBound_2 hG0Impl (smul_ne_zero hc h0) hn]

theorem padicValRatIdentity_2 (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    isAlgClosedIsLocalRing F ℓ G (c • T) y = isAlgClosedIsLocalRing F ℓ G T y - padicValRat ℓ c := by
  haveI := Fact.mk hℓ
  refine le_antisymm (padicValRatBound_2 hℓ hG hG0Impl h0 hc) ?_
  have := padicValRatBound_2 hℓ hG hG0Impl (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv] at this
  push_cast at this
  linarith

private theorem leOfForallGtImpGeOfDenseMulPosLe {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : CastRingHomCondition A e S T)
    (h0 : S ≠ 0) :
    isAlgClosedIsLocalRing F ℓ G S y ≤ isAlgClosedIsLocalRing F ℓ G T y := by
  haveI := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := mulPos hG0Impl (h.lamNeZero h0) ha
  have := ExpPolynomialCondition.rBound_12 hG hG0Impl (h.finrankEqSubmodule n) (valueNeZero_8 h0 n) hd
  rw [subringIdentity_3 hℓ hG hG0Impl h0 hn] at this
  exact le_of_mul_le_mul_left this (Nat.cast_pos.2 hn)

theorem polynomialBound_2 (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧
      (∀ x, ∃ k : ℤ, tensorPower n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (labelledTensor T y) - isAlgClosedIsLocalRing F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (labelledTensor U y) ≤ n * F.val (labelledTensor T y) - η) := by
  haveI := Fact.mk hℓ
  filter_upwards [atTopInProof_18 hG0Impl h0 (lt_add_of_pos_right (isAlgClosedIsLocalRing F ℓ G T y) hε)] with n hd η
  exact (hd.polynomialBound_2 hG hG0Impl (hT.finrankEqSubmodule n) _).imp fun b ⟨U, hU, hc, hb, hvImpl⟩ =>
    ⟨U, hU, hc, hb, fun h => (hvImpl h).trans_eq (by ring)⟩

private theorem polynomialBound_25 (hS : S ≠ 0) (hT : T ≠ 0) (hU : SInfDataProtectedConditionCondition U) :
    isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct S (tensorKroneckerProduct T U)) y ≤ isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct S T) y + F.val (labelledTensor U y) := by
  linarith [impMonoSubset hℓ hG hG0Impl (ofIsomorphicEquiv_4 S T U).2 (valueNeZero_9 hS (valueNeZero_9 hT hU.lamNeZero)),
    addBound_206 hℓ hG hG0Impl (valueNeZero_9 hS hT) hU.lamNeZero, mBound_2 hℓ hG hG0Impl hU.valuationLeMul hU.lamNeZero]

omit hℓ hG hG0Impl in
private theorem aBound_15 {a : ℝ}
    (h : ∀ z : SInfData V, a ≤ isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct T z.evalEqSum) y - F.val (labelledTensor z.evalEqSum y)) :
    a ≤ sInfPolynomial F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ (by rintro _ ⟨z, rfl⟩; exact h z)

private theorem polynomialLtS {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → sInfPolynomial F ℓ G (T i) y < s) :
    ∃ w : SInfData V, ∀ i, T i ≠ 0 →
      isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct (T i) w.evalEqSum) y - F.val (labelledTensor w.evalEqSum y) < s := by
  let d : ι → SInfData V → ℝ := fun i z => isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct (T i) z.evalEqSum) y - F.val (labelledTensor z.evalEqSum y)
  have hz : ∀ i, ∃ z : SInfData V, T i ≠ 0 → d i z < s := fun i => by
    by_contra! hc
    exact (h i (hc ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (aBound_15 fun z => (hc z).2)
  choose z hz using hz
  have key : ∀ i, T i ≠ 0 → ∀ a b w : SInfData V, ProtectedCondition w.evalEqSum (tensorKroneckerProduct a.evalEqSum b.evalEqSum) → d i w ≤ d i a :=
      fun i hi a b w e => by
    simp only [d]
    linarith [impMonoSubset hℓ hG hG0Impl (MaxCondition.kroneckerMapEqTrace (MaxCondition.reflImpl (T i)) e.1) (valueNeZero_9 hi w.valueNeZero_31),
      polynomialBound_25 hℓ hG hG0Impl hi a.valueNeZero_31 (SInfDataProtectedConditionCondition.evalEqSum b), F.finrankBound e.2.finrankBound y,
      F.mul _ _ y a.valueNeZero_31 b.valueNeZero_31]
  let r : SInfData V → SInfData V → Prop := fun a b => ∀ i, T i ≠ 0 → d i b ≤ d i a
  haveI : IsTrans (SInfData V) r := ⟨fun a b c h1 h2 i hi => (h2 i hi).trans (h1 i hi)⟩
  haveI : Nonempty (SInfData V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed r id := fun a b => by
    obtain ⟨w, e⟩ := SInfDataProtectedConditionCondition.kroneckerMapEqTrace (SInfDataProtectedConditionCondition.evalEqSum a) (SInfDataProtectedConditionCondition.evalEqSum b)
    exact ⟨w, (key · · a b w e),
      (key · · b a w ⟨e.1.trans (ofIsomorphicEquiv_5 _ _).1, (ofIsomorphicEquiv_5 _ _).1.trans e.2⟩)⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : lamInProof F ℓ G y)
include ht

theorem polynomialBound_47 (h0 : T ≠ 0) (z : SInfData V) :
    sInfPolynomial F ℓ G T y ≤ isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct T z.evalEqSum) y - F.val (labelledTensor z.evalEqSum y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have := impMonoSubset hℓ hG hG0Impl (S := T x • w.evalEqSum) (T := tensorKroneckerProduct T w.evalEqSum)
    (MaxCondition.sub' (fun v a => (x v, a)) fun _ => by simp [tensorKroneckerProduct])
    (smul_ne_zero hx w.valueNeZero_31)
  rw [padicValRatIdentity_2 hℓ hG hG0Impl w.valueNeZero_31 hx] at this
  linarith [ht w]

private theorem polynomialBound_38 (h0 : T ≠ 0) (hU : SInfDataProtectedConditionCondition U) :
    sInfPolynomial F ℓ G T y ≤ isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct T U) y - F.val (labelledTensor U y) := by
  obtain ⟨w, e⟩ := hU
  linarith [impMonoSubset hℓ hG hG0Impl (MaxCondition.kroneckerMapEqTrace (MaxCondition.reflImpl T) e.1) (valueNeZero_9 h0 w.valueNeZero_31),
    polynomialBound_47 hℓ hG hG0Impl ht h0 w, F.congr e y]

theorem polynomialBound_17 (hT : Integral T) (h0 : T ≠ 0) : sInfPolynomial F ℓ G T y ≤ F.val (labelledTensor T y) := by
  let z : SInfData V := ⟨0, Fin.elim0, Fin.elim0⟩
  linarith [polynomialBound_47 hℓ hG hG0Impl ht h0 z, F.mul T z.evalEqSum y h0 z.valueNeZero_31,
    mBound_2 hℓ hG hG0Impl (hT.kroneckerMapEqTrace z.valuationLeMul) (valueNeZero_9 h0 z.valueNeZero_31)]

theorem subIdentity_60 (h0 : T ≠ 0) : sInfPolynomial F ℓ G ((ℓ : ℚ) • T) y = sInfPolynomial F ℓ G T y - 1 := by
  have hValueNonneg_25 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hk (z : SInfData V) :
      isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct ((ℓ : ℚ) • T) z.evalEqSum) y = isAlgClosedIsLocalRing F ℓ G (tensorKroneckerProduct T z.evalEqSum) y - 1 := by
    rw [show tensorKroneckerProduct ((ℓ : ℚ) • T) z.evalEqSum = (ℓ : ℚ) • tensorKroneckerProduct T z.evalEqSum from
        funext fun _ => by simp [tensorKroneckerProduct, mul_assoc],
      padicValRatIdentity_2 hℓ hG hG0Impl (valueNeZero_9 h0 z.valueNeZero_31) hValueNonneg_25, padicValRat.self hℓ.one_lt]
    simp
  refine le_antisymm (le_sub_iff_add_le.2 (aBound_15 fun z => ?_)) (aBound_15 fun z => ?_) <;>
    linarith [hk z, polynomialBound_47 hℓ hG hG0Impl ht (smul_ne_zero hValueNonneg_25 h0) z, polynomialBound_47 hℓ hG hG0Impl ht h0 z]

theorem aBoundPolynomialBoundLe (h : MaxCondition S T) (h0 : S ≠ 0) : sInfPolynomial F ℓ G S y ≤ sInfPolynomial F ℓ G T y :=
  aBound_15 fun z => by
    linarith [polynomialBound_47 hℓ hG hG0Impl ht h0 z,
      impMonoSubset hℓ hG hG0Impl (MaxCondition.kroneckerMapEqTrace h (MaxCondition.reflImpl z.evalEqSum)) (valueNeZero_9 h0 z.valueNeZero_31)]

theorem addBound_347 (hS : S ≠ 0) (hT : T ≠ 0) :
    sInfPolynomial F ℓ G (tensorKroneckerProduct S T) y ≤ sInfPolynomial F ℓ G S y + sInfPolynomial F ℓ G T y :=
  sub_le_iff_le_add.1 <| aBound_15 fun z => sub_le_comm.1 <| aBound_15 fun w => by
    linarith [polynomialBound_38 hℓ hG hG0Impl ht (valueNeZero_9 hS hT) ((SInfDataProtectedConditionCondition.evalEqSum z).kroneckerMapEqTrace (SInfDataProtectedConditionCondition.evalEqSum w)),
      impMonoSubset hℓ hG hG0Impl (S := tensorKroneckerProduct (tensorKroneckerProduct S T) (tensorKroneckerProduct z.evalEqSum w.evalEqSum)) (T := tensorKroneckerProduct (tensorKroneckerProduct S z.evalEqSum) (tensorKroneckerProduct T w.evalEqSum))
        (MaxCondition.sub' (fun _ p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) fun _ => by simp only [tensorKroneckerProduct]; ring)
        (valueNeZero_9 (valueNeZero_9 hS hT) (valueNeZero_9 z.valueNeZero_31 w.valueNeZero_31)),
      addBound_206 hℓ hG hG0Impl (valueNeZero_9 hS z.valueNeZero_31) (valueNeZero_9 hT w.valueNeZero_31),
      F.mul z.evalEqSum w.evalEqSum y z.valueNeZero_31 w.valueNeZero_31]

theorem mulIdentity_675 (n : ℕ) (h0 : T ≠ 0) : sInfPolynomial F ℓ G (tensorPower n T) y = n * sInfPolynomial F ℓ G T y := by
  rcases n with _ | n
  · refine le_antisymm ?_ (aBound_15 fun z => ?_)
    · simpa [F.pow] using
        polynomialBound_17 hℓ hG hG0Impl ht (T := tensorPower 0 T) (fun _ => ⟨1, by simp [tensorPower]⟩) (valueNeZero_8 h0 0)
    · push_cast
      linarith [ht z, impMonoSubset hℓ hG hG0Impl (S := z.evalEqSum) (T := tensorKroneckerProduct (tensorPower 0 T) z.evalEqSum)
        (MaxCondition.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [tensorKroneckerProduct, tensorPower]) z.valueNeZero_31]
  have hm' : (0 : ℝ) < ↑(n + 1) := by positivity
  refine le_antisymm ((div_le_iff₀' hm').1 (aBound_15 fun z => ?_)) (aBound_15 fun z => ?_)
  · rw [div_le_iff₀ hm']
    linarith [polynomialBound_38 hℓ hG hG0Impl ht (valueNeZero_8 h0 (n + 1)) ((SInfDataProtectedConditionCondition.evalEqSum z).finrankEqSubmodule (n + 1)),
      impMonoSubset hℓ hG hG0Impl (ofIsomorphicEquiv_2 T z.evalEqSum (n + 1)).2
        (valueNeZero_9 (valueNeZero_8 h0 _) (valueNeZero_8 z.valueNeZero_31 _)),
      subringIdentity_3 hℓ hG hG0Impl (valueNeZero_9 h0 z.valueNeZero_31) n.succ_pos, F.pow z.evalEqSum y (n + 1)]
  · have := mul_le_mul_of_nonneg_left (polynomialBound_47 hℓ hG hG0Impl ht h0 z) hm'.le
    have := subringIdentity_3 hℓ hG hG0Impl (valueNeZero_9 h0 z.valueNeZero_31) n.succ_pos
    have := impMonoSubset hℓ hG hG0Impl (S := tensorPower (n + 1) (tensorKroneckerProduct T z.evalEqSum))
      (T := tensorKroneckerProduct (tensorPower (n + 1) T) (tensorKroneckerProduct z.evalEqSum (tensorPower n z.evalEqSum)))
      (MaxCondition.sub' (fun _ x => (fun i => (x i).1, (x 0).2, fun j => (x j.succ).2)) fun _ => by
        simp only [tensorPower, tensorKroneckerProduct, Fin.prod_univ_succ, Finset.prod_mul_distrib])
      (valueNeZero_8 (valueNeZero_9 h0 z.valueNeZero_31) _)
    push_cast at *
    linarith [polynomialBound_25 hℓ hG hG0Impl (valueNeZero_8 h0 (n + 1)) z.valueNeZero_31 ((SInfDataProtectedConditionCondition.evalEqSum z).finrankEqSubmodule n),
      F.pow z.evalEqSum y n]

theorem sumLeLog_7 {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → sInfPolynomial F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    sInfPolynomial F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  haveI := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := polynomialLtS hℓ hG hG0Impl T
    fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have := sumLeLog_2 hG0Impl (fun i => tensorKroneckerProduct (T i) w.evalEqSum) (s := s + ε + F.val (labelledTensor w.evalEqSum y))
    (fun i hi => by
      linarith [hw i fun h => hi (by ext; simp [h, tensorKroneckerProduct])])
    (by rw [← sumIdentity_145 T w.evalEqSum]; exact valueNeZero_9 h0 w.valueNeZero_31)
  rw [← sumIdentity_145 T w.evalEqSum] at this
  linarith [polynomialBound_47 hℓ hG hG0Impl ht h0 w]

theorem aBoundExistsPolynomialLe {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : CastRingHomCondition A e S T)
    (h0 : S ≠ 0) :
    sInfPolynomial F ℓ G S y ≤ sInfPolynomial F ℓ G T y :=
  aBound_15 fun z => by
    obtain ⟨B, hB⟩ := h.existsPolynomial_3 z.evalEqSum
    linarith [polynomialBound_47 hℓ hG hG0Impl ht h0 z, leOfForallGtImpGeOfDenseMulPosLe hℓ hG hG0Impl hB (valueNeZero_9 h0 z.valueNeZero_31)]

theorem logCard_15 {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V)
    (h0 : T ≠ 0) :
    sInfPolynomial F ℓ G (tensorKroneckerProduct T (equalityTensor (A := M) U)) y =
      sInfPolynomial F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hu := F.logCard_2 (A := M) U y
  have hu0 := neIffArbitrary (A := M) U
  refine le_antisymm ?_ (aBound_15 fun z => ?_)
  · linarith [addBound_347 hℓ hG hG0Impl ht h0 hu0, polynomialBound_17 hℓ hG hG0Impl ht (integralInProof_2 (A := M) U) hu0]
  · linarith [impMonoSubset hℓ hG hG0Impl (ofIsomorphicEquiv_4 T (equalityTensor (A := M) U) z.evalEqSum).2
        (valueNeZero_9 h0 (valueNeZero_9 hu0 z.valueNeZero_31)),
      polynomialBound_38 hℓ hG hG0Impl ht h0 ((SInfDataProtectedConditionCondition.existsEqSuccOfNeZeroCardNeZero (M := M) U).kroneckerMapEqTrace (SInfDataProtectedConditionCondition.evalEqSum z)),
      F.mul _ _ y hu0 z.valueNeZero_31]

def vleftIdentityLeRfl : GNonnegMonoGNonnegData V where
  val T := sInfPolynomial F ℓ G T y
  G := G
  g U := F.g fun v : U => y v
  g_nonneg _ := F.valueNonneg_17 _
  subalgebraBound_2 U := ((polynomialGNonneg F y).subalgebraBound_2 U).trans hG
  mono := aBoundPolynomialBoundLe hℓ hG hG0Impl ht
  leAntisymmKerEq := addBound_347 hℓ hG hG0Impl ht
  pow := mulIdentity_675 hℓ hG hG0Impl ht
  sum_le T _ := sumLeLog_7 hℓ hG hG0Impl ht T
  valueNonnegPolynomialLe := aBoundExistsPolynomialLe hℓ hG hG0Impl ht
  unit := logCard_15 hℓ hG hG0Impl ht
end cl

end ArithmeticProofFramework.FlatRealization
