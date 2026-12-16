module

public import P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule
import Q.WittVectorsAndTensors.TensorValuationMetrics.Module

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework.SpaceAnalyticAtCondition

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def MvPolynomialSubmoduleSubgroupData (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  IsRationalTensorRestriction S (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) T)

theorem MvPolynomialSubmoduleSubgroupData.univUnivSub {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsRationalTensorRestriction S (tensorKroneckerProduct (equalityTensor (A := A) univ) T)) :
    MvPolynomialSubmoduleSubgroupData J S T := by
  let e := Fintype.equivFinOfCardEq hA
  exact h.trans (IsRationalTensorRestriction.sub' (fun _ z => (e z.1, z.2)) fun _ => by simp [tensorKroneckerProduct, equalityTensor])

theorem MvPolynomialSubmoduleSubgroupData.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h' : IsRationalTensorRestriction S' S) (h : MvPolynomialSubmoduleSubgroupData J S T) : MvPolynomialSubmoduleSubgroupData J S' T := h'.trans h

theorem MvPolynomialSubmoduleSubgroupData.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : MvPolynomialSubmoduleSubgroupData J S T) (h' : IsRationalTensorRestriction T T') : MvPolynomialSubmoduleSubgroupData J S T' := h.trans ((IsRationalTensorRestriction.reflImpl _).kroneckerMapEqTrace h')

protected theorem MvPolynomialSubmoduleSubgroupData.kroneckerMapEqTrace {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : MvPolynomialSubmoduleSubgroupData J S T) (h' : MvPolynomialSubmoduleSubgroupData J' S' T') :
    MvPolynomialSubmoduleSubgroupData (J * J') (tensorKroneckerProduct S S') (tensorKroneckerProduct T T') := by
  refine MvPolynomialSubmoduleSubgroupData.univUnivSub (A := Fin J × Fin J') (by simp) <| (IsRationalTensorRestriction.kroneckerMapEqTrace h h').trans <|
    IsRationalTensorRestriction.trans ?_ ((ofIsomorphicEquiv_6 univ).1.finrankBound.kroneckerMapEqTrace (IsRationalTensorRestriction.reflImpl (tensorKroneckerProduct T T')))
  exact IsRationalTensorRestriction.sub' (fun v (z : (Fin J × Y v) × Fin J' × Y' v) => ((z.1.1, z.2.1), z.1.2, z.2.2))
    fun _ => by simp only [tensorKroneckerProduct]; ring

protected theorem MvPolynomialSubmoduleSubgroupData.finrankEqSubmodule {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : MvPolynomialSubmoduleSubgroupData J S T)
    (n : ℕ) : MvPolynomialSubmoduleSubgroupData (J ^ n) (tensorPower n S) (tensorPower n T) :=
  MvPolynomialSubmoduleSubgroupData.univUnivSub (A := Fin n → Fin J) (by simp) <| (IsRationalTensorRestriction.finrankEqSubmodule h n).trans <|
    (ofIsomorphicEquiv_2 _ _ n).1.finrankBound.trans ((ofIsomorphicEquiv_3 univ n).1.finrankBound.kroneckerMapEqTrace (IsRationalTensorRestriction.reflImpl _))

theorem MvPolynomialSubmoduleSubgroupData.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    MvPolynomialSubmoduleSubgroupData (Fintype.card (∀ v, X v)) S T := by
  classical
  refine MvPolynomialSubmoduleSubgroupData.univUnivSub rfl <| (IsRationalTensorRestriction.mvPolynomialIdentity S id fun x _ => ⟨x, rfl⟩).trans <|
    IsRationalTensorRestriction.trans ?_ ((IsRationalTensorRestriction.reflImpl _).kroneckerMapEqTrace (IsRationalTensorRestriction.prodGt_7 (fun _ (_ : Unit) => 1) hT))
  exact IsRationalTensorRestriction.sub' (fun _ a => (a, ())) fun _ => by simp [tensorKroneckerProduct]

theorem pushInProof_6 (S : (∀ v, X v) → ℚ) : IsRationalTensorRestriction S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hx | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => (IsEmpty.false x).elim⟩
  · exact IsRationalTensorRestriction.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem pushInProof_9 (S : (∀ v, X v) → ℚ) : IsRationalTensorRestriction (push id S) S :=
  IsRationalTensorRestriction.sub' (fun v z => z v) fun _ => rfl

theorem matrixBound_171 [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) {φ : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ V → ℝ}
    (hφ : MulUnusedSectionVarsTheory.submoduleAddSubmonoid φ) : φ (MulUnusedSectionVarsTheory.matrixInProof_26 (push id S)) ≤ φ (MulUnusedSectionVarsTheory.matrixInProof_26 (push id T)) := by
  obtain ⟨F, hF⟩ := TensorValuation.logIdentity_8 hφ
  have key := h F
  rw [hF, hF] at key
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (pushNeZero h0 id)
  have h1 := hφ.logBound_2 _ t ht
  rcases (hφ.valueNonneg_3 (MulUnusedSectionVarsTheory.matrixInProof_26 (push id S))).eq_or_lt with h2 | h2
  · rw [← h2]; linarith
  · exact (Real.log_le_log_iff h2 (by linarith)).1 key

theorem subLeRexp [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ MvPolynomialSubmoduleSubgroupData J (tensorPower (m * k) S) (tensorPower (m * k) T) := by
  haveI : Inhabited V := Classical.inhabited_of_nonempty ‹_›
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (valueNeZero_8 (pushNeZero h0 id) k)
  obtain ⟨m, J, hm, hJImpl, R, hR, hS⟩ := MulUnusedSectionVarsTheory.evalIdentity_3 (MulUnusedSectionVarsTheory.finrankEqSubmodule k (push id S))
    (MulUnusedSectionVarsTheory.finrankEqSubmodule k (push id T)) ht fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.valueNonneg_3 _) (matrixBound_171 h0 h hφ) k
  refine ⟨m, J, hm, hJImpl, MvPolynomialSubmoduleSubgroupData.left ((ofIsomorphicEquiv S m k).1.finrankBound.trans (((pushInProof_6 S).finrankEqSubmodule k).finrankEqSubmodule m))
    (MvPolynomialSubmoduleSubgroupData.right ?_ ((((pushInProof_9 T).finrankEqSubmodule k).finrankEqSubmodule m).trans (ofIsomorphicEquiv T m k).2.finrankBound))⟩
  have := IsRationalTensorRestriction.mprInProof (T := tensorPower m (tensorPower k (push id T))) hR
  rwa [← hS] at this

theorem MvPolynomialSubmoduleSubgroupData.detGtFromBlocks [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : MvPolynomialSubmoduleSubgroupData J (tensorPower N S) (tensorPower N T)) (l r : ℕ) :
    MvPolynomialSubmoduleSubgroupData (J ^ l * Fintype.card (∀ v, X v) ^ r) (tensorPower (l * N + r) S) (tensorPower (l * N + r) T) :=
  MvPolynomialSubmoduleSubgroupData.left (singleEqMul S _ r).1.finrankBound <| MvPolynomialSubmoduleSubgroupData.right (.kroneckerMapEqTrace (MvPolynomialSubmoduleSubgroupData.left (ofIsomorphicEquiv S l N).1.finrankBound <|
    MvPolynomialSubmoduleSubgroupData.right (h.finrankEqSubmodule l) (ofIsomorphicEquiv T l N).2.finrankBound) ((MvPolynomialSubmoduleSubgroupData.card S h0).finrankEqSubmodule r)) (singleEqMul T _ r).2.finrankBound

theorem powLeExp_2 {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (hJImpl : J ≤ 2 ^ m)
    (hn : l * (m * k) ≤ n) : ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ (Real.exp 1 ^ m) ^ l := by
        push_cast; gcongr; exact (Nat.cast_le.2 hJImpl).trans (by push_cast; gcongr)
    _ = Real.exp (l * (m * 1)) := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ ≤ Real.exp (η * n) := Real.exp_le_exp.2 (by
        nlinarith [mul_le_mul_of_nonneg_left hn' hη, mul_le_mul_of_nonneg_left hk
          (mul_nonneg (Nat.cast_nonneg l) (Nat.cast_nonneg m) : (0 : ℝ) ≤ l * m)])

theorem expBound_57 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ MvPolynomialSubmoduleSubgroupData J (tensorPower n S) (tensorPower n T) := by
  have hk : 1 ≤ η / 2 * ⌈2 / η⌉₊ := by
    have := (div_le_iff₀ hη).1 (Nat.le_ceil (2 / η))
    linarith
  obtain ⟨m, J, hm, hJImpl, hc⟩ := subLeRexp h0 h ⌈2 / η⌉₊
  have hN : 0 < m * ⌈2 / η⌉₊ := Nat.mul_pos hm (Nat.ceil_pos.2 (by positivity))
  filter_upwards [(Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
    (half_pos hη))).eventually_ge_atTop
      (((Fintype.card (∀ v, X v) + 1) ^ (m * ⌈2 / η⌉₊) : ℕ) : ℝ)] with n hn
  refine ⟨_, ?_, Nat.div_add_mod' n (m * ⌈2 / η⌉₊) ▸ hc.detGtFromBlocks h0 (n / _) (n % _)⟩
  have h2 : ((Fintype.card (∀ v, X v) ^ (n % (m * ⌈2 / η⌉₊)) : ℕ) : ℝ) ≤
      ((Fintype.card (∀ v, X v) + 1) ^ (m * ⌈2 / η⌉₊) : ℕ) := Nat.cast_le.2 <|
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.mod_lt n hN).le)
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul (powLeExp_2 hk hJImpl (Nat.div_mul_le_self _ _)) (h2.trans hn) (Nat.cast_nonneg _)
    (Real.exp_pos _).le

end ArithmeticProofFramework.SpaceAnalyticAtCondition
