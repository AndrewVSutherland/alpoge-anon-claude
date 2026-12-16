module

public import P.Framework.TensorValuations.LabelSpaceGeometry.TensorValuationSpec
import P.Framework.TensorValuations.LabelSpaceGeometry.SubProtected
import P.Framework.TensorValuations.LabelSpaceGeometry.ComapComapSubmoduleInlToRightData

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem IsRationalTensorRestriction.expBound_12 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      IsRationalTensorRestriction (tensorPower n S) (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) (tensorPower n T)) := by
  exact SpaceAnalyticAtCondition.expBound_57 h0 h hη

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem comapSubmoduleIdentity_31 {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.comapSubmodule Sum.inl = F ∧
      ∀ x : LabelledTensor (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comapSubmodule (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with _ | _
  · exact SpaceAnalyticAtCondition.comapSubmoduleIdentity_32 F σ hw1
  · exact SpaceAnalyticAtCondition.comapSubmoduleIdentity_44 F σ hw hw1

theorem evalLePow (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧
      F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (labelledTensor T m) ≤ (1 - r) * F.val (labelledTensor T y) + r * F.val (labelledTensor T y') := by
  obtain ⟨G, hG1Impl, hG⟩ := F.comapSubmoduleIdentity_31 (Z := V) (fun b => cond b r (1 - r))
    (Bool.forall_bool.mpr ⟨sub_nonneg.mpr hr.2, hr.1⟩) (by simp) fun b => cond b y' y
  have hi : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← hG1Impl]; simp
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := hG (labelledTensor (equalityTensor (A := Bool) (univ : Finset (Fin 2))) ![a, b])
    simp only [Fintype.sum_bool, cond_true, cond_false] at this
    rw [← comapSubmoduleIdentity_4, ← comapSubmoduleIdentity_4]
    simp only [d, g, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right this (Real.log_nonneg one_le_two)
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h1 := hd (.inl (y v)) (.inr v)
    have h2 := hd (.inr v) (.inl (y' v))
    have h3 := G.addBound_12 (.inl (y v)) (.inr v) (.inl (y' v))
    simp only [Sum.elim_inl, Sum.elim_inr, id, F.valueEqZero_35, mul_zero, add_zero, zero_add, hi]
      at h1 h2 h3
    have c := G.distBound_5 (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr
      (by rw [hi]; linarith) (by rw [hi]; linarith) (.inl (m v))
    rw [hi, hi, hi, F.orCommEq (y' v), (h v).1, (h v).2] at c
    have c0 : G.d (.inr v) (.inl (m v)) ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm c0 (sq_nonneg _))
  have hm := G.logBound_48 T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  simp only [Function.comp_apply, hz, mul_zero, sum_const_zero, add_zero] at hm
  have hb := hG (labelledTensor T Sum.inr)
  simp only [Fintype.sum_bool, cond_true, cond_false, comapSubmoduleIdentity_14, Sum.elim_comp_inr] at hb
  have e : F.val (labelledTensor T m) = G.val (labelledTensor T (Sum.inl ∘ m)) := by rw [← hG1Impl]; rfl
  linarith

end TensorValuation

end ArithmeticProofFramework
