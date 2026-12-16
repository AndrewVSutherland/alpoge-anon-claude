import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.InterpolationDeterminants.SubsemiringClassOfSub
set_option autoImplicit false

namespace CanonicalHeights.P.SubAddEqAddSubImpCongrLeftTheory
open Matrix
variable {ι T : Type} [Fintype ι] {y : T → ι → Q}
theorem mono (ne : ∀ a, y a ≠ 0) (S : Set T) {n m : ℕ} (h : n ≤ m) : rowInProof_2 m y S ⊆ rowInProof_2 n y S := by
  induction h with
  | refl => exact subset_rfl
  | @step m _ ih =>
    refine fun b hb => ih fun p hp => ?_
    obtain ⟨k, mvPolynomialInProof⟩ := Function.ne_iff.1 (ne b)
    have a1 : (∑ w, p w • fun z : ι → Q => ∏ s, z (w s)) ∈ IsAlgebraicSubfieldCondition.V Q ι m :=
      Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    have a2 : (fun z : ι → Q => z k) ∈ IsAlgebraicSubfieldCondition.V Q ι 1 := Submodule.subset_span ⟨fun _ => k, funext fun z => by simp⟩
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 (IsAlgebraicSubfieldCondition.mulMemAdd_23 a1 a2)
    have smImpl : ∀ z, q ⬝ᵥ optionEquivLeftEqZero (m + 1) z = (p ⬝ᵥ optionEquivLeftEqZero m z) * z k := fun z => by
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, dotProduct, optionEquivLeftEqZero] using congrFun hq z
    exact (mul_eq_zero.1 ((smImpl _).symm.trans (hb q fun a ha => by rw [smImpl, hp a ha, zero_mul]))).resolve_right mvPolynomialInProof
variable [AddCommGroup T] {L : matrixInProof_18 ι}
theorem algebraicIndependentEqZero (c : MatrixAckData y L) (w : T) {e : ℕ} (p : subringInProof_4 e ι) {S : Set T} {b : T} (hb : b ∈ rowInProof_2 (2 * e) y S) :
    ((∀ a ∈ S, p ⬝ᵥ optionEquivLeftEqZero e (y (w + a)) = 0) → p ⬝ᵥ optionEquivLeftEqZero e (y (w + b)) = 0) ∧
      ((∀ a ∈ S, p ⬝ᵥ optionEquivLeftEqZero e (y (w - a)) = 0) → p ⬝ᵥ optionEquivLeftEqZero e (y (w - b)) = 0) := by
  choose t t0 ht using c.add w
  have q : ∀ r, (fun z => castGtNeSec L (y w) z r) ∈ IsAlgebraicSubfieldCondition.V Q ι 2 := fun r => by
    rw [show (fun z => castGtNeSec L (y w) z r) = ∑ u, (L r u * optionEquivLeftEqZero 2 (y w) u.1) • fun z : ι → Q => ∏ s, z (u.2 s) from funext fun z => by
      simp only [castGtNeSec, mulVec, dotProduct, evalEqSum, optionEquivLeftEqZero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have key : ∀ (φ : T → T) (u : T → Q) (r : ι → ι × ι), u b ≠ 0 → (∀ a j, castGtNeSec L (y w) (y a) (r j) = u a * y (φ a) j) →
      (∀ a ∈ S, p ⬝ᵥ optionEquivLeftEqZero e (y (φ a)) = 0) → p ⬝ᵥ optionEquivLeftEqZero e (y (φ b)) = 0 := fun φ u r u0 h hp => by
    obtain ⟨q', hq⟩ := IsAlgebraicSubfieldCondition.comp (fun z j => castGtNeSec L (y w) z (r j)) (fun j => q _) p
    have smImpl : ∀ a, q' ⬝ᵥ optionEquivLeftEqZero (2 * e) (y a) = u a ^ e * (p ⬝ᵥ optionEquivLeftEqZero e (y (φ a))) := fun a => (hq _).trans (by
      simp only [h, optionEquivLeftEqZero, dotProduct, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum,
        mul_left_comm])
    exact (mul_eq_zero.1 ((smImpl b).symm.trans (hb q' fun a ha => by rw [smImpl, hp a ha, mul_zero]))).resolve_left (pow_ne_zero e u0)
  obtain ⟨k, mvPolynomialInProof⟩ := Function.ne_iff.1 (c.ne (w - b))
  obtain ⟨l, analyticAtInProof⟩ := Function.ne_iff.1 (c.ne (w + b))
  exact ⟨key (w + ·) (fun a => t a * y (w - a) k) (·, k) (mul_ne_zero (t0 b) mvPolynomialInProof) fun a j => (congrFun (ht a) _).trans (by
      simp only [Pi.smul_apply, evalEqSum, smul_eq_mul]; ring),
    key (w - ·) (fun a => t a * y (w + a) l) (l, ·) (mul_ne_zero (t0 b) analyticAtInProof) fun a j => (congrFun (ht a) _).trans (by
      simp only [Pi.smul_apply, evalEqSum, smul_eq_mul]; ring)⟩
end CanonicalHeights.P.SubAddEqAddSubImpCongrLeftTheory
open CanonicalHeights CanonicalHeights.P.SubAddEqAddSubImpCongrLeftTheory in
theorem CanonicalHeights.P.subgroupInProof_5 : CanonicalHeights.AddSubgroupRowCondition := by
  intro ι T _ _ y L Γ e c
  let Z : Set T := {z | ∀ a ∈ Γ, z + a ∈ rowInProof_2 (2 * e) y Γ}
  let H : AddSubgroup T :=
    { carrier := {g | ∀ z ∈ Z, z + g ∈ Z ∧ z - g ∈ Z}
      zero_mem' := fun z h => by simpa using h
      add_mem' := fun a b z h => by
        rw [← add_assoc, ← sub_sub]
        exact ⟨(b _ (a z h).1).1, (b _ (a z h).2).2⟩
      neg_mem' := fun a z h => by
        rw [← sub_eq_add_neg, sub_neg_eq_add]
        exact (a z h).symm }
  have z0 : (0 : T) ∈ Z := fun a m p h => by rw [zero_add]; exact h a m
  have le : Γ ≤ H := fun g m z h => ⟨fun a n => by rw [add_assoc]; exact h _ (Γ.add_mem m n),
    fun a n => by rw [sub_add_eq_add_sub, add_sub_assoc]; exact h _ (Γ.sub_mem n m)⟩
  have up : ∀ g ∈ H, g ∈ rowInProof_2 (2 * e) y Γ := fun g m => by simpa using (m 0 z0).1 0 Γ.zero_mem
  refine ⟨H, le, fun g m z h => ?_, fun g m n ne => ?_⟩
  · have m := mono c.ne _ (by omega : 2 * (2 * e) ≤ 4 * e) m
    refine ⟨fun a n p hp => ?_, fun a n p hp => ?_⟩
    · rw [add_right_comm]
      exact (algebraicIndependentEqZero c _ p m).1 fun b hb => by rw [add_right_comm]; exact (hb z h).1 a n p hp
    · rw [sub_add_eq_add_sub]
      exact (algebraicIndependentEqZero c _ p m).2 fun b hb => by rw [← sub_add_eq_add_sub]; exact (hb z h).2 a n p hp
  · refine Set.ext fun b => forall_congr' fun p => imp_congr_left ⟨fun h a ha => ?_, ?_⟩
    · have := (algebraicIndependentEqZero c g p (mono c.ne _ (by omega : 2 * n ≤ 2 * e) (up _ (H.sub_mem (le ha) m)))).1 fun a' h' => h _ ⟨a', h', add_comm _ _⟩
      rwa [add_sub_cancel] at this
    · rintro h _ ⟨a, ha, rfl⟩
      exact mono c.ne _ (by omega : n ≤ 2 * e) (up _ (H.add_mem (le ha) m)) p h
