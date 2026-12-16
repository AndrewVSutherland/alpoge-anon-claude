module
public import Mathlib

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_2

private theorem jNePow_5 {α : Type*} {f : α → α} (hf : Function.Injective f)
    {S : Set α} (hS : S.Finite) (hmapImpl : Set.MapsTo f S S) {a : α} (ha : a ∈ S) :
    ∃ j : ℕ, j ≠ 0 ∧ f^[j] a = a := by
  obtain ⟨i, j, hij, h⟩ := hS.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => f^[n] a)
    (fun n => hmapImpl.iterate n ha)
  refine ⟨j - i, by omega, hf.iterate i ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]
  exact h.symm

private theorem jNePow_3 {α : Type*} [DecidableEq α] (f : α → α) (T : Finset α)
    (hT : ∀ x ∈ T, ∃ j : ℕ, j ≠ 0 ∧ f^[j] x = x) : ∃ J : ℕ, J ≠ 0 ∧ ∀ x ∈ T, f^[J] x = x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a T _ ih =>
    obtain ⟨j, hj, hjaImpl⟩ := hT a (Finset.mem_insert_self a T)
    obtain ⟨J, hJImpl, conjInProof_14⟩ := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
    refine ⟨j * J, mul_ne_zero hj hJImpl, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Function.IsPeriodicPt.mul_const (f := f) hjaImpl J
    · exact Function.IsPeriodicPt.const_mul (f := f) (conjInProof_14 x hx) j

private theorem powIdentity_425 {L : Type*} [Field L] (s : L ≃+* L) (n : ℕ) :
    (⇑s)^[n] = ⇑((s : L →+* L) ^ n) := by
  rw [RingHom.coe_pow]; rfl

private def subfieldInProof_124 {L : Type*} [Field L] (s : L ≃+* L) : Subfield L where
  carrier := {c | ∃ J : ℕ, J ≠ 0 ∧ (⇑s)^[J] c = c}
  zero_mem' := ⟨1, one_ne_zero, map_zero s⟩
  one_mem' := ⟨1, one_ne_zero, map_one s⟩
  add_mem' := by
    rintro c d ⟨i, hi, hc⟩ ⟨j, hj, hd⟩
    have h1 : (⇑s)^[i * j] c = c := Function.IsPeriodicPt.mul_const (f := ⇑s) hc j
    have h2 : (⇑s)^[i * j] d = d := Function.IsPeriodicPt.const_mul (f := ⇑s) hd i
    refine ⟨i * j, mul_ne_zero hi hj, ?_⟩
    simp only [powIdentity_425] at h1 h2 ⊢
    rw [map_add, h1, h2]
  mul_mem' := by
    rintro c d ⟨i, hi, hc⟩ ⟨j, hj, hd⟩
    have h1 : (⇑s)^[i * j] c = c := Function.IsPeriodicPt.mul_const (f := ⇑s) hc j
    have h2 : (⇑s)^[i * j] d = d := Function.IsPeriodicPt.const_mul (f := ⇑s) hd i
    refine ⟨i * j, mul_ne_zero hi hj, ?_⟩
    simp only [powIdentity_425] at h1 h2 ⊢
    rw [map_mul, h1, h2]
  neg_mem' := by
    rintro c ⟨i, hi, hc⟩
    refine ⟨i, hi, ?_⟩
    simp only [powIdentity_425] at hc ⊢
    rw [map_neg, hc]
  inv_mem' := by
    rintro c ⟨i, hi, hc⟩
    refine ⟨i, hi, ?_⟩
    simp only [powIdentity_425] at hc ⊢
    rw [map_inv₀, hc]

private theorem subfieldIffPow {L : Type*} [Field L] (s : L ≃+* L) (c : L) :
    c ∈ subfieldInProof_124 s ↔ ∃ J : ℕ, J ≠ 0 ∧ (⇑s)^[J] c = c := Iff.rfl

private theorem jNePow_4 {L : Type*} [Field L] (s : L ≃+* L) (q : Polynomial L)
    (hq : q ≠ 0) (hcoeff : ∀ n, ∃ j : ℕ, j ≠ 0 ∧ (⇑s)^[j] (q.coeff n) = q.coeff n) {z : L}
    (hz : q.IsRoot z) : ∃ j : ℕ, j ≠ 0 ∧ (⇑s)^[j] z = z := by
  classical
  obtain ⟨J, hJImpl, hJq⟩ := jNePow_3 (⇑s) (q.support.image q.coeff)
    (fun c hc => by obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hc; exact hcoeff n)
  have hqt : q.map ((s : L →+* L) ^ J) = q := by
    ext n
    rw [Polynomial.coeff_map]
    by_cases hn : n ∈ q.support
    · rw [← powIdentity_425]; exact hJq _ (Finset.mem_image_of_mem _ hn)
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
  have hmaps : Set.MapsTo ((s : L →+* L) ^ J) (q.roots.toFinset : Set L) (q.roots.toFinset : Set L) := by
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def] at hx ⊢
    rw [← hqt, Polynomial.eval_map, Polynomial.eval₂_at_apply, hx, map_zero]
  obtain ⟨m, hm, hzmImpl⟩ := jNePow_5 (RingHom.injective _) (Finset.finite_toSet _) hmaps
    (a := z) (by simpa [Polynomial.mem_roots hq] using hz)
  refine ⟨J * m, mul_ne_zero hJImpl hm, ?_⟩
  rw [Function.iterate_mul, powIdentity_425]
  exact hzmImpl

theorem jNePow_2 {E L : Type} [Field E] [Field L] [Algebra E L] (σ : E ≃+* E)
    (hσ : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ σ^[j] a = a) (s : L ≃+* L)
    (hs : ∀ a, s (algebraMap E L a) = algebraMap E L (σ a)) (Y : Finset L) {j : ℕ} (hj : j ≠ 0)
    (hY : ∀ y ∈ Y, s^[j] y = y) (Z : Finset L)
    (hZImpl : ∀ z ∈ Z, IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) z) :
    ∃ J : ℕ, J ≠ 0 ∧ ∀ z ∈ Z, s^[J] z = z := by
  classical
  have algebraMapInProof_175 : Function.Semiconj (algebraMap E L) σ s := fun x => (hs x).symm
  let K : IntermediateField E L := (subfieldInProof_124 s).toIntermediateField (fun a => by
    obtain ⟨i, hi, ha⟩ := hσ a
    refine (subfieldIffPow s _).mpr ⟨i, hi, ?_⟩
    rw [← algebraMapInProof_175.iterate_right i a, ha])
  have tagInProof_11 : IntermediateField.adjoin E (Y : Set L) ≤ K :=
    IntermediateField.adjoin_le_iff.mpr (fun y hy => (subfieldIffPow s y).mpr ⟨j, hj, hY y hy⟩)
  refine jNePow_3 _ Z (fun z hz => ?_)
  obtain ⟨p, hp0, hpz⟩ := hZImpl z hz
  refine jNePow_4 s (p.map (algebraMap _ L))
    (Polynomial.map_ne_zero hp0) (fun n => ?_) ?_
  · rw [Polynomial.coeff_map]
    exact (subfieldIffPow s _).mp (tagInProof_11 (p.coeff n).2)
  · rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hpz

theorem jNePow {k E : Type} [Field k] [Field E] [Algebra k E] [Algebra.IsAlgebraic k E]
    (σ : E ≃ₐ[k] E) (a : E) : ∃ j : ℕ, j ≠ 0 ∧ σ^[j] a = a := by
  have ha : IsIntegral k a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  refine jNePow_5 σ.injective ((minpoly k a).rootSet_finite E) ?_ ?_
  · intro x hx
    rw [Polynomial.mem_rootSet] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [show σ x = (σ : E →ₐ[k] E) x from rfl, Polynomial.aeval_algHom_apply, hx.2, map_zero]
  · rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero ha, minpoly.aeval k a⟩

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_2
