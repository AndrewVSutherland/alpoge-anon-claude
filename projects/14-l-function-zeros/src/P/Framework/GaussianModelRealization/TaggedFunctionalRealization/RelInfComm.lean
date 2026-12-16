module

public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι : Type} [Fintype ι]

theorem relBound_9 (A A' B B' : M.toSubmoduleSystem.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' :=
  (M.relBound_2 _ (A' ⊔ B) _).trans <| add_le_add (M.relLeENNReal A A' B) <| by
    simpa only [sup_comm A'] using M.relLeENNReal B B' A'

theorem relBound_15 (A A' B B' : M.toSubmoduleSystem.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' :=
  (M.relBound_2 _ (A' ⊓ B) _).trans <| add_le_add (M.relBound_7 A A' B) <| by
    simpa only [inf_comm A'] using M.relBound_7 B B' A'

theorem relBound_11 {A A' B B' : M.toSubmoduleSystem.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.relBound_3 hA B).trans (M.relBound A' hB)

theorem relBound_48 {P P' Q X : M.toSubmoduleSystem.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have h : X ⊓ ((X ⊔ P') ⊓ Q ⊔ P') = X ⊓ (P' ⊔ Q) := by
    rw [inf_sup_assoc_of_le _ le_sup_right, ← inf_assoc, inf_sup_self, sup_comm]
  rw [← M.relIdentity ((X ⊔ P') ⊓ Q) P']
  exact (M.relBound_2 _ _ _).trans <| add_le_add ((M.relIdentity_3 h).trans_le <|
    (M.relBound_3 hX _).trans (M.relLeENNReal P P' Q)) le_rfl

theorem sLeRel {P : ℝ → M.toSubmoduleSystem.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  by_contra! hcon
  have hn0Impl : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hn))
  set d := (t - s) / n
  have hd : 0 < d := div_pos (sub_pos.2 hst) hn0Impl
  have hnd : n * d = t - s := mul_div_cancel₀ _ hn0Impl.ne'
  have key : ∀ k : ℕ, k ≤ n → k * ε ≤ M.rel (P s) (P (s + k * d)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ((k : ℝ) + 1) * d ≤ n * d := by gcongr; exact_mod_cast hk
      have h2 : s ≤ s + k * d := le_add_of_nonneg_right (by positivity)
      push_cast
      rw [M.rel_add (hP (by linarith)) (hP h2), add_mul, one_mul]
      exact add_le_add (ih (by omega)) (hcon _ _ h2 (by linarith) (by linarith)).le
  exact not_le.2 hn (by simpa [hnd] using key n le_rfl)

def CondSuccCondition {α : Type} (l : Filter α) (A B : α → M.toSubmoduleSystem.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace CondSuccCondition
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toSubmoduleSystem.Sub ι}

theorem tendstoOfTendstoOfTendstoOfLeOfLe {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0))
    (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) : M.CondSuccCondition l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (.of_forall fun _ => zero_le) h

theorem lamInProof_2 (h : ∀ᶠ x in l, A x ≤ B x) : M.CondSuccCondition l A B :=
  tendstoOfTendstoOfTendstoOfLeOfLe tendsto_const_nhds (h.mono fun _ hx => (M.rel_eq_zero_of_le hx).le)

theorem trans (h : M.CondSuccCondition l A B) (h' : M.CondSuccCondition l B C) : M.CondSuccCondition l A C :=
  tendstoOfTendstoOfTendstoOfLeOfLe (by simpa using h.add h') (.of_forall fun _ => M.relBound_2 _ _ _)

theorem mono (h : M.CondSuccCondition l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) :
    M.CondSuccCondition l A B :=
  tendstoOfTendstoOfTendstoOfLeOfLe h ((hA.and hB).mono fun _ hx => M.relBound_11 hx.1 hx.2)

theorem submoduleEqTop (h : M.CondSuccCondition l A A') (h' : M.CondSuccCondition l B B') :
    M.CondSuccCondition l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  tendstoOfTendstoOfTendstoOfLeOfLe (by simpa using h.add h') (.of_forall fun _ => M.relBound_9 _ _ _ _)

theorem degreeOfLeN (h : M.CondSuccCondition l A A') (h' : M.CondSuccCondition l B B') :
    M.CondSuccCondition l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  tendstoOfTendstoOfTendstoOfLeOfLe (by simpa using h.add h') (.of_forall fun _ => M.relBound_15 _ _ _ _)

theorem degBoundInProof (h : M.CondSuccCondition l A C) (h' : M.CondSuccCondition l B C) : M.CondSuccCondition l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using CondSuccCondition.submoduleEqTop h h'

theorem infIdemGt (h : M.CondSuccCondition l A B) (h' : M.CondSuccCondition l A C) : M.CondSuccCondition l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using CondSuccCondition.degreeOfLeN h h'

theorem supGt {J : Type*} {s : Finset J} {F : J → α → M.toSubmoduleSystem.Sub ι}
    (h : ∀ j ∈ s, M.CondSuccCondition l (F j) C) : M.CondSuccCondition l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact lamInProof_2 (.of_forall fun _ => by simp)
  | insert j s hj ih => simpa using (h j (by simp)).degBoundInProof (ih fun i hi => h i (by simp [hi]))

theorem infGt {J : Type*} {s : Finset J} {F : J → α → M.toSubmoduleSystem.Sub ι}
    (h : ∀ j ∈ s, M.CondSuccCondition l A (F j)) : M.CondSuccCondition l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact lamInProof_2 (.of_forall fun _ => by simp)
  | insert j s hj ih => simpa using (h j (by simp)).infIdemGt (ih fun i hi => h i (by simp [hi]))

theorem relIff_2 [l.NeBot] {X Y : M.toSubmoduleSystem.Sub ι} (h : M.CondSuccCondition l (fun _ => X) fun _ => Y) :
    M.rel X Y = 0 :=
  tendsto_const_nhds_iff.mp h
end CondSuccCondition
end MeasuredSubmoduleSystem

namespace CompleteMeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : CompleteMeasuredSubmoduleSystem.{u} R) {ι : Type} [Fintype ι] {A B : M.toSubmoduleSystem.Sub ι}

theorem aLeB_3 (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem eRealLeDeg {α : Type} {l : Filter α} [l.NeBot]
    (h : M.toMeasuredSubmoduleSystem.CondSuccCondition l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict (MeasuredSubmoduleSystem.CondSuccCondition.relIff_2 h)
end CompleteMeasuredSubmoduleSystem

end ArithmeticProofFramework
