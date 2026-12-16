import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.NcardLeNcardElimNoneTheory
open Set

theorem ncardLePow {α : Type} {MvPolynomialTotalDegreeCondition : ℕ → α → Prop} {C : ℕ → ℕ} {O T : α → Set α} {P : α → Prop} {r : α → ℕ} {a : ℕ} (le : ∀ x, x ≤ C x)
    (finsuppAntidiagIffDegree : ∀ {b b' Y}, b ≤ b' → MvPolynomialTotalDegreeCondition b Y → MvPolynomialTotalDegreeCondition b' Y) (mvPolynomialLeFinrank : ∀ b Z, MvPolynomialTotalDegreeCondition b Z → (O Z).Finite ∧ (O Z).ncard ≤ C b ∧ ∀ W ∈ O Z, MvPolynomialTotalDegreeCondition (C b) W)
    (st : ∀ b Y, a ≤ b → P Y → MvPolynomialTotalDegreeCondition b Y → T Y ⊆ O Y ∨ ∃ Z, MvPolynomialTotalDegreeCondition b Z ∧ (∀ W ∈ O Z, P W ∧ r W < r Y) ∧ T Y ⊆ ⋃ W ∈ O Z, T W) (d : ℕ) :
    ∀ b Y, a ≤ b → P Y → MvPolynomialTotalDegreeCondition b Y → r Y < d → (T Y).Finite ∧ (T Y).ncard ≤ C^[d] b ^ d ∧ ∀ W ∈ T Y, MvPolynomialTotalDegreeCondition (C^[d] b) W := by
  induction d with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro b Y l p c h
    have k : C b ≤ C^[d + 1] b := Function.id_le_iterate_of_id_le le d (C b)
    rcases st b Y l p c with s | ⟨Z, z, u, s⟩
    · obtain ⟨f1, f2, f3Impl⟩ := mvPolynomialLeFinrank b Y c
      exact ⟨f1.subset s, (ncard_le_ncard s f1).trans (f2.trans (k.trans (Nat.le_self_pow d.succ_ne_zero _))), fun W m => finsuppAntidiagIffDegree k (f3Impl W (s m))⟩
    obtain ⟨f1, f2, f3Impl⟩ := mvPolynomialLeFinrank b Z z
    have i := fun W m => ih _ W (l.trans (le b)) (u W m).1 (f3Impl W m) ((u W m).2.trans_le (Nat.le_of_lt_succ h))
    have f := f1.biUnion fun W m => (i W m).1
    refine ⟨f.subset s, (ncard_le_ncard s f).trans ?_, fun W m => let ⟨V, v, n⟩ := mem_iUnion₂.1 (s m); (i V v).2.2 W n⟩
    lift O Z to Finset α using f1 with t
    rw [ncard_coe_finset] at f2
    rw [pow_succ']
    exact (Finset.set_ncard_biUnion_le t T).trans ((Finset.sum_le_card_nsmul _ _ _ fun W m => (i W m).2.1).trans
      (Nat.mul_le_mul_right _ (f2.trans k)))

section
variable {A : Type} (submoduleResidueField submoduleAddSubmonoid : Set A → Prop)
def submoduleInProof_32 (W : Set A) : Prop := submoduleResidueField W ∧ W.Nonempty ∧ ∀ Y Z, submoduleResidueField Y → submoduleResidueField Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def derivationMvPolynomial (W : Set A) : ℕ := sSup {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, submoduleInProof_32 submoduleResidueField (c i) ∧ c i ⊆ W}
def supportEqUpdate (W : Set A) : ℤ := (sInf {n | ∃ S, submoduleAddSubmonoid S ∧ W ⊆ S ∧ derivationMvPolynomial submoduleResidueField S = n} : ℕ) - (derivationMvPolynomial submoduleResidueField W : ℤ)
def submoduleInProof_28 (V W : Set A) : Prop := submoduleInProof_32 submoduleResidueField W ∧ W ⊆ V ∧ ∀ W', submoduleInProof_32 submoduleResidueField W' → W ⊂ W' → W' ⊆ V → supportEqUpdate submoduleResidueField submoduleAddSubmonoid W < supportEqUpdate submoduleResidueField submoduleAddSubmonoid W'
end
def isPullbackSpec {A B : Type} (X : Set A) (τ : A → B) (Z : Set B) : Set A := {x ∈ X | τ x ∈ Z}

theorem topEqAlg {A B : Type} {X : Set A} {τ : A → B} {submoduleResidueField submoduleAddSubmonoid : Set A → Prop} {subgroupInProof_128 csInfEq : Set B → Prop} {S : Set B}
    (totalDegreeIffEval : ∀ Z, subgroupInProof_128 Z → submoduleResidueField (isPullbackSpec X τ Z)) (up : ∀ Y, submoduleResidueField Y → ∃ Z, subgroupInProof_128 Z ∧ Z ⊆ S ∧ isPullbackSpec X τ Z = Y)
    (h : ∀ Z Z', subgroupInProof_128 Z → subgroupInProof_128 Z' → Z ⊆ S → isPullbackSpec X τ Z ⊆ isPullbackSpec X τ Z' → Z ⊆ Z') (e0 : subgroupInProof_128 ∅) (un : ∀ Y Z, subgroupInProof_128 Y → subgroupInProof_128 Z → subgroupInProof_128 (Y ∪ Z))
    (sp : ∀ Y, submoduleAddSubmonoid Y ↔ ∃ T, csInfEq T ∧ T ⊆ S ∧ Y = isPullbackSpec X τ T) (hS : csInfEq S) (c0 : ∀ T, csInfEq T → subgroupInProof_128 T)
    (s0 : ∀ W, submoduleInProof_32 subgroupInProof_128 W → ∃ T, IsLeast {T | csInfEq T ∧ W ⊆ T} T) (i4Impl : ∀ W W', W ⊆ W' → derivationMvPolynomial subgroupInProof_128 W ≤ derivationMvPolynomial subgroupInProof_128 W')
    {V : Set B} (v1 : subgroupInProof_128 V) (v2 : V ⊆ S) : {Y | submoduleInProof_28 submoduleResidueField submoduleAddSubmonoid (isPullbackSpec X τ V) Y} ⊆ isPullbackSpec X τ '' {W | submoduleInProof_28 subgroupInProof_128 csInfEq V W} := by
  have finsuppAntidiagIffDegree : ∀ {Z Z'}, Z ⊆ Z' → isPullbackSpec X τ Z ⊆ isPullbackSpec X τ Z' := fun u x m => ⟨m.1, u m.2⟩
  have lt : ∀ {Z Z'}, subgroupInProof_128 Z → subgroupInProof_128 Z' → Z ⊆ S → Z' ⊆ S → (isPullbackSpec X τ Z ⊂ isPullbackSpec X τ Z' ↔ Z ⊂ Z') := fun a b c d =>
    and_congr ⟨h _ _ a b c, finsuppAntidiagIffDegree⟩ (not_congr ⟨h _ _ b a d, finsuppAntidiagIffDegree⟩)
  have s1 : ∀ W, submoduleInProof_32 subgroupInProof_128 W → W ⊆ S → submoduleInProof_32 submoduleResidueField (isPullbackSpec X τ W) := fun W w c =>
    ⟨totalDegreeIffEval W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 e0 c (fun y m => (u ⟨y, m⟩).elim) hx, fun Y Z y z u => by
      obtain ⟨Y, y1Impl, -, rfl⟩ := up Y y
      obtain ⟨Z, z1Impl, -, rfl⟩ := up Z z
      exact (w.2.2 Y Z y1Impl z1Impl (h W _ w.1 (un _ _ y1Impl z1Impl) c fun x m => ⟨m.1, (u m).imp (·.2) (·.2)⟩)).imp finsuppAntidiagIffDegree finsuppAntidiagIffDegree⟩
  have s2 : ∀ Y, submoduleInProof_32 submoduleResidueField Y → ∃ W, submoduleInProof_32 subgroupInProof_128 W ∧ W ⊆ S ∧ isPullbackSpec X τ W = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.elim fun x m => ⟨_, m.2⟩, fun Y Z a b u => (y.2.2 _ _ (totalDegreeIffEval Y a) (totalDegreeIffEval Z b) fun x m =>
      (u m.2).imp (⟨m.1, ·⟩) (⟨m.1, ·⟩)).imp (h _ _ w a c) (h _ _ w b c)⟩, c, rfl⟩
  have zilberPinkConjectureEqToL : ∀ Z, subgroupInProof_128 Z → Z ⊆ S → derivationMvPolynomial submoduleResidueField (isPullbackSpec X τ Z) = derivationMvPolynomial subgroupInProof_128 Z := fun Z z c => congrArg sSup (Set.ext fun n =>
    ⟨fun ⟨k, k1Impl, k2Impl⟩ => by
      choose W w1Impl w2Impl submoduleExpSym using fun i => s2 _ (k2Impl i).1
      exact ⟨W, fun i i' u => (lt (w1Impl i).1 (w1Impl i').1 (w2Impl i) (w2Impl i')).1 (by rw [submoduleExpSym, submoduleExpSym]; exact k1Impl u),
        fun i => ⟨w1Impl i, h _ _ (w1Impl i).1 z (w2Impl i) (by rw [submoduleExpSym]; exact (k2Impl i).2)⟩⟩,
    fun ⟨k, k1Impl, k2Impl⟩ => ⟨fun i => isPullbackSpec X τ (k i), fun i i' u => (lt (k2Impl i).1.1 (k2Impl i').1.1 ((k2Impl i).2.trans c)
      ((k2Impl i').2.trans c)).2 (k1Impl u), fun i => ⟨s1 _ (k2Impl i).1 ((k2Impl i).2.trans c), finsuppAntidiagIffDegree (k2Impl i).2⟩⟩⟩)
  have differentiableOnGtEval : ∀ W, submoduleInProof_32 subgroupInProof_128 W → W ⊆ S → supportEqUpdate submoduleResidueField submoduleAddSubmonoid (isPullbackSpec X τ W) = supportEqUpdate subgroupInProof_128 csInfEq W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, t3Impl⟩ := s0 W w
    have mvPowerSeries_4 : T ⊆ S := t3Impl ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, submoduleAddSubmonoid Y ∧ isPullbackSpec X τ W ⊆ Y ∧ derivationMvPolynomial submoduleResidueField Y = n} (derivationMvPolynomial subgroupInProof_128 T) :=
      ⟨⟨_, (sp _).2 ⟨T, t1, mvPowerSeries_4, rfl⟩, finsuppAntidiagIffDegree t2, zilberPinkConjectureEqToL T (c0 T t1) mvPowerSeries_4⟩, by
        rintro _ ⟨Y, y, wittVector, rfl⟩
        obtain ⟨T', u1, primrecGtUnpair, rfl⟩ := (sp Y).1 y
        rw [zilberPinkConjectureEqToL T' (c0 T' u1) primrecGtUnpair]
        exact i4Impl _ _ (t3Impl ⟨u1, h _ _ w.1 (c0 T' u1) c wittVector⟩)⟩
    have b : IsLeast {n | ∃ T, csInfEq T ∧ W ⊆ T ∧ derivationMvPolynomial subgroupInProof_128 T = n} (derivationMvPolynomial subgroupInProof_128 T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, primrecGtUnpair, rfl⟩; exact i4Impl _ _ (t3Impl ⟨u1, primrecGtUnpair⟩)⟩
    rw [supportEqUpdate, supportEqUpdate, a.csInf_eq, b.csInf_eq, zilberPinkConjectureEqToL W w.1 c]
  intro Y y
  obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
  refine ⟨W, ⟨w, h _ _ w.1 v1 c y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
  rw [← differentiableOnGtEval W w c, ← differentiableOnGtEval W' w' (u'.trans v2)]
  exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (finsuppAntidiagIffDegree u')

end PureShimuraBounds.B.NcardLeNcardElimNoneTheory
