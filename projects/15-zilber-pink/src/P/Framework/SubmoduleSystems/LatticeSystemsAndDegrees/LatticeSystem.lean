module

public import P.Framework.SubmoduleSystems.MeasuredSystems.OverValuationCondition
public import P.Framework.SubmoduleSystems.CAT0Geometry.IntegralIdentityIdentity
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

structure LatticeSystem (R : Type) [CommRing R] extends CompleteMeasuredSubmoduleSystem.{u} R where
  o : toSubmoduleSystem.Sub Unit
  L : ∀ (ι : Type) [Fintype ι], Sublattice (toSubmoduleSystem.Sub ι)
  pow_mem : ∀ ι [Fintype ι], o.pow ι ∈ L ι
  fin : ∀ {ι} [Fintype ι], ∀ A ∈ L ι, rel A (o.pow ι) ≠ ∞ ∧ rel (o.pow ι) A ≠ ∞
  inf_comap_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A ⊓ B.comap t ∈ L ι
  map_sup_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ L ι, ∀ B ∈ L κ,
    A.map t ⊔ B ∈ L κ
  map_mem' : ∀ {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R) (s : Matrix ι κ R),
    t * s = 1 → (∀ A ∈ L ι, A.map t ∈ L κ) ∧ ∀ A ∈ L ι, A.comap s ∈ L κ
  directSum_mem : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ A ∈ L ι, ∀ B ∈ L κ, A.directSum B ∈ L (ι ⊕ κ)
  closed : ∀ {ι} [Fintype ι] (A : ℕ → toSubmoduleSystem.Sub ι) (B), (∀ n, A n ∈ L ι) →
    Tendsto (fun n => rel (A n) B + rel B (A n)) atTop (𝓝 0) → B ∈ L ι
  shift : ℝ → ∀ (ι : Type) [Fintype ι], L ι ≃o L ι
  shift_add : ∀ s t ι [Fintype ι] A, shift (s + t) ι A = shift s ι (shift t ι A)
  rel_shift_shift : ∀ s ι [Fintype ι] (A B : L ι), rel (shift s ι A).1 (shift s ι B).1 = rel A.1 B.1
  pow_le_shift_and_rel_eq : ∀ s ι [Fintype ι], 0 ≤ s → o.pow ι ≤ (shift s ι ⟨_, pow_mem ι⟩).1 ∧
    rel (shift s ι ⟨_, pow_mem ι⟩).1 (o.pow ι) = ENNReal.ofReal (s * Fintype.card ι)
  shift_map_sup : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s κ ⟨_, map_sup_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1.map t ⊔ (shift s κ B).1
  shift_inf_comap : ∀ s {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : L ι) (B : L κ),
    (shift s ι ⟨_, inf_comap_mem t A.1 A.2 B.1 B.2⟩).1 = (shift s ι A).1 ⊓ (shift s κ B).1.comap t
  shift_map_and_comap : ∀ r {ι κ} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : Matrix κ ι R)
    (s : Matrix ι κ R) (h : t * s = 1) (A : L ι),
    (shift r κ ⟨_, (map_mem' t s h).1 A.1 A.2⟩).1 = (shift r ι A).1.map t ∧
      (shift r κ ⟨_, (map_mem' t s h).2 A.1 A.2⟩).1 = (shift r ι A).1.comap s
  shift_directSum : ∀ r {ι κ} [Fintype ι] [Fintype κ] (A : L ι) (B : L κ),
    (shift r (ι ⊕ κ) ⟨_, directSum_mem A.1 A.2 B.1 B.2⟩).1 = (shift r ι A).1.directSum (shift r κ B).1

namespace LatticeSystem
variable {R : Type} [CommRing R] (N : LatticeSystem.{u} R) (ι : Type) [Fintype ι]
def logIndex {ι : Type} [Fintype ι] (A : N.toSubmoduleSystem.Sub ι) : ℝ :=
  (N.rel A (N.o.pow ι)).toReal - (N.rel (N.o.pow ι) A).toReal

theorem integralIdentityEqZero : N.logIndex (N.o.pow ι) = 0 := sub_self _
section Basic
variable {N ι} {A B : N.toSubmoduleSystem.Sub ι}

private theorem relDistinct_28 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) : N.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin A hA).1, (N.fin B hB).2⟩)
    (N.relBound_2 A (N.o.pow ι) B)

private theorem relIdentity_85 {D : N.toSubmoduleSystem.Sub ι} (hA : A ∈ N.L ι) (hB : B ∈ N.L ι)
    (hD : D ∈ N.L ι) (h : D ≤ A) (h' : D ≤ B) :
    (N.rel A B).toReal - (N.rel B A).toReal = (N.rel A D).toReal - (N.rel B D).toReal := by
  have hI : A ⊓ B ∈ N.L ι := (N.L ι).infClosed hA hB
  have e1 := N.rel_add (le_inf h h') (inf_le_left : A ⊓ B ≤ A)
  have e2 := N.rel_add (le_inf h h') (inf_le_right : A ⊓ B ≤ B)
  rw [N.rel_inf] at e1
  rw [show N.rel B (A ⊓ B) = N.rel B A by rw [inf_comm]; exact N.rel_inf B A] at e2
  rw [e1, e2, ENNReal.toReal_add (relDistinct_28 hA hB) (relDistinct_28 hI hD),
    ENNReal.toReal_add (relDistinct_28 hB hA) (relDistinct_28 hI hD)]
  ring

private theorem integralIdentityEqRel_3 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) :
    N.logIndex A - N.logIndex B = (N.rel A B).toReal - (N.rel B A).toReal := by
  have hO := N.pow_mem ι
  have hD : A ⊓ B ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed ((N.L ι).infClosed hA hB) hO
  unfold logIndex
  linarith [relIdentity_85 hA hO hD (inf_le_left.trans inf_le_left) inf_le_right,
    relIdentity_85 hB hO hD (inf_le_left.trans inf_le_right) inf_le_right,
    relIdentity_85 hA hB hD (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)]

private theorem integralIdentityEqRel_2 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.logIndex A - N.logIndex B = (N.rel A B).toReal := by
  rw [integralIdentityEqRel_3 hA hB, N.rel_eq_zero_of_le h, ENNReal.toReal_zero, sub_zero]

private theorem relEqENNReal_44 (hA : A ∈ N.L ι) (hB : B ∈ N.L ι) (h : B ≤ A) :
    N.rel A B = ENNReal.ofReal (N.logIndex A - N.logIndex B) := by
  rw [integralIdentityEqRel_2 hA hB h, ENNReal.ofReal_toReal (relDistinct_28 hA hB)]

private theorem shiftEqA (A : N.L ι) : N.shift 0 ι A = A :=
  (N.shift 0 ι).injective (by rw [← N.shift_add, add_zero])

private theorem integralIdentityIdentity_37 {s : ℝ} (hs : 0 ≤ s) (A : N.L ι) :
    N.logIndex (N.shift s ι A).1 = N.logIndex A.1 + s * Fintype.card ι := by
  obtain ⟨hle, hrel⟩ := N.pow_le_shift_and_rel_eq s ι hs
  have h := integralIdentityEqRel_2 (N.shift s ι ⟨_, N.pow_mem ι⟩).2 (N.pow_mem ι) hle
  rw [hrel, ENNReal.toReal_ofReal (by positivity)] at h
  have h1 := integralIdentityEqRel_3 (N.shift s ι A).2 (N.shift s ι ⟨_, N.pow_mem ι⟩).2
  rw [N.rel_shift_shift, N.rel_shift_shift, ← integralIdentityEqRel_3 A.2 (N.pow_mem ι)] at h1
  linarith [integralIdentityEqZero N ι]
end Basic

variable {N ι} in
theorem addIdentity_78 (A B : N.L ι) :
    N.logIndex (A ⊔ B).1 + N.logIndex (A ⊓ B).1 = N.logIndex A.1 + N.logIndex B.1 := by
  have h1 := integralIdentityEqRel_2 (A ⊔ B).2 A.2 (le_sup_left : A ≤ A ⊔ B)
  have h2 := integralIdentityEqRel_2 B.2 (A ⊓ B).2 (inf_le_right : A ⊓ B ≤ B)
  erw [N.relIdentity_7, ← N.rel_inf B.1, inf_comm] at h1
  linarith [h1.trans h2.symm]

theorem strictMonoGtIntegralIdentity : StrictMono fun A : N.L ι => N.logIndex A.1 := by
  intro A B hAB
  have := ENNReal.toReal_pos (fun h0 => hAB.not_ge (N.strict h0)) (relDistinct_28 B.2 A.2)
  dsimp only
  linarith [integralIdentityEqRel_2 B.2 A.2 hAB.le]

theorem tendstoBound_12 (a : ℕ → N.L ι) (h : Monotone a)
    (hb : BddAbove (Set.range fun n => N.logIndex (a n).1)) :
    ∃ b : N.L ι, (∀ n, a n ≤ b) ∧ Tendsto (fun n => N.logIndex (a n).1) atTop (𝓝 (N.logIndex b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a n).1 (a 0).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C - N.logIndex (a 0).1)) (iSup_le fun n =>
      (relEqENNReal_44 (a n).2 (a 0).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, hB2⟩ := N.complete.up (fun n => (a n).1) h hsup
  have hAlgebraMapIdentity_8 : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa [hB1] using hB2)
  refine ⟨⟨B, hAlgebraMapIdentity_8⟩, fun n => N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.logIndex B)).sub
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB2) using 2
  · simp [← integralIdentityEqRel_2 hAlgebraMapIdentity_8 (a _).2 (N.strict (hB1 _))]
  · simp

theorem tendstoBound_7 (a : ℕ → N.L ι) (h : Antitone a)
    (hb : BddBelow (Set.range fun n => N.logIndex (a n).1)) :
    ∃ b : N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.logIndex (a n).1) atTop (𝓝 (N.logIndex b.1)) := by
  obtain ⟨C, hC⟩ := hb
  have hsup : (⨆ n, N.rel (a 0).1 (a n).1) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N.logIndex (a 0).1 - C)) (iSup_le fun n =>
      (relEqENNReal_44 (a 0).2 (a n).2 (h n.zero_le)).trans_le
        (ENNReal.ofReal_le_ofReal (by linarith [hC ⟨n, rfl⟩])))
  obtain ⟨B, hB1, hB2⟩ := N.complete.down (fun n => (a n).1) h hsup
  have hAlgebraMapIdentity_8 : B ∈ N.L ι := N.closed _ B (fun n => (a n).2) (by simpa [hB1] using hB2)
  refine ⟨⟨B, hAlgebraMapIdentity_8⟩, fun n => N.strict (hB1 n), ?_⟩
  convert (tendsto_const_nhds (x := N.logIndex B)).add
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB2) using 2
  · simp [← integralIdentityEqRel_2 (a _).2 hAlgebraMapIdentity_8 (N.strict (hB1 _))]
  · simp

theorem integralIdentityIdentity_9 (s : ℝ) (A : N.L ι) :
    N.logIndex (N.shift s ι A).1 = N.logIndex A.1 + s * Fintype.card ι := by
  rcases le_or_gt 0 s with hs | hs
  · exact integralIdentityIdentity_37 hs A
  · have h := integralIdentityIdentity_37 (neg_nonneg.2 hs.le) (N.shift s ι A)
    rw [← N.shift_add, neg_add_cancel, shiftEqA] at h
    linarith

instance : ShiftLattice (N.L ι) where
  val A := N.logIndex A.1
  val_sup_add_val_inf := addIdentity_78
  strict := strictMonoGtIntegralIdentity N ι
  up := tendstoBound_12 N ι
  down := tendstoBound_7 N ι
  rank := Fintype.card ι
  shift s := N.shift s ι
  shift_add s t := N.shift_add s t ι
  val_shift := integralIdentityIdentity_9 N ι
  base := ⟨_, N.pow_mem ι⟩
  val_base := integralIdentityEqZero N ι
  base_le_shift s hs := (N.pow_le_shift_and_rel_eq s ι hs).1

abbrev X := L2Point (N.L Unit)
section Laws
variable {N ι} {κ : Type} [Fintype κ]

theorem relDistinct (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ := relDistinct_28 A.2 B.2

theorem relEqENNReal_2 (A B : N.L ι) : N.rel A.1 B.1 = ENNReal.ofReal (RealValuedLattice.rel A B) :=
  (N.rel_inf A.1 B.1).symm.trans (relEqENNReal_44 A.2 (A ⊓ B).2 inf_le_left)

theorem integralIdentityEqRel (A B : N.L ι) :
    N.logIndex A.1 - N.logIndex B.1 = (N.rel A.1 B.1).toReal - (N.rel B.1 A.1).toReal := integralIdentityEqRel_3 A.2 B.2

private theorem comapSubmoduleEqSubmoduleSystem_3 {μ : Type} [Fintype μ] [DecidableEq ι] {j : Matrix ι μ R}
    {p : Matrix κ ι R} {r : Matrix μ ι R} {s : Matrix ι κ R} (h₃ : j * r + s * p = 1)
    (h₄ : p * j = 0) (X : N.toSubmoduleSystem.Sub ι) : (X.comap j).map j = X ⊓ SubmoduleSystem.Sub.comap p ⊥ := by
  rw [SubmoduleSystem.Sub.comapSubmoduleEqSub, inf_comm]
  congr 1
  refine le_antisymm ?_ (SubmoduleSystem.Sub.iffIffConst.2 fun x hx => ?_)
  · rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.comapEqV, h₄, SubmoduleSystem.Sub.comapSubmoduleEqTop]
  · have hp : arithmeticAction N.W p x = 0 := by simpa using SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 hx
    refine SubmoduleSystem.Sub.specIffTop.2 ⟨arithmeticAction N.W r x, by simp, ?_⟩
    simpa [arithmeticActionIdentity_5, arithmeticActionIdentity, hp] using   congrArg (fun t => arithmeticAction N.W t x) h₃

private theorem leAntisymmSubmoduleSystemEq_2 [DecidableEq κ] {p : Matrix κ ι R} {s : Matrix ι κ R}
    (h : p * s = 1) (U : N.toSubmoduleSystem.Sub Unit) : (U.pow ι).map p = U.pow κ := by
  refine le_antisymm (SubmoduleSystem.Sub.iffIffConst.2 fun y hy => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
    rw [SubmoduleSystem.Sub.aevalMemSubmodule_3] at hx ⊢
    refine fun k => ?_
    convert Submodule.sum_mem (t := Finset.univ) _ fun i _ => Submodule.smul_mem _ (p k i) (hx i)
      using 1
    funext u
    simp [arithmeticActionEqSum, Finset.sum_apply]
  · calc U.pow κ = ((U.pow κ).map s).map p := by rw [SubmoduleSystem.Sub.hIdentity, h, SubmoduleSystem.Sub.matrixEqS]
      _ ≤ (U.pow ι).map p :=
        SubmoduleSystem.Sub.monoIdentity p (SubmoduleSystem.Sub.comapSubmoduleIff.2 (SubmoduleSystem.Sub.comapSubmoduleIdentity_16 h U).ge)

theorem integralIdentityEqDeg {μ : Type} [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (j : Matrix ι μ R) (p : Matrix κ ι R) (r : Matrix μ ι R) (s : Matrix ι κ R) (h₁ : r * j = 1)
    (h₂ : p * s = 1) (h₃ : j * r + s * p = 1) (h₄ : p * j = 0) {A : N.toSubmoduleSystem.Sub ι}
    (hA : A ∈ N.L ι) : N.logIndex A = N.logIndex (A.comap j) + N.logIndex (A.map p) := by
  have hO := N.pow_mem ι
  have hD : A ⊓ N.o.pow ι ∈ N.L ι := (N.L ι).infClosed hA hO
  have hj : ∀ {X}, X ∈ N.L ι → X.comap j ∈ N.L μ := fun hX => (N.map_mem' r j h₁).2 _ hX
  have hp : ∀ {X}, X ∈ N.L ι → X.map p ∈ N.L κ := fun hX => (N.map_mem' p s h₂).1 _ hX
  have key : ∀ {X}, X ∈ N.L ι → A ⊓ N.o.pow ι ≤ X → (N.rel X (A ⊓ N.o.pow ι)).toReal =
      (N.logIndex (X.map p) - N.logIndex ((A ⊓ N.o.pow ι).map p)) +
        (N.logIndex (X.comap j) - N.logIndex ((A ⊓ N.o.pow ι).comap j)) := by
    intro X hX hle
    rw [integralIdentityEqRel_2 (hp hX) (hp hD) (SubmoduleSystem.Sub.monoIdentity p hle),
      integralIdentityEqRel_2 (hj hX) (hj hD) (SubmoduleSystem.Sub.monotoneSetoid j hle),
      ← ENNReal.toReal_add (relDistinct_28 (hp hX) (hp hD)) (relDistinct_28 (hj hX) (hj hD)),
      N.relIdentity_8 p hle, ← comapSubmoduleEqSubmoduleSystem_3 h₃ h₄, N.relIdentity_6 j]
  have hKSubsetO := key hO inf_le_right
  rw [leAntisymmSubmoduleSystemEq_2 h₂, SubmoduleSystem.Sub.comapSubmoduleIdentity_16 h₁, integralIdentityEqZero, integralIdentityEqZero] at hKSubsetO
  linarith [integralIdentityEqZero N ι, key hA inf_le_left,
    (integralIdentityEqRel_3 hA hO).trans (relIdentity_85 hA hO hD inf_le_left inf_le_right)]

private theorem comapSubmoduleMembership_6 (e : κ ≃ ι) {X : N.toSubmoduleSystem.Sub κ} (hX : X ∈ N.L κ) :
    X.comap (selImpl R e) ∈ N.L ι := by
  classical
  exact (N.map_mem' (selImpl R e.symm) (selImpl R e)
    (by rw [selIdentity, Equiv.self_comp_symm, oneIdentity_6])).2 X hX

private theorem submoduleSystemMembership_7 {J J' : Type} [Fintype J] [Fintype J'] (e : J ≃ J')
    (h : ∀ A : J → N.toSubmoduleSystem.Sub ι, (∀ j, A j ∈ N.L ι) → SubmoduleSystem.Sub.pi A ∈ N.L (ι × J))
    (A : J' → N.toSubmoduleSystem.Sub ι) (hA : ∀ j, A j ∈ N.L ι) : SubmoduleSystem.Sub.pi A ∈ N.L (ι × J') := by
  convert comapSubmoduleMembership_6 ((Equiv.refl ι).prodCongr e) (h (A ∘ e) fun j => hA (e j)) using 1
  ext x
  simp [SubmoduleSystem.Sub.submoduleSystemIff, Function.comp_def, e.forall_congr_left]

private theorem submoduleSystemMembership_10 {J : Type} [Fintype J]
    (h : ∀ A : J → N.toSubmoduleSystem.Sub ι, (∀ j, A j ∈ N.L ι) → SubmoduleSystem.Sub.pi A ∈ N.L (ι × J))
    (A : Option J → N.toSubmoduleSystem.Sub ι) (hA : ∀ j, A j ∈ N.L ι) :
    SubmoduleSystem.Sub.pi A ∈ N.L (ι × Option J) := by
  convert comapSubmoduleMembership_6 (((Equiv.refl ι).prodCongr (Equiv.optionEquivSumPUnit.{0} J)).trans
    ((Equiv.prodSumDistrib ι J PUnit).trans ((Equiv.refl _).sumCongr (Equiv.prodPUnit ι)))).symm
    (N.directSum_mem _ (h (A ∘ some) fun j => hA _) _ (hA none)) using 1
  ext x
  rw [SubmoduleSystem.Sub.submoduleSystemIff, SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.submoduleSystemIff]
  simp [Option.forall, and_comm]

theorem comapMembership {J : Type} [Fintype J] {A : J → N.toSubmoduleSystem.Sub ι} (h : ∀ j, A j ∈ N.L ι) :
    SubmoduleSystem.Sub.pi A ∈ N.L (ι × J) := by
  refine Fintype.induction_empty_option (P := fun J [Fintype J] => ∀ A : J → N.toSubmoduleSystem.Sub ι,
    (∀ j, A j ∈ N.L ι) → SubmoduleSystem.Sub.pi A ∈ N.L (ι × J)) ?_ ?_ (fun _ => submoduleSystemMembership_10) J A h
  · intro α β _ e h
    let := Fintype.ofEquiv β e.symm
    exact submoduleSystemMembership_7 e h
  · intro A _
    convert N.pow_mem (ι × PEmpty) using 1
    ext x
    simp [Subsingleton.elim x 0, zero_mem]

theorem comapLinearMap {A : N.toSubmoduleSystem.Sub Unit} (h : A ∈ N.L Unit) : A.pow ι ∈ N.L ι := by
  convert comapSubmoduleMembership_6 (Equiv.punitProd ι) (comapMembership (J := ι) fun _ => h) using 1
  ext x
  rw [SubmoduleSystem.Sub.aevalMemSubmodule_3, SubmoduleSystem.Sub.comapSubmoduleIff_2, SubmoduleSystem.Sub.submoduleSystemIff]
  rfl
end Laws
end LatticeSystem

end ArithmeticProofFramework
