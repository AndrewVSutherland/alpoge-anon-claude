module

public import P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
import P.Framework.SubmoduleSystems.FiniteMassSystems.IccSub
import P.MetricUltralimits.QuotientAndGradedSystems.IdealBound
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.EvalApplyInjectiveMapQTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {R : Type} [CommRing R]

section System
variable {M : SubmoduleSystem.{0} R} {κ : Type} [Fintype κ] {A B : M.Sub κ}

theorem inrIff_12 (t : Matrix κ κ M.subalgebraEnd) (B : M.Sub κ) :
    ∃ X : M.Sub ((Unit ⊕ Unit) × κ), ∀ x,
    x ∈ X.1 ↔ (fun k => x (.inr (), k)) - linearMapProj t (fun k => x (.inl (), k)) ∈ B.1 := by
  classical
  refine ⟨(B.subInProof_53 (Matrix.fromCols (-t) 1)).comap
    (selImpl R (Sum.elim (Prod.mk (.inl ())) (Prod.mk (.inr ())))),
    fun x => Sub.comapSubmoduleIff_2.trans (iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_)))⟩
  simp [sumIdentity_15, Fintype.sum_sum_type, Matrix.one_apply, apply_ite, ite_apply, sub_eq_neg_add]

theorem submoduleIdentity_32 (hBA : B ≤ A) (t : Matrix κ κ M.subalgebraEnd) (hA : A.subInProof_34 t ≤ A)
    (hB : B.subInProof_34 t ≤ B) :
    ∃ g : (SubmoduleSystem.sNeMass A B hBA).subalgebraEnd, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨linearMapProj t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  obtain ⟨X, hX⟩ := inrIff_12 t B
  have hBX : B.mvPolynomialIffEval _ ≤ X := fun z hz =>
    (hX z).2 (sub_mem (Sub.subIff_7.1 hz _) (hB ⟨_, Sub.subIff_7.1 hz _, rfl⟩))
  refine ⟨⟨(B.1.comap A.1.subtype).mapQ (B.1.comap A.1.subtype)
    ((linearMapProj t).restrict fun x hx => hA ⟨x, hx, rfl⟩) fun x hx => hB ⟨x.1, hx, rfl⟩,
    (subInProof_67 hBA X).1, (subInProof_67 hBA X).2, fun y => ?_⟩, fun x => rfl⟩
  obtain ⟨x, rfl⟩ := AppSubTheory.idealBound_2 y
  refine (AppSubTheory.submoduleIff_24 (S := subInProof_67 hBA X) x).trans ?_
  rw [existsSubInjectiveEq, sup_eq_left.2 (le_inf hBX (MapRelIffMapInfTheory.subIffLe hBA))]
  refine (Submodule.mem_inf.trans (and_iff_left (Sub.subIff_7.2 fun i => (x i).2))).trans
    ((hX _).trans ?_)
  show _ ↔ Submodule.Quotient.mk (x (.inr ())) =
    Submodule.Quotient.mk (⟨linearMapProj t (x (.inl ())).1, hA ⟨_, (x (.inl ())).2, rfl⟩⟩ : A.1)
  rw [Submodule.Quotient.eq]
  exact Iff.rfl
end System

variable {M : FiniteMassSubmoduleSystem.{0} R} {b a : M.Sub Unit} (h : b ≤ a)

abbrev idealInclusion (x : a.1) : (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.W := Submodule.Quotient.mk x

theorem idealInclusionIff_3 {S : M.Sub Unit} (hS : S ≤ a) {y : Unit → (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.W} :
    y ∈ (subInProof_31 h Unit S).1 ↔ ∃ x : a.1, x.1 ∈ S.1 ∧ y = fun _ => idealInclusion h x := by
  have key : ∀ v : a.1, (fun _ => idealInclusion h v) ∈ (subInProof_31 h Unit S).1 ↔ v.1 ∈ (S ⊔ b).1 := fun v => by
    have := (AppSubTheory.submoduleIff_24 (S := subInProof_31 h Unit S) fun _ => v).trans
      (MapRelIffMapInfTheory.maximalIdealIff_2 (T := subInProof_31 h Unit S) (x := v.1)).symm
    rwa [MapRelIffMapInfTheory.symmApplyEqSubEq, Sub.nIdentity, Sub.nIdentity, inf_eq_left.2 hS] at this
  constructor
  · intro hy
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (y ())
    obtain rfl : y = fun _ => idealInclusion h w := funext fun _ => hw.symm
    obtain ⟨s, hs, c, hc, e⟩ := Submodule.mem_sup.1 ((key w).1 hy)
    refine ⟨⟨s, hS hs⟩, hs, funext fun _ => (Submodule.Quotient.eq _).2 ?_⟩
    show w.1 - s ∈ b.1
    rwa [← e, add_sub_cancel_left]
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 (Submodule.mem_sup_left hx)

def IdealInclusionCondition (f : M.toSubmoduleSystem.subalgebraEnd) (g : (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.subalgebraEnd) : Prop :=
  ∀ x y : a.1, (fun k => f.1 (x.1 k)) = y.1 → g.1 (idealInclusion h x) = idealInclusion h y

theorem existsActMatrix (f : M.toSubmoduleSystem.subalgebraEnd) (ha : a.subInProof_3 f ≤ a) (hb : b.subInProof_3 f ≤ b) :
    ∃ g, IdealInclusionCondition h f g := by
  have e : ∀ y, linearMapProj (fun _ _ => f : Matrix Unit Unit M.toSubmoduleSystem.subalgebraEnd) y = fun k => f.1 (y k) :=
    fun y => funext fun k => (sumIdentity_15 _ y k).trans (Fintype.sum_unique _)
  obtain ⟨g, hg⟩ := submoduleIdentity_32 h (fun _ _ => f)
    (fun z ⟨y, hy, hz⟩ => ha ⟨y, hy, (e y).symm.trans hz⟩)
    (fun z ⟨y, hy, hz⟩ => hb ⟨y, hy, (e y).symm.trans hz⟩)
  exact ⟨g, fun x y hxy => (hg x).trans (congrArg _ (Subtype.ext ((e x.1).trans hxy)))⟩

theorem gIdentity_29 {g g' : (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.subalgebraEnd} (e : ∀ x, g.1 (idealInclusion h x) = g'.1 (idealInclusion h x)) :
    g = g' :=
  Subtype.ext (Submodule.linearMap_qext _ (LinearMap.ext e))

theorem algebraMapInProof_29 (r : R) : IdealInclusionCondition h (algebraMap R _ r) (algebraMap R _ r) := by
  intro x y e
  obtain rfl : y = r • x := Subtype.ext (by rw [← e]; ext k; simp)
  exact Module.algebraMap_end_apply R R (M.relDistinctSubmoduleSystem b a h).W r _

namespace IdealInclusionCondition
variable {h} {f f' : M.toSubmoduleSystem.subalgebraEnd} {g g' : (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.subalgebraEnd}

theorem apply (hg : IdealInclusionCondition h f g) (ha : a.subInProof_3 f ≤ a) (x : a.1) :
    g.1 (idealInclusion h x) = idealInclusion h ⟨fun k => f.1 (x.1 k), ha ⟨x.1, x.2, rfl⟩⟩ :=
  hg x _ rfl

theorem isomorphicImpl (hg : IdealInclusionCondition h f g) (hg' : IdealInclusionCondition h f g') (ha : a.subInProof_3 f ≤ a) : g = g' :=
  gIdentity_29 h fun x => (hg.apply ha x).trans (hg'.apply ha x).symm

theorem mul (hg : IdealInclusionCondition h f g) (hg' : IdealInclusionCondition h f' g') (ha' : a.subInProof_3 f' ≤ a) :
    IdealInclusionCondition h (f * f') (g * g') :=
  fun x y e => (congrArg g.1 (hg'.apply ha' x)).trans (hg _ y e)

theorem add (hg : IdealInclusionCondition h f g) (hg' : IdealInclusionCondition h f' g') (ha : a.subInProof_3 f ≤ a)
    (ha' : a.subInProof_3 f' ≤ a) :
    IdealInclusionCondition h (f + f') (g + g') := fun x y e => by
  rw [show y = ⟨_, ha ⟨x.1, x.2, rfl⟩⟩ + ⟨_, ha' ⟨x.1, x.2, rfl⟩⟩ from Subtype.ext e.symm]
  exact congrArg₂ (· + ·) (hg.apply ha x) (hg'.apply ha' x)

theorem subMonotoneLEq (hg : IdealInclusionCondition h f g) (ha : a.subInProof_3 f ≤ a) {S : M.Sub Unit} (hS : S ≤ a) :
    (subInProof_31 h Unit S).subInProof_3 g = subInProof_31 h Unit (S.subInProof_3 f) := by
  have hfSImpl : S.subInProof_3 f ≤ a := ((Sub.galoisConnectionSub f).monotone_l hS).trans ha
  refine SubmoduleSystem.Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (idealInclusionIff_3 h hS).1 hz
    exact (idealInclusionIff_3 h hfSImpl).2
      ⟨⟨_, ha ⟨x.1, x.2, rfl⟩⟩, ⟨x.1, hx, rfl⟩, funext fun _ => hg.apply ha x⟩
  · obtain ⟨x, ⟨s, hs, e⟩, rfl⟩ := (idealInclusionIff_3 h hfSImpl).1 hy
    exact ⟨_, (idealInclusionIff_3 h hS).2 ⟨⟨s, hS hs⟩, hs, rfl⟩, funext fun _ => hg _ _ e⟩

theorem iffGIdentity (hg : IdealInclusionCondition h f g) (ha : a.subInProof_3 f ≤ a) : g = 0 ↔ a.subInProof_3 f ≤ b := by
  constructor
  · rintro rfl z ⟨x, hx, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (b.1.comap a.1.subtype)).1 (hg.apply ha ⟨x, hx⟩).symm
  · exact fun hb => gIdentity_29 h fun x =>
      (hg.apply ha x).trans ((Submodule.Quotient.mk_eq_zero _).2 (hb ⟨x.1, x.2, rfl⟩))
end IdealInclusionCondition

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.EvalApplyInjectiveMapQTheory
