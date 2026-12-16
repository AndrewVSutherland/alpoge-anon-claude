module
public import P.IntegralSubmoduleSystems.ScalarRestriction.LogIdealSub

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure ClosedBasisSubPureData (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O) (f : ℕ) where
  u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  pure : ∀ (κ : Type) [Fintype κ], T.IsPure (u κ)
  pure' : ∀ (κ : Type) [Fintype κ], T.IsPure (u' κ)
  intermediateFieldAlgebraicNumbers : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], SubCondition_2 T ω (u κ)
  subCondition_3 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], SubCondition_2 T ω (u' κ)
  op : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), subInProof_33 T ω t (u κ) ≤ u κ'
  sup : ∀ (κ : Type) [Fintype κ], u κ ⊔ u' κ = T.o.pow (κ × D)
  inf : ∀ (κ : Type) [Fintype κ], u κ ⊓ u' κ = ⊥
  rk : ∀ (κ : Type) [Fintype κ], T.localRank (u κ) = f * Fintype.card κ

namespace ClosedBasisSubPureData
variable {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (B : ClosedBasisSubPureData T ω f) {κ κ' : Type} [Fintype κ]
  [Fintype κ']

def subalgebraInProof (S : T.Sub (κ × D)) : Prop := Tendsto (fun φ : ℝ => T.rel S (T.scale (-φ) (B.u κ))) atTop (𝓝 0)

theorem subringClosure : B.u κ ∈ T.C (κ × D) := (B.pure κ).1

theorem pureMem : B.u' κ ∈ T.C (κ × D) := (B.pure' κ).1

theorem botIdentity_42 (a b : ℝ) : T.scale a (B.u κ) ⊓ T.scale b (B.u' κ) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc T.scale a (B.u κ) ⊓ T.scale b (B.u' κ) ≤ T.scale (min a b) (B.u κ) ⊓ T.scale (min a b) (B.u' κ) :=
        inf_le_inf (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (min_le_left a b) B.subringClosure) (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (min_le_right a b) B.pureMem)
    _ = ⊥ := by rw [← ClosedSubmoduleSystem.infMemHSEq _ B.subringClosure B.pureMem, B.inf, ClosedSubmoduleSystem.subEqBot_4]

theorem subalgebraInProof.mono {S S' : T.Sub (κ × D)} (h : B.subalgebraInProof S) (le : S' ≤ S) : B.subalgebraInProof S' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun _ => relBound_30 le _)

theorem subalgebraInProof.submoduleEqTop {S S' : T.Sub (κ × D)} (h : B.subalgebraInProof S) (h' : B.subalgebraInProof S') : B.subalgebraInProof (S ⊔ S') := by
  have := h.add h'
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
    (fun _ => relBound_39 _ _ _)

theorem subalgebraInProof_74 : B.subalgebraInProof (B.u κ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine (T.rel_eq_zero_of_le ?_).symm
  calc B.u κ = T.scale 0 (B.u κ) := (ClosedSubmoduleSystem.sIdentity B.subringClosure).symm
    _ ≤ T.scale (-φ) (B.u κ) := ClosedSubmoduleSystem.subAddCancelSubNonnegLe (by linarith) B.subringClosure

theorem subalgebraSub : B.subalgebraInProof (⊥ : T.Sub (κ × D)) := subalgebraInProof.mono B (subalgebraInProof_74 B) bot_le

theorem subalgebraInProof.finrankEqSubmodule {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : B.subalgebraInProof S) (r : ℝ) : B.subalgebraInProof (T.scale r S) := by
  have h2 : Tendsto (fun φ : ℝ => φ + r) atTop atTop := tendsto_atTop_add_const_right _ r tendsto_id
  refine (h.comp h2).congr (fun φ => ?_)
  show T.rel S (T.scale (-(φ + r)) (B.u κ)) = T.rel (T.scale r S) (T.scale (-φ) (B.u κ))
  rw [← ClosedSubmoduleSystem.relEqENNReal r hS (T.scale_mem_C _ _ B.subringClosure), ← ClosedSubmoduleSystem.singleEqMul r _ B.subringClosure, show r + -(φ + r) = -φ by ring]

theorem botIdentity_50 {S : T.Sub (κ × D)} (h : B.subalgebraInProof S) (ψ : ℝ) : S ⊓ T.scale ψ (B.u' κ) = ⊥ := by
  set Z := S ⊓ T.scale ψ (B.u' κ)
  have key : ∀ φ : ℝ, T.rel Z ⊥ ≤ T.rel S (T.scale (-φ) (B.u κ)) := fun φ => by
    have hZImpl : Z ⊓ T.scale (-φ) (B.u κ) = ⊥ := by
      refine le_antisymm ?_ bot_le
      calc Z ⊓ T.scale (-φ) (B.u κ) ≤ T.scale (-φ) (B.u κ) ⊓ T.scale ψ (B.u' κ) :=
            le_inf inf_le_right (inf_le_left.trans inf_le_right)
        _ = ⊥ := B.botIdentity_42 _ _
    calc T.rel Z ⊥ = T.rel Z (T.scale (-φ) (B.u κ)) := by rw [← hZImpl, T.rel_inf]
      _ ≤ _ := relBound_30 inf_le_left _
  have h0 : T.rel Z ⊥ ≤ 0 := ge_of_tendsto' h key
  exact le_antisymm (T.strict (le_antisymm h0 bot_le)) bot_le

theorem relIdentity_59 {S S' : T.Sub (κ × D)} (h : B.subalgebraInProof S) (h' : B.subalgebraInProof S') (ψ : ℝ) :
    T.rel (S ⊔ T.scale ψ (B.u' κ)) (S' ⊔ T.scale ψ (B.u' κ)) = T.rel S S' := by
  set V := T.scale ψ (B.u' κ)
  have hW : S ⊓ (S' ⊔ V) = S ⊓ S' := by
    refine le_antisymm ?_ (inf_le_inf_left _ le_sup_left)
    have h1 : S ⊓ (S' ⊔ V) ⊔ S' = S' := by
      have e := subtypeSubmoduleSystemEq V (le_sup_right : S' ≤ S ⊓ (S' ⊔ V) ⊔ S')
      rw [inf_eq_right.2 (sup_le inf_le_right le_sup_left)] at e
      rw [e]
      have : V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') = ⊥ := by
        refine le_antisymm ?_ bot_le
        calc V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') ≤ (S ⊔ S') ⊓ V :=
              le_inf (inf_le_right.trans (sup_le_sup_right inf_le_left _)) inf_le_left
          _ = ⊥ := botIdentity_50 B (subalgebraInProof.submoduleEqTop B h h') ψ
      rw [this, sup_bot_eq]
    exact le_inf inf_le_left (le_sup_left.trans h1.le)
  rw [relIdentity_48 S (le_sup_right : V ≤ S' ⊔ V), ← T.rel_inf S (S' ⊔ V), hW, T.rel_inf]

theorem subalgebraInProof.optionEquivLeftEqAeval_3 {S : T.Sub (κ × D)} (h : B.subalgebraInProof S) (t : Matrix κ' κ O) : B.subalgebraInProof (subInProof_33 T ω t S) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun φ => ?_)
  have hle : subInProof_33 T ω t (T.scale (-φ) (B.u κ)) ≤ T.scale (-φ) (B.u κ') := by
    unfold subInProof_33
    rw [← ClosedSubmoduleSystem.mapMatrixEqUnits _ _ B.subringClosure]
    exact (ClosedSubmoduleSystem.monotoneInProof _ (T.map_mem_C _ _ B.subringClosure) B.subringClosure).2 (B.op t)
  calc T.rel (subInProof_33 T ω t S) (T.scale (-φ) (B.u κ')) ≤ T.rel (subInProof_33 T ω t S) (subInProof_33 T ω t (T.scale (-φ) (B.u κ))) :=
        relBound_26 _ hle
    _ ≤ T.rel S (T.scale (-φ) (B.u κ)) := MeasuredSubmoduleSystem.relBound_5 _ _ _ _

theorem appIdentity_8 (r : ℝ) : T.scale r (T.o.pow (κ × D)) = T.scale r (B.u κ) ⊔ T.scale r (B.u' κ) := by
  rw [← ClosedSubmoduleSystem.supMemHSEq _ B.subringClosure B.pureMem, B.sup]

end ClosedBasisSubPureData

theorem unfoldClosed {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {κ : Type} [Fintype κ] [DecidableEq κ]
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : SubCondition_2 T ω S) (r : ℝ) : SubCondition_2 T ω (T.scale r S) := fun a => by
  unfold subInProof_36 subInProof_33 at *
  rw [← ClosedSubmoduleSystem.mapMatrixEqUnits _ _ hS]
  exact (ClosedSubmoduleSystem.monotoneInProof _ (T.map_mem_C _ _ hS) hS).2 (h a)

end ZeroFreeHalfPlane.Field
