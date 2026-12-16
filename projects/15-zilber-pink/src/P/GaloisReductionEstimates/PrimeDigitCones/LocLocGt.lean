module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Box
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.NegMulLogHright

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

theorem equivSubtypeEquivRightGt {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, SubmoduleCondition_3 (f α)) :
    SubmoduleCondition_3 (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {a : ∀ α, Γ α // (fun α => f α (a α)) = c} ≃ ∀ α, {b : Γ α // f α b = c α} :=
    (Equiv.subtypeEquivRight fun a => funext_iff).trans (Equiv.subtypePiEquivPi (p := fun α b => f α b = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)

theorem zModGt_13 {q Ω v : ℕ} [NeZero q] [NeZero v] (hq : q = Ω * v) :
    SubmoduleCondition_3 (fun x : ZMod q => (((x.val / Ω : ℕ)) : ZMod v)) := by
  intro c
  have mvPowerSeriesPderiv : 0 < Ω := by
    rcases Nat.eq_zero_or_pos Ω with h | h
    · exact absurd (by rw [hq, h, zero_mul]) (NeZero.ne q)
    · exact h
  have hcvImpl : c.val < v := ZMod.val_lt c
  have hlt : ∀ k < Ω, c.val * Ω + k < q := fun k hk => by
    rw [hq]; nlinarith
  have e : {a : ZMod q // (((a.val / Ω : ℕ)) : ZMod v) = c} ≃ Fin Ω :=
    { toFun := fun a => ⟨a.1.val % Ω, Nat.mod_lt _ mvPowerSeriesPderiv⟩
      invFun := fun k => ⟨((c.val * Ω + k.val : ℕ) : ZMod q), by
        rw [ZMod.val_natCast_of_lt (hlt k.val k.2), Nat.add_comm, Nat.add_mul_div_right _ _ mvPowerSeriesPderiv,
          Nat.div_eq_of_lt k.2, zero_add, ZMod.natCast_zmod_val]⟩
      left_inv := fun a => by
        obtain ⟨a, ha⟩ := a
        apply Subtype.ext
        have hav : a.val / Ω < v := by
          rw [Nat.div_lt_iff_lt_mul mvPowerSeriesPderiv, mul_comm, ← hq]; exact ZMod.val_lt a
        have hc : c.val = a.val / Ω := by
          rw [← ha, ZMod.val_natCast_of_lt hav]
        show ((c.val * Ω + a.val % Ω : ℕ) : ZMod q) = a
        rw [hc, Nat.div_add_mod', ZMod.natCast_zmod_val]
      right_inv := fun k => by
        apply Fin.ext
        show (((c.val * Ω + k.val : ℕ) : ZMod q)).val % Ω = k.val
        rw [ZMod.val_natCast_of_lt (hlt k.val k.2), Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt k.2] }
  rw [Nat.card_congr e, Nat.card_fin, ZMod.card, ZMod.card, hq]

theorem locLocGt {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z)
    (f : ∀ α, Γ α → Δ α) : MutuallyIndependent fun α => f α ∘ Z α := by
  obtain ⟨g, I, hd, hI⟩ := h.pairwiseGtDisjoint
  have hloc : ∀ α, Loc (f α ∘ Z α) := fun α => (h.1 α).comp (f α)
  have h1 : MutuallyIndependent fun α => moveVar g (f α ∘ Z α) := by
    refine keyInductionOn (I := I) (fun α => ?_) hd
    intro x y hxy
    exact congrArg (f α) (hI α hxy)
  refine ⟨hloc, fun c => ?_⟩
  have key := h1.2 c
  have logHeightLeFinrank : Loc fun ω => ∀ α, (f α ∘ Z α) ω = c α :=
    (Loc.productSubmodules hloc).comp (fun y : ∀ α, Δ α => ∀ α, y α = c α)
  rw [show (fun ω => ∀ α, moveVar g (f α ∘ Z α) ω = c α) = moveVar g (fun ω => ∀ α, (f α ∘ Z α) ω = c α) from rfl,
    locIdentity_2 g logHeightLeFinrank] at key
  rw [key]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [show (fun ω => moveVar g (f α ∘ Z α) ω = c α) = moveVar g (fun ω => (f α ∘ Z α) ω = c α) from rfl]
  exact locIdentity_2 g (show Loc fun ω => (f α ∘ Z α) ω = c α from (hloc α).comp (fun y => y = c α))

end ZeroFreeHalfPlane
