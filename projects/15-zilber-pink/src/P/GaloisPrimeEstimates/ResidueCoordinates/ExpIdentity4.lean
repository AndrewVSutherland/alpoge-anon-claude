module

public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize

@[expose] public section


noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace MulAddModSelfRightAddMulModSelfTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def submoduleZMod_37 (h n : ι → ℕ) (V₀ : MixedSampleSpace → ∀ α, expIdentity D (h α ^ 2)) (Y₀ : MixedSampleSpace → ∀ α, expIdentity D (n α)) :
    MixedSampleSpace → ∀ α, expIdentity D (n α * h α ^ 2) :=
  fun ω α j => (((V₀ ω α j).val * n α + (Y₀ ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

def submoduleZMod_46 (h n : ι → ℕ) (H : MixedSampleSpace → ∀ α, expIdentity D (h α)) (L : MixedSampleSpace → ∀ α, expIdentity D (n α))
    (Y₀ : MixedSampleSpace → ∀ α, expIdentity D (n α)) : MixedSampleSpace → ∀ α, expIdentity D (h α * n α) :=
  fun ω α j => (((H ω α j).val * n α + (L ω α j).val : ℕ) : ZMod (h α * n α)) -
    (((Y₀ ω α j).val : ℕ) : ZMod (h α * n α))

def submoduleZMod_42 (b : Module.Basis D ℤ O) (q hLogBound_2 h n : ι → ℕ) (π : ι → O) (X : MixedSampleSpace → ∀ α, expIdentity D (q α))
    (U : MixedSampleSpace → ∀ α, expIdentity D (hLogBound_2 α)) (Yv : MixedSampleSpace → ∀ α, expIdentity D (n α * h α ^ 2)) : MixedSampleSpace → ∀ α, expIdentity D (q α) :=
  fun ω α => X ω α + expIdentity_2 b (q α) (π α * lieLeNorm b (Yv ω α)) - expIdentity_2 b (q α) (lieLeNorm b (U ω α))

def submoduleZMod_65 (b : Module.Basis D ℤ O) (q hLogBound_2 h n : ι → ℕ) (π : ι → O) (Z : MixedSampleSpace → ∀ α, expIdentity D (q α))
    (U : MixedSampleSpace → ∀ α, expIdentity D (hLogBound_2 α)) (V₀ : MixedSampleSpace → ∀ α, expIdentity D (h α ^ 2)) : MixedSampleSpace → ∀ α, expIdentity D (q α) :=
  fun ω α => Z ω α + expIdentity_2 b (q α) (lieLeNorm b (U ω α)) - expIdentity_2 b (q α) (π α * (n α • lieLeNorm b (V₀ ω α)))

def submoduleZMod_49 (h n : ι → ℕ) (Yv : MixedSampleSpace → ∀ α, expIdentity D (n α * h α ^ 2)) (W : MixedSampleSpace → ∀ α, expIdentity D (h α * n α)) :
    MixedSampleSpace → ∀ α, expIdentity D (n α * h α ^ 2) :=
  fun ω α j => Yv ω α j + (((W ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

theorem submoduleZModEqAdd_2 (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : MixedSampleSpace → ∀ α, expIdentity D (h α ^ 2)) (Y₀ : MixedSampleSpace → ∀ α, expIdentity D (n α)) (ω : MixedSampleSpace) (α : ι) (j : D) :
    (submoduleZMod_37 h n V₀ Y₀ ω α j).val = (V₀ ω α j).val * n α + (Y₀ ω α j).val := by
  unfold submoduleZMod_37
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have h1 := ZMod.val_lt (V₀ ω α j)
  have h2 := ZMod.val_lt (Y₀ ω α j)
  have h3 : (V₀ ω α j).val + 1 ≤ h α ^ 2 := h1
  calc (V₀ ω α j).val * n α + (Y₀ ω α j).val < (V₀ ω α j).val * n α + n α := by omega
    _ = ((V₀ ω α j).val + 1) * n α := by ring
    _ ≤ h α ^ 2 * n α := Nat.mul_le_mul_right _ h3
    _ = n α * h α ^ 2 := by ring

theorem submoduleZModEqAdd_3 (b : Module.Basis D ℤ O) (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : MixedSampleSpace → ∀ α, expIdentity D (h α ^ 2)) (Y₀ : MixedSampleSpace → ∀ α, expIdentity D (n α)) (ω : MixedSampleSpace) (α : ι) :
    lieLeNorm b (submoduleZMod_37 h n V₀ Y₀ ω α) = n α • lieLeNorm b (V₀ ω α) + lieLeNorm b (Y₀ ω α) := by
  unfold lieLeNorm
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [submoduleZModEqAdd_2]
  push_cast
  rw [add_smul, mul_comm, mul_smul, natCast_zsmul]

theorem expIdentityIdentity (b : Module.Basis D ℤ O) (q : ℕ) (s t : O) : expIdentity_2 b q (s + t) = expIdentity_2 b q s + expIdentity_2 b q t := by
  funext j
  simp [expIdentity_2, map_add]

def expIdentity_297 (h n : ι → ℕ) {hLogBound_2 : ι → ℕ}
    (p : ((∀ α, expIdentity D (hLogBound_2 α)) × (∀ α, expIdentity D (h α ^ 2)) × (∀ α, expIdentity D (h α)) × (∀ α, expIdentity D (n α))) ×
      (∀ α, expIdentity D (n α))) :
    (∀ α, expIdentity D (hLogBound_2 α)) × (∀ α, expIdentity D (n α * h α ^ 2)) × (∀ α, expIdentity D (h α * n α)) :=
  (p.1.1, fun α j => (((p.1.2.1 α j).val * n α + (p.2 α j).val : ℕ) : ZMod (n α * h α ^ 2)),
    fun α j => (((p.1.2.2.1 α j).val * n α + (p.1.2.2.2 α j).val : ℕ) : ZMod (h α * n α)) -
      (((p.2 α j).val : ℕ) : ZMod (h α * n α)))

theorem bijectiveExpIdentity (h n : ι → ℕ) (hLogBound_2 : ι → ℕ) [∀ α, NeZero (hLogBound_2 α)] [∀ α, NeZero (h α)]
    [∀ α, NeZero (n α)] : Function.Bijective (expIdentity_297 (D := D) h n (hLogBound_2 := hLogBound_2)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨u, v, hh, l⟩, y⟩ ⟨⟨u', v', hh', l'⟩, y'⟩ heq
    simp only [expIdentity_297, Prod.mk.injEq] at heq
    obtain ⟨hu, hyv, hw⟩ := heq
    have key : ∀ α j, v α j = v' α j ∧ y α j = y' α j := by
      intro α j
      have e := congrArg ZMod.val (congrFun (congrFun hyv α) j)
      have b2Impl := ZMod.val_lt (y α j)
      have hZModIdentity_8 := ZMod.val_lt (y' α j)
      have lt : ∀ (a : ZMod (h α ^ 2)) (c : ZMod (n α)), a.val * n α + c.val < n α * h α ^ 2 := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        have h3 : a.val + 1 ≤ h α ^ 2 := by omega
        calc a.val * n α + c.val < a.val * n α + n α := by omega
          _ = (a.val + 1) * n α := by ring
          _ ≤ h α ^ 2 * n α := Nat.mul_le_mul_right _ h3
          _ = n α * h α ^ 2 := by ring
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have eyImpl : (y α j).val = (y' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b2Impl,
          Nat.mod_eq_of_lt hZModIdentity_8] using this
      have ev : (v α j).val = (v' α j).val := by
        rw [eyImpl] at e
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel e)
      exact ⟨ZMod.val_injective _ ev, ZMod.val_injective _ eyImpl⟩
    have hvImpl : v = v' := funext fun α => funext fun j => (key α j).1
    have hy : y = y' := funext fun α => funext fun j => (key α j).2
    subst hvImpl hy
    have key2Impl : ∀ α j, hh α j = hh' α j ∧ l α j = l' α j := by
      intro α j
      have e0 := congrFun (congrFun hw α) j
      have e := congrArg ZMod.val (sub_left_injective e0)
      have lt : ∀ (a : ZMod (h α)) (c : ZMod (n α)), a.val * n α + c.val < h α * n α := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        have h3 : a.val + 1 ≤ h α := by omega
        calc a.val * n α + c.val < a.val * n α + n α := by omega
          _ = (a.val + 1) * n α := by ring
          _ ≤ h α * n α := Nat.mul_le_mul_right _ h3
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have b2Impl := ZMod.val_lt (l α j)
      have hZModIdentity_8 := ZMod.val_lt (l' α j)
      have el : (l α j).val = (l' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b2Impl,
          Nat.mod_eq_of_lt hZModIdentity_8] using this
      have submoduleGt_4 : (hh α j).val = (hh' α j).val := by
        rw [el] at e
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel e)
      exact ⟨ZMod.val_injective _ submoduleGt_4, ZMod.val_injective _ el⟩
    have hh2Impl : hh = hh' := funext fun α => funext fun j => (key2Impl α j).1
    have hl2Impl : l = l' := funext fun α => funext fun j => (key2Impl α j).2
    subst hu hh2Impl hl2Impl
    rfl
  · simp only [expIdentity, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
    ring

end MulAddModSelfRightAddMulModSelfTheory

open MulAddModSelfRightAddMulModSelfTheory in
theorem existsSubmoduleExpIdentity_3 {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (q hLogBound_2 h n : ι → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (hLogBound_2 α)]
    [∀ α, NeZero (h α)] [∀ α, NeZero (n α)] {Γ : ι → Type} [∀ α, Fintype (Γ α)] [∀ α, Nonempty (Γ α)]
    (π : ι → O) (X : MixedSampleSpace → ∀ α, expIdentity D (q α)) (Rx : MixedSampleSpace → ∀ α, Γ α) (U : MixedSampleSpace → ∀ α, expIdentity D (hLogBound_2 α))
    (V₀ : MixedSampleSpace → ∀ α, expIdentity D (h α ^ 2)) (H : MixedSampleSpace → ∀ α, expIdentity D (h α)) (L : MixedSampleSpace → ∀ α, expIdentity D (n α))
    (hU : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables U (pairVariables V₀ (pairVariables H L))))) :
    ∃ Y₀ : MixedSampleSpace → ∀ α, expIdentity D (n α),
      IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀)) ∧
      IsUniformLocal (pairVariables (submoduleZMod_42 b q hLogBound_2 h n π X U (submoduleZMod_37 h n V₀ Y₀)) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀)) ∧
      IsUniformLocal (pairVariables (submoduleZMod_42 b q hLogBound_2 h n π X U (submoduleZMod_37 h n V₀ Y₀))
        (pairVariables U (pairVariables (submoduleZMod_37 h n V₀ Y₀) (submoduleZMod_46 h n H L Y₀)))) ∧
      IsDeterminedBy U (pairVariables U (pairVariables V₀ (pairVariables H L))) ∧
      IsDeterminedBy (submoduleZMod_37 h n V₀ Y₀) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀) ∧
      IsDeterminedBy (submoduleZMod_46 h n H L Y₀) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀) ∧
      (∀ ω α, X ω α = submoduleZMod_42 b q hLogBound_2 h n π X U (submoduleZMod_37 h n V₀ Y₀) ω α + expIdentity_2 b (q α) (lieLeNorm b (U ω α)) -
        expIdentity_2 b (q α) (π α * lieLeNorm b (submoduleZMod_37 h n V₀ Y₀ ω α))) ∧
      (∀ ω α, X ω α = submoduleZMod_65 b q hLogBound_2 h n π (submoduleZMod_42 b q hLogBound_2 h n π X U (submoduleZMod_37 h n V₀ Y₀)) U V₀ ω α -
        expIdentity_2 b (q α) (π α * lieLeNorm b (Y₀ ω α))) ∧
      IsUniformLocal (pairVariables (fun ω α => ((submoduleZMod_65 b q hLogBound_2 h n π (submoduleZMod_42 b q hLogBound_2 h n π X U (submoduleZMod_37 h n V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (pairVariables U (pairVariables V₀ (pairVariables H L)))) ∧
      ∃ σ : mixedRenamingGroup, moveVar σ (submoduleZMod_42 b q hLogBound_2 h n π X U (submoduleZMod_37 h n V₀ Y₀)) =
          submoduleZMod_42 b q hLogBound_2 h n π X U (submoduleZMod_37 h n V₀ Y₀) ∧
        moveVar σ U = U ∧ moveVar σ (submoduleZMod_46 h n H L Y₀) = submoduleZMod_46 h n H L Y₀ ∧
        moveVar σ (submoduleZMod_37 h n V₀ Y₀) = submoduleZMod_49 h n (submoduleZMod_37 h n V₀ Y₀) (submoduleZMod_46 h n H L Y₀) := by
  classical
  obtain ⟨Y₀, hValuationIdentity_5, hExpIdentity_118⟩ := isRatLeSqrt (∀ α, expIdentity D (n α)) hU.1
  have univInvFun : IsUniformLocal (pairVariables (pairVariables (pairVariables X Rx) (pairVariables U (pairVariables V₀ (pairVariables H L)))) Y₀) :=
    indepIff.2 ⟨hU, hValuationIdentity_5, hExpIdentity_118.symm⟩
  have c1 : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀)) :=
    ExportDependsOnTheory.submoduleIndep univInvFun (Equiv.prodAssoc _ _ _)
  have hCardEqGcongr : IsUniformLocal (pairVariables X (pairVariables Rx (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀))) :=
    ExportDependsOnTheory.submoduleIndep c1 (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, hIndepIff_69, hIndepEqIndepIff_2⟩ := indepIff.1 hCardEqGcongr
  obtain ⟨castAddInProof_7, evalAlgebraMapInProof_5, -⟩ := indepIff.1 hIndepIff_69
  let e : ((∀ α, Γ α) × (((∀ α, expIdentity D (hLogBound_2 α)) × (∀ α, expIdentity D (h α ^ 2)) × (∀ α, expIdentity D (h α)) ×
      (∀ α, expIdentity D (n α))) × (∀ α, expIdentity D (n α)))) → ((∀ α, expIdentity D (q α)) ≃ (∀ α, expIdentity D (q α))) := fun p =>
    Equiv.addRight (fun α => expIdentity_2 b (q α) (π α * lieLeNorm b (fun j =>
      ((((p.2.1.2.1 α j).val * n α + (p.2.2 α j).val : ℕ) : ZMod (n α * h α ^ 2))))) -
      expIdentity_2 b (q α) (lieLeNorm b (p.2.1.1 α)))
  obtain ⟨hZu, hAlgebraicIndependentGt⟩ := Indep.mvPolynomialDvdAeval hX hIndepEqIndepIff_2 e
  have hZeq : (fun ω => e (pairVariables Rx (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀) ω) (X ω)) =
      submoduleZMod_42 b q hLogBound_2 h n π X U (submoduleZMod_37 h n V₀ Y₀) := by
    funext ω α
    simp only [e, Equiv.coe_addRight, Pi.add_apply, submoduleZMod_42, submoduleZMod_37]
    exact (add_sub_assoc _ _ _).symm
  rw [hZeq] at hZu hAlgebraicIndependentGt
  set IsIntegralSubgroupCondition := submoduleZMod_42 b q hLogBound_2 h n π X U (submoduleZMod_37 h n V₀ Y₀) with hMem_26
  have c2 : IsUniformLocal (pairVariables IsIntegralSubgroupCondition (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀)) :=
    indepIff.2 ⟨hZu, evalAlgebraMapInProof_5, hAlgebraicIndependentGt.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective_2 _ _)⟩
  have hXInProof_7 : IsUniformLocal (pairVariables U (pairVariables (submoduleZMod_37 h n V₀ Y₀) (submoduleZMod_46 h n H L Y₀))) :=
    ExportDependsOnTheory.submoduleIndep evalAlgebraMapInProof_5 (Equiv.ofBijective _ (bijectiveExpIdentity (D := D) h n hLogBound_2))
  have hSubmoduleZMod_8 : IsDeterminedBy (pairVariables U (pairVariables (submoduleZMod_37 h n V₀ Y₀) (submoduleZMod_46 h n H L Y₀)))
      (pairVariables Rx (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀)) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨-, ⟨hu, hvImpl, hh, hl⟩, hy⟩ := hω
    show (U ω, submoduleZMod_37 h n V₀ Y₀ ω, submoduleZMod_46 h n H L Y₀ ω) = (U ω', submoduleZMod_37 h n V₀ Y₀ ω', submoduleZMod_46 h n H L Y₀ ω')
    unfold submoduleZMod_37 submoduleZMod_46
    rw [hu, hvImpl, hh, hl, hy]
  have c3Impl : IsUniformLocal (pairVariables IsIntegralSubgroupCondition (pairVariables U (pairVariables (submoduleZMod_37 h n V₀ Y₀) (submoduleZMod_46 h n H L Y₀)))) :=
    indepIff.2 ⟨hZu, hXInProof_7, hAlgebraicIndependentGt.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) hSubmoduleZMod_8⟩
  have f1 : IsDeterminedBy U (pairVariables U (pairVariables V₀ (pairVariables H L))) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have f2 : IsDeterminedBy (submoduleZMod_37 h n V₀ Y₀) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, hvImpl, -, -⟩, hy⟩ := hω
    show submoduleZMod_37 h n V₀ Y₀ ω = submoduleZMod_37 h n V₀ Y₀ ω'
    unfold submoduleZMod_37
    rw [hvImpl, hy]
  have f3Impl : IsDeterminedBy (submoduleZMod_46 h n H L Y₀) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, -, hh, hl⟩, hy⟩ := hω
    show submoduleZMod_46 h n H L Y₀ ω = submoduleZMod_46 h n H L Y₀ ω'
    unfold submoduleZMod_46
    rw [hh, hl, hy]
  have i1Impl : ∀ ω α, X ω α = IsIntegralSubgroupCondition ω α + expIdentity_2 b (q α) (lieLeNorm b (U ω α)) -
      expIdentity_2 b (q α) (π α * lieLeNorm b (submoduleZMod_37 h n V₀ Y₀ ω α)) := by
    intro ω α
    simp only [hMem_26, submoduleZMod_42]
    abel
  have i2Impl : ∀ ω α, X ω α = submoduleZMod_65 b q hLogBound_2 h n π IsIntegralSubgroupCondition U V₀ ω α - expIdentity_2 b (q α) (π α * lieLeNorm b (Y₀ ω α)) := by
    intro ω α
    simp only [hMem_26, submoduleZMod_65, submoduleZMod_42]
    rw [submoduleZModEqAdd_3, mul_add, expIdentityIdentity]
    abel
  let e2 : ((∀ α, Γ α) × (((∀ α, expIdentity D (hLogBound_2 α)) × (∀ α, expIdentity D (h α ^ 2)) × (∀ α, expIdentity D (h α)) ×
      (∀ α, expIdentity D (n α))) × (∀ α, expIdentity D (n α)))) → ((∀ α, expIdentity D (q α)) ≃ (∀ α, expIdentity D (q α))) := fun p =>
    Equiv.addRight (fun α => expIdentity_2 b (q α) (π α * lieLeNorm b (p.2.2 α)))
  obtain ⟨hXEqIndepIff, hIndep_21⟩ := Indep.mvPolynomialDvdAeval hX hIndepEqIndepIff_2 e2
  have hMulAddModSelfRight : (fun ω => e2 (pairVariables Rx (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀) ω) (X ω)) =
      submoduleZMod_65 b q hLogBound_2 h n π IsIntegralSubgroupCondition U V₀ := by
    funext ω α
    simp only [e2, Equiv.coe_addRight, Pi.add_apply]
    rw [i2Impl ω α]
    exact sub_add_cancel _ _
  rw [hMulAddModSelfRight] at hXEqIndepIff hIndep_21
  have hSubmoduleZModIdentity_20 : IsUniformLocal (pairVariables (submoduleZMod_65 b q hLogBound_2 h n π IsIntegralSubgroupCondition U V₀) (pairVariables Rx (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀))) :=
    indepIff.2 ⟨hXEqIndepIff, hIndepIff_69, hIndep_21⟩
  let e3Impl : ((∀ α, expIdentity D (q α)) × (∀ α, Γ α) × (((∀ α, expIdentity D (hLogBound_2 α)) × (∀ α, expIdentity D (h α ^ 2)) ×
      (∀ α, expIdentity D (h α)) × (∀ α, expIdentity D (n α))) × (∀ α, expIdentity D (n α)))) ≃
      ((∀ α, (expIdentity D (q α) × expIdentity D (n α)) × Γ α) × ((∀ α, expIdentity D (hLogBound_2 α)) × (∀ α, expIdentity D (h α ^ 2)) ×
      (∀ α, expIdentity D (h α)) × (∀ α, expIdentity D (n α)))) :=
    { toFun := fun p => (fun α => ((p.1 α, p.2.2.2 α), p.2.1 α), p.2.2.1)
      invFun := fun p => (fun α => (p.1 α).1.1, fun α => (p.1 α).2, p.2, fun α => (p.1 α).1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have mkHu := ExportDependsOnTheory.submoduleIndep hSubmoduleZModIdentity_20 e3Impl
  have hF : IsUniformLocal (pairVariables IsIntegralSubgroupCondition (pairVariables U (pairVariables (submoduleZMod_46 h n H L Y₀) (submoduleZMod_37 h n V₀ Y₀)))) :=
    ExportDependsOnTheory.submoduleIndep c3Impl (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodComm _ _)))
  let φ : ((∀ α, expIdentity D (q α)) × (∀ α, expIdentity D (hLogBound_2 α)) × (∀ α, expIdentity D (h α * n α)) ×
      (∀ α, expIdentity D (n α * h α ^ 2))) ≃
      ((∀ α, expIdentity D (q α)) × (∀ α, expIdentity D (hLogBound_2 α)) × (∀ α, expIdentity D (h α * n α)) ×
      (∀ α, expIdentity D (n α * h α ^ 2))) :=
    { toFun := fun p => (p.1, p.2.1, p.2.2.1,
        fun α j => p.2.2.2 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      invFun := fun p => (p.1, p.2.1, p.2.2.1,
        fun α j => p.2.2.2 α j - (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      left_inv := fun p => by obtain ⟨a, b, c, d⟩ := p; simp
      right_inv := fun p => by obtain ⟨a, b, c, d⟩ := p; simp }
  have hF' : IsUniformLocal (pairVariables IsIntegralSubgroupCondition (pairVariables U (pairVariables (submoduleZMod_46 h n H L Y₀)
      (submoduleZMod_49 h n (submoduleZMod_37 h n V₀ Y₀) (submoduleZMod_46 h n H L Y₀))))) :=
    ExportDependsOnTheory.submoduleIndep hF φ
  obtain ⟨g, hg⟩ := conj' hF.1 hF'.1 (ExportDependsOnTheory.bothInProof hF hF')
  refine ⟨Y₀, c1, c2, c3Impl, f1, f2, f3Impl, i1Impl, i2Impl, mkHu, g, ?_, ?_, ?_, ?_⟩
  · funext ω
    exact congrArg Prod.fst (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.2.2) (congrFun hg ω)

end ZeroFreeHalfPlane.Field
