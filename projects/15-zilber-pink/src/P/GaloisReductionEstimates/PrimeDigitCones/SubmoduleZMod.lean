module

public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace SubLeftInjLtOfLtOfEqTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def submoduleZMod_37 (h D : ι → ℕ) (V₀ : MixedSampleSpace → ∀ α, ZMod (h α ^ 2)) (Y₀ : MixedSampleSpace → ∀ α, ZMod (D α)) :
    MixedSampleSpace → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => (((V₀ ω α).val * D α + (Y₀ ω α).val : ℕ) : ZMod (D α * h α ^ 2))

def submoduleZMod_46 (h D : ι → ℕ) (H : MixedSampleSpace → ∀ α, ZMod (h α)) (L : MixedSampleSpace → ∀ α, ZMod (D α)) (Y₀ : MixedSampleSpace → ∀ α, ZMod (D α)) :
    MixedSampleSpace → ∀ α, ZMod (h α * D α) :=
  fun ω α => (((H ω α).val * D α + (L ω α).val : ℕ) : ZMod (h α * D α)) - (((Y₀ ω α).val : ℕ) : ZMod (h α * D α))

def submoduleZMod_42 (q hLogBound_2 h D : ι → ℕ) (P : ℕ) (X : MixedSampleSpace → ∀ α, ZMod (q α)) (U : MixedSampleSpace → ∀ α, ZMod (hLogBound_2 α))
    (Yv : MixedSampleSpace → ∀ α, ZMod (D α * h α ^ 2)) : MixedSampleSpace → ∀ α, ZMod (q α) :=
  fun ω α => X ω α + ((P * (Yv ω α).val : ℕ) : ZMod (q α)) - (((U ω α).val : ℕ) : ZMod (q α))

def submoduleZMod_65 (q hLogBound_2 h D : ι → ℕ) (P : ℕ) (Z : MixedSampleSpace → ∀ α, ZMod (q α)) (U : MixedSampleSpace → ∀ α, ZMod (hLogBound_2 α))
    (V₀ : MixedSampleSpace → ∀ α, ZMod (h α ^ 2)) : MixedSampleSpace → ∀ α, ZMod (q α) :=
  fun ω α => Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * D α * (V₀ ω α).val : ℕ) : ZMod (q α))

def submoduleZMod_49 (h D : ι → ℕ) (Yv : MixedSampleSpace → ∀ α, ZMod (D α * h α ^ 2)) (W : MixedSampleSpace → ∀ α, ZMod (h α * D α)) :
    MixedSampleSpace → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => Yv ω α + (((W ω α).val : ℕ) : ZMod (D α * h α ^ 2))

theorem addLtMul_3 {m D a b : ℕ} (ha : a < m) (hb : b < D) : a * D + b < D * m := by
  calc a * D + b < a * D + D := by omega
    _ = (a + 1) * D := by ring
    _ ≤ m * D := Nat.mul_le_mul_right _ ha
    _ = D * m := mul_comm _ _

theorem xIdentity_81 {D a a' b b' : ℕ} (hb : b < D) (hb' : b' < D) (h : a * D + b = a' * D + b') :
    a = a' ∧ b = b' := by
  have hD : 0 < D := by omega
  have e : b + D * a = b' + D * a' := by linarith
  have q1Impl : (b + D * a) / D = a := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb, zero_add]
  have q2Impl : (b' + D * a') / D = a' := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb', zero_add]
  have r1 : (b + D * a) % D = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have r2 : (b' + D * a') % D = b' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb']
  exact ⟨by rw [← q1Impl, ← q2Impl, e], by rw [← r1, ← r2, e]⟩

theorem zModEqAdd_12 {m D : ℕ} [NeZero m] [NeZero D] (a : ZMod m) (b : ZMod D) :
    (((a.val * D + b.val : ℕ)) : ZMod (D * m)).val = a.val * D + b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (addLtMul_3 (ZMod.val_lt a) (ZMod.val_lt b))]

theorem zModEqAdd_9 {m D : ℕ} [NeZero m] [NeZero D] (a : ZMod m) (b : ZMod D) :
    (((a.val * D + b.val : ℕ)) : ZMod (m * D)).val = a.val * D + b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (addLtMul_3 (ZMod.val_lt a) (ZMod.val_lt b)) (mul_comm D m))]

theorem aIdentity_74 {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (D * m)) = (((a'.val * D + b'.val : ℕ)) : ZMod (D * m))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [zModEqAdd_12, zModEqAdd_12] at h'
  obtain ⟨h1, h2⟩ := xIdentity_81 (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem aIdentity_98 {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (m * D)) = (((a'.val * D + b'.val : ℕ)) : ZMod (m * D))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [zModEqAdd_9, zModEqAdd_9] at h'
  obtain ⟨h1, h2⟩ := xIdentity_81 (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem submoduleZModEqAdd (h D : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] (V₀ : MixedSampleSpace → ∀ α, ZMod (h α ^ 2))
    (Y₀ : MixedSampleSpace → ∀ α, ZMod (D α)) (ω : MixedSampleSpace) (α : ι) :
    (submoduleZMod_37 h D V₀ Y₀ ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val :=
  zModEqAdd_12 _ _

end SubLeftInjLtOfLtOfEqTheory

open SubLeftInjLtOfLtOfEqTheory in
theorem existsSubmoduleZMod_6 {ι : Type} [Fintype ι] [DecidableEq ι] (q hLogBound_2 h D v : ι → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (hLogBound_2 α)] [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] [∀ α, NeZero (v α)] (P : ℕ)
    (X : MixedSampleSpace → ∀ α, ZMod (q α)) (Rx : MixedSampleSpace → ∀ α, Fin (v α)) (U : MixedSampleSpace → ∀ α, ZMod (hLogBound_2 α))
    (V₀ : MixedSampleSpace → ∀ α, ZMod (h α ^ 2)) (H : MixedSampleSpace → ∀ α, ZMod (h α)) (L : MixedSampleSpace → ∀ α, ZMod (D α))
    (hU : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables U (pairVariables V₀ (pairVariables H L))))) :
    ∃ Y₀ : MixedSampleSpace → ∀ α, ZMod (D α),
      IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀)) ∧
      IsUniformLocal (pairVariables (submoduleZMod_42 q hLogBound_2 h D P X U (submoduleZMod_37 h D V₀ Y₀)) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀)) ∧
      IsUniformLocal (pairVariables (submoduleZMod_42 q hLogBound_2 h D P X U (submoduleZMod_37 h D V₀ Y₀))
        (pairVariables U (pairVariables (submoduleZMod_37 h D V₀ Y₀) (submoduleZMod_46 h D H L Y₀)))) ∧
      IsDeterminedBy U (pairVariables U (pairVariables V₀ (pairVariables H L))) ∧
      IsDeterminedBy (submoduleZMod_37 h D V₀ Y₀) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀) ∧
      IsDeterminedBy (submoduleZMod_46 h D H L Y₀) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H L))) Y₀) ∧
      (∀ ω α, X ω α = submoduleZMod_42 q hLogBound_2 h D P X U (submoduleZMod_37 h D V₀ Y₀) ω α + (((U ω α).val : ℕ) : ZMod (q α)) -
        ((P * (submoduleZMod_37 h D V₀ Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      (∀ ω α, X ω α = submoduleZMod_65 q hLogBound_2 h D P (submoduleZMod_42 q hLogBound_2 h D P X U (submoduleZMod_37 h D V₀ Y₀)) U V₀ ω α -
        ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      IsUniformLocal (pairVariables (fun ω α => ((submoduleZMod_65 q hLogBound_2 h D P (submoduleZMod_42 q hLogBound_2 h D P X U (submoduleZMod_37 h D V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (pairVariables U (pairVariables V₀ (pairVariables H L)))) ∧
      ∃ σ : mixedRenamingGroup, moveVar σ (submoduleZMod_42 q hLogBound_2 h D P X U (submoduleZMod_37 h D V₀ Y₀)) = submoduleZMod_42 q hLogBound_2 h D P X U (submoduleZMod_37 h D V₀ Y₀) ∧
        moveVar σ U = U ∧ moveVar σ (submoduleZMod_46 h D H L Y₀) = submoduleZMod_46 h D H L Y₀ ∧
        moveVar σ (submoduleZMod_37 h D V₀ Y₀) = submoduleZMod_49 h D (submoduleZMod_37 h D V₀ Y₀) (submoduleZMod_46 h D H L Y₀) := by
  open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory in
  set G := pairVariables U (pairVariables V₀ (pairVariables H L)) with hG
  obtain ⟨Y₀, setoidInProof_20, iY⟩ := isRatLeSqrt (∀ α, ZMod (D α)) hU.1
  have powMemMem : IsUniformLocal (pairVariables (pairVariables (pairVariables X Rx) G) Y₀) := indepIff.mpr ⟨hU, setoidInProof_20, iY.symm⟩
  have u1 : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables G Y₀)) := submoduleIndep powMemMem (Equiv.prodAssoc _ _ _)
  obtain ⟨hIndepIff_31, hIndepIff_47, hIndepIff_19⟩ := indepIff.mp u1
  have eqvInProof_51 : IsUniformLocal X := submoduleSubmoduleHA hIndepIff_31
  have iX : Indep X (pairVariables G Y₀) := hIndepIff_19.mono (submoduleInjective X Rx) (submoduleInjectiveSubmodule _)
  set Yv := submoduleZMod_37 h D V₀ Y₀ with topInProof_64
  set Z := submoduleZMod_42 q hLogBound_2 h D P X U Yv with hZImpl
  set W := submoduleZMod_46 h D H L Y₀ with hW
  let c : ((∀ α, ZMod (hLogBound_2 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) ×
      (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) := fun gy α =>
    ((P * ((((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2))).val : ℕ) : ZMod (q α)) -
      (((gy.1.1 α).val : ℕ) : ZMod (q α))
  obtain ⟨hIndepEquiv, hIndepEquiv_2⟩ := Indep.mvPolynomialDvdAeval eqvInProof_51 iX (fun gy => Equiv.addRight (c gy))
  have eZ : (fun ω => Equiv.addRight (c (pairVariables G Y₀ ω)) (X ω)) = Z := by
    funext ω α
    simp only [Equiv.coe_addRight, Pi.add_apply, c, hZImpl, submoduleZMod_42, topInProof_64, submoduleZMod_37, hG, pairVariables]
    abel
  rw [eZ] at hIndepEquiv hIndepEquiv_2
  have primrecGtUnpair : IsUniformLocal (pairVariables Z (pairVariables G Y₀)) := indepIff.mpr ⟨hIndepEquiv, hIndepIff_47, hIndepEquiv_2⟩
  let f3Impl : (∀ α, ZMod (q α)) × (((∀ α, ZMod (hLogBound_2 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) ×
      (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (hLogBound_2 α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) :=
    fun p => (p.1, (p.2.1.1, (fun α => (((p.2.1.2.1 α).val * D α + (p.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2)),
      fun α => (((p.2.1.2.2.1 α).val * D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (h α * D α)))))
  have injectiveElim : Function.Injective f3Impl := by
    rintro ⟨z, ⟨u, v, hh, l⟩, y⟩ ⟨z', ⟨u', v', hh', l'⟩, y'⟩ e
    simp only [f3Impl, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e1, e2⟩ := e
    have hvy : ∀ α, v α = v' α ∧ y α = y' α := fun α => aIdentity_74 (congrFun e1 α)
    have hy : y = y' := funext fun α => (hvy α).2
    subst hy
    have hHiLeMul : ∀ α, hh α = hh' α ∧ l α = l' α := fun α => aIdentity_98 (sub_left_inj.mp (congrFun e2 α))
    have hvImpl : v = v' := funext fun α => (hvy α).1
    have hh2Impl : hh = hh' := funext fun α => (hHiLeMul α).1
    have hl : l = l' := funext fun α => (hHiLeMul α).2
    subst hvImpl hh2Impl hl
    rfl
  have hBijectiveEqBijectiveIffInjective_2 : Function.Bijective f3Impl := (Fintype.bijective_iff_injective_and_card f3Impl).mpr ⟨injectiveElim, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_mul_distrib, Finset.prod_pow]; ring⟩
  have wittVector : IsUniformLocal (pairVariables Z (pairVariables U (pairVariables Yv W))) := primrecGtUnpair.comp (uniqueApplySymmApply (Equiv.ofBijective f3Impl hBijectiveEqBijectiveIffInjective_2))
  have hZModIdentity_40 : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (Yv ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [hZImpl, submoduleZMod_42]
    abel
  have hSubmoduleZModIdentity_17 : ∀ ω α, X ω α = submoduleZMod_65 q hLogBound_2 h D P Z U V₀ ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    have hvImpl : (Yv ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val := submoduleZModEqAdd h D V₀ Y₀ ω α
    simp only [submoduleZMod_65, hZImpl, submoduleZMod_42]
    rw [hvImpl]
    push_cast
    ring
  let subgroupRelFderivIdentity_2 : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (hLogBound_2 α)) × ((∀ α, ZMod (h α ^ 2)) ×
      ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, (ZMod (q α) × ZMod (D α)) × Fin (v α)) ×
      ((∀ α, ZMod (hLogBound_2 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) :=
    fun p => (fun α => ((p.1.1 α + ((P * (p.2.2 α).val : ℕ) : ZMod (q α)), p.2.2 α), p.1.2 α), p.2.1)
  have hInjectiveEqBy_15 : Function.Injective subgroupRelFderivIdentity_2 := by
    rintro ⟨⟨x, r⟩, g, y⟩ ⟨⟨x', r'⟩, g', y'⟩ e
    simp only [subgroupRelFderivIdentity_2, Prod.mk.injEq] at e
    obtain ⟨e1, rfl⟩ := e
    have e2 := fun α => congrFun e1 α
    simp only [Prod.mk.injEq] at e2
    have hy : y = y' := funext fun α => (e2 α).1.2
    subst hy
    have hr : r = r' := funext fun α => (e2 α).2
    have hx : x = x' := funext fun α => add_right_cancel (e2 α).1.1
    subst hr hx
    rfl
  have hBijectiveEqBijectiveIffInjective : Function.Bijective subgroupRelFderivIdentity_2 := (Fintype.bijective_iff_injective_and_card subgroupRelFderivIdentity_2).mpr ⟨hInjectiveEqBy_15, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib]; ring⟩
  have hEquivIdentity_8 := u1.comp (uniqueApplySymmApply (Equiv.ofBijective subgroupRelFderivIdentity_2 hBijectiveEqBijectiveIffInjective))
  have intermediateFieldIndepConditionMap : (fun ω α => ((submoduleZMod_65 q hLogBound_2 h D P Z U V₀ ω α, Y₀ ω α), Rx ω α)) =
      fun ω α => ((X ω α + ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)), Y₀ ω α), Rx ω α) := by
    funext ω α
    rw [← eq_sub_iff_add_eq.mp (hSubmoduleZModIdentity_17 ω α)]
  let subNeZero : (∀ α, ZMod (q α)) × ((∀ α, ZMod (hLogBound_2 α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) ≃
      (∀ α, ZMod (D α * h α ^ 2)) × ((∀ α, ZMod (q α)) × ((∀ α, ZMod (hLogBound_2 α)) × (∀ α, ZMod (h α * D α)))) :=
    { toFun := fun p => (p.2.2.1, (p.1, (p.2.1, p.2.2.2)))
      invFun := fun p => (p.2.1, (p.2.2.1, (p.1, p.2.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hZMod_3 : IsUniformLocal (pairVariables Yv (pairVariables Z (pairVariables U W))) := submoduleIndep wittVector subNeZero
  obtain ⟨hPowBoundIndepIff, -, powBoundInProof_48⟩ := indepIff.mp hZMod_3
  obtain ⟨σ, hσ1, hσ2⟩ := locIdentity_5 hPowBoundIndepIff powBoundInProof_48
    (fun equivAddRight_2 => Equiv.addRight (fun α => (((equivAddRight_2.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2))))
  refine ⟨Y₀, u1, primrecGtUnpair, wittVector, submoduleInjective U _, ?_, ?_, hZModIdentity_40, hSubmoduleZModIdentity_17, ?_, σ, ?_, ?_, ?_, ?_⟩
  · exact dependsOnGt (pairVariables G Y₀)
      (fun gy α => (((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2)))
  · exact dependsOnGt (pairVariables G Y₀)
      (fun gy α => (((gy.1.2.2.1 α).val * D α + (gy.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((gy.2 α).val : ℕ) : ZMod (h α * D α)))
  · rw [intermediateFieldIndepConditionMap]
    exact hEquivIdentity_8
  · funext ω
    exact congrArg Prod.fst (congrFun hσ2 ω)
  · funext ω
    exact congrArg (fun t => t.2.1) (congrFun hσ2 ω)
  · funext ω
    exact congrArg (fun t => t.2.2) (congrFun hσ2 ω)
  · funext ω
    rw [hσ1]
    rfl

end ZeroFreeHalfPlane
