module
public import P.GaloisPrimeEstimates.WitnessUpdates.SubmoduleExpIdentity
public import P.GaloisPrimeEstimates.WitnessUpdates.ExpIdentityGt
public import P.GaloisPrimeEstimates.WitnessUpdates.ExpIdentity
public import P.GaloisPrimeEstimates.WitnessUpdates.PosGt
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory_4
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem posEqZMod (w : PairMemDomUpperData L) {κ ν : Type} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (pos : κ → ν) {ω : ℕ} [NeZero ω] (W : κ → MixedSampleSpace → expIdentity w.D ω) {s : ℕ}
    (α : κ) (hs : s ∣ AlgebraicNumbersImpl (pos α)) (hSDivisibility : s ∣ ω) (o : MixedSampleSpace) (j : w.D) :
    (submoduleExpIdentity_15 w X pos W α o j).val % s =
      (ZMod.castHom hSDivisibility (ZMod s) ((((X (pos α) o j).val : ℕ) : ZMod ω) - W α o j)).val := by
  have e1 : submoduleExpIdentity_15 w X pos W α o j = X (pos α) o j - ((((W α o j).val : ℕ)) : ZMod (AlgebraicNumbersImpl (pos α))) := by
    simp [submoduleExpIdentity_15, expIdentity_3, expIdentity_2, reprIdentity, sub_eq_add_neg]
  have key : ∀ {Q : ℕ} [NeZero Q] (h : s ∣ Q) (y : ZMod Q), y.val % s = (ZMod.castHom h (ZMod s) y).val := by
    intro Q _ h y
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [e1, key hs]
  congr 1
  simp only [map_sub, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem expIdentityLeCard_5 (w : PairMemDomUpperData L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (pos finiteTypeEqSpec : κ → ν)
    (hpos : Function.Injective pos) (hft : Function.Injective finiteTypeEqSpec) (hdisj : ∀ α β, pos α ≠ finiteTypeEqSpec β) (s : ℕ)
    (hs : ∀ α, s ∣ AlgebraicNumbersImpl (pos α) ∧ s ∣ AlgebraicNumbersImpl (finiteTypeEqSpec α)) [∀ α, NeZero (AlgebraicNumbersImpl (pos α) / s)] (ω : ℕ) [NeZero ω]
    (W : κ → MixedSampleSpace → expIdentity w.D ω) (indepInProof_38 : IsUniformLocal (fun o => ((fun γ => X γ o), (fun α => W α o)))) (hSDivisibility : s ∣ ω) :
    ∃ (X₀ : ∀ α, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec α))) (Z : ∀ α, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl (pos α) / s)),
      IsUniformLocal (fun o => ((fun γ => X γ o), fun α => X₀ α o)) ∧
      (∀ (S : Finset κ) (α₀ : κ), α₀ ∉ S →
        IsUniformLocal (fun o => ((fun α => submoduleExpIdentity_14 w S X₀ (submoduleExpIdentity_15 w X pos W) α o), Z α₀ o))) ∧
      (∀ S : Finset κ, IsUniformLocal (fun o α => submoduleExpIdentity_14 w S X₀ (submoduleExpIdentity_15 w X pos W) α o)) ∧
      ∀ α, eventProbability (fun o => w.submoduleInProof_5 1 (submoduleExpIdentity_15 w X pos W α) o ≠ w.submoduleInProof_5 1 (X₀ α) o + (s : 𝓞 L) * w.submoduleInProof_5 1 (Z α) o) ≤
        Fintype.card w.D * (AlgebraicNumbersImpl (finiteTypeEqSpec α) : ℝ) / AlgebraicNumbersImpl (pos α) := by
  classical
  have hR0Impl : ∀ α, NeZero (AlgebraicNumbersImpl (finiteTypeEqSpec α) / s) := fun α => ⟨by
    have h1 := (hs α).2
    have hq : 0 < AlgebraicNumbersImpl (finiteTypeEqSpec α) := Nat.pos_of_ne_zero (NeZero.ne _)
    have hs' : 0 < s := Nat.pos_of_ne_zero (by
      rintro rfl
      exact (NeZero.ne (AlgebraicNumbersImpl (finiteTypeEqSpec α))) (zero_dvd_iff.mp h1))
    exact (Nat.div_pos (Nat.le_of_dvd hq h1) hs').ne'⟩
  have hIndepIffIdentity_17 := (indepIff (E := fun o γ => X γ o) (E' := fun o α => W α o)).mp indepInProof_38
  obtain ⟨hXLeExp, hIsUnitEqBy, hIndep_12⟩ := hIndepIffIdentity_17
  obtain ⟨SubmoduleMatrixCondition, aevalInProof_82, hCastSuccIdentity_2⟩ := isRatLeSqrt (∀ α, expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec α) / s))
    (Z := pairVariables (fun o γ => X γ o) (fun o α => W α o)) indepInProof_38.1
  have commuteInProof_57 : Indep SubmoduleMatrixCondition (fun o γ => X γ o) := hCastSuccIdentity_2.mono (submoduleInjectiveSubmodule _) (submoduleInjective _ _)
  have schemeInProof_21 : Indep SubmoduleMatrixCondition (fun o α => W α o) := hCastSuccIdentity_2.mono (submoduleInjectiveSubmodule _) (submoduleInjective_2 _ _)
  have hPosEqPosGt : IsUniformLocal (fun o α => X (pos α) o) := ProdCongrCastCastTheory.posGt AlgebraicNumbersImpl pos hpos X hXLeExp
  have hfunImpl : IsDeterminedBy (fun o α => X (pos α) o) (fun o γ => X γ o) := fun o o' h =>
    funext fun α => congrFun h (pos α)
  have hPosIdentity_8 : IsUniformLocal (pairVariables (fun o α => X (pos α) o) SubmoduleMatrixCondition) :=
    indepIff.mpr ⟨hPosEqPosGt, aevalInProof_82, (commuteInProof_57.mono (submoduleInjectiveSubmodule _) hfunImpl).symm⟩
  have hIndepIdentity_80 : Indep (pairVariables SubmoduleMatrixCondition (fun o γ => X γ o)) (fun o α => W α o) := (Indep.elimInProof hCastSuccIdentity_2 hIndep_12).1
  have hIndepIdentity_78 : Indep (pairVariables (fun o α => X (pos α) o) SubmoduleMatrixCondition) (fun o α => W α o) :=
    hIndepIdentity_80.mono (fun o o' h => by
      simp only [pairVariables, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun α => congrFun h.2 (pos α), h.1⟩) (submoduleInjectiveSubmodule _)
  have hTR : IsUniformLocal (pairVariables (fun o α => submoduleExpIdentity_15 w X pos W α o) SubmoduleMatrixCondition) := by
    have := (Indep.mvPolynomialDvdAeval hPosIdentity_8 hIndepIdentity_78 (fun v => Equiv.prodCongr
      (Equiv.addRight (fun α => expIdentity_2 (w.linearIndependentMemSubmodule 1) (AlgebraicNumbersImpl (pos α)) (-(lieLeNorm (w.linearIndependentMemSubmodule 1) (v α))))) (Equiv.refl _))).1
    exact this
  obtain ⟨hTuImpl, -, hIndepIff_49⟩ := indepIff.mp hTR
  have hXZ : IsUniformLocal (pairVariables (fun o α => (expIdentity_37 s (submoduleExpIdentity_15 w X pos W α o) (SubmoduleMatrixCondition o α) : expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec α))))
      (fun o α => (expIdentity_36 s (submoduleExpIdentity_15 w X pos W α o) (SubmoduleMatrixCondition o α) : expIdentity w.D (AlgebraicNumbersImpl (pos α) / s)))) :=
    ProdCongrCastCastTheory.expIdentityGt_8 s (fun α => AlgebraicNumbersImpl (pos α)) (fun α => AlgebraicNumbersImpl (finiteTypeEqSpec α)) hs
      (T := submoduleExpIdentity_15 w X pos W) (R := fun α o => SubmoduleMatrixCondition o α) hTR
  have hRootInProof_3 : ∀ S : Finset κ, IsUniformLocal (pairVariables (fun o (a : {α // α ∈ S}) => submoduleExpIdentity_15 w X pos W a o)
      (pairVariables (fun o (a : {α // α ∉ S}) => (expIdentity_37 s (submoduleExpIdentity_15 w X pos W a o) (SubmoduleMatrixCondition o a) : expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec a))))
        (fun o (a : {α // α ∉ S}) =>
          (expIdentity_36 s (submoduleExpIdentity_15 w X pos W a o) (SubmoduleMatrixCondition o a) : expIdentity w.D (AlgebraicNumbersImpl (pos a) / s))))) := by
    intro S
    have hP : IsUniformLocal (pairVariables (fun o (a : {α // α ∈ S}) => submoduleExpIdentity_15 w X pos W a o)
        (pairVariables (fun o (a : {α // α ∉ S}) => submoduleExpIdentity_15 w X pos W a o) (fun o (a : {α // α ∉ S}) => SubmoduleMatrixCondition o a))) := by
      let p : ((∀ α, expIdentity w.D (AlgebraicNumbersImpl (pos α))) × (∀ α, expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec α) / s))) →+
          ((∀ a : {α // α ∈ S}, expIdentity w.D (AlgebraicNumbersImpl (pos a))) × ((∀ a : {α // α ∉ S}, expIdentity w.D (AlgebraicNumbersImpl (pos a))) ×
            (∀ a : {α // α ∉ S}, expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec a) / s)))) :=
        { toFun := fun y => (fun a => y.1 a, (fun a => y.1 a, fun a => y.2 a)), map_zero' := rfl,
          map_add' := fun _ _ => rfl }
      have hp : Function.Surjective p := by
        intro z
        refine ⟨(fun α => if h : α ∈ S then z.1 ⟨α, h⟩ else z.2.1 ⟨α, h⟩,
          fun α => if h : α ∈ S then 0 else z.2.2 ⟨α, h⟩), ?_⟩
        refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
        · simp [p, a.2]
        · simp [p, a.2]
        · simp [p, a.2]
      have := hTR.comp (cardEqFintypeCardCardSubtype p hp)
      exact this
    exact ProdCongrCastCastTheory.expIdentityGt_6 s (fun a : {α // α ∉ S} => AlgebraicNumbersImpl (pos a)) (fun a => AlgebraicNumbersImpl (finiteTypeEqSpec a))
      (fun a => hs a) (T := fun a o => submoduleExpIdentity_15 w X pos W a o) (R := fun a o => SubmoduleMatrixCondition o a) _ hP
  refine ⟨fun α o => expIdentity_37 s (submoduleExpIdentity_15 w X pos W α o) (SubmoduleMatrixCondition o α),
    fun α o => expIdentity_36 s (submoduleExpIdentity_15 w X pos W α o) (SubmoduleMatrixCondition o α), ?_, ?_, ?_, ?_⟩
  ·
    have extInProof_6 : IsUniformLocal (pairVariables (fun o α => W α o) SubmoduleMatrixCondition) := indepIff.mpr ⟨hIsUnitEqBy, aevalInProof_82, schemeInProof_21.symm⟩
    have hIndepEqBy_5 : Indep (pairVariables (fun o α => W α o) SubmoduleMatrixCondition) (fun o γ => X γ o) := by
      have h1 : Indep SubmoduleMatrixCondition (pairVariables (fun o α => W α o) (fun o γ => X γ o)) :=
        hCastSuccIdentity_2.mono (submoduleInjectiveSubmodule _) (fun o o' h => by
          simp only [pairVariables, Prod.mk.injEq] at h ⊢
          exact ⟨h.2, h.1⟩)
      exact (Indep.elimInProof h1 hIndep_12.symm).1.mono (fun o o' h => by
        simp only [pairVariables, Prod.mk.injEq] at h ⊢
        exact ⟨h.2, h.1⟩) (submoduleInjectiveSubmodule _)
    have hsh := (Indep.mvPolynomialDvdAeval extInProof_6 hIndepEqBy_5 (fun x => Equiv.prodCongr
      (Equiv.subLeft (fun α j => ((((x (pos α) j).val : ℕ)) : ZMod ω))) (Equiv.refl _))).2
    have hind : Indep (fun o γ => X γ o)
        (fun o α => (expIdentity_37 s (submoduleExpIdentity_15 w X pos W α o) (SubmoduleMatrixCondition o α) : expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec α)))) := by
      refine (hsh.mono ?_ (submoduleInjectiveSubmodule _)).symm
      intro o o' h
      simp only [pairVariables, Equiv.prodCongr_apply, Prod.map, Equiv.subLeft_apply, Equiv.refl_apply,
        Prod.mk.injEq] at h
      funext α j
      have h1 : ((((X (pos α) o j).val : ℕ)) : ZMod ω) - W α o j =
          ((((X (pos α) o' j).val : ℕ)) : ZMod ω) - W α o' j := congrFun (congrFun h.1 α) j
      simp only [expIdentity_37]
      rw [posEqZMod w X pos W α (hs α).1 hSDivisibility o j, posEqZMod w X pos W α (hs α).1 hSDivisibility o' j, h1, h.2]
    exact indepIff.mpr ⟨hXLeExp, submoduleSubmoduleHA hXZ, hind⟩
  · intro S α₀ hα₀
    have hV := hRootInProof_3 S
    let q : ((∀ a : {α // α ∈ S}, expIdentity w.D (AlgebraicNumbersImpl (pos a))) × ((∀ a : {α // α ∉ S}, expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec a))) ×
        (∀ a : {α // α ∉ S}, expIdentity w.D (AlgebraicNumbersImpl (pos a) / s)))) →+
        (((∀ a : {α // α ∈ S}, expIdentity w.D (AlgebraicNumbersImpl (pos a))) × (∀ a : {α // α ∉ S}, expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec a)))) ×
          expIdentity w.D (AlgebraicNumbersImpl (pos α₀) / s)) :=
      { toFun := fun y => ((y.1, y.2.1), y.2.2 ⟨α₀, hα₀⟩), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z =>
      ⟨(z.1.1, (z.1.2, Pi.single (⟨α₀, hα₀⟩ : {α // α ∉ S}) z.2)), by simp [q]⟩
    have h2 := hV.comp (cardEqFintypeCardCardSubtype q hq)
    exact ProdCongrCastCastTheory.submoduleIndepExpIdentityGt_3 w S (fun α o => expIdentity_37 s (submoduleExpIdentity_15 w X pos W α o) (SubmoduleMatrixCondition o α))
      (submoduleExpIdentity_15 w X pos W) (fun o => expIdentity_36 s (submoduleExpIdentity_15 w X pos W α₀ o) (SubmoduleMatrixCondition o α₀)) h2
  · intro S
    have hV := hRootInProof_3 S
    let q : ((∀ a : {α // α ∈ S}, expIdentity w.D (AlgebraicNumbersImpl (pos a))) × ((∀ a : {α // α ∉ S}, expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec a))) ×
        (∀ a : {α // α ∉ S}, expIdentity w.D (AlgebraicNumbersImpl (pos a) / s)))) →+
        ((∀ a : {α // α ∈ S}, expIdentity w.D (AlgebraicNumbersImpl (pos a))) × (∀ a : {α // α ∉ S}, expIdentity w.D (AlgebraicNumbersImpl (finiteTypeEqSpec a)))) :=
      { toFun := fun y => (y.1, y.2.1), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hq : Function.Surjective q := fun z => ⟨(z.1, (z.2, 0)), rfl⟩
    have h2 := hV.comp (cardEqFintypeCardCardSubtype q hq)
    exact ProdCongrCastCastTheory.submoduleIndepExpIdentityGt w S (fun α o => expIdentity_37 s (submoduleExpIdentity_15 w X pos W α o) (SubmoduleMatrixCondition o α))
      (submoduleExpIdentity_15 w X pos W) h2
  · intro α
    have hPosIdentity_3 : IsUniformLocal (submoduleExpIdentity_15 w X pos W α) := (iffCardSubmoduleIndep.mp hTuImpl).1 α
    have hIndep_2 : IsUniformLocal (fun o => SubmoduleMatrixCondition o α) := (iffCardSubmoduleIndep (E := fun α o => SubmoduleMatrixCondition o α)).mp aevalInProof_82 |>.1 α
    have hIndepIdentity_43 : Indep (submoduleExpIdentity_15 w X pos W α) (fun o => SubmoduleMatrixCondition o α) :=
      hIndepIff_49.mono (fun o o' h => congrFun h α) (fun o o' h => congrFun h α)
    exact expIdentityLeCard_3 (w.linearIndependentMemSubmodule 1) (hs α).1 (hs α).2 hPosIdentity_3 hIndep_2 hIndepIdentity_43

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory_4
