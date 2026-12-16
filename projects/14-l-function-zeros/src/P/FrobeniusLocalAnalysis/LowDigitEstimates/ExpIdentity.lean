module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.CoeffIdentityGt
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.FinrankBoundIdentity

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ArtinLSeries.LocalResolutionData.NatCastZmodValPropTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def powBoundInProof_281 {ι : Type} (hAuxBnd powBoundInProof_14 mulIdentityNatAbs_2 : ℕ) : Option (Option ι) → ℕ
  | none => hAuxBnd
  | some none => powBoundInProof_14
  | some (some _) => mulIdentityNatAbs_2

instance instNeZeroPowBound {ι : Type} {hAuxBnd powBoundInProof_14 mulIdentityNatAbs_2 : ℕ} [NeZero hAuxBnd] [NeZero powBoundInProof_14] [NeZero mulIdentityNatAbs_2] :
    ∀ i : Option (Option ι), NeZero (powBoundInProof_281 hAuxBnd powBoundInProof_14 mulIdentityNatAbs_2 i)
  | none => ‹_›
  | some none => ‹_›
  | some (some _) => ‹_›

def submoduleExpIdentity_20 {D ι : Type} {hAuxBnd powBoundInProof_14 mulIdentityNatAbs_2 : ℕ} (U : MixedSampleSpace → expIdentity D hAuxBnd) (Y : MixedSampleSpace → expIdentity D powBoundInProof_14) (T : ι → MixedSampleSpace → expIdentity D mulIdentityNatAbs_2) :
    ∀ i : Option (Option ι), MixedSampleSpace → expIdentity D (powBoundInProof_281 hAuxBnd powBoundInProof_14 mulIdentityNatAbs_2 i)
  | none => U
  | some none => Y
  | some (some z) => T z

def expIdentity_108 (D ι : Type) (hAuxBnd powBoundInProof_14 mulIdentityNatAbs_2 : ℕ) :
    (expIdentity D hAuxBnd × expIdentity D powBoundInProof_14 × (ι → expIdentity D mulIdentityNatAbs_2)) ≃ ∀ i : Option (Option ι), expIdentity D (powBoundInProof_281 hAuxBnd powBoundInProof_14 mulIdentityNatAbs_2 i) where
  toFun p i := match i with
    | none => p.1
    | some none => p.2.1
    | some (some z) => p.2.2 z
  invFun c := (c none, c (some none), fun z => c (some (some z)))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ | _ <;> rfl

theorem submoduleIndepExpIdentityGt_2 {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι] {hAuxBnd powBoundInProof_14 mulIdentityNatAbs_2 : ℕ}
    [NeZero hAuxBnd] [NeZero powBoundInProof_14] [NeZero mulIdentityNatAbs_2] (U : MixedSampleSpace → expIdentity D hAuxBnd) (Y : MixedSampleSpace → expIdentity D powBoundInProof_14) (T : ι → MixedSampleSpace → expIdentity D mulIdentityNatAbs_2)
    (h : IsUniformLocal fun ω => (U ω, Y ω, fun z => T z ω)) : IsUniformLocal fun ω i => submoduleExpIdentity_20 U Y T i ω := by
  have h' := submoduleIndep h (expIdentity_108 D ι hAuxBnd powBoundInProof_14 mulIdentityNatAbs_2)
  convert h' using 2 with ω
  funext i
  rcases i with _ | _ | _ <;> rfl

theorem zModEqY {n N : ℕ} [NeZero n] (d : n ∣ N) (y : ZMod n) :
    ZMod.castHom d (ZMod n) ((y.val : ℕ) : ZMod N) = y := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem coeffIdentityGt_4 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] {toExtInProof oneLeMulOfOneLeOfOneLe oneLeMulOfOneLeOfOneLe_3 : ℕ}
    [NeZero toExtInProof] [NeZero oneLeMulOfOneLeOfOneLe] [NeZero oneLeMulOfOneLeOfOneLe_3] (X : MixedSampleSpace → expIdentity E.w.D toExtInProof) (Y : MixedSampleSpace → expIdentity E.w.D oneLeMulOfOneLeOfOneLe)
    (H H' : MixedSampleSpace → expIdentity E.w.D oneLeMulOfOneLeOfOneLe_3) (T : ι → MixedSampleSpace → expIdentity E.w.D oneLeMulOfOneLeOfOneLe)
    (hU : IsUniformLocal (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    IsUniformLocal fun ω => (E.coeffIdentity X Y ω, Y ω, fun z => T z ω) := by
  let e : ((expIdentity E.w.D toExtInProof × expIdentity E.w.D oneLeMulOfOneLeOfOneLe × expIdentity E.w.D oneLeMulOfOneLeOfOneLe_3 × (ι → expIdentity E.w.D oneLeMulOfOneLeOfOneLe)) × expIdentity E.w.D oneLeMulOfOneLeOfOneLe_3) ≃
      ((expIdentity E.w.D toExtInProof × expIdentity E.w.D oneLeMulOfOneLeOfOneLe × (ι → expIdentity E.w.D oneLeMulOfOneLeOfOneLe)) × (expIdentity E.w.D oneLeMulOfOneLeOfOneLe_3 × expIdentity E.w.D oneLeMulOfOneLeOfOneLe_3)) :=
    { toFun := fun p => ((fun j => p.1.1 j + (((p.1.2.1 j).val : ℕ) : ZMod toExtInProof), p.1.2.1, p.1.2.2.2),
        (p.1.2.2.1, p.2))
      invFun := fun p => ((fun j => p.1.1 j - (((p.1.2.1 j).val : ℕ) : ZMod toExtInProof), p.1.2.1, p.2.1, p.1.2.2), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h := submoduleIndep hU e
  exact submoduleSubmoduleHA (E' := fun ω => (e ((X ω, Y ω, H ω, fun z => T z ω), H' ω)).2) h

theorem coeffIdentityGt_2 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (hreImpl : r ≤ e)
    (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
    (H H' : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
    (hU : IsUniformLocal (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    IsUniformLocal fun ω => (E.coeffIdentity X Y ω,
      E.coeffIdentity (E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.coeffIdentity X Y) ω, fun z => T z ω) := by
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have d : E.P ^ e ∣ E.P ^ e * E.Υ ^ 2 := Dvd.intro _ rfl
  let Y₀ : MixedSampleSpace → expIdentity E.w.D (E.P ^ e) := fun ω j => ZMod.castHom d _ (-(X ω j))
  have key : ∀ (x : ZMod (E.P ^ e * E.Υ ^ 2)) (y : ZMod (E.P ^ e)),
      ZMod.castHom d _ (-x) + ZMod.castHom d _ (x + ((y.val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))) = y := by
    intro x y
    rw [map_add, map_neg, zModEqY d]
    abel
  let e₂ : ((expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × expIdentity E.w.D (E.P ^ e) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
        (ι → expIdentity E.w.D (E.P ^ e))) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ≃
      ((expIdentity E.w.D (E.P ^ e * E.Υ ^ 2) × expIdentity E.w.D (E.P ^ e) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
        (ι → expIdentity E.w.D (E.P ^ e))) × expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) :=
    { toFun := fun p => ((fun j => p.1.1 j + (((p.1.2.1 j).val : ℕ) : ZMod _),
          fun j => ZMod.castHom d _ (-(p.1.1 j)), p.2, p.1.2.2.2), p.1.2.2.1)
      invFun := fun p =>
        ((fun j => p.1.1 j - (((p.1.2.1 j + ZMod.castHom d _ (p.1.1 j)).val : ℕ) : ZMod _),
          fun j => p.1.2.1 j + ZMod.castHom d _ (p.1.1 j), p.2, p.1.2.2.2), p.1.2.2.1)
      left_inv := fun p => by
        obtain ⟨⟨x, y, h, t⟩, h'⟩ := p
        simp only [key, add_sub_cancel_right]
      right_inv := fun p => by
        obtain ⟨⟨u, w, h, t⟩, h'⟩ := p
        have hw : (fun j => ZMod.castHom d _ (-(u j - (((w j + ZMod.castHom d _ (u j)).val : ℕ) : ZMod _)))) = w := by
          funext j
          rw [neg_sub, map_sub, zModEqY d]
          abel
        simp only [sub_add_cancel, hw] }
  have h₁ := submoduleIndep hU e₂
  have h₂ : IsUniformLocal fun ω => (E.coeffIdentity X Y ω, Y₀ ω, H' ω, fun z => T z ω) :=
    submoduleSubmoduleHA (E' := fun ω => (e₂ ((X ω, Y ω, H ω, fun z => T z ω), H' ω)).2) h₁
  have h₃ := RingHomSurjectiveAddMulDivLeftTheory.coeffIdentityGt E r e (E.coeffIdentity X Y) Y₀ H' T hreImpl h₂
  have hr : E.submoduleExpIdentity_3 r Y₀ H' (E.P ^ e * E.Υ ^ 4) = E.submoduleExpIdentity_3 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4) := by
    have comapInProof : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ hreImpl
    have hres : E.finrankBound r Y₀ = E.finrankBound r (fun ω j => -X ω j) := by
      have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
      funext o j
      rw [finrankBoundEqZMod_2 E r comapInProof, finrankBoundEqZMod_2 E r (comapInProof.trans d)]
      simp only [Y₀]
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    funext ω j
    show (((E.finrankBound r Y₀ ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
      (((E.finrankBound r (fun ω j => -X ω j) ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    rw [hres]
  rw [hr] at h₃
  exact h₃

end ArtinLSeries.LocalResolutionData.NatCastZmodValPropTheory

end
