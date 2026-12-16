module
public import P.GaloisPrimeEstimates.ResidueCoordinates.Quantitative
public import P.GaloisPrimeEstimates.ResidueCoordinates.ExpIdentity4
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard2
public import P.GaloisPrimeEstimates.ResidueCoordinates.ZModLeCard
public import P.GaloisPrimeEstimates.ResidueCoordinates.ZModGt3
public import P.GaloisPrimeEstimates.ResidueCoordinates.ZModGt
public import P.GaloisPrimeEstimates.ResidueCoordinates.ExpIdentityLePow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field MulAddModSelfRightAddMulModSelfTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {lab : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → DepTauCardDepData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AtTopMeasureCondition sc lab (q α) (S α).of_applyInProof}
  {p : valuationSubringInProof L} {s : σ → ℝ} {cS : ℕ}

theorem submoduleZMod_68 (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L}
    (numberFieldHouse_2 : NumberField.house (π : L) ≤ sc.T) (hW : w.algebraMapInProof ^ 10 ≤ sc.T) {carrierInProof_19 : σ → Type} [∀ α, Fintype (carrierInProof_19 α)]
    (X : MixedSampleSpace → ∀ α, expIdentity w.D (q α)) (Rx : MixedSampleSpace → ∀ α, carrierInProof_19 α) (U : MixedSampleSpace → ∀ α, expIdentity w.D (ST.hLogBound_2 α))
    (V₀ : MixedSampleSpace → ∀ _ : σ, expIdentity w.D (ST.h ^ 2)) (H : MixedSampleSpace → ∀ _ : σ, expIdentity w.D ST.h)
    (Lt : MixedSampleSpace → ∀ α, expIdentity w.D (ST.D α)) (Y₀ : MixedSampleSpace → ∀ α, expIdentity w.D (ST.D α))
    (hvImpl : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H Lt))) Y₀))) :
    let Yv := submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := submoduleZMod_42 (w.linearIndependentMemSubmodule lab) q ST.hLogBound_2 (fun _ => ST.h) ST.D (fun _ => π) X U Yv
    let U₀ : MixedSampleSpace → ∀ α, expIdentity w.D (ST.hLogBound_2 α) := fun ω α =>
      U ω α - expIdentity_2 (w.linearIndependentMemSubmodule lab) (ST.hLogBound_2 α) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) (Yv ω α))
    IsUniformLocal (fun ω α => (Z ω α, U₀ ω α, Yv ω α)) ∧ IsUniformLocal U₀ ∧
      (∀ α, IsDeterminedBy (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, Yv ω α))) ∧
      (∀ α, IsUniformLocal (pairVariables (fun ω => X ω α) (fun ω => Yv ω α))) ∧
      ∀ α, eventProbability (fun ω => w.submoduleInProof_5 lab (fun ω => X ω α) ω ≠
        w.submoduleInProof_5 lab (fun ω => Z ω α) ω + w.submoduleInProof_5 lab (fun ω => U₀ ω α) ω) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  intro Yv Z U₀
  have hT : IsUniformLocal (fun ω α => (Z ω α, U₀ ω α, Yv ω α)) :=
    SubLeftInjBijectiveIffInjectiveAndTheory.zModGt_20 (w.linearIndependentMemSubmodule lab) π X Rx U V₀ H Lt Y₀ hvImpl
  have hXY : IsUniformLocal (fun ω α => (X ω α, Yv ω α)) := SubLeftInjBijectiveIffInjectiveAndTheory.zModGt_21 X Rx U V₀ H Lt Y₀ hvImpl
  have corollariesInProof_536 : IsUniformLocal U := ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleHASubmodule hvImpl))
  have k : ∀ ω α, X ω α = Z ω α + expIdentity_2 (w.linearIndependentMemSubmodule lab) (q α) (lieLeNorm (w.linearIndependentMemSubmodule lab) (U ω α)) -
      expIdentity_2 (w.linearIndependentMemSubmodule lab) (q α) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) (Yv ω α)) := by
    intro ω α
    simp only [Z, submoduleZMod_42]
    ring
  refine ⟨hT, ?_, ?_, fun α => (iffCardSubmoduleIndep.1 hXY).1 α, ?_⟩
  · let e : (∀ α, expIdentity w.D (q α) × expIdentity w.D (ST.hLogBound_2 α) × expIdentity w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, expIdentity w.D (ST.hLogBound_2 α)) × (∀ α, expIdentity w.D (q α) × expIdentity w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleIndep hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, toFunFinsupp, mvPolynomialInProof_12⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + expIdentity_2 (w.linearIndependentMemSubmodule lab) (ST.hLogBound_2 α) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) (Yv ω α)) :=
        (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + expIdentity_2 (w.linearIndependentMemSubmodule lab) (ST.hLogBound_2 α) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) (Yv ω' α)) :=
        (sub_add_cancel _ _).symm
      rw [h1, h2, toFunFinsupp, mvPolynomialInProof_12]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, mvPolynomialInProof_12]
  · intro α
    obtain ⟨B, hB, hnum⟩ := HundredHouseMulLeTheory.expIdentityLePow_3 ST numberFieldHouse_2 hW α
    have hValLt : IsUniformLocal (fun ω => Z ω α) := ExportDependsOnTheory.submoduleSubmoduleHA ((iffCardSubmoduleIndep.1 hT).1 α)
    have hXIdentity_5 : IsUniformLocal (fun ω => U ω α) := (iffCardSubmoduleIndep.1 corollariesInProof_536).1 α
    exact le_trans (PushNegValAddOfLtTheory.addLeCard_7 (w.linearIndependentMemSubmodule lab) (Z := fun ω => Z ω α) (X := fun ω => X ω α)
      (U := fun ω => U ω α) (t := fun ω => π * lieLeNorm (w.linearIndependentMemSubmodule lab) (Yv ω α)) hValLt hXIdentity_5 (fun ω => k ω α)
      (fun ω => hB (Yv ω α))) hnum

theorem cardBound_55 (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS) {carrierInProof_19 : σ → Type} [∀ α, Fintype (carrierInProof_19 α)]
    (X : MixedSampleSpace → ∀ α, expIdentity w.D (q α)) (Rx : MixedSampleSpace → ∀ α, carrierInProof_19 α) (U : MixedSampleSpace → ∀ α, expIdentity w.D (ST.hLogBound_2 α))
    (V₀ : MixedSampleSpace → ∀ _ : σ, expIdentity w.D (ST.h ^ 2)) (H : MixedSampleSpace → ∀ _ : σ, expIdentity w.D ST.h)
    (Lt : MixedSampleSpace → ∀ α, expIdentity w.D (ST.D α)) (Y₀ : MixedSampleSpace → ∀ α, expIdentity w.D (ST.D α))
    (hvImpl : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H Lt))) Y₀))) :
    IsUniformLocal (submoduleZMod_43 ST V₀ H Lt) ∧ ∀ α, eventProbability (fun ω => submoduleZMod_49 (fun _ => ST.h) ST.D
      (submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀) (submoduleZMod_46 (fun _ => ST.h) ST.D H Lt Y₀) ω α ≠ submoduleZMod_43 ST V₀ H Lt ω α) ≤
        2 * (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hG : IsUniformLocal (pairVariables U (pairVariables V₀ (pairVariables H Lt))) := ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleHASubmodule hvImpl)
  refine ⟨SubLeftInjBijectiveIffInjectiveAndTheory.zModGt_35 (n := ST.D) hG, fun α => ?_⟩
  have rpowNonneg_3 : IsUniformLocal H := ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleHASubmodule (ExportDependsOnTheory.submoduleHASubmodule hG))
  have hH : IsUniformLocal (fun ω => H ω α) := (iffCardSubmoduleIndep.1 rpowNonneg_3).1 α
  have hb := PushNegValAddOfLtTheory.zModLeCard_2 (n := ST.D α) (V₀ := fun ω => V₀ ω α) (Lt := fun ω => Lt ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  exact le_trans hb (div_le_div_of_nonneg_right (by linarith) hh.le)

theorem locBound (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS) {π : 𝓞 L} {carrierInProof_19 : σ → Type}
    [∀ α, Fintype (carrierInProof_19 α)] (X : MixedSampleSpace → ∀ α, expIdentity w.D (q α)) (Rx : MixedSampleSpace → ∀ α, carrierInProof_19 α)
    (U : MixedSampleSpace → ∀ α, expIdentity w.D (ST.hLogBound_2 α)) (V₀ : MixedSampleSpace → ∀ _ : σ, expIdentity w.D (ST.h ^ 2))
    (H : MixedSampleSpace → ∀ _ : σ, expIdentity w.D ST.h) (Lt : MixedSampleSpace → ∀ α, expIdentity w.D (ST.D α)) (Y₀ : MixedSampleSpace → ∀ α, expIdentity w.D (ST.D α))
    (hvImpl : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables (pairVariables U (pairVariables V₀ (pairVariables H Lt))) Y₀))) (valLt_2 : mixedRenamingGroup)
    (hLocEqZ : moveVar valLt_2 (submoduleZMod_42 (w.linearIndependentMemSubmodule lab) q ST.hLogBound_2 (fun _ => ST.h) ST.D (fun _ => π) X U
        (submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀)) =
      submoduleZMod_42 (w.linearIndependentMemSubmodule lab) q ST.hLogBound_2 (fun _ => ST.h) ST.D (fun _ => π) X U (submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀))
    (hLocEqU : moveVar valLt_2 U = U)
    (hLocGt_2 : moveVar valLt_2 (submoduleZMod_46 (fun _ => ST.h) ST.D H Lt Y₀) = submoduleZMod_46 (fun _ => ST.h) ST.D H Lt Y₀)
    (hYBound_2 : moveVar valLt_2 (submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀) =
      submoduleZMod_49 (fun _ => ST.h) ST.D (submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀) (submoduleZMod_46 (fun _ => ST.h) ST.D H Lt Y₀)) :
    IsUniformLocal (fun ω α => (X ω α, submoduleZMod_46 (fun _ => ST.h) ST.D H Lt Y₀ ω α)) ∧
      ∀ α, eventProbability (fun ω => moveVar valLt_2 X ω α ≠ w.submoduleSubfieldZMod lab (fun ω => X ω α)
        (fun ω => -(π * w.submoduleInProof_5 lab (fun ω => submoduleZMod_46 (fun _ => ST.h) ST.D H Lt Y₀ ω α) ω)) ω) ≤
          (Fintype.card w.D : ℝ) / ST.h := by
  haveI : ∀ α, NeZero (ST.h * ST.D α) := fun α => ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  refine ⟨SubLeftInjBijectiveIffInjectiveAndTheory.expIdentityGt_9 X Rx U V₀ H Lt Y₀ hvImpl, fun α => ?_⟩
  have hSubmoduleZModIdentity_9 : IsUniformLocal (fun ω => submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    ExportDependsOnTheory.submoduleHASubmodule ((iffCardSubmoduleIndep.1 (SubLeftInjBijectiveIffInjectiveAndTheory.zModGt_21 X Rx U V₀ H Lt Y₀ hvImpl)).1 α)
  set Yv := submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀ with topInProof_64
  set W := submoduleZMod_46 (fun _ => ST.h) ST.D H Lt Y₀ with hW
  set Z := submoduleZMod_42 (w.linearIndependentMemSubmodule lab) q ST.hLogBound_2 (fun _ => ST.h) ST.D (fun _ => π) X U Yv with hZImpl
  have k : ∀ ω, X ω α = Z ω α + expIdentity_2 (w.linearIndependentMemSubmodule lab) (q α) (lieLeNorm (w.linearIndependentMemSubmodule lab) (U ω α)) -
      expIdentity_2 (w.linearIndependentMemSubmodule lab) (q α) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) (Yv ω α)) := by
    intro ω
    rw [hZImpl]
    simp only [submoduleZMod_42]
    ring
  have hX' : ∀ ω, moveVar valLt_2 X ω α = X ω α + expIdentity_2 (w.linearIndependentMemSubmodule lab) (q α) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) (Yv ω α)) -
      expIdentity_2 (w.linearIndependentMemSubmodule lab) (q α) (π * lieLeNorm (w.linearIndependentMemSubmodule lab)
        (fun j => Yv ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)))) := by
    intro ω
    have eZ : Z (valLt_2.1.symm ω) α = Z ω α := congrFun (congrFun hLocEqZ ω) α
    have toFunFinsupp : U (valLt_2.1.symm ω) α = U ω α := congrFun (congrFun hLocEqU ω) α
    have mvPolynomialInProof_12 : Yv (valLt_2.1.symm ω) α = fun j => Yv ω α j + (((W ω α j).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun hYBound_2 ω) α
    show X (valLt_2.1.symm ω) α = _
    rw [k (valLt_2.1.symm ω), eZ, toFunFinsupp, mvPolynomialInProof_12, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := PushNegValAddOfLtTheory.mulLeCard_8 (w.linearIndependentMemSubmodule lab) π (X := fun ω => X ω α) (X' := fun ω => moveVar valLt_2 X ω α)
    (Y := fun ω => Yv ω α) (W := fun ω => W ω α) hSubmoduleZModIdentity_9 hX' hM
  have e : (Fintype.card w.D : ℝ) * (1 / ST.h) = Fintype.card w.D / ST.h := by ring
  exact le_trans hb e.le

end ZeroFreeHalfPlane.Field.QuantitativeImpl
