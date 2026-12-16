module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MulNonposIffHPosTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem depthGtSubmodule_3 {m q q' : ℕ} [NeZero q] [NeZero q'] {a a' : MeasurableBddAboveCarrier L} (ha : lamInProof w sc c B m a)
    (ha' : lamInProof w sc c B m a') (hq : IntegralIdentityLogCondition w sc m q) (hq' : IntegralIdentityLogCondition w sc m q') {X : MixedSampleSpace → expIdentity w.D q}
    {Y : MixedSampleSpace → expIdentity w.D q'} (hX : IsUniformLocal X) (hY : IsUniformLocal Y) :
    w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (fun p : Fin 2 × (L ≃ₐ[ℚ] L) => ![a, a'] p.1 p.2)
      ![w.submoduleInProof_5 1 X, w.submoduleInProof_5 1 Y] (R.fractionRingAlgebraMap a q X ⊞₂ R.fractionRingAlgebraMap a' q' Y) := by
  haveI hq2Impl : ∀ i : Fin 2, NeZero (![q, q'] i) := by
    intro i
    fin_cases i
    · simpa using (inferInstance : NeZero q)
    · simpa using (inferInstance : NeZero q')
  let submoduleExpIdentity_4 : ∀ i : Fin 2, MixedSampleSpace → expIdentity w.D (![q, q'] i) :=
    Fin.cases (motive := fun i => MixedSampleSpace → expIdentity w.D (![q, q'] i)) X
      (Fin.cases (motive := fun i => MixedSampleSpace → expIdentity w.D (![q, q'] i.succ)) Y fun j => j.elim0)
  have hT : (Fintype.card (Fin 2) : ℝ) ≤ sc.T := by
    have := sc.tEqLeSelfPowLe
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have h := R.submoduleZMod_16 (ν := Fin 2) m ![a, a'] ![q, q'] submoduleExpIdentity_4 (fun _ => 1) hT
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) (fun _ => le_rfl)
  have hMulBound_31 : (fun p : Fin 2 × (L ≃ₐ[ℚ] L) => (fun _ : Fin 2 => (1 : ℝ≥0)) p.1 • ![a, a'] p.1 p.2) =
      fun p : Fin 2 × (L ≃ₐ[ℚ] L) => ![a, a'] p.1 p.2 := by
    funext p
    exact one_smul _ _
  have hvar : (fun i => w.submoduleInProof_5 1 (submoduleExpIdentity_4 i)) = ![w.submoduleInProof_5 1 X, w.submoduleInProof_5 1 Y] := by
    funext i
    fin_cases i <;> rfl
  have prodMulDistribHprod : boxSum Finset.univ (fun i : Fin 2 => (fun _ : Fin 2 => (1 : ℝ≥0)) i • R.fractionRingAlgebraMap (![a, a'] i) (![q, q'] i) (submoduleExpIdentity_4 i)) =
      R.fractionRingAlgebraMap a q X ⊞₂ R.fractionRingAlgebraMap a' q' Y := by
    rw [LevelLift.spanIdentity_6]
    simp only [one_smul]
    rfl
  rw [hMulBound_31, hvar, prodMulDistribHprod] at h
  exact h

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MulNonposIffHPosTheory
