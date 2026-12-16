module

public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisGeometryBaseChange.BaseChangeData.Ext
public import P.GaloisReductionEstimates.LiftingModels.ResIdentity3
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul
public import P.GaloisReductionEstimates.RationalPointHeights.SmulLowIdentity
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.IdealIdentity
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.OfSurjectiveKerLiftMkTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem valueEqZero_96 {K : Type} [Field K] (V : GaussianGeometry K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, MixedSampleSpace → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (normLeBoundedContinuousFunction V Z t).firstMoment = 0 := by
  have key : ∀ l : List V.M.F, (∀ x ∈ l, x.firstMoment = 0) → (l.foldr (· ⊞₂ ·) 0).firstMoment = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using L2Filtration.valueEqZero_6
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, L2Filtration.addIdentity, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold normLeBoundedContinuousFunction boxSum
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [L2Filtration.mulIdentity_2, ZeroFreeHalfPlane.valueEqZero_44 V (hL j), mul_zero]

theorem indepGtAdd (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {κ : Type} [Fintype κ] [DecidableEq κ] {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {ω : ℕ} [NeZero ω]
    {W : κ → MixedSampleSpace → expIdentity w.D ω} (indepInProof_38 : IsUniformLocal (fun o => ((fun γ => X γ o), (fun α => W α o))))
    (hP : quantitativeInProof p ∣ ω) (s : (∀ γ, expIdentity w.D (AlgebraicNumbersImpl γ)) → κ → 𝓞 L) :
    Indep (fun o α => p.1.ι (s (fun γ => X γ o) α) + submoduleInProof_48 p (W α) o) (fun o γ => X γ o) ∧
      MutuallyIndependent (fun α o => p.1.ι (s (fun γ => X γ o) α) + submoduleInProof_48 p (W α) o) := by
  obtain ⟨R, _, e, he⟩ := ZeroFreeHalfPlane.Field.SurjInvEqSurjInvTheory.idealIdentity_9 (w.linearIndependentMemSubmodule 1) p.1.ι hP
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  obtain ⟨-, hW, overIndep_2⟩ := indepIff.1 indepInProof_38
  have hE : IsUniformLocal fun o => (Equiv.piCongrRight fun _ : κ => e) (fun α => W α o) :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hW _
  have hEX : Indep (fun o => (Equiv.piCongrRight fun _ : κ => e) (fun α => W α o)) (fun o γ => X γ o) :=
    overIndep_2.symm.mono (fun o o' h => by simp only [h]) (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  have hS := Indep.mvPolynomialDvdAeval hE hEX fun x => Equiv.piCongrRight fun α =>
    Equiv.prodCongr (Equiv.addLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (s x α))) (Equiv.refl R)
  have key : ∀ o α, p.1.ι (s (fun γ => X γ o) α) + submoduleInProof_48 p (W α) o = RingHom.kerLift p.1.ι
      ((Equiv.piCongrRight fun α => Equiv.prodCongr (Equiv.addLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι)
        (s (fun γ => X γ o) α))) (Equiv.refl R)) ((Equiv.piCongrRight fun _ : κ => e) (fun α => W α o)) α).1 := by
    intro o α
    show _ = RingHom.kerLift p.1.ι (Ideal.Quotient.mk _ (s (fun γ => X γ o) α) + (e (W α o)).1)
    rw [he, map_add, RingHom.kerLift_mk, RingHom.kerLift_mk]
    first | rfl | simp [submoduleInProof_48, PairMemDomUpperData.submoduleInProof_5]
  refine ⟨hS.2.mono (fun o o' h => funext fun α => by
    rw [key o α, key o' α]
    exact congrArg (fun v => RingHom.kerLift p.1.ι (v α).1) h)
    (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule _), ?_⟩
  have hF := (iffCardSubmoduleIndep.1 hS.1).2
  have hc := locLocGt hF fun _ z => RingHom.kerLift p.1.ι z.1
  convert hc using 1
  funext α o
  exact key o α

theorem resIdentity_26 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ}
    {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → MixedSampleSpace → expIdentity w.D ω} (hG : ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W) {TrdegSubmoduleCondition : FamElimInrDepNilData} (hBX : TrdegSubmoduleCondition.Is (fun o α => X (pos α) o))
    (t : κ → ℝ≥0) (Y : κ → MixedSampleSpace → AlgebraicClosureZMod p.1.P)
    (hY : Y = (fun α o => submoduleInProof_48 p (X (pos α)) o + submoduleInProof_48 p (W α) o) ∨ Y = fun α => submoduleInProof_48 p (W α)) :
    w.toSubmoduleMaskElimMaskData.resInProof p (normLeBoundedContinuousFunction w.W Y t ⊞₂ TrdegSubmoduleCondition.top w.W) = normLeBoundedContinuousFunction (w.A.res p.1.P) Y t ⊞₂ TrdegSubmoduleCondition.top (w.A.res p.1.P) := by
  have hENNRealBound : Indep (fun o α => Y α o) (fun o γ => X γ o) ∧ MutuallyIndependent Y := by
    rcases hY with rfl | rfl
    · have := indepGtAdd w p hG.hGt hG.dvd fun x α => lieLeNorm (w.linearIndependentMemSubmodule 1) (x (pos α))
      simpa only [submoduleInProof_48, PairMemDomUpperData.submoduleInProof_5] using this
    · have := indepGtAdd w p hG.hGt hG.dvd fun _ _ => 0
      simpa only [map_zero, zero_add] using this
  obtain ⟨hI, hF⟩ := hENNRealBound
  have hLogBound_48 : ∀ α, Loc (Y α) := hF.1
  have algebraicClosureInProof_18 : Indep (fun o α => Y α o) (fun o α => X (pos α) o) :=
    hI.mono (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule _) fun o o' h => funext fun α => by
      simp only [congrFun h (pos α)]
  have htop : TrdegSubmoduleCondition.top w.W = entropyFiltration w.W (fun o α => X (pos α) o) := by
    unfold FamElimInrDepNilData.top entropyFiltration
    rw [hBX]
  have htop' : TrdegSubmoduleCondition.top (w.A.res p.1.P) = entropyFiltration (w.A.res p.1.P) (fun o α => X (pos α) o) := by
    unfold FamElimInrDepNilData.top entropyFiltration
    rw [hBX]
  rw [htop, htop', TEqSideTheory.resIdentity_17 w p (ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep.submoduleMatrixGt_4 w.toSubmoduleMaskElimMaskData Y t hLogBound_48)
    (valueEqZero_96 w.W hLogBound_48 t) algebraicClosureInProof_18 hBX.detLog, ZeroFreeHalfPlane.Field.QuantitativeImpl.resIdentity_21 (w := w) p hF hLogBound_48 t]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.OfSurjectiveKerLiftMkTheory_2

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.OfSurjectiveKerLiftMkTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem resIdentity_26 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ}
    {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → MixedSampleSpace → expIdentity w.D ω} (hG : ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W) {TrdegSubmoduleCondition : FamElimInrDepNilData} (hBX : TrdegSubmoduleCondition.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (Y : κ → MixedSampleSpace → AlgebraicClosureZMod p.1.P)
    (hY : Y = (fun α o => submoduleInProof_48 p (X (pos α)) o + submoduleInProof_48 p (W α) o) ∨ Y = fun α => submoduleInProof_48 p (W α)) :
    w.toSubmoduleMaskElimMaskData.resInProof p (normLeBoundedContinuousFunction w.W Y t ⊞₂ TrdegSubmoduleCondition.top w.W) = normLeBoundedContinuousFunction (w.A.res p.1.P) Y t ⊞₂ TrdegSubmoduleCondition.top (w.A.res p.1.P) :=
  OfSurjectiveKerLiftMkTheory_2.resIdentity_26 hG hBX t Y hY

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.OfSurjectiveKerLiftMkTheory
