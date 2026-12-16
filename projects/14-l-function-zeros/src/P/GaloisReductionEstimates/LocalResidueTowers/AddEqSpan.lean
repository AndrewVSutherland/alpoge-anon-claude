module

public import P.GaloisReductionEstimates.LocalResidueTowers.RingHomEqSupport
public import P.GaloisReductionEstimates.LocalResidueTowers.FinrankBoundGt2
public import P.GaloisReductionEstimates.LocalResidueTowers.RedDataGt

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.NotMemRangeSelfInvInjTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

theorem cardIdentity_133 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : IsUniformLocal Z)
    (hZ' : IsUniformLocal Z') (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') [Nonempty Γ] : Fintype.card Γ = Fintype.card Δ := by
  obtain ⟨dimInProof_29, -⟩ := hZImpl.surjective (Classical.arbitrary Γ)
  have e1 := hZImpl.2 (Z dimInProof_29)
  have e2 := hZ'.2 (Z' dimInProof_29)
  have ev : (fun ω => Z ω = Z dimInProof_29) = fun ω => Z' ω = Z' dimInProof_29 := funext fun ω => propext (h ω dimInProof_29)
  rw [ev, e2] at e1
  have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hΔ : (0 : ℝ) < Fintype.card Δ := by
    have : Nonempty Δ := ⟨Z' dimInProof_29⟩
    exact_mod_cast Fintype.card_pos
  have := e1
  rw [one_div, one_div, inv_inj] at this
  exact_mod_cast this.symm

theorem equivOfCardEqSubmoduleIndep {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : IsUniformLocal Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : IsUniformLocal Z' := by
  classical
  let e := Fintype.equivOfCardEq hc
  refine IsUniformLocal.surjectiveHasRightInverse (ExportDependsOnTheory.submoduleIndep hZImpl e) fun ω ω' => ?_
  rw [e.injective.eq_iff]
  exact h ω ω'

theorem spanIdentity_171 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L} {Γ : ℕ → Type}
    [∀ i, Fintype (Γ i)] (Y : ∀ i, MixedSampleSpace → Γ i) {n : ℕ} (hU : IsUniformLocal fun ω (i : Fin n) => Y i ω)
    {𝒦 : Set E.w.W.M.F} (h : SmulBoxMatrixInfixlData 𝒦) (hm : ∀ i < n, entropyFiltration E.w.W (Y i) ∈ 𝒦) :
    ∀ k ≤ n, entropyFiltration E.w.W (fun ω (i : Fin k) => Y i ω) = boxSum (Finset.range k) fun i => entropyFiltration E.w.W (Y i) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.range_zero, IndepIsDenseTheory.spanEqZero, ← valueEqZero_20 (W := E.w.W) ()]
    exact leAntisymmSetoidBoundEq (fun _ _ _ => funext fun i => i.elim0) fun _ _ _ => rfl
  | succ k ih =>
    intro hk
    have hknImpl : k < n := hk
    let a : Fin n := ⟨k, hknImpl⟩
    have hs := ExportDependsOnTheory.submoduleIndep hU (Equiv.piSplitAt a fun i : Fin n => Γ i)
    obtain ⟨-, -, hI⟩ := (indepIff (E := Y k) (E' := fun ω (j : {j : Fin n // j ≠ a}) => Y j ω)).1 hs
    have hI' : ArithmeticProofFramework.ResidueGeometry.Indep (Y k) (fun ω (i : Fin k) => Y i ω) := by
      refine hI.mono (fun ω ω' e => e) fun ω ω' e => funext fun i => ?_
      have := congrFun e ⟨⟨i, by omega⟩, fun h' => by
        have := congrArg Fin.val h'
        simp [a] at this
        omega⟩
      exact this
    have ePImpl : entropyFiltration E.w.W (fun ω (i : Fin (k + 1)) => Y i ω) =
        entropyFiltration E.w.W (pairVariables (Y k) (fun ω (i : Fin k) => Y i ω)) := by
      refine leAntisymmSetoidBoundEq (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · have e' : (Y k ω, fun i : Fin k => Y i ω) = (Y k ω', fun i : Fin k => Y i ω') := e
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
        funext i
        obtain ⟨i, hi0Impl⟩ := i
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi0Impl with hi | hi
        · exact congrFun e2 ⟨i, hi⟩
        · subst hi
          exact e1
      · show (Y k ω, fun i : Fin k => Y i ω) = (Y k ω', fun i : Fin k => Y i ω')
        refine Prod.ext ?_ (funext fun i => ?_)
        · exact congrFun e ⟨k, by omega⟩
        · exact congrFun e ⟨i, by omega⟩
    rw [ePImpl, (entropyFiltration_pair_and_orthogonal_of_indep hI').1, Finset.range_add_one, ToNNRealSumOfNonnegToNNRealAddTheory.spanIdentity_4 h Finset.notMem_range_self
      fun i hi => hm i (by simp at hi; omega), ih (by omega)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L}

theorem addEqSpan_2 (F : E.LocalLogConditionRLeTopLeData) {m : ℕ} (C : MixedSampleSpace → Fin m)
    (hU : IsUniformLocal (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : IsDeterminedBy C (fun ω => (F.X.V ω, F.X.A ω)))
    (hAlgebraMapMemA : IsDeterminedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ∃ 𝒦 : Set E.w.W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ i < F.S.r, entropyFiltration E.w.W (F.X.δ i) ∈ 𝒦) ∧
      (∀ i < F.S.r, entropyFiltration E.w.W (F.X.H i) ∈ 𝒦) ∧ entropyFiltration E.w.W C ∈ 𝒦 ∧
      (∀ j < F.S.r, entropyFiltration E.w.W (fun ω => (F.X.δ j ω, F.X.H j ω)) = entropyFiltration E.w.W (F.X.δ j) ⊞₂ entropyFiltration E.w.W (F.X.H j)) ∧
      ∀ j < F.S.r, entropyFiltration E.w.W (fun ω => ((fun i : Fin (j + 1) => F.X.δ i ω), ((fun i : Fin F.S.r => F.X.H i ω), C ω))) =
        boxSum (Finset.range (j + 1)) (fun i => entropyFiltration E.w.W (F.X.δ i)) ⊞₂
          (boxSum (Finset.range F.S.r) (fun i => entropyFiltration E.w.W (F.X.H i)) ⊞₂ entropyFiltration E.w.W C) := by
  classical
  obtain ⟨j0Impl, hr⟩ : ∃ j0Impl, F.S.r = j0Impl + 1 := ⟨F.S.r - 1, by have := F.S.hOneLeR; omega⟩
  have hj0 : j0Impl < F.S.r := by omega
  have u1 : IsUniformLocal (fun ω => (F.X.finrankBound (j0Impl + 1) ω, F.X.V ω, F.X.A ω)) := by
    refine equivOfCardEqSubmoduleIndep (LocalImpl.ZeroEmodSubEmodTheory.MeasureSubgroupEquivCondition.finrankBoundGt_3 F.X) (fun ω ω' => ?_) ?_
    · simp only [Prod.mk.injEq]
      rw [ModOneModMulRightDivSelfTheory.finrankBoundIffCenterInvariant, ModOneModMulRightDivSelfTheory.finrankBoundIffCenterInvariant]
      exact and_congr (forall_congr' fun c => by rw [hr]) Iff.rfl
    · simp only [Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, ZMod.card, hr]
  have primrecGtUnpair : IsUniformLocal (fun ω => ((fun i : Fin (j0Impl + 1) => F.X.δ i ω), F.X.V ω, F.X.A ω)) := by
    refine equivOfCardEqSubmoduleIndep u1 (fun ω ω' => ⟨fun e => LocalImpl.ZeroEmodSubEmodTheory.IndicatorIdentitySubmoduleZModLink.finrankBoundGt F.X j0Impl hj0 ω ω' e,
      fun e => LocalImpl.ZeroEmodSubEmodTheory.IndicatorIdentitySubmoduleZModLink.finrankBoundGt_2 F.X j0Impl hj0 ω ω' e⟩) ?_
    simp only [Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hFoldr_3 : IsUniformLocal (fun ω => (F.X.V ω, F.X.A ω)) :=
    ((indepIff (E := F.X.finrankBound (j0Impl + 1)) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 u1).2.1
  have hkerImpl : ∀ ω ω', (F.X.V ω, F.X.A ω) = (F.X.V ω', F.X.A ω') ↔
      ((fun j : Fin F.S.r => F.X.H j ω), C ω) = ((fun j : Fin F.S.r => F.X.H j ω'), C ω') :=
    fun ω ω' => ⟨fun e => Prod.ext (LocalImpl.ZeroEmodSubEmodTheory.RedData.redDataGt F.X ω ω' e) (hC ω ω' e),
      fun e => hAlgebraMapMemA ω ω' e⟩
  have hcard := cardIdentity_133 hFoldr_3 hU hkerImpl
  have wittVector : IsUniformLocal (fun ω => ((fun i : Fin (j0Impl + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))) := by
    refine equivOfCardEqSubmoduleIndep primrecGtUnpair (fun ω ω' => ⟨fun e => ?_, fun e => ?_⟩) ?_
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 ((hkerImpl ω ω').1 e2)
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 ((hkerImpl ω ω').2 e2)
    · simp only [Fintype.card_prod] at hcard ⊢
      rw [hcard]
  let Γ : Option (Fin (j0Impl + 1) ⊕ Fin F.S.r) → Type := fun o => match o with
    | none => Fin m
    | some (Sum.inl _) => expIdentity E.w.D F.S.P
    | some (Sum.inr j) => expIdentity E.w.D (F.S.AlgSpanBoundCondition j)
  have : ∀ o, Fintype (Γ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (Fin m))
    | some (Sum.inl _) => inferInstanceAs (Fintype (expIdentity E.w.D F.S.P))
    | some (Sum.inr j) => inferInstanceAs (Fintype (expIdentity E.w.D (F.S.AlgSpanBoundCondition j)))
  let X : ∀ o, MixedSampleSpace → Γ o := fun o => match o with
    | none => C
    | some (Sum.inl i) => F.X.δ i
    | some (Sum.inr j) => F.X.H j
  let e2 : ((Fin (j0Impl + 1) → expIdentity E.w.D F.S.P) × ((j : Fin F.S.r) → expIdentity E.w.D (F.S.AlgSpanBoundCondition j)) × Fin m) ≃
      ∀ o, Γ o :=
    { toFun := fun t o => match o with
        | none => t.2.2
        | some (Sum.inl i) => t.1 i
        | some (Sum.inr j) => t.2.1 j
      invFun := fun g => (fun i => g (some (Sum.inl i)), fun j => g (some (Sum.inr j)), g none)
      left_inv := fun t => rfl
      right_inv := fun g => by funext o; rcases o with _ | i | j <;> rfl }
  have hX : IsUniformLocal (fun ω o => X o ω) := by
    have h2 := ExportDependsOnTheory.submoduleIndep wittVector e2
    convert h2 using 1
    funext ω o
    rcases o with _ | i | j <;> rfl
  obtain ⟨𝒦, h, hmem⟩ := NatCastEqNatCastIffHITheory.existsIsDenseExt (E := E) hX
  have hInlIdentity_5 : ∀ i < j0Impl + 1, entropyFiltration E.w.W (F.X.δ i) ∈ 𝒦 := fun i hi => hmem (some (Sum.inl ⟨i, hi⟩))
  have hCoeffEqZero : ∀ i < F.S.r, entropyFiltration E.w.W (F.X.H i) ∈ 𝒦 := fun i hi => hmem (some (Sum.inr ⟨i, hi⟩))
  have hCm : entropyFiltration E.w.W C ∈ 𝒦 := hmem none
  obtain ⟨hIsUnitIdentity_3, -, hI⟩ := (indepIff (E := fun ω (i : Fin (j0Impl + 1)) => F.X.δ i ω)
    (E' := fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))).1 wittVector
  obtain ⟨valuationAeval, -, hIndepIff_63⟩ := (indepIff (E := fun ω (j : Fin F.S.r) => F.X.H j ω) (E' := C)).1 hU
  have hMinIdentity := spanIdentity_171 (E := E) (fun i => F.X.δ i) hIsUnitIdentity_3 h hInlIdentity_5
  have powerSeriesCoeff_14 := spanIdentity_171 (E := E) (fun i => F.X.H i) valuationAeval h hCoeffEqZero
  refine ⟨𝒦, h, fun i hi => hInlIdentity_5 i (by omega), hCoeffEqZero, hCm, fun j hj => ?_, fun j hj => ?_⟩
  · have hI1 : ArithmeticProofFramework.ResidueGeometry.Indep (F.X.δ j) (F.X.H j) :=
      hI.mono (fun ω ω' e => congrFun e ⟨j, by omega⟩) (fun ω ω' e => congrFun (Prod.ext_iff.1 e).1 ⟨j, hj⟩)
    exact (entropyFiltration_pair_and_orthogonal_of_indep hI1).1
  · have hI2 : ArithmeticProofFramework.ResidueGeometry.Indep (fun ω (i : Fin (j + 1)) => F.X.δ i ω)
        (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) :=
      hI.mono (fun ω ω' e => funext fun i => congrFun e ⟨i, by omega⟩) (fun ω ω' e => e)
    refine ((entropyFiltration_pair_and_orthogonal_of_indep hI2).1).trans ?_
    rw [hMinIdentity (j + 1) (by omega)]
    congr 1
    refine ((entropyFiltration_pair_and_orthogonal_of_indep hIndepIff_63).1).trans ?_
    rw [powerSeriesCoeff_14 F.S.r le_rfl]

end ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2.NotMemRangeSelfInvInjTheory

end
