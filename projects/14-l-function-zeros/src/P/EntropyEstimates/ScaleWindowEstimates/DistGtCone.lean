module
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsNeZeroLog3
public import P.ResidueConePoints.ProfileLinks.DistLeLog
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.MeasureTheoryBigOperatorsTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

private theorem spanRangeIdentity_28 (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) (n : ℕ) {a a' : ℕ → ℝ → ℝ≥0}
    (h : ∀ j, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, a j μ = a' j μ) (E : MixedSampleSpace → ZMod (p ^ n)) :
    ZeroFreeHalfPlane.spanRange S n a E = ZeroFreeHalfPlane.spanRange S n a' E := by
  unfold ZeroFreeHalfPlane.spanRange
  refine spanIdentity fun j _ => ?_
  congr 1
  funext μ
  by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, h j μ hμ, h (j + 1) μ hμ]
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

private theorem coneIdentity_75 (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) (n : ℕ) {σ : Type} [Fintype σ] {a a' : σ → ℕ → ℝ → ℝ≥0}
    (h : ∀ α j, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, a α j μ = a' α j μ) (E : MixedSampleSpace → σ → ZMod (p ^ n)) :
    ZeroFreeHalfPlane.Cone.lNeCard S n a E = ZeroFreeHalfPlane.Cone.lNeCard S n a' E := by
  unfold ZeroFreeHalfPlane.Cone.lNeCard
  exact spanIdentity fun α _ => spanRangeIdentity_28 S n (h α) _

private theorem coneRevIdentity_16 (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) (n : ℕ) {r : ℕ} {a a' : FinSignTypeAttributeData r}
    (h : ∀ i j, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, a i j μ = a' i j μ) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) (v : SpecAlgebraicClosureCarrier) :
    coneRev S n a Z v = coneRev S n a' Z v := by
  cases v with
  | none => exact coneIdentity_75 S n (fun i => h (Fin.rev i)) Z
  | some t => exact coneIdentity_75 S n h _

private theorem mulEqCoeffGt (ϖ : ℝ≥0) (v : Fin 3) : ϖ * padicIntDistinct (mulEqZero v) = 5 * ϖ * (coeffGt v).toNNReal := by
  apply NNReal.eq
  fin_cases v <;> simp [padicIntDistinct, mulEqZero, coeffGt, A] <;> norm_num <;> ring

theorem distGtCone (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {κ m : ℕ}
    (hMStrictBound_2 : m < (P : ℕ)) {ϖ : ℝ≥0} (hϖ : 1 ≤ ϖ) {𝒥 : Set ℝ} (measurableSetInProof_35 : MeasurableSet 𝒥)
    (hIciInclusion : 𝒥 ⊆ Set.Ici (10 * (ϖ : ℝ))) (E : matrixInProof_2 κ m → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n))
    (hE : IsUniformLocal fun o α => E α o) :
    dist ((w.core P).evalEqZero_2 (ϖ⁻¹ • fibZMod (P : ℕ) (onePointZMod_16 P) (fun x => (ϖ * padicIntDistinct (mulEqZero (idealInclusion_2 P x))) •
        boxSum Finset.univ fun k : Fin κ =>
          coneRev (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) •
            ZeroFreeHalfPlane.Cone.coneInProof_2 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0)))
            (fun o i => E (k, i) o) (mulEqZero (idealInclusion_2 P x))) (SpecAlgebraicClosureCarrier.idealInclusion P (some 0))))
      ((w.core P).evalEqZero_2 (((5 * m : ℕ) : ℝ≥0) • boxSum Finset.univ fun k : Fin κ =>
        ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) sc.n
          (fun _ : Fin (m + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0)))
          (fun o i => E (k, i) o))) ≤
      Real.sqrt (κ * ((m + 1) * m ^ 2 * sc.n * Real.log P)) / ϖ := by
  have hIooIdentity : ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.fueterPolyaConjectureStatement.1 P
  have hValueNeZero_16 : ϖ ≠ 0 := (lt_of_lt_of_le one_pos hϖ).ne'
  set γ : ℝ → ℝ≥0 := 𝒥.indicator fun _ => (1 : ℝ≥0) with gcdInProof_6
  set J' : Set ℝ := 𝒥 ∩ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ) with hJ'
  set γ' : ℝ → ℝ≥0 := J'.indicator fun _ => (1 : ℝ≥0) with indicatorInProof_23
  have hγ : ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ), γ μ = γ' μ := by
    intro μ hμ
    by_cases h : μ ∈ 𝒥
    · rw [gcdInProof_6, indicatorInProof_23, Set.indicator_of_mem h, Set.indicator_of_mem (show μ ∈ J' from ⟨h, hμ⟩)]
    · rw [gcdInProof_6, indicatorInProof_23, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show μ ∉ J' from fun h' => h h'.1)]
  have hAddBound_18 : ∀ j, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ),
      ZeroFreeHalfPlane.Cone.coneInProof_2 sc.n γ j μ = ZeroFreeHalfPlane.Cone.coneInProof_2 sc.n γ' j μ := by
    intro j μ hμ
    unfold ZeroFreeHalfPlane.Cone.coneInProof_2
    split_ifs
    · exact hγ μ hμ
    · rfl
  have hMeasurableSetEqInter : MeasurableSet J' := measurableSetInProof_35.inter (hIooIdentity ▸ measurableSet_Ioo)
  have hmeas : Measurable γ' := measurable_const.indicator hMeasurableSetEqInter
  have hbdImpl : ∃ B : ℝ≥0, ∀ μ, γ' μ ≤ B := ⟨1, fun μ => by
    rw [indicatorInProof_23]; unfold Set.indicator; split_ifs <;> simp⟩
  have hst : ZeroFreeHalfPlane.MeasurableCondition sc.n (ZeroFreeHalfPlane.Cone.coneInProof_2 sc.n γ') := ZeroFreeHalfPlane.Cone.measurableConditionGt hmeas hbdImpl le_rfl
  have hUT : MeasurableConditionCondition sc.n (coneInProof_6 m sc.n γ') := fun i => by
    unfold coneInProof_6
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
    obtain ⟨h1, ⟨B, h2⟩, h3, h4⟩ := hst
    refine ⟨fun j => by rw [Pi.smul_apply]; exact (h1 j).const_smul _, ⟨((m - (i : ℕ) : ℕ) : ℝ≥0) * B, fun j μ => ?_⟩,
      fun j μ => ?_, fun j hj => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h2 j μ) (by positivity)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 j μ) (by positivity)
    · rw [Pi.smul_apply, h4 j hj, _root_.smul_zero]
  set Z : MixedSampleSpace → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n) := fun ω k i => E (k, i) ω with spaceInProof_38
  have hZImpl : IsUniformLocal Z := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hE (Equiv.curry _ _ _)
  have hPowEqPowAdd : ∀ k, IsUniformLocal fun ω => Z ω k := IsUniformLocal.ackMembership (E := fun k ω => Z ω k) hZImpl
  have hJSubsetIci : J' ⊆ Set.Ici (2 * (((5 : ℝ≥0) * ϖ : ℝ≥0) : ℝ)) ∩ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ) := by
    intro μ hμ
    refine ⟨?_, hμ.2⟩
    have := hIciInclusion hμ.1
    simp only [Set.mem_Ici] at this ⊢
    push_cast
    linarith
  have key := distLeLog_10 (w.sys P h7) w.fueterPolyaConjectureStatement sc.nBound h7 hMStrictBound_2 hZImpl hMeasurableSetEqInter hJSubsetIci
  have hL : (fun x => (ϖ * padicIntDistinct (mulEqZero (idealInclusion_2 P x))) • boxSum Finset.univ fun k : Fin κ =>
      coneRev (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • ZeroFreeHalfPlane.Cone.coneInProof_2 sc.n γ)
        (fun o i => E (k, i) o) (mulEqZero (idealInclusion_2 P x))) =
      fun x => boxSum Finset.univ fun k : Fin κ =>
        coneRev (w.sys P h7) sc.n (((5 : ℝ≥0) * ϖ * (coeffGt (idealInclusion_2 P x)).toNNReal) • coneInProof_6 m sc.n γ')
          (fun ω => Z ω k) (mulEqZero (idealInclusion_2 P x)) := by
    funext x
    rw [mulEqCoeffGt, spanIdentity_3]
    refine spanIdentity fun k _ => ?_
    rw [coneRevEq (w.sys P h7) hUT _ (hPowEqPowAdd k)]
    congr 1
    refine coneRevIdentity_16 (w.sys P h7) sc.n (fun i j μ hμ => ?_) _ _
    simp only [coneInProof_6, Pi.smul_apply]
    rw [hAddBound_18 j μ hμ]
  have hSpanGtCone : (boxSum Finset.univ fun k : Fin κ => ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) sc.n
      (fun _ : Fin (m + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 sc.n γ) (fun o i => E (k, i) o)) =
      boxSum Finset.univ fun k : Fin κ => ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) sc.n
        (fun _ : Fin (m + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 sc.n γ') fun ω => Z ω k :=
    spanIdentity fun k _ => coneIdentity_75 (w.sys P h7) sc.n (fun _ j μ hμ => hAddBound_18 j μ hμ) _
  have isLtInProof_6 : (boxSum Finset.univ fun k : Fin κ => ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) sc.n
      (fun _ : Fin (m + 1) => ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) • ZeroFreeHalfPlane.Cone.coneInProof_2 sc.n γ') fun ω => Z ω k) =
      ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) • boxSum Finset.univ fun k : Fin κ => ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h7) sc.n
        (fun _ : Fin (m + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 sc.n γ') fun ω => Z ω k := by
    rw [spanIdentity_3]
    exact spanIdentity fun k _ => ZeroFreeHalfPlane.Cone.coreIdentityConeEq (w.sys P h7) (fun _ => hst) _ (hPowEqPowAdd k)
  have hc : ((5 * m : ℕ) : ℝ≥0) = ϖ⁻¹ * ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) := by
    field_simp
    push_cast
    ring
  rw [hL, hSpanGtCone, hc, ← smul_smul, ← isLtInProof_6, (w.core P).isometryInProof.dist_eq, RadialMetricAction.distIdentity,
    div_eq_inv_mul, NNReal.coe_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end ArtinLSeries.Filter.MeasureTheoryBigOperatorsTheory_2
