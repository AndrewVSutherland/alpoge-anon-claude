module
public import P.RationalPointApproximation.LogPowerBounds.MeasureLePow
public import P.GaloisReductionEstimates.PrimeDigitCones.ValNatCastOfLtZMod
public import P.RationalPointApproximation.LogPowerBounds.InsertLeIco
public import P.GaloisPrimeEstimates.BumpProfiles.DistIdentity
public import P.RationalPointApproximation.LogPowerBounds.DataExtIff
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.PrimeDigitModels.WeightApproximation.StarIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.RationalPointApproximation.BoxShearEstimates.InjectiveGtMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction

theorem distLeMatrix_2 (w : PairMemDomUpperData) {P : Nat.Primes} {k : ℕ} (hk : 3 ≤ k) (coreInProof : k ≤ (P : ℕ))
    {f : ℝ → ℝ≥0} (hfm : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (hValueNonneg_30 : 2 * l < P)
    (finsuppSingle_53 : 4 * k * l * √(Real.log P) / P ≤ 1)
    {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : MixedSampleSpace → ZMod q₀} {Y : MixedSampleSpace → ZMod q'} (hX : Loc X) (hY : Loc Y)
    {τ f₀ : ℝ} (hf₀ : 0 ≤ f₀) {y : w.A.M.F}
    (hy : ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ 1), ZModCondition_2 τ E (lieLeNorm X) →
      dist (w.A.reduceFiltration P y) (w.indicatorIdentity P (fun μ => f μ / l.toNNReal) (digitAt (P : ℕ) 0 ∘ E)) ≤ f₀)
    {z : w.A.M.F} (hz : dist z (l.toNNReal • y) ≤ 2)
    (g : Fin k → mixedRenamingGroup) (hg : ∀ v : Fin k, moveVar (g v) X = mvPolynomialPolynomial_2 X fun o => -((v : ℕ) : ℤ) * lieLeNorm Y o)
    (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData w.A k) (hEqInProof_43 : ∀ v, E.z v = g v • z) (naturalInProof_39 : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : ℤ); 0, 1])
    {R : ℕ} (hAlgebraMapMembership : ∀ v, E.R v = R) {Q : ℕ} (hQ : 1 ≤ Q)
    (hgood : ∀ E' : BinaryForms.Data (w.A.res P).M k, E.ResCondition P E' →
      dist (w.A.reduceFiltration P ((E.h w.A.mass).fiber (atTopElim ((Q : ℤ), 1))))
          ((E'.h (w.A.res P).mass).fiber (((Q : ℤ) : AlgebraicClosureZMod P), ((1 : ℤ) : AlgebraicClosureZMod P))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.A.reduceFiltration P ((E.h w.A.mass).fiber (atTopElim (-((v : ℕ) : ℤ), 1))))
          ((E'.h (w.A.res P).mass).fiber (((-((v : ℕ) : ℤ) : ℤ) : AlgebraicClosureZMod P), ((1 : ℤ) : AlgebraicClosureZMod P))) ≤ 1)
    {E₁ E₂ : MixedSampleSpace → ZMod ((P : ℕ) ^ 1)} (hE : IsUniformLocal (pairVariables E₁ E₂))
    (submoduleZMod_124 : ∀ v : ℕ, v < k → ZModCondition_2 τ (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
      (lieLeNorm (mvPolynomialPolynomial_2 X fun o => -(v : ℤ) * lieLeNorm Y o))) :
    dist (w.A.reduceFiltration P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.ringHomBound (atTopElim ((Q : ℤ), 1))).shiftByNegFirstMoment))
        (w.indicatorIdentity P (fun μ => measurableNNReal k f μ / l.toNNReal) (digitAt (P : ℕ) 0 ∘ E₁) ⊞₂
          w.indicatorIdentity P (fun μ => (f μ - measurableNNReal k f μ) / l.toNNReal) (digitAt (P : ℕ) 0 ∘ E₂)) ≤ f₀ + 4 / l ∧
      ∑ v, conePairing (E.z v) (E.saturatedFiltration.fiber (atTopElim (-((v : ℕ) : ℤ), 1))) - radius (E.ringHomBound (atTopElim ((Q : ℤ), 1))) ^ 2 ≤
        k * (2 * (∫ μ, (measurableNNReal k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by
  classical
  set c := w.core P
  set D := w.digits P
  set F : ℝ → ℝ≥0 := aevalEqRange P f with hArgIdentity
  have hIooIdentity : ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.fueterPolyaConjectureStatement.1 P
  have hAlgebraMapNeZero : (0 : ℝ) < l := by linarith
  have hToNNRealEqCoeToNNReal_5 : ((l.toNNReal : ℝ≥0) : ℝ) = l := Real.coe_toNNReal _ hAlgebraMapNeZero.le
  have hIntermediateFieldIdentity_3 : ∀ μ, F μ ≤ f μ := fun μ => Set.indicator_le_self _ _ μ
  have monicInProof_34 : Measurable F := measurableGt hIooIdentity hfm
  have depInProof_134 : ∀ μ, (F μ : ℝ) ≤ l := fun μ => le_trans (by exact_mod_cast hIntermediateFieldIdentity_3 μ) (hfl μ)
  have hLeTransIdentity_67 : ∀ μ, 0 ≤ μ → (F μ : ℝ) ≤ μ := fun μ h => le_trans (by exact_mod_cast hIntermediateFieldIdentity_3 μ) (hfμ μ h)
  have hFs : ∀ μ, F μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ h =>
    hsupp μ fun h0 => h (le_antisymm (h0 ▸ hIntermediateFieldIdentity_3 μ) bot_le)
  have modelInProof_49 : ∀ μ, F μ ≤ l.toNNReal := fun μ => by
    rw [← NNReal.coe_le_coe, hToNNRealEqCoeToNNReal_5]; exact depInProof_134 μ
  have hFPImpl : IsBoundedWeight (P : ℕ) F := setIntegralCongrSet monicInProof_34 modelInProof_49
  have hEqnEqBy : IsBoundedWeight (P : ℕ) (measurableNNReal k F) :=
    setIntegralCongrSet (measurableInProof_2 k monicInProof_34) fun μ => le_trans (maxLeTsubLeSelfLe k F μ) (modelInProof_49 μ)
  have asIdealInProof_4 : IsBoundedWeight (P : ℕ) (F - measurableNNReal k F) :=
    setIntegralCongrSet (monicInProof_34.sub (measurableInProof_2 k monicInProof_34)) fun μ => le_trans tsub_le_self (modelInProof_49 μ)
  set e₁ : MixedSampleSpace → ZMod (P : ℕ) := fun ω => digitAt (P : ℕ) 0 (E₁ ω) - (Q : ZMod (P : ℕ)) * digitAt (P : ℕ) 0 (E₂ ω)
  set e₂ : MixedSampleSpace → ZMod (P : ℕ) := digitAt (P : ℕ) 0 ∘ E₂
  have hd : IsUniformLocal (pairVariables (digitAt (P : ℕ) 0 ∘ E₁) e₂) := zMod_31 hE
  have he : IsUniformLocal (pairVariables e₁ e₂) := updateGt hd _
  have hint' : ∀ v, BinaryForms.IsIntegerStepWithin (w.A.reduceFiltration P (E.z v)) R := fun v => ArithmeticGaussianGeometry.supportMonomialRes P (hAlgebraMapMembership v ▸ E.int v)
  set E' : BinaryForms.Data (w.A.res P).M k :=
    TranscendentalAevalCondition.dataInProof (TranscendentalAevalCondition.injectiveGtOnePoint (AlgebraicClosureZMod P) (P : ℕ) coreInProof) (fun v => w.A.reduceFiltration P (E.z v)) R hint'
  have hred : E.ResCondition P E' := ⟨fun v => by simp [E', TranscendentalAevalCondition.dataInProof, naturalInProof_39 v], fun v => rfl,
    funext fun v => (hAlgebraMapMembership v).symm⟩
  have hExpIdentity_23 : ∀ v, E'.g v = intMatrixCast _ !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  obtain ⟨hgQImpl, hgvImpl⟩ := hgood E' hred
  have hloc : ∀ v : ℕ, Loc (lieLeNorm (mvPolynomialPolynomial_2 X fun o => -(v : ℤ) * lieLeNorm Y o)) := fun v =>
    (hX.evalEqZero hY).comp (fun x : ZMod q₀ × ZMod q' => ((x.1 + ((-(v : ℤ) * ((x.2.val : ℕ) : ℤ) : ℤ) : ZMod q₀)).val : ℤ))
  have hzvImpl : ∀ v : Fin k, dist (E'.z v) (c.evalEqZero_2 (D.weightedFiltration F fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) ≤
      l * f₀ + 2 := by
    intro v
    set matrixCardIdentity : MixedSampleSpace → ZMod ((P : ℕ) ^ 1) := fun o => E₁ o - ((Q + (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o
    have hHEqSpan := submoduleZMod_124 v v.2
    have hZModIdentity_24 : (fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω) = digitAt (P : ℕ) 0 ∘ matrixCardIdentity := by
      funext ω
      simp only [e₁, e₂, matrixCardIdentity, Function.comp, zModIdentity_41]
      push_cast
      ring
    have hSphereMembership_3 : IsUniformLocal (digitAt (P : ℕ) 0 ∘ matrixCardIdentity) := zMod_17 hHEqSpan.1
    have hZModConditionEqBy_2 : ZModCondition_2 τ (moveVar (g v)⁻¹ matrixCardIdentity) (lieLeNorm X) := by
      have h1 := hHEqSpan.locInProof (hloc v) (g v)⁻¹
      have h2 : moveVar (g v)⁻¹ (lieLeNorm (mvPolynomialPolynomial_2 X fun o => -((v : ℕ) : ℤ) * lieLeNorm Y o)) = lieLeNorm X := by
        rw [← hg v]
        funext ω
        simp only [moveVar, lieLeNorm, Function.comp_apply, InvMemClass.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm,
          Equiv.symm_apply_apply]
      rwa [h2] at h1
    have hAddBound_23 : w.indicatorIdentity P f (digitAt (P : ℕ) 0 ∘ moveVar (g v)⁻¹ matrixCardIdentity) =
        l.toNNReal • w.indicatorIdentity P (fun μ => f μ / l.toNNReal) (digitAt (P : ℕ) 0 ∘ moveVar (g v)⁻¹ matrixCardIdentity) := by
      have hU : IsUniformLocal (digitAt (P : ℕ) 0 ∘ moveVar (g v)⁻¹ matrixCardIdentity) := zMod_17 hZModConditionEqBy_2.1
      unfold PairMemDomUpperData.indicatorIdentity
      rw [indicatorOfMemDivEqInvMulGt, D.smul hFPImpl hU, c.isometryDistEqEq, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [hZModIdentity_24]
    show dist (w.A.reduceFiltration P (E.z v)) (w.indicatorIdentity P f (digitAt (P : ℕ) 0 ∘ matrixCardIdentity)) ≤ l * f₀ + 2
    rw [hEqInProof_43 v]
    rw [w.distIdentity_44 P (g v) z hFPImpl hSphereMembership_3]
    change dist (w.A.reduceFiltration P z) (w.indicatorIdentity P f (digitAt (P : ℕ) 0 ∘ moveVar (g v)⁻¹ matrixCardIdentity)) ≤ l * f₀ + 2
    calc dist (w.A.reduceFiltration P z) (w.indicatorIdentity P f (digitAt (P : ℕ) 0 ∘ moveVar (g v)⁻¹ matrixCardIdentity))
        ≤ dist (w.A.reduceFiltration P z) (w.A.reduceFiltration P (l.toNNReal • y)) +
            dist (w.A.reduceFiltration P (l.toNNReal • y)) (w.indicatorIdentity P f (digitAt (P : ℕ) 0 ∘ moveVar (g v)⁻¹ matrixCardIdentity)) :=
          dist_triangle _ _ _
      _ ≤ 2 + l * f₀ := by
          gcongr
          · exact le_trans (ArithmeticProofFramework.ResidueGeometry.distBound_3 P z _) hz
          · rw [ArithmeticGaussianGeometry.resIdentity, hAddBound_23, RadialMetricAction.distIdentity, hToNNRealEqCoeToNNReal_5]
            exact mul_le_mul_of_nonneg_left (hy _ hZModConditionEqBy_2) hAlgebraMapNeZero.le
      _ = l * f₀ + 2 := by ring
  have hδ : 0 ≤ l * f₀ + 2 := by positivity
  have hf2 := measureLePow hIooIdentity hfm hl hfl hfμ hsupp
  set h : ℤ → (w.A.res P).M.F := fun s => w.A.reduceFiltration P ((E.h w.A.mass).fiber (atTopElim (s, 1))) with isLocalInProof
  have hQ' : dist (h Q) ((E'.h (w.A.res P).mass).fiber (((Q : ℤ) : AlgebraicClosureZMod P), 1)) ≤ 1 := by
    simpa [h] using hgQImpl
  have hv' : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ)))
      ((E'.h (w.A.res P).mass).fiber (((-((v : ℕ) : ℤ) : ℤ) : AlgebraicClosureZMod P), 1)) ≤ 1 := fun v => by
    simpa [h] using hgvImpl v
  obtain ⟨hA, hB⟩ := insertLeIco c D hk coreInProof hFPImpl hl hδ depInProof_134 hLeTransIdentity_67 hFs hf2 finsuppSingle_53 he (fun v => E'.z v) E' rfl
    hExpIdentity_23 hzvImpl (Q : ℤ) h hQ' hv'
  have hoff := TranscendentalAevalCondition.dataCast E naturalInProof_39 hQ
  have hResIdentity_7 : w.A.reduceFiltration P (E.ringHomBound (atTopElim ((Q : ℤ), 1))) = h Q := by
    simp only [h]
    rw [show (E.h w.A.mass) = E.saturatedFiltration from rfl, BinaryForms.Data.stepIdentityUnusedVariablesEq _ hoff]
  have extInProof : IsUniformLocal E₁ := submoduleSubmoduleHA hE
  have hU2Impl : IsUniformLocal E₂ := submoduleHASubmodule hE
  refine ⟨?_, ?_⟩
  · have hQmem : (Q : ℤ) ∈ insert (Q : ℤ) ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
      Finset.mem_insert_self _ _
    have hA1 := hA (Q : ℤ) hQmem
    have hcongInProof_3 : (fun ω => e₁ ω + (((Q : ℤ) : ℤ) : ZMod (P : ℕ)) * e₂ ω) = digitAt (P : ℕ) 0 ∘ E₁ := by
      funext ω
      simp only [e₁, e₂, Function.comp, Int.cast_natCast]
      ring
    rw [hcongInProof_3] at hA1
    set T' := c.evalEqZero_2 (D.weightedFiltration (measurableNNReal k F) (digitAt (P : ℕ) 0 ∘ E₁) ⊞₂ D.weightedFiltration (F - measurableNNReal k F) e₂) with updateInProof_23
    have hc1 : aevalEqRange (P : ℕ) (measurableNNReal k f) = measurableNNReal k F := by
      simp only [F, aevalEqRange, indicatorIdentity_8]
    have hc2Impl : aevalEqRange (P : ℕ) (fun μ => f μ - measurableNNReal k f μ) = F - measurableNNReal k F := by
      funext μ
      simp only [F, aevalEqRange, indicatorIdentity_8, Pi.sub_apply]
      by_cases hμ : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ)
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    have hT : w.indicatorIdentity P (fun μ => measurableNNReal k f μ / l.toNNReal) (digitAt (P : ℕ) 0 ∘ E₁) ⊞₂
        w.indicatorIdentity P (fun μ => (f μ - measurableNNReal k f μ) / l.toNNReal) (digitAt (P : ℕ) 0 ∘ E₂) = l.toNNReal⁻¹ • T' := by
      unfold PairMemDomUpperData.indicatorIdentity
      rw [indicatorOfMemDivEqInvMulGt, indicatorOfMemDivEqInvMulGt, hc1, hc2Impl, D.smul hEqnEqBy (zMod_17 extInProof), D.smul asIdealInProof_4 (zMod_17 hU2Impl), c.isometryDistEqEq,
        c.isometryDistEqEq, updateInProof_23, c.coneIdentityMatrixEq, RadialMetricAction.boxIdentity]
    have : (w.core P).W'.IsDense := (w.core P).dense
    have spanUniv_33 : T'.firstMoment = 0 := by
      rw [updateInProof_23, (c.submoduleLocEq_2 _).2]
      exact IsPolarToInvariants.eNNRealLeBall (ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory.topEqv (D.eqvRefl hEqnEqBy) (D.eqvRefl asIdealInProof_4) hd)
    have hToNNRealIdentity_3 : (l.toNNReal⁻¹ • T').firstMoment = 0 := by
      rw [L2Filtration.mulIdentity_2, spanUniv_33, mul_zero]
    have hENNRealGt : ArithmeticProofFramework.totalRank ((w.A.res P).M.Sub Unit) = 1 := by
      rw [FiniteMassSubmoduleSystem.matrixEqRange]
      exact (w.A.res P).mass
    rw [hT, Lift.resIdentity_6, ArithmeticGaussianGeometry.resIdentity, hResIdentity_7]
    have hk0Impl : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have integerInProof_23 : l.toNNReal ≠ 0 := by simp; linarith
    have hsmImpl : l.toNNReal⁻¹ • T' = ((k : ℝ≥0) * l.toNNReal)⁻¹ • ((k : ℝ≥0) • T') := by
      rw [smul_smul]
      congr 1
      field_simp
    calc dist ((((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q).shiftByNegFirstMoment) (l.toNNReal⁻¹ • T')
        ≤ dist (((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q) (l.toNNReal⁻¹ • T') := (distBound_2 hENNRealGt _ hToNNRealIdentity_3).1
      _ = ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * dist (h Q) ((k : ℝ≥0) • T') := by
          rw [hsmImpl, RadialMetricAction.distIdentity]
      _ ≤ ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * (k * (l * f₀ + 2) + 2) := by gcongr
      _ ≤ f₀ + 4 / l := by
          have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          rw [NNReal.coe_inv, NNReal.coe_mul, hToNNRealEqCoeToNNReal_5, NNReal.coe_natCast]
          rw [inv_mul_le_iff₀ (by positivity)]
          have : k * l * (f₀ + 4 / l) = k * l * f₀ + 4 * k := by field_simp
          rw [this]
          nlinarith
  · have hint := icoEqIntegral hIooIdentity k hfm hfl hsupp hValueNonneg_30
    have hB' := hB
    rw [hint] at hB'
    have hsum : ∑ v, conePairing (E.z v) (E.saturatedFiltration.fiber (atTopElim (-((v : ℕ) : ℤ), 1))) ≤
        ∑ v : Fin k, conePairing (E'.z v) (h (-((v : ℕ) : ℤ))) :=
      Finset.sum_le_sum fun v _ => ArithmeticGaussianGeometry.matrixBound_4 P _ _
    have sqrtLog_7 : radius (E.ringHomBound (atTopElim ((Q : ℤ), 1))) = radius (h Q) := by
      rw [← hResIdentity_7, ArithmeticGaussianGeometry.resIdentity_3]
    have hring : 20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) =
        20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by ring
    rw [sqrtLog_7]
    linarith

end ZeroFreeHalfPlane
