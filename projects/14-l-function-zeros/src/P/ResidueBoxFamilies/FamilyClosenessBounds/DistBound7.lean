module
public import P.ResidueBoxFamilies.FamilyClosenessBounds.IndepCondition
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.FamilyClosenessBounds.SmulIdentity
public import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
public import P.ResidueBoxFamilies.BoxPlaceSplittings.DistBound2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem powLeLog_23 {T x : ℝ} (hT : 1 ≤ T)
    (logBound : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have hT0Impl : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := logBound

theorem logPos_25 {T : ℝ} (hT : 4 ≤ T)
    (logBound : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (hLogLePow_13 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hE1 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have hExpBound_10 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hIndepGt_2 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le hE1 hExpBound_10
  have hCoeffEqPolynomial : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have hq0Impl : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log hq0Impl).symm
      _ ≤ _ := Real.exp_le_exp.mpr hLogLePow_13
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, hLogIdentity_16, hPosOfNeZeroIdentity⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, hExpEqCastPow, hLogIdentity_26⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul hIndepGt_2 hExpBound_10 zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right hLogIdentity_16 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have hGt_9 : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) hExpBound_10).trans hPosOfNeZeroIdentity
  have hAddBound_19 : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) hExpBound_10
  have hAevalGtElim : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hGt_9
  have h11Impl : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have hExpEqCeilLtAddOne_2 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left h11Impl hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast hAevalGtElim, by exact_mod_cast (lt_of_lt_of_le hAevalGtElim (hAddBound_19.trans hExpEqCastPow)), ?_, hExpEqCastPow,
    powLeLog_23 coefficientNormInProof logBound hGt_9 hExpEqCeilLtAddOne_2, powLeLog_23 coefficientNormInProof logBound (hGt_9.trans (hAddBound_19.trans hExpEqCastPow)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right hCoeffEqPolynomial (by positivity)).trans hPosOfNeZeroIdentity

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem distBound_192 (H : IndepCondition w sc grImpl q q' p g g' top lam)
    {finiteIndexInProof_22 : NeZeroFamZModCellData w sc q p} (rpowLeRpowOfExponentLe : ResidueFamilyEstimates.NeZeroSubmoduleZModData finiteIndexInProof_22)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (aevalEqRange w.A.toGaussianGeometry 2 (finiteIndexInProof_22.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry X' ⊞₂
        (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X'))
      (finiteIndexInProof_22.Y Z ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry X') ≤ ResidueFamilyEstimates.oneInProof sc 2 := by
  classical
  have hLeTransIdentity_83 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) H.subfieldIdentity_2.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hcoordEach_2 : (4 : ℝ) ≤ sc.T := by linarith
  have hCastPosIdentity : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, hAevalGtElim, hCastPosIdentity_3, hqQ, hLeTransIdentity_31, ⟨hPosOfNeZeroIdentity, hLogIdentity_16⟩, ⟨hExpEqCastPow, hLogIdentity_26⟩⟩ :=
    logPos_25 hcoordEach_2 H.logBound hCastPosIdentity H.inrInProof
  haveI : NeZero Q := ⟨hAevalGtElim.ne'⟩
  haveI : NeZero Q₂ := ⟨hCastPosIdentity_3.ne'⟩
  have hTopEqLeSelfAdd : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_self_add.trans (H.le_top j μ)
  have hsup := H.logInProof_10 p H.of_applyInProof.1 H.tiles.1 hTopEqLeSelfAdd
  have J : w.AtTopMeasureCondition sc Q p := (hsup.1 Q hPosOfNeZeroIdentity hLogIdentity_16).some
  have J₂ : w.AtTopMeasureCondition sc Q₂ p := (hsup.1 Q₂ hExpEqCastPow hLogIdentity_26).some
  have hZImpl : IsUniformLocal Z := IsUniformLocal.computableGt (E' := X') setoidInProof_19
  have hX' : IsUniformLocal X' := IsUniformLocal.snd (E := Z) setoidInProof_19
  have hI : Indep Z X' := IsUniformLocal.pEqZero setoidInProof_19
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (by positivity)).trans H.qq
  have hqqImpl : (q' : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ coefficientNormInProof)).trans hq
  have hLeMulOfOneLeRightIdentity_2 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ coefficientNormInProof)).trans hqQ
  have hPosOfNeZeroIdentity_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hf1 : ∀ V : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal V →
      IsUniformLocal fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) := by
    intro V hV
    have h := IsUniformLocal.computableGt (IsUniformLocal.addGt (E := fun o => (V o).1) (E' := fun o => (V o).2) hV
      (fun d : ZMod q' => -((d.val : ℕ) : ZMod q)))
    simpa only [sub_eq_add_neg] using h
  have hf2 : ∀ V : MixedSampleSpace → ZMod q × ZMod q', IsUniformLocal V → IsUniformLocal fun o => (fun v : ZMod q × ZMod q' => v.1) (V o) :=
    fun V hV => IsUniformLocal.computableGt (E' := fun o => (V o).2) hV
  let derivationGtGt_2 : FamImpl w (ZMod q × ZMod q') :=
    distDistBound lam Prod.snd (finiteIndexInProof_22.toFamImpl.comapSubmodule (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) hf1)
  let y0Impl : FamImpl w (ZMod q × ZMod q') := distDistBound lam Prod.snd (finiteIndexInProof_22.toFamImpl.comapSubmodule (fun v : ZMod q × ZMod q' => v.1) hf2)
  have valuationAlgebraMap_5 : CondSuccCondition derivationGtGt_2 y0Impl (ResidueFamilyEstimates.oneInProof sc 2) := by
    intro V hV
    have extInProof : IsUniformLocal fun o => (V o).1 := hf2 V hV
    have hU2Impl : IsUniformLocal fun o => (V o).2 := IsUniformLocal.snd (E := fun o => (V o).1) hV
    have key := ResidueFamilyEstimates.distBound_91 (a := p) (θ := lam) H.submoduleBound_27 H.lamLeExp hqQ hLogIdentity_16 H.subfieldIdentity_2 J hLeTransIdentity_31 hLogIdentity_26 J₂ rpowLeRpowOfExponentLe
      (β := fun o => (V o).2) hU2Impl.1 hU2Impl
      (by
        rw [hU2Impl.H, ZMod.card]
        exact (Real.log_le_log hPosOfNeZeroIdentity_2 (hqqImpl.trans hLeMulOfOneLeRightIdentity_2)).trans hLogIdentity_16)
      extInProof (IsUniformLocal.pEqZero (E := fun o => (V o).1) (E' := fun o => (V o).2) hV)
      (fun d : ZMod q' => -((d.val : ℕ) : ℤ)) (fun d => by
        have hvImpl : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
        have habs : |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by
          push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
        rw [habs]
        calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
              mul_le_mul_of_nonneg_right hvImpl (by positivity)
          _ ≤ (q : ℝ) := hq)
    have hsh : mvPolynomialPolynomial_2 (fun o => (V o).1) ((fun d : ZMod q' => -((d.val : ℕ) : ℤ)) ∘ fun o => (V o).2) =
        fun o => (V o).1 - (((V o).2.val : ℕ) : ZMod q) := by
      funext o; simp [mvPolynomialPolynomial_2, sub_eq_add_neg]
    rw [hsh] at key
    exact key
  have h1 := CondSuccCondition.toExtLeMatrix 2 Prod.fst Prod.snd valuationAlgebraMap_5 (pairVariables Z X') setoidInProof_19
  have hx : IsFixedByStabilizer Z (finiteIndexInProof_22.Y Z) := finiteIndexInProof_22.fix Z hZImpl
  have hx' : IsFixedByStabilizer X' (lam • entropyFiltration w.A.toGaussianGeometry X') := FamImpl.submoduleMatrix_53 (w := w) lam X' hX'
  have h2 := hZSubmoduleMatrixEq (w := w) 2 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) y0Impl (pairVariables Z X')
    setoidInProof_19 hI hx hx' (finiteIndexInProof_22.mean Z hZImpl) (FamImpl.valueEqZero_61 (w := w) lam X' hX') rfl
  have e1 : (toExtLeMatrix 2 Prod.fst Prod.snd derivationGtGt_2).Y (pairVariables Z X') =
      aevalEqRange w.A.toGaussianGeometry 2 (finiteIndexInProof_22.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry X' ⊞₂
        (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry Z ⊞₂ (2 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry X') := rfl
  have e2 : y0Impl.Y (pairVariables Z X') = finiteIndexInProof_22.Y Z ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry X' := rfl
  rw [← e1, ← e2, ← h2]
  exact h1

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
