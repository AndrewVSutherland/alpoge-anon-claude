module
public import P.ResidueBoxProfiles.ShiftedFamilyCores.HaveIPrime
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.SqrtBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

theorem rangeIoiIdentity_7 (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    rangeIoi n (c • a) (c • a) = (c : ℝ) ^ 2 * rangeIoi n a a := by
  unfold rangeIoi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem oneStrictBound_113 (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) : ResidueFamilyEstimates.oneInProof sc 5 < 1 := by
  unfold ResidueFamilyEstimates.oneInProof
  have h10Impl : (1 : ℝ) < 10 ^ 5000 := one_lt_pow₀ (by norm_num) (by norm_num)
  have hT : 1 < sc.T := lt_of_lt_of_le h10Impl hscImpl.1
  exact Real.rpow_lt_one_of_one_lt_of_neg hT (by norm_num)

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m : ℕ} {Q Q' : ℕ} [NeZero Q] [NeZero Q']

theorem sqrtLeMatrix (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (v : SpecAlgebraicClosureCarrier) (hvImpl : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0)
    (hρ : (m : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (m + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AtTopMeasureCondition sc Q (g α)) (hQ : 3 ^ m * (m + 1) * (Q' : ℝ) * sc.T ^ 10 ≤ Q)
    (hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q') (differentiableOnEqExp : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : MixedSampleSpace → ∀ _ : Φ × Fin (m + 1), ZMod Q') (hX : IsUniformLocal X) :
    Real.sqrt (∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * rangeIoi sc.n (g α) (g α)) -
        ResidueFamilyEstimates.oneInProof sc 5 ≤
      radius ((ShiftedCoefficientFamilies.evalIdentity_2 (fun _ => Q') v ρ₀ (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) ρ₀ J)).Y X) := by
  have hsh := ShiftedCoefficientFamilies.fullGtCore_2 (Q := fun _ => Q) (Q' := fun _ => Q') hscImpl v hvImpl ρ₀ hρ J
    (fun α => (J α).of_applyInProof) (fun α => (J α).le_one) (fun _ _ => hQ) (fun _ => hQ') (fun _ => differentiableOnEqExp) hnm
  obtain ⟨P, errInProof_14, hP⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω (hsh X hX) (oneStrictBound_113 hscImpl)
  have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P errInProof_14
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hlo : sc.lo ≤ (P : ℝ) := (sc.existsComputableEffectiveCase P errInProof_14).1
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P errInProof_14).2
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hτ1 : sc.τ ≤ 1 := by
    have h1 := sc.hPowBound_2
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith [sc.addLeLog, (div_le_one (by linarith : (0 : ℝ) < sc.T)).2 (by linarith : (1 : ℝ) ≤ sc.T)]
    have he0 : 0 ≤ sc.e / sc.T := div_nonneg sc.valuePos.le (by linarith)
    exact h1.trans (pow_le_one₀ he0 he)
  have hSumMemRange : ((P : ℕ) ^ sc.n : ℝ) ≤ sc.Y ^ sc.n :=
    pow_le_pow_left₀ (by positivity) hPY _
  have hPolynomialIdentity_5 : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q')
  have hPowEqBy_451 : ((P : ℕ) ^ sc.n : ℝ) * sc.T ≤ sc.τ * Q' := by
    have : 0 ≤ sc.Y ^ sc.n * sc.T := by
      have : 0 ≤ sc.Y := le_trans (by positivity) hPY
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hSumMemRange (by linarith : (0 : ℝ) ≤ sc.T)]
  have hmqImpl : (P : ℕ) ^ sc.n ≤ Q' := by
    have h : ((P : ℕ) ^ sc.n : ℝ) ≤ Q' := by
      have hAlgebraMapIdentity_16 : sc.τ * Q' ≤ Q' := by nlinarith
      have hP0 : (0 : ℝ) ≤ (P : ℕ) ^ sc.n := by positivity
      nlinarith
    exact_mod_cast h
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, squarefreeInProof_10, hValuePos_60⟩ := zModLePow_2 (q := fun _ : Φ × Fin (m + 1) => Q') (X := fun α o => X o α)
    hX (m := (P : ℕ) ^ sc.n) (fun _ => hmqImpl)
  have hcondImpl : ∀ α, eventProbability (fun o => E α o ≠ submoduleInProof_2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T := by
    intro α
    refine (hValuePos_60 α).trans ?_
    rw [div_le_div_iff₀ hPolynomialIdentity_5 (by linarith)]
    exact_mod_cast hPowEqBy_451
  have hd := hP (fun o α => E α o) squarefreeInProof_10 hcondImpl
  have hnt := haveIPrime_5 (w := w) P h7 sc.n (ShiftedCoefficientFamilies.mulVecInProof ρ₀ g) (fun φ i => ?_) (fun o α => E α o) squarefreeInProof_10 v
  rotate_left
  · exact ZeroFreeHalfPlane.LocHeadConsTheory.measurableCondition_10 (J (φ, i)).of_applyInProof _
  rw [← ArithmeticProofFramework.ArithmeticGaussianGeometry.resIdentity_3 P]
  have transvectionInProof_6 : ∑ φ, coneInProof_3 (P : ℕ) sc.n (ShiftedCoefficientFamilies.mulVecInProof ρ₀ g φ) (ShiftedCoefficientFamilies.mulVecInProof ρ₀ g φ) =
      ∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * rangeIoi sc.n (g α) (g α) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold coneInProof_3 ShiftedCoefficientFamilies.mulVecInProof
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : ∀ j μ, ((((m - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)) j μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
      intro j μ h
      refine (J (φ, i)).supp j μ ?_
      intro h0
      apply h
      simp [h0]
    rw [coneIdentity_8 w.fueterPolyaConjectureStatement hlo hs hs, rangeIoiIdentity_7]
  rw [transvectionInProof_6] at hnt
  have hsq : Real.sqrt (∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * rangeIoi sc.n (g α) (g α)) =
      radius ((w.core P).evalEqZero_2 (ShiftedCoefficientFamilies.coreInProof_5 (w := w) P sc.n (ShiftedCoefficientFamilies.mulVecInProof ρ₀ g) (fun o α => E α o) v)) := by
    rw [← hnt, Real.sqrt_sq (valueNonneg _)]
  rw [hsq]
  have htriImpl := dist_triangle ((w.core P).evalEqZero_2 (ShiftedCoefficientFamilies.coreInProof_5 (w := w) P sc.n (ShiftedCoefficientFamilies.mulVecInProof ρ₀ g) (fun o α => E α o) v))
    (w.A.reduceFiltration P ((ShiftedCoefficientFamilies.evalIdentity_2 (fun _ => Q') v ρ₀ (ShiftedCoefficientFamilies.famZMod (Q := fun _ => Q) ρ₀ J)).Y X)) 0
  rw [dist_comm] at hd
  unfold radius
  linarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.SqrtBoxTheory
