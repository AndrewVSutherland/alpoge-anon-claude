import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

namespace DepStdCondition_2

theorem expUnfold {F : Type} [Field F] [NumberField F] (c : ℤ) :
    |(c : ℝ)| ≤ Real.exp (varLocalHeight (c : 𝓞 F)) := by
  unfold varLocalHeight
  have h : ((c : 𝓞 F) : F) = ((c : ℤ) : F) := rfl
  rw [h, house_intCast, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  push_cast
  exact le_max_right _ _

theorem singleIdentity_48 {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n) (k : ℤ) :
    K.val (fun I => if I = ∅ then k else 0) = (k : A.idealMvPowerSeries) := by
  unfold RealDepData.val
  rw [Finset.sum_eq_single ∅ (fun I _ hI => by simp [hI]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [K.hMonEqOne]

end DepStdCondition_2

theorem oneLtOnePos : DepConditionLiouvilleCondition_2 := by
  classical
  intro hSubMemIdeal hH A T K a Q' M equivFinInProof_2 y e hK hQ equivFinInProof_9 _hι hV
  have hN := hK.num
  have hF := hSubMemIdeal A.idealMvPowerSeries T.n
  have hq0Impl : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have differentiableOnEqExp : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have hPolynomialIdentity_5 : (0 : ℝ) < (Q' : ℝ) := (hN.powStrictBound_2 13).trans_le hQR
  have hPowIdentity_390 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 13 :=
    div_le_div_of_nonneg_left hN.valuePos_3.le (hN.powStrictBound_2 13) hQR
  have hDivNonnegIdentity_5 : 0 ≤ K.J / (Q' : ℝ) := div_nonneg hN.valuePos_3.le hPolynomialIdentity_5.le
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hN.powBoundInProof_20 hN.valuePos_3.le (by norm_num)
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hN.valuePos_3 (hN.powStrictBound_2 13)).le
  have hx0 : 0 ≤ K.x := hN.logDetEqMax.2.2.2.2.2
  have hoff : ∀ I, K.existsMvPolynomialAeval I ≤ K.x := fun I => by unfold RealDepData.existsMvPolynomialAeval; split_ifs <;> linarith
  have hUnivEqBy_3 : K.existsMvPolynomialAeval ∅ = 0 := by simp [RealDepData.existsMvPolynomialAeval]
  have hLogIdentity_43 : ∀ l, 3 * K.x ≤ a.PrimrecConstCondition l * Real.log ((a.q : ℕ) : ℝ) := fun l =>
    hN.flat.1.trans ((hV.flat.2.1 l).trans (a.valuationBound l).1)
  have hAddLeFoldl : ∀ l I, K.logBound (a.PrimrecConstCondition l * Real.log ((a.q : ℕ) : ℝ)) I =
      K.J / (K.Q : ℝ) ^ 12 - K.existsMvPolynomialAeval I := fun l I => by
    unfold RealDepData.logBound; simp only [hLogIdentity_43 l, ↓reduceIte]
  have he : ∀ v l, e v l ≤ a.PrimrecConstCondition l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.valuationBound l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.valuePos_3.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.PrimrecConstCondition l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 differentiableOnEqExp
  have hLogBound_51 : ∀ v l, varLocalHeight (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
    intro v l
    have h := (le_div_iff₀' hPolynomialIdentity_5).2 (hV.adm v l).2
    linarith
  have hlq : ∀ k : ℕ, varLocalHeight (((a.q : ℕ) : A.idealMvPowerSeries) ^ k) ≤ k * Real.log ((a.q : ℕ) : ℝ) := by
    intro k
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 (((a.q : ℕ) : ℤ) ^ k) (k * Real.log ((a.q : ℕ) : ℝ))
      (mul_nonneg (Nat.cast_nonneg _) differentiableOnEqExp.le) (by
        rw [Real.exp_nat_mul, Real.exp_log hq0Impl]; push_cast
        exact (abs_of_nonneg (by positivity)).le)
    push_cast at h
    exact h
  have hw : ∀ v l, ∃ c : K.C → ℤ, K.val c = 1 * ((a.q : ℕ) : A.idealMvPowerSeries) ^ (a.PrimrecConstCondition l - e v l) * y v l ∧
      (y v l = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l *
        Real.exp (K.logBound (a.PrimrecConstCondition l * Real.log ((a.q : ℕ) : ℝ)) I) := by
    intro v l
    have hfl : RedBaseCondition T.n (((a.q : ℕ) : A.idealMvPowerSeries) ^ (a.PrimrecConstCondition l - e v l) * y v l) := by
      have h1 : RedBaseCondition T.n (((((a.q : ℕ) : ℤ) ^ (a.PrimrecConstCondition l - e v l) : ℤ) : A.idealMvPowerSeries)) := hF.1 _
      push_cast at h1
      exact ((hF.2.1 _ _ h1 (hV.flat.2.2.1 v l)).2.2)
    have hz : varLocalHeight (((a.q : ℕ) : A.idealMvPowerSeries) ^ (a.PrimrecConstCondition l - e v l) * y v l) ≤
        a.PrimrecConstCondition l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
      have h1 := (hH (F := A.F) (((a.q : ℕ) : A.idealMvPowerSeries) ^ (a.PrimrecConstCondition l - e v l)) (y v l)).2.2.1
      have h2 := hlq (a.PrimrecConstCondition l - e v l)
      have h3 := hLogBound_51 v l
      have h4 : ((a.PrimrecConstCondition l - e v l : ℕ) : ℝ) = a.PrimrecConstCondition l - e v l := Nat.cast_sub (he v l)
      rw [h4] at h2
      have h5 : ((a.PrimrecConstCondition l : ℝ) - e v l) * Real.log ((a.q : ℕ) : ℝ) + e v l * Real.log ((a.q : ℕ) : ℝ) =
          a.PrimrecConstCondition l * Real.log ((a.q : ℕ) : ℝ) := by ring
      linarith
    obtain ⟨c, hc, hc0, hcb⟩ := hK.hCIdentity _ _ hfl hz (by linarith [hLogIdentity_43 l])
    refine ⟨c, by rw [one_mul, ← hc], fun hy => hc0 (by rw [hy, mul_zero]), fun I => ?_⟩
    rw [hAddLeFoldl l I]
    calc |(c I : ℝ)|
        ≤ Real.exp (a.PrimrecConstCondition l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' + K.J / (K.Q : ℝ) ^ 13 - K.x) := hcb I
      _ ≤ Real.exp (a.PrimrecConstCondition l * Real.log ((a.q : ℕ) : ℝ) + (K.J / (K.Q : ℝ) ^ 12 - K.existsMvPolynomialAeval I)) :=
          Real.exp_le_exp.2 (by linarith [hoff I])
      _ = ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.existsMvPolynomialAeval I) := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq0Impl]
  choose subalgebraMatrixOfReal hMulLeJ using hw
  choose c0 hc0 using hV.flat.2.2.2
  have hExpEqBy_31 : ∀ v (h : v ∈ T.small) l, |(c0 v h l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v h l
    have h1 := DepStdCondition_2.expUnfold (F := A.F) (c0 v h l)
    have h2 := hLogBound_51 v l
    have he0 : e v l = 0 := by simp [hV.small v h]
    rw [he0, hc0 v h l, Nat.cast_zero, zero_mul, zero_add] at h2
    exact h1.trans (Real.exp_le_exp.2 (h2.trans (hPowIdentity_390.trans (by linarith))))
  let c : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ T.small then fun I => if I = ∅ then c0 v h l * ((a.q : ℕ) : ℤ) ^ a.PrimrecConstCondition l else 0
    else subalgebraMatrixOfReal v l
  refine ⟨1, c, ⟨one_ne_zero, ?_⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v hvImpl => ?_, fun v _ l => ?_⟩
  ·
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    push_cast at h
    exact h.trans hN.valuePos_3.le
  ·
    show |(((c v l I : ℤ)) : ℝ)| ≤ ((1 : ℕ) : ℝ) *
      (((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l * Real.exp (K.logBound (a.PrimrecConstCondition l * Real.log ((a.q : ℕ) : ℝ)) I))
    rw [Nat.cast_one, one_mul]
    by_cases hvImpl : v ∈ T.small
    · simp only [c, hvImpl, ↓reduceDIte]
      rw [hAddLeFoldl l I]
      split_ifs with hI
      · subst hI
        push_cast
        rw [abs_mul, abs_of_nonneg (pow_nonneg hq0Impl.le _), mul_comm, hUnivEqBy_3, sub_zero]
        exact mul_le_mul_of_nonneg_left (hExpEqBy_31 v hvImpl l) (pow_nonneg hq0Impl.le _)
      · simp only [Int.cast_zero, abs_zero]
        positivity
    · simp only [c, hvImpl, ↓reduceDIte]
      exact (hMulLeJ v l).2.2 I
  ·
    by_cases hvImpl : v ∈ T.small
    · have h0 : c0 v hvImpl l = 0 := by
        have h := hc0 v hvImpl l
        rw [hy] at h
        exact_mod_cast h.symm
      funext I
      simp [c, hvImpl, h0]
    · simp only [c, hvImpl, ↓reduceDIte]
      exact (hMulLeJ v l).2.1 hy
  ·
    refine ⟨fun l I => if I = ∅ then c0 v hvImpl l else 0, fun l I => ?_, ?_⟩
    · dsimp only
      rw [hAddLeFoldl l ∅, hUnivEqBy_3, sub_zero]
      split_ifs with hI
      · exact hExpEqBy_31 v hvImpl l
      · simp
    · funext l I
      simp only [c, hvImpl, ↓reduceDIte]
      split_ifs <;> simp
  ·
    by_cases hvImpl : v ∈ T.small
    · simp only [c, hvImpl, ↓reduceDIte]
      have he0 : e v l = 0 := by simp [hV.small v hvImpl]
      rw [DepStdCondition_2.singleIdentity_48, hc0 v hvImpl l, he0, Nat.sub_zero]
      push_cast
      ring
    · simp only [c, hvImpl, ↓reduceDIte]
      exact (hMulLeJ v l).1

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
