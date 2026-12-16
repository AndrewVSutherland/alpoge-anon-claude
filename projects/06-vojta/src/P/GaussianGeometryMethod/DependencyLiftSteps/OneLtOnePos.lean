import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

namespace DepStdCondition_2

theorem algebraMapEqMul_4 {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.idealMvPowerSeries) * K.val f := by
  simp only [RealDepData.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem expBound_4 {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (hK : K.LamLowDepData) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have hPolynomialIdentity_5 : (0 : ℝ) < (Q' : ℝ) := (hK.powStrictBound_2 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.valuePos_3 (hK.powStrictBound_2 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' hPolynomialIdentity_5).2 h).trans (div_le_div_of_nonneg_left hK.valuePos_3.le (hK.powStrictBound_2 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.powBoundInProof_20 hK.valuePos_3.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end DepStdCondition_2

theorem oneLtOnePos : DepConditionLiouvilleCondition_2 := by
  classical
  intro A T K a Q' M equivFinInProof_2 y e hK hQ hEquivFinIff hι hV
  have hN := hK.num
  have hq0Impl : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have differentiableOnEqExp : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.hCIdentity (Fin equivFinInProof_2.length × T.ι) (fun p => y (equivFinInProof_2.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul hEquivFinIff hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ equivFinInProof_2 then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ equivFinInProof_2, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + varLocalHeight (y v l)) := by
    intro v hvImpl l
    have hs := (List.mem_iff_get.1 hvImpl).choose_spec
    have := hc' ((List.mem_iff_get.1 hvImpl).choose, l)
    simp only [hs] at this
    simp only [d, hvImpl, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := DepStdCondition_2.expBound_4 hN hQ hq0Impl (e v l) (hV.adm v l).2
    by_cases hvImpl : v ∈ equivFinInProof_2
    · exact ((hd v hvImpl l).2.2 I).trans hx
    · simp only [d, hvImpl, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.PrimrecConstCondition l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.valuationBound l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.valuePos_3.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.PrimrecConstCondition l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 differentiableOnEqExp
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.PrimrecConstCondition l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v hvImpl => ?_, fun v hvImpl l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.PrimrecConstCondition l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg hq0Impl.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.PrimrecConstCondition l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.PrimrecConstCondition l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg hq0Impl.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases hvImpl : v ∈ equivFinInProof_2
      · exact (hd v hvImpl l).2.1 hy
      · funext I
        simp only [d, hvImpl, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v hvImpl
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v hvImpl l).1
    rw [DepStdCondition_2.algebraMapEqMul_4, ← h1]
    push_cast
    ring

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
