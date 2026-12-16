module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.ToFinsetLog
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.CardLeRexp
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.SubLeRexp2
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.TendstoLeRexp
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiEqPrimes2
public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.AtTopLeRexp
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiExp

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology

theorem existsNNRealLipschitzOnWith_4 {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (ioiRexp_3 a α) (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := existsNNRealLipschitzOnWith_3 ha ha' hα hα'
  exact existsNNRealLipschitzOnWith_2 (fun k => by fin_cases k <;> norm_num) hL

theorem existsNNRealLipschitzOnWith_5 :
    ∃ L : NNReal, LipschitzOnWith L ioiRexp (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := existsNNRealLipschitzOnWith
  exact existsNNRealLipschitzOnWith_2 (fun k => by fin_cases k <;> norm_num) hL

theorem integrableOnIoi_7 {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : IntegrableOn g (Set.Ioi 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hle : ∀ t ≥ t₀, ‖f t‖ ≤ g t) :
    IntegrableOn f (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀]
  refine IntegrableOn.union ?_ ?_
  · exact ((hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · refine Integrable.mono' (hg.mono_set (Set.Ioi_subset_Ioi ht₀))
      ((hf.mono fun t ht => ?_).aestronglyMeasurable measurableSet_Ioi) ?_
    · exact le_of_lt (lt_of_le_of_lt ht₀ ht)
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hle t (le_of_lt ht)

theorem integrableOnStrictBound_2 {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (hsh : PrimeCondition_3 sh) {𝒬 : Set ℕ} (offInProof : AtTopIccCondition 𝒬) {δ : ℝ} (hδ : 0 < δ) (hLe_2 : δ ≤ 1 / 2)
    (h : WeightedPrimeSumBound sh 𝒬 δ) (c : Γ) :
    ∃ ℓ : ℝ, ∀ σ < δ, IntegrableOn
      (fun t => |ioiRexp_3 (sh c) (1 / Fintype.card Γ) t - ℓ| * rexp (σ * t))
        (Set.Ioi 0) := by
  classical
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact hn1
  set S : Γ → ℝ → ℝ := fun c => ioiRexp_3 (sh c) (1 / Fintype.card Γ) with hSdef
  set E := ioiRexp_3 (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) 0 with hE
  choose sublatticeSub_2 hBallMembership using fun c => existsNNRealLipschitzOnWith_4 (hsh.1 c) (hsh.finitePlaceLeOne c) hα hα'
  obtain ⟨SubmoduleParSubalgebraMatrixBindData, hPowBound_81⟩ := existsNNRealLipschitzOnWith_5
  have depInProof_135 := toFinsetLog hsh offInProof hδ hLe_2 h
  obtain ⟨primesInProof_25, hPowIdentity_40⟩ := integrableOnStrictBound_3 hδ hLe_2 depInProof_135
  obtain ⟨C₀, hC₀⟩ := subLeRexp_3 hPowBound_81 (by linarith : (0 : ℝ) ≤ δ / 2)
    (hPowIdentity_40 (δ / 2) (by linarith))
  obtain ⟨m, C₁, hC₁⟩ := subLeRexp_2 (fun p => (hsh.primeNonneg p).1)
    (fun p => (hsh.primeNonneg p).2) hsh.supportGtPrime
  have hT : ∀ t, 0 ≤ t → ∑ c, S c t = ioiRexp t - E t := fun t ht => by
    rw [ioiRexpEqCard hsh ht]
    ring
  have hOneBound_72 : ∀ t, 1 ≤ t →
      |∑ c, S c t - (primesInProof_25 - m)| ≤ |ioiRexp t - primesInProof_25| + |C₁| * (t * rexp (-t)) := by
    intro t ht
    rw [hT t (by linarith)]
    have h2 := hC₁ t ht
    have h3 : C₁ * t * rexp (-t) ≤ |C₁| * (t * rexp (-t)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _)
        (mul_nonneg (by linarith) (Real.exp_pos _).le)
    calc |ioiRexp t - E t - (primesInProof_25 - m)| = |(ioiRexp t - primesInProof_25) - (E t - m)| := by
          ring_nf
      _ ≤ |ioiRexp t - primesInProof_25| + |E t - m| := abs_sub _ _
      _ ≤ |ioiRexp t - primesInProof_25| + |C₁| * (t * rexp (-t)) := by linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, ∀ t, 1 ≤ t → |∑ c, S c t - (primesInProof_25 - m)| ≤ C₂ * rexp (-(δ / 4) * t) := by
    refine ⟨|C₀| + |C₁| * (1 / (1 - δ / 4)), fun t ht => (hOneBound_72 t ht).trans ?_⟩
    have h1 := hC₀ t (by linarith)
    have a1 : C₀ * rexp (-(δ / 2 / 2) * t) ≤ |C₀| * rexp (-(δ / 4) * t) := by
      rw [show δ / 2 / 2 = δ / 4 by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have h3 : t * rexp (-t) ≤ 1 / (1 - δ / 4) * rexp (-(δ / 4) * t) := by
      have hm := BddMulAEStronglyMeasurableTheory.expBound_60 (δ := 1 - δ / 4) (t := t) (by linarith)
      have e : rexp (-t) = rexp (-(1 - δ / 4) * t) * rexp (-(δ / 4) * t) := by
        rw [← Real.exp_add]
        ring_nf
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    have a2 : |C₁| * (t * rexp (-t)) ≤ |C₁| * (1 / (1 - δ / 4)) * rexp (-(δ / 4) * t) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    nlinarith [a1, a2, h1]
  obtain ⟨A, hA1, hupImpl⟩ := WeightedPrimeSumBound.cardLeRexp hsh (by linarith) h
  have hshift : ∀ c, ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S c (t + Real.log q) - S c t| ≤ C * rexp (-(δ / 4) * t) := by
    intro c B
    obtain ⟨C, hC⟩ := hupImpl B
    refine ⟨|C| * Fintype.card Γ + 2 * |C₂|, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with t ht ht1Impl q hq hqA coeffInProof_55
    have logInProof_150 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have hNormIdentity := fun c' => ht q hq hqA coeffInProof_55 c'
    have hdec : rexp (-δ * t) ≤ rexp (-(δ / 4) * t) := Real.exp_le_exp.2 (by nlinarith)
    have hRexpIdentity : rexp (-(δ / 4) * (t + Real.log q)) ≤ rexp (-(δ / 4) * t) :=
      Real.exp_le_exp.2 (by nlinarith)
    have coefficientNormInProof := abs_le.1 (hC₂ t ht1Impl)
    have hT2Impl := abs_le.1 (hC₂ (t + Real.log q) (by linarith))
    have herase := Finset.add_sum_erase Finset.univ
      (fun c' => S c' (t + Real.log q) - S c' t) (Finset.mem_univ c)
    have hsum : ∑ c', (S c' (t + Real.log q) - S c' t) =
        (∑ c', S c' (t + Real.log q) - (primesInProof_25 - m)) - (∑ c', S c' t - (primesInProof_25 - m)) := by
      rw [Finset.sum_sub_distrib]
      ring
    have hrestImpl : ∑ c' ∈ Finset.univ.erase c, (S c' (t + Real.log q) - S c' t) ≤
        Fintype.card Γ * (|C| * rexp (-δ * t)) := by
      calc _ ≤ ∑ c' ∈ Finset.univ.erase c, |C| * rexp (-δ * t) :=
            Finset.sum_le_sum fun c' _ => (hNormIdentity c').trans
              (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
        _ ≤ ∑ _c' : Γ, |C| * rexp (-δ * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have f1 : C₂ * rexp (-(δ / 4) * t) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have f2 : C₂ * rexp (-(δ / 4) * (t + Real.log q)) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hRexpIdentity (abs_nonneg _))
    have f3Impl : Fintype.card Γ * (|C| * rexp (-δ * t)) ≤
        |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
      have := mul_le_mul_of_nonneg_left hdec (mul_nonneg (abs_nonneg C) hn.le)
      linarith
    have f4 : C * rexp (-δ * t) ≤ |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
      have g1 : C * rexp (-δ * t) ≤ |C| * rexp (-(δ / 4) * t) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left hdec (abs_nonneg _))
      have g2 : |C| * rexp (-(δ / 4) * t) ≤ |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
        have := mul_le_mul_of_nonneg_left hn1 (mul_nonneg (abs_nonneg C) (Real.exp_pos (-(δ / 4) * t)).le)
        linarith
      linarith
    have hc' := hNormIdentity c
    rw [abs_le]
    constructor
    · nlinarith [herase, hsum, hrestImpl, f1, f2, f3Impl, coefficientNormInProof, hT2Impl]
    · nlinarith [hc', f4, abs_nonneg C₂, Real.exp_pos (-(δ / 4) * t)]
  have hlim : ∀ c, ∃ ℓ : ℝ, Tendsto (S c) atTop (𝓝 ℓ) := by
    intro c
    obtain ⟨ℓ, _, hℓ, _⟩ := tendstoLeRexp (hBallMembership c) offInProof (by linarith : (0 : ℝ) < A)
      (by linarith : (0 : ℝ) < δ / 4) (hshift c)
    exact ⟨ℓ, hℓ⟩
  choose ℓ hℓ using hlim
  have hlowImpl : ∀ c, ∃ D : ℝ, ∀ᶠ t : ℝ in atTop, ℓ c - S c t ≤ D * rexp (-δ * t) := by
    intro c
    obtain ⟨B, hB⟩ := offInProof.atTopLePow (by linarith : (0 : ℝ) < A)
    obtain ⟨C, hC⟩ := hupImpl B
    refine atTopLeRexp (C := C) hδ (Real.log_pos one_lt_two) (hℓ c) ?_
    filter_upwards [tendsto_exp_atTop.eventually hB, hC, eventually_ge_atTop (1 : ℝ)]
      with t htBImpl hValueEqZero_37 ht1Impl
    obtain ⟨q, hq, hqA, coeffInProof_55⟩ := htBImpl
    have eA : rexp t ^ A = rexp (A * t) := by rw [← Real.exp_mul, mul_comm]
    have eB : rexp t ^ B = rexp (B * t) := by rw [← Real.exp_mul, mul_comm]
    rw [eA] at hqA
    rw [eB] at coeffInProof_55
    refine ⟨t + Real.log q, ?_, hValueEqZero_37 q hq hqA coeffInProof_55 c⟩
    have h2 : (2 : ℝ) ≤ q := by
      have := Real.add_one_le_exp (A * t)
      nlinarith
    have := Real.log_le_log (by norm_num) h2
    linarith
  choose D hD using hlowImpl
  have hFilterEqBy_4 : Tendsto (fun t => ∑ c, S c t) atTop (𝓝 (∑ c, ℓ c)) :=
    tendsto_finsetSum _ fun c _ => hℓ c
  have hTendstoEqBy_2 : Tendsto (fun t : ℝ => C₂ * rexp (-(δ / 4) * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(δ / 4) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C₂
  have hTendstoEqBy_22 : Tendsto (fun t => ∑ c, S c t) atTop (𝓝 (primesInProof_25 - m)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ hTendstoEqBy_2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.dist_eq]
    exact hC₂ t ht
  have hLogBound_47 : ∑ c, ℓ c = primesInProof_25 - m := tendsto_nhds_unique hFilterEqBy_4 hTendstoEqBy_22
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (Filter.eventually_all.2 hD)
  set Dt := ∑ c, |D c| with hDt
  have hSumNonnegIdentity_2 : 0 ≤ Dt := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hbound : ∀ t ≥ max t₁ 1, |S c t - ℓ c| ≤
      |ioiRexp t - primesInProof_25| + |C₁| * (t * rexp (-t)) + Dt * rexp (-δ * t) := by
    intro t ht
    have ht1Impl : t₁ ≤ t := le_trans (le_max_left _ _) ht
    have hCoeffEqAlgebraMap : 1 ≤ t := le_trans (le_max_right _ _) ht
    have hDrestrict := ht₁ t ht1Impl
    have hab : ∀ c', D c' * rexp (-δ * t) ≤ |D c'| * rexp (-δ * t) := fun c' =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have hle : |D c| * rexp (-δ * t) ≤ Dt * rexp (-δ * t) :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun c' _ => abs_nonneg (D c')) (Finset.mem_univ c))
        (Real.exp_pos _).le
    have herase := Finset.add_sum_erase Finset.univ (fun c' => S c' t - ℓ c') (Finset.mem_univ c)
    have hsum : ∑ c', (S c' t - ℓ c') = ∑ c', S c' t - (primesInProof_25 - m) := by
      rw [Finset.sum_sub_distrib, hLogBound_47]
    have hrestImpl : -(∑ c' ∈ Finset.univ.erase c, (S c' t - ℓ c')) ≤ Dt * rexp (-δ * t) := by
      rw [← Finset.sum_neg_distrib]
      calc _ ≤ ∑ c' ∈ Finset.univ.erase c, |D c'| * rexp (-δ * t) :=
            Finset.sum_le_sum fun c' _ => by linarith [hDrestrict c', hab c']
        _ ≤ ∑ c' : Γ, |D c'| * rexp (-δ * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = Dt * rexp (-δ * t) := by rw [hDt, Finset.sum_mul]
    have hEqInProof_37 := abs_le.1 ((hOneBound_72 t hCoeffEqAlgebraMap).trans le_rfl)
    have hk := abs_nonneg (ioiRexp t - primesInProof_25)
    have hcomapImpl : 0 ≤ |C₁| * (t * rexp (-t)) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (Real.exp_pos _).le)
    rw [abs_le]
    constructor
    · linarith [hDrestrict c, hab c, hle]
    · linarith [hEqInProof_37.2, hrestImpl, herase, hsum]
  refine ⟨ℓ c, fun σ hσ => ?_⟩
  have hcont : ContinuousOn (fun t => |S c t - ℓ c| * rexp (σ * t)) (Set.Ici 0) :=
    (((hBallMembership c).continuousOn.sub continuousOn_const).abs).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hσ1 : 0 < 1 - σ := by linarith
  have hg : IntegrableOn (fun t => |ioiRexp t - primesInProof_25| * rexp (σ * t) +
      |C₁| * (t * rexp (-((1 - σ) * t))) + Dt * rexp (-(δ - σ) * t)) (Set.Ioi 0) :=
    ((hPowIdentity_40 σ hσ).add ((integrableOnGtExp hσ1).const_mul _)).add
      ((exp_neg_integrableOn_Ioi 0 (by linarith : 0 < δ - σ)).const_mul _)
  refine integrableOnIoi_7 hcont hg (le_trans zero_le_one (le_max_right t₁ 1))
    fun t ht => ?_
  have hb := hbound t ht
  have e1 : t * rexp (-t) * rexp (σ * t) = t * rexp (-((1 - σ) * t)) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : rexp (-δ * t) * rexp (σ * t) = rexp (-(δ - σ) * t) := by
    rw [← Real.exp_add]
    ring_nf
  have hpos := Real.exp_pos (σ * t)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos hpos]
  have := mul_le_mul_of_nonneg_right hb hpos.le
  calc |S c t - ℓ c| * rexp (σ * t) ≤
      (|ioiRexp t - primesInProof_25| + |C₁| * (t * rexp (-t)) + Dt * rexp (-δ * t)) * rexp (σ * t) :=
        this
    _ = _ := by
      rw [add_mul, add_mul, mul_assoc |C₁|, e1, mul_assoc Dt, e2]

end ZeroFreeHalfPlane
