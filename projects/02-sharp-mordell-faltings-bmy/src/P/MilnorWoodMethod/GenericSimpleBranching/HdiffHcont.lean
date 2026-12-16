import P.MilnorWoodMethod.GenericSimpleBranching.ContainsSpecialLinear

noncomputable section

namespace Arithmetic.MilnorWood.MarkedCurves.CardNatAbsCondition

open Set Filter Topology Metric
open GenusImpl (small IsAdmissibleNotInPrimeCondition)
open FormsL2Norm (adjugateEqPerm aIdentity PosDefOrderCondition)
open GenusImpl (small IsAdmissibleNotInPrimeCondition)
open FormsL2Norm (adjugateEqPerm aIdentity PosDefOrderCondition)

namespace hdiffHcont

theorem normGt_5 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hNeInProof : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ m : ℕ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
      a * ‖s‖ ^ m ≤ ‖f s‖ ∧ ‖f s‖ ≤ b * ‖s‖ ^ m := by
  have hnz : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := by
    intro h
    obtain ⟨z, hz⟩ := (hNeInProof.and (nhdsWithin_le_nhds h)).exists
    exact hz.1 hz.2
  obtain ⟨n, u, hu, hu0, hfu⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnz
  have hpos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
  have hc := hu.continuousAt.norm
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u 0‖ / 2 < ‖u z‖ := hc.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u z‖ < 2 * ‖u 0‖ := hc.eventually (gt_mem_nhds (by linarith))
  refine ⟨n, ‖u 0‖ / 2, by positivity, 2 * ‖u 0‖, by positivity, ?_⟩
  filter_upwards [hfu, h1, h2] with z hz hz1Impl hz2
  rw [hz, sub_zero, smul_eq_mul, norm_mul, norm_pow]
  have := pow_nonneg (norm_nonneg z) n
  constructor <;> nlinarith

theorem pNeNatDegree {N : ℕ} (hN : 0 < N) {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P (s ^ N)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨ε, hε, hP⟩ := h
  refine ⟨ε ^ N, by positivity, fun t ht ht0Impl => ?_⟩
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t hN
  refine hP ?_ ?_
  · rw [dist_zero_right] at ht ⊢
    rw [norm_pow] at ht
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hN.ne').mp ht
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht0Impl ⊢
    rintro rfl
    exact ht0Impl (zero_pow hN.ne')

theorem powIdentity_423 {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (w m : ℕ) (e : ℤ) :
    (q ^ N) ^ ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = (q ^ (e : ℝ) * q ^ m) ^ w := by
  rw [← Real.rpow_natCast_mul hq.le]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (N : ℝ) * ((w : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) = ((e : ℝ) + (m : ℝ)) * (w : ℕ) := by
    field_simp
  rw [this, Real.rpow_mul_natCast hq.le, Real.rpow_add hq, Real.rpow_natCast]

theorem powIdentity_225 {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) (P m : ℕ) (e : ℤ) :
    (q ^ N) ^ (2 * ((P : ℝ) * ((e : ℝ) / N) - (m : ℝ) / N)) * (q ^ m) ^ 2 =
      (q ^ (e : ℝ)) ^ (2 * P) := by
  rw [← Real.rpow_natCast_mul hq.le, ← Real.rpow_mul_natCast hq.le, ← pow_mul,
    ← Real.rpow_natCast q (m * 2), ← Real.rpow_add hq]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  congr 1
  push_cast
  field_simp
  ring

theorem injectiveEqAlgebraMap {N : ℕ} (hN : 0 < N) {e : ℤ} {m k : ℕ} {a B : ℝ} (ha : 0 < a)
    {y auxTerm sp : ℂ → ℂ} (hspImpl : ∀ s : ℂ, s ≠ 0 → ‖sp s‖ = ‖s‖ ^ (e : ℝ))
    (hB : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(sp s * auxTerm s) ^ k * y (s ^ N)‖ ≤ B)
    (hmi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), a * ‖s‖ ^ m ≤ ‖auxTerm s‖) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖y t‖ * ‖t‖ ^ ((k : ℝ) * ((e : ℝ) / N + (m : ℝ) / N)) ≤ B / a ^ k := by
  refine pNeNatDegree hN ?_
  filter_upwards [hB, hmi, self_mem_nhdsWithin] with s hs hab hs0
  have hs0Impl : s ≠ 0 := hs0
  have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs0Impl
  rw [norm_pow, powIdentity_423 hq hN, le_div_iff₀ (by positivity)]
  calc ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * ‖s‖ ^ m) ^ k * a ^ k
      = ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * (a * ‖s‖ ^ m)) ^ k := by ring
    _ ≤ ‖y (s ^ N)‖ * (‖s‖ ^ (e : ℝ) * ‖auxTerm s‖) ^ k := by gcongr
    _ = ‖(sp s * auxTerm s) ^ k * y (s ^ N)‖ := by
        rw [norm_mul, norm_pow, norm_mul, hspImpl s hs0Impl]; ring
    _ ≤ B := hs

end hdiffHcont

theorem hdiffHcont : DetConditionCondition := by
  intro hE hVBImpl g n N e M M' hg hM hC
  obtain ⟨hN, r, hr, hdiff, hvalImpl, Φ, hcont, hiso⟩ := hM
  set μ : ℂ → ℂˣ := fun s => if h : s = 0 then 1 else Units.mk0 s h ^ e with hμ
  have hNatDegreeIdentity_14 : ∀ s : ℂ, s ≠ 0 → ‖((μ s : ℂˣ) : ℂ)‖ = ‖s‖ ^ (e : ℝ) := by
    intro s hs
    simp only [hμ, hs, ↓reduceDIte, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow,
      Real.rpow_intCast]
  have hC0Impl : M ((0 : ℂ) ^ N) = M 0 := by rw [zero_pow hN.ne']
  have valuationAlgebraMap_5 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ ‖s‖ < r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr)]
      with s hs hs'
    exact ⟨hs, by simpa using hs'⟩
  have hSubsemiringDepEqBy_3 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → (M (s ^ N)).subsemiringDep (M' s) (μ s) (Φ s) := by
    intro s hs hsr
    have := hiso (Units.mk0 s hs) hsr
    simpa [hμ, hs] using this
  have hdisc : FormsL2Norm.DifferentiableOnBallCondition_7 fun s => (M' s).toMvPolynomialPolynomialConstBallData :=
    ⟨r, hr, fun j w => hdiff (Sum.inl (j, w)), fun s hs => ⟨(hvalImpl s hs).1, (hvalImpl s hs).2.1⟩⟩
  have conjInProof_45 := fun j w => hE.tensorInProof g (fun s => (M (s ^ N)).toMvPolynomialPolynomialConstBallData)
    (fun s => (M' s).toMvPolynomialPolynomialConstBallData) μ j w hg hdisc (by
      filter_upwards [valuationAlgebraMap_5] with s hs
      have hf := (hC (s ^ N)).1.1
      refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_, Φ s, (hSubsemiringDepEqBy_3 s hs.1 hs.2).1⟩
      simp only [hC0Impl]; exact hf.2.2.2)
  obtain ⟨han, -⟩ := conjInProof_45 0 0
  obtain ⟨m, a, ha, b, hb, hab⟩ := hdiffHcont.normGt_5 han (by
    obtain ⟨B, hB⟩ := (conjInProof_45 0 0).2
    exact hB.mono fun s hs => hs.1)
  simp only [hC0Impl] at hab
  have hmi : ∀ᶠ s in 𝓝[≠] (0 : ℂ), a * ‖s‖ ^ m ≤ ‖adjugateEqPerm (M' s).toMvPolynomialPolynomialConstBallData (M 0).toMvPolynomialPolynomialConstBallData‖ := by
    filter_upwards [nhdsWithin_le_nhds hab] with s hs using hs.1
  have hHdiffIdentity_3 := fun i j => hVBImpl g n (fun s => M (s ^ N)) M' μ r i j hg hr hdiff hvalImpl (by
      filter_upwards [valuationAlgebraMap_5] with s hs
      refine ⟨?_, Φ s, hSubsemiringDepEqBy_3 s hs.1 hs.2⟩
      simp only [hC0Impl]; exact (hC _).1)
  have hMatrixGt : ∀ s, adjugateEqPerm (M' s).toMvPolynomialPolynomialConstBallData (M (s ^ N)).toMvPolynomialPolynomialConstBallData =
      adjugateEqPerm (M' s).toMvPolynomialPolynomialConstBallData (M 0).toMvPolynomialPolynomialConstBallData := by
    intro s; simp only [adjugateEqPerm, aIdentity, (hC (s ^ N)).1.1.2.2.2]
  have hpos : ∀ s, ∑ a, aIdentity (M (s ^ N)).toMvPolynomialPolynomialConstBallData a = ∑ a, aIdentity (M 0).toMvPolynomialPolynomialConstBallData a := by
    intro s; simp only [aIdentity, (hC (s ^ N)).1.1.2.2.2]
  refine ⟨(m : ℝ) / N, by positivity, fun p => ?_, ?_⟩
  · rcases p with ⟨j, w⟩ | ⟨i, j⟩
    · rcases lt_or_ge w 0 with hw | hw
      · refine ⟨0, Filter.Eventually.of_forall fun s => ?_⟩
        have h0 : (M s).evalIdentity_2 (Sum.inl (j, w)) = 0 := (hC s).1.1.2.1 j w hw
        rw [h0, norm_zero, zero_mul]
      · obtain ⟨w', rfl⟩ := Int.eq_ofNat_of_zero_le hw
        obtain ⟨-, B, hB⟩ := conjInProof_45 j w'
        have hw' : (CardCarrier.expBound (Sum.inl (j, (w' : ℤ)) : CardCarrier n)).toNat = w' := by
          simp [CardCarrier.expBound]
        refine ⟨B / a ^ w', ?_⟩
        rw [hw']
        refine hdiffHcont.injectiveEqAlgebraMap hN ha (y := fun t => (M t).evalIdentity_2 (Sum.inl (j, (w' : ℤ))))
          (sp := fun s => ((μ s : ℂˣ) : ℂ)) hNatDegreeIdentity_14 ?_ hmi
        filter_upwards [hB] with s hs
        simp only [hC0Impl] at hs
        exact hs.2
    · obtain ⟨B, hB⟩ := hHdiffIdentity_3 i j
      have hw' : (CardCarrier.expBound (Sum.inr (i, j) : CardCarrier n)).toNat = j := by
        simp [CardCarrier.expBound]
      refine ⟨B / a ^ j, ?_⟩
      rw [hw']
      refine hdiffHcont.injectiveEqAlgebraMap hN ha (y := fun t => (M t).evalIdentity_2 (Sum.inr (i, j)))
        (sp := fun s => ((μ s : ℂˣ) : ℂ)) hNatDegreeIdentity_14 ?_ hmi
      filter_upwards [hB] with s hs
      simp only [hC0Impl] at hs
      exact hs
  · obtain ⟨c, hc, hCLeH⟩ := hE.tensorInProof_3 g (fun s => (M' s).toMvPolynomialPolynomialConstBallData) hg hdisc
    refine ⟨c / b ^ 2, by positivity, hdiffHcont.pNeNatDegree hN ?_⟩
    obtain ⟨-, B, hB⟩ := conjInProof_45 0 0
    filter_upwards [hB, valuationAlgebraMap_5, nhdsWithin_le_nhds hab, nhdsWithin_le_nhds hCLeH]
      with s hs hs' hab' hAddIdentity_88 H hH
    simp only [hC0Impl] at hs
    have hq : 0 < ‖s‖ := norm_pos_iff.mpr hs'.1
    have hsr : s ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hs'.2
    have hf := (hC (s ^ N)).1.1
    have hiS := hSubsemiringDepEqBy_3 s hs'.1 hs'.2
    have hint' : IsIntegrallyClosed (M' s).ring := by
      have h1 := (hC (s ^ N)).2
      rw [← hiS.1.2]
      exact @IsIntegrallyClosed.of_equiv _ _ _ _
        ((Φ s).subalgebraMap (M (s ^ N)).ring).toRingEquiv h1
    obtain ⟨H', hHImpl⟩ := (hE.birationalInProof_5 g (M' s).toMvPolynomialPolynomialConstBallData (hvalImpl s hsr).2.1 hint').1
    have heq := (hE.birationalInProof_5 g (M (s ^ N)).toMvPolynomialPolynomialConstBallData hf.1 (hC _).2).2 (M' s).toMvPolynomialPolynomialConstBallData (μ s) (Φ s)
      H H' hf.2.1 (hvalImpl s hsr).2.1 hiS.1 hH hHImpl
    rw [hMatrixGt, hpos, hNatDegreeIdentity_14 s hs'.1] at heq
    have hc' := hAddIdentity_88 H' hHImpl
    have hmpos : 0 < ‖adjugateEqPerm (M' s).toMvPolynomialPolynomialConstBallData (M 0).toMvPolynomialPolynomialConstBallData‖ := norm_pos_iff.mpr hs.1
    have key := hdiffHcont.powIdentity_225 hq hN (∑ a, aIdentity (M 0).toMvPolynomialPolynomialConstBallData a) m e
    rw [norm_pow]
    set X := (‖s‖ ^ N) ^ (2 * (((∑ a, aIdentity (M 0).toMvPolynomialPolynomialConstBallData a : ℕ) : ℝ) * ((e : ℝ) / N)
      - (m : ℝ) / N))
    set Y := ‖s‖ ^ m
    set A2 := (‖s‖ ^ (e : ℝ)) ^ (2 * ∑ a, aIdentity (M 0).toMvPolynomialPolynomialConstBallData a)
    set auxTerm := ‖adjugateEqPerm (M' s).toMvPolynomialPolynomialConstBallData (M 0).toMvPolynomialPolynomialConstBallData‖
    have hA : A2 * c ≤ A2 * H'.det.re := mul_le_mul_of_nonneg_left hc' (by positivity)
    have hPowEqPowLePowLeft_12 : auxTerm ^ 2 ≤ (b * Y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab'.2 2
    have hb0Impl : b ≠ 0 := hb.ne'
    refine le_of_mul_le_mul_right ?_ (pow_pos hmpos 2)
    calc c / b ^ 2 * X * auxTerm ^ 2 ≤ c / b ^ 2 * X * (b * Y) ^ 2 := by gcongr
      _ = c * (X * Y ^ 2) := by field_simp
      _ = A2 * c := by rw [key]; ring
      _ ≤ A2 * H'.det.re := hA
      _ = H.det.re * auxTerm ^ 2 := heq.symm

end Arithmetic.MilnorWood.MarkedCurves.CardNatAbsCondition
