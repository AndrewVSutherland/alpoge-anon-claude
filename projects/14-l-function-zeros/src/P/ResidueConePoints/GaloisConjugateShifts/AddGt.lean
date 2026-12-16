module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.OneDivLeOneDivOfLeSqrtLog
public import P.GaloisPrimeEstimates.PrimeFamilies.LamMatrix
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ScaleParameters.MeasurableConditionSmul
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.ResidueConePoints.ProjectiveLinePoints.HPHcomm
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LeadCarrier

theorem zModLePow_3 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → MixedSampleSpace → ZMod (q α)} (hX : IsUniformLocal fun o α => X α o) (P : Nat.Primes) (n : ℕ) {τ : ℝ}
    (hτ : τ ≤ 1) (hq : ∀ α, ((P : ℕ) : ℝ) ^ n ≤ τ * q α) :
    ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), IsUniformLocal (fun o α => E α o) ∧
      ∀ α, eventProbability (fun o => E α o ≠ submoduleInProof_2 ((P : ℕ) ^ n) (lieLeNorm (X α)) o) ≤ τ := by
  obtain ⟨idealInProof_10, hIX⟩ := hX.1
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have hmqImpl : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have hq0Impl : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
    have h1 : τ * q α ≤ q α := by nlinarith
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := (hq α).trans h1
    exact_mod_cast this
  obtain ⟨E, Q, hGt_9, -, hpr⟩ := ZeroFreeHalfPlane.expIdentityLePow hX (Z := fun _ : MixedSampleSpace => ()) ⟨∅, fun _ _ _ => rfl⟩
    (indepInProof hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)) hmqImpl
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Fin (q α / (P : ℕ) ^ n)) ≃
      ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Fin (q α / (P : ℕ) ^ n)) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : IsUniformLocal (pairVariables (fun o α => E α o) (fun o α => Q α o)) := ExportDependsOnTheory.submoduleIndep hGt_9 e
  refine ⟨E, ExportDependsOnTheory.submoduleSubmoduleHA hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ submoduleInProof_2 ((P : ℕ) ^ n) (lieLeNorm (X α)) o} ⊆
      {o | lieLeNorm (X α) o ≠ lieLeNorm (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)} := by
    intro o ho heq
    apply ho
    simp only [submoduleInProof_2]
    rw [heq]
    simp only [ArithmeticProofFramework.ResidueGeometry.lieLeNorm, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  have hq0Impl : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  calc eventProbability (fun o => E α o ≠ submoduleInProof_2 ((P : ℕ) ^ n) (lieLeNorm (X α)) o)
      ≤ eventProbability (fun o => lieLeNorm (X α) o ≠ lieLeNorm (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)) :=
        measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ τ := by
      rw [div_le_iff₀ hq0Impl]
      push_cast
      exact hq α

theorem rangeLeAdd {N G e Λ : ℝ} (hN : 1 ≤ N) (hMulBound_25 : N ≤ G) (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1)
    (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) / e ^ 3
      ≤ Λ := by
  set S := N * (G + 2) with hS
  have hS0 : 0 < S := by positivity
  have frameInProof_2 : 3 ≤ S := by nlinarith
  have hS2 : S ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right hMulBound_25 (by linarith)
    nlinarith
  have hx : 0 < 2 * S / e := by positivity
  have hL0Impl : 0 ≤ Real.log (2 * S / e) := Real.log_nonneg (by rw [le_div_iff₀ he]; nlinarith)
  have hL : Real.log (2 * S / e) ≤ 4 * G ^ 2 / e := by
    have h1 : Real.log (2 * S / e) ≤ 2 * S / e := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) he.le)
  have hPowBound_4 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (by linarith) hMulBound_25 3
  have hG0Impl : 0 ≤ G := by linarith
  have mvPolynomialInProof_45 : G ^ 2 ≤ G ^ 5 / e := by
    have h1 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact h1.trans (le_div_self (by positivity) he he1)
  have hH : N * G + 2000 * N * S * Real.log (2 * S / e) ≤ 16001 * (G ^ 5 / e) := by
    have h1 : N * G ≤ G ^ 2 := by nlinarith
    have h2 : 2000 * N * S * Real.log (2 * S / e) ≤ 2000 * G * (2 * G ^ 2) * (4 * G ^ 2 / e) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hMulBound_25 (by norm_num)) hS2 hS0.le (by positivity)) hL hL0Impl
        (by positivity)
    have h3 : 2000 * G * (2 * G ^ 2) * (4 * G ^ 2 / e) = 16000 * (G ^ 5 / e) := by ring
    linarith
  have hH0 : 0 ≤ N * G + 2000 * N * S * Real.log (2 * S / e) := by positivity
  have hP : 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) ≤
      8 * (2 * G ^ 2) * G ^ 3 * (16001 * (G ^ 5 / e)) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hS2 (by norm_num)) hPowBound_4 (by positivity) (by positivity)) hH
      hH0 (by positivity)
  have hPowEqLeTrans_13 : (256016 : ℝ) ≤ G ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 10)
  have hE2Nonneg : e ^ 20 ≤ e ^ 4 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  refine le_trans ?_ hΛ
  calc 8 * S * N ^ 3 * (N * G + 2000 * N * S * Real.log (2 * S / e)) / e ^ 3
      ≤ 8 * (2 * G ^ 2) * G ^ 3 * (16001 * (G ^ 5 / e)) / e ^ 3 :=
        div_le_div_of_nonneg_right hP (by positivity)
    _ = 256016 * G ^ 10 / e ^ 4 := by field_simp; ring
    _ ≤ (G / e) ^ 20 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 256016 * G ^ 10 * e ^ 20 ≤ 256016 * G ^ 10 * e ^ 4 :=
            mul_le_mul_of_nonneg_left hE2Nonneg (by positivity)
        _ ≤ G ^ 10 * G ^ 10 * e ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPowEqLeTrans_13 (by positivity)) (by positivity)
        _ = G ^ 20 * e ^ 4 := by ring

theorem sqrtBound_6 {S : ℝ} (hS : 100 ≤ S) (j k : ℕ) (hjk : j + 5 ≤ k) : 22 * S * S⁻¹ ^ k ≤ S⁻¹ ^ j := by
  have hS0 : 0 < S := by linarith
  have hu0 : 0 < S⁻¹ := inv_pos.2 hS0
  have hu : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  obtain ⟨t, rfl⟩ : ∃ t, k = j + 4 + 1 + t := ⟨k - (j + 5), by omega⟩
  have factInProof_2 : S * S⁻¹ = 1 := mul_inv_cancel₀ hS0.ne'
  have h4 : S⁻¹ ^ 4 ≤ 100⁻¹ ^ 4 := pow_le_pow_left₀ hu0.le hu 4
  have ht : S⁻¹ ^ t ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have hj : 0 ≤ S⁻¹ ^ j := by positivity
  have e1 : 22 * S * S⁻¹ ^ (j + 4 + 1 + t) = 22 * (S * S⁻¹) * S⁻¹ ^ j * S⁻¹ ^ 4 * S⁻¹ ^ t := by ring
  rw [e1, factInProof_2]
  have hLogIdentity_13 : 22 * S⁻¹ ^ 4 ≤ 1 := by nlinarith
  calc 22 * 1 * S⁻¹ ^ j * S⁻¹ ^ 4 * S⁻¹ ^ t ≤ 22 * 1 * S⁻¹ ^ j * S⁻¹ ^ 4 * 1 := by gcongr
    _ = S⁻¹ ^ j * (22 * S⁻¹ ^ 4) := by ring
    _ ≤ S⁻¹ ^ j * 1 := mul_le_mul_of_nonneg_left hLogIdentity_13 hj
    _ = S⁻¹ ^ j := mul_one _

end LeadCarrier

theorem addGt_105 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData sc.ω S G) (hST : S ≤ sc.T)
    (hPowBound_106 : sc.e ≤ S⁻¹ ^ 14) (hLe_101 : sc.τ ≤ rankLeMinpoly S) {σ : Type} [Fintype σ]
    [DecidableEq σ] [Nonempty σ] {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : MatrixPosCardBitsData sc.ω S sc.n q)
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition sc.ω S sc.n fun _ => a) (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α))
    {R D ε : ℝ} (hR : R ≤ S ^ 7) (hD : D ≤ G) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (h : w.GenusTailGtCondition J R D ε)
    {c₀ : ℝ≥0} (hc₀ : (c₀ : ℝ) = (Fintype.card σ : ℝ) ^ (-(1 / 2 : ℝ))) :
    w.SrcCompatAevalIffTgtData sc.ω S sc.n (fun _ α => c₀ • a α) q (c₀ * D) (ε + 1 / S) := by
  classical
  intro X hX
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hNS : (Fintype.card σ : ℝ) ≤ S := ha.2.1
  have hN1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have hep := sc.valuePos
  have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 := sc.hPowBound_2.trans
    (pow_le_one₀ (div_nonneg hep.le (by linarith)) ((div_le_self hep.le (by linarith)).trans he1))
  have hLe_55 : sc.τ ≤ 4 * rankLeMinpoly S := by
    have : 0 ≤ ZeroFreeHalfPlane.rankLeMinpoly S := by unfold ZeroFreeHalfPlane.rankLeMinpoly; positivity
    linarith
  have hHyx_2 : ∀ α, IsUniformLocal (X α) := ZeroFreeHalfPlane.volumeIco hX
  have hPowerSeriesDistinct_2 : (0 : ℝ) ≤ c₀ := c₀.2
  have hByIdentity_38 : (c₀ : ℝ) ≤ 1 := by
    rw [hc₀]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hSqrtIdentity_21 : (c₀ : ℝ) * Real.sqrt (Fintype.card σ) = 1 := by
    rw [hc₀, Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]; norm_num
  obtain ⟨y, hy, hyx⟩ := h X hX
  have hyr : IsRat w.d (c₀ • y) (c₀ * R) (c₀ * D) := hy.smul w.bGt c₀
  have hst : MeasurableConditionCardCondition sc.ω S sc.n fun (_ : Nat.Primes) α => c₀ • a α := by
    refine ⟨fun P _ => ⟨fun α => (J α).of_applyInProof.smul c₀, fun α m μ => ?_⟩, ha.2.1, ha.2.2⟩
    have h1 : ((a α m μ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast (J α).le_one m μ
    have h2 : (0 : ℝ) ≤ a α m μ := (a α m μ).2
    show ((c₀ * a α m μ : ℝ≥0) : ℝ) ≤ S
    push_cast
    nlinarith
  have ht := ZeroFreeHalfPlane.lamMatrix (by linarith) hst hq hX
  have hex : ∀ P : Nat.Primes, ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), P ∈ sc.ω.S →
      IsUniformLocal (fun o α => E α o) ∧ ∀ α, eventProbability (fun o => E α o ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm (X α)) o) ≤ sc.τ := by
    intro P
    by_cases hP : P ∈ sc.ω.S
    · have hPY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
      have hq' : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α := by
        intro α
        have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) hPY _
        have h2 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h1
        have h3 := (J α).hat
        linarith
      obtain ⟨E, hE1, hE2Impl⟩ := LeadCarrier.zModLePow_3 hX P sc.n hτ1 hq'
      exact ⟨E, fun _ => ⟨hE1, hE2Impl⟩⟩
    · exact ⟨fun _ _ => 0, fun h' => absurd h' hP⟩
  choose E hE using hex
  have hOrderOfEqP := (w.spanGtDist Finset.univ (le_of_eq Finset.card_univ) Fintype.card_pos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (fun α _ => (J α).mean _ (hHyx_2 α))
    (fun α _ => (J α).approx _ (hHyx_2 α)) (fun _ _ => le_rfl) (by linarith) (by linarith) hep he1 hep rfl
    (LeadCarrier.rangeLeAdd hN1 (by linarith) (by linarith) hep he1 sc.hPowBound)).2
  simp only [one_smul] at hOrderOfEqP
  have hCardEqStep := TotalDegreeRegularCondition.inductionOnEmptyMem (ω := sc.ω) Finset.univ (fun _ => sc.e)
    (fun α P => ∀ E' : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E' (lieLeNorm (X α)) →
      dist (w.A.reduceFiltration P ((J α).Y (X α))) (w.coneImpl P sc.n (a α) E') ≤ sc.e)
    fun α _ => (J α).names (X α) (hHyx_2 α)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hCardEqStep
  have hRS : (c₀ : ℝ) * R ≤ S ^ 7 := by
    rcases le_total 0 R with hR0Impl | hR0Impl
    · calc (c₀ : ℝ) * R ≤ 1 * R := mul_le_mul_of_nonneg_right hByIdentity_38 hR0Impl
        _ = R := one_mul R
        _ ≤ S ^ 7 := hR
    · have h1 : (c₀ : ℝ) * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hPowerSeriesDistinct_2 hR0Impl
      have h2 : (0 : ℝ) ≤ S ^ 7 := by positivity
      linarith
  have memComplSingletonIff_2 : (Fintype.card σ + 1 : ℝ) * sc.e ≤ 22 * S * S⁻¹ ^ 14 :=
    mul_le_mul (by linarith) hPowBound_106 hep.le (by positivity)
  have hCardIdentity_126 : (21 * Fintype.card σ + 1 : ℝ) * sc.e ≤ 22 * S * S⁻¹ ^ 14 :=
    mul_le_mul (by linarith) hPowBound_106 hep.le (by positivity)
  have hSmoothHypersurfacesEqIdx : (Fintype.card σ : ℝ) * sc.e + sc.e ≤ S⁻¹ ^ 9 := by
    have h1 := LeadCarrier.sqrtBound_6 hS 9 14 (by norm_num)
    have e1 : (Fintype.card σ + 1 : ℝ) * sc.e = Fintype.card σ * sc.e + sc.e := by ring
    linarith
  have finsuppSingle_53 : 20 * (Fintype.card σ : ℝ) * sc.e + sc.e + Fintype.card σ * sc.e ≤ S⁻¹ ^ 2 := by
    have h1 := LeadCarrier.sqrtBound_6 hS 2 14 (by norm_num)
    have e1 : (21 * Fintype.card σ + 1 : ℝ) * sc.e = 20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e := by
      ring
    linarith
  refine w.oneDivLeOneDivOfLeSqrtLog hreg ht hyr hRS E (fun P hP => ⟨(hE P hP).1, fun α => ((hE P hP).2 α).trans hLe_55⟩)
    (g := fun _ => ε) (fun _ => hε) (e := ε) (by linarith) (TotalDegreeRegularCondition.sumLeB_3 (ω := sc.ω) fun _ _ => le_rfl) ?_
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := sc.ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) hCardEqStep hOrderOfEqP) hSmoothHypersurfacesEqIdx ?_
  rintro P hP ⟨hn, hm⟩
  have numInProof_6 := hE P hP
  have hHyx := ZeroFreeHalfPlane.evalAddMonoidHomZMod numInProof_6.1
  have hyx' : dist y (boxSum Finset.univ fun α => (J α).Y (X α)) ≤ ε * Real.sqrt (Fintype.card σ) := hyx
  have hsum : dist (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y (X α)))
      (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E P α)) ≤ Fintype.card σ * sc.e := by
    refine (distBound_7 _ _ _).trans ?_
    calc ∑ α, dist (w.A.reduceFiltration P ((J α).Y (X α))) (w.coneImpl P sc.n (a α) (E P α)) ≤ ∑ _α : σ, sc.e :=
          Finset.sum_le_sum fun α _ => hn α (Finset.mem_univ _) (E P α) ⟨hHyx α, numInProof_6.2 α⟩
      _ = Fintype.card σ * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hkeyImpl : dist (w.A.reduceFiltration P y) (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E P α)) ≤
      ε * Real.sqrt (Fintype.card σ) + (20 * Fintype.card σ * sc.e + sc.e) + Fintype.card σ * sc.e :=
    (dist_triangle4 _ (w.A.reduceFiltration P (boxSum Finset.univ fun α => (J α).Y (X α)))
      (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y (X α))) _).trans
      (add_le_add (add_le_add ((ArithmeticProofFramework.ResidueGeometry.distBound_3 P y _).trans hyx') hm) hsum)
  have prodMulDistribHprod : w.lNeCard P sc.n (fun α => c₀ • a α) (E P) =
      c₀ • boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E P α) := by
    unfold ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard
    rw [spanIdentity_65]
    congr 1
    funext α
    exact w.coneIdentity_14 P (J α).of_applyInProof c₀ (hHyx α)
  show dist (w.A.reduceFiltration P (c₀ • y)) (w.lNeCard P sc.n (fun α => c₀ • a α) (E P)) ≤ ε + S⁻¹ ^ 2
  rw [ArithmeticProofFramework.ArithmeticGaussianGeometry.resIdentity, prodMulDistribHprod, ArithmeticProofFramework.RadialMetricAction.distIdentity]
  have hAevalGtElim : 0 ≤ 20 * (Fintype.card σ : ℝ) * sc.e + sc.e + Fintype.card σ * sc.e := by positivity
  have hCardBound_26 : (c₀ : ℝ) * (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e) ≤
      20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e := mul_le_of_le_one_left hAevalGtElim hByIdentity_38
  calc (c₀ : ℝ) * dist (w.A.reduceFiltration P y) (boxSum Finset.univ fun α => w.coneImpl P sc.n (a α) (E P α))
      ≤ c₀ * (ε * Real.sqrt (Fintype.card σ) + (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e)) := by
        refine mul_le_mul_of_nonneg_left ?_ hPowerSeriesDistinct_2
        linarith
    _ = ε * (c₀ * Real.sqrt (Fintype.card σ)) +
          c₀ * (20 * Fintype.card σ * sc.e + sc.e + Fintype.card σ * sc.e) := by ring
    _ ≤ ε + S⁻¹ ^ 2 := by rw [hSqrtIdentity_21]; linarith

end ArtinLSeries.GaloisConjugateShifts
