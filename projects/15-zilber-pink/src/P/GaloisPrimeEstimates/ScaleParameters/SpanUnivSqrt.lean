module
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.BoxTileEstimates.RationalApproximation.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace PairMemDomUpperData
variable (w : PairMemDomUpperData)

theorem spanUnivSqrt {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] [Nonempty σ] {S B e' r z : ℝ} {s : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a : σ → ℕ → ℝ → ℝ≥0}
    (unitInProof_2 : w.SrcCompatAevalIffTgtData sc.ω S sc.n s q B e') (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α))
    (hst : ∀ P ∈ sc.ω.S, ∀ α, MeasurableCondition sc.n (s P α)) (hs : ∀ P α m μ, s P α m μ ≤ 1) (hr : 0 ≤ r)
    (hd : ∀ P ∈ sc.ω.S, ∑ α, Cone.finrankZMod (P : ℕ) sc.n (s P α) (a α) ≤ r ^ 2)
    (hz : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ z)
    (hτ : sc.τ ≤ rankLeMinpoly S) (hS : 1 ≤ S) (hR : S ^ 3 ≤ sc.G) (hB : B ^ 2 ≤ sc.ω.Λ) (heImpl : e' ≤ 1)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T)
    (X : ∀ α, MixedSampleSpace → ZMod (q α)) (hX : IsUniformLocal (fun o α => X α o)) :
    w.IsHomogeneousSubalgebraCondition (w.spanUniv_2 J X) (S ^ 3) B
      (Real.sqrt (r ^ 2 + 10 ^ 4 * (Fintype.card σ : ℝ) ^ 2 * (e' + sc.e) * z)) := by
  classical
  set N : ℕ := Fintype.card σ
  have hNpos : 0 < N := Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have he0 : 0 < sc.e := sc.valuePos
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hEBound : sc.e ≤ 1 / sc.T := sc.addLeLog
  have he1 : sc.e ≤ 1 / 100 := hEBound.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left hEBound (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hG : 100 ≤ sc.G := hT.trans sc.maxBound
  have hMulBound_25 : 10 * (N : ℝ) ≤ sc.G := hN.trans sc.maxBound
  have hτ1 : sc.τ ≤ 1 := by
    have h := sc.hPowBound_2
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he0.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := h
      _ ≤ 1 := pow_le_one₀ h0 h1
  have hHyx_2 : ∀ α, IsUniformLocal (X α) := volumeIco hX
  obtain ⟨y, f, hy, rEqZero, hfm, hfy⟩ := unitInProof_2 X hX
  have he'0 : 0 ≤ e' :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (sc.ω.nonneg P) (rEqZero P)) hfm
  obtain ⟨hSpanUnivIdentity, hcomm⟩ := w.spanGtDist Finset.univ (N := N) le_rfl hNpos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (hHyx_2 α)) (fun α _ => (J α).approx _ (hHyx_2 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he0 (by linarith) (by positivity) rfl
    (logBound_53 hG he0 he1 hN1 hMulBound_25 sc.hPowBound)
  simp only [one_smul] at hSpanUnivIdentity hcomm
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have hz1Impl : 1 ≤ z := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.naturalInProof P₀ hP₀
    have differentiableOnEqExp : 1 ≤ Real.log (P₀ : ℕ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
    nlinarith [hz P₀ hP₀]
  set r₁ := min r (Real.sqrt (N * z)) with hr₁
  set η := (2 * e' + sc.e) + r₁ + N * sc.e + (20 * N * sc.e + sc.e / 4) with hη
  have hM1 := TotalDegreeRegularCondition.unfoldLeDivIffLe sc.ω rEqZero (K := 2 * e' + sc.e) (by linarith) hfm
  have hM2 := TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω Finset.univ (fun _ => sc.e) _
    (fun α _ => (J α).names (X α) (hHyx_2 α))
  have parInProof_21 : sc.ω.EvalGtNcardCondition (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4)
      fun P => dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P (w.spanUniv_2 J X)) ≤ η := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hM1 hM2) hcomm) le_rfl ?_
    rintro P hP ⟨⟨hfP, hCardEqStep⟩, hcP⟩
    have naturalInProof_35 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have hSumMemRange : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
      have h2 := (J α).hat
      linarith
    have hq0Impl : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h := hSumMemRange α
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ q α := by nlinarith [hq0Impl α, sc.valuePos_2]
      exact_mod_cast h'
    obtain ⟨E, squarefreeInProof_10, hValuePos_60⟩ := zModLePow_2 hX (m := (P : ℕ) ^ sc.n) hm
    have hPeriodicIdentity : ∀ α, eventProbability (fun o => E α o ≠ submoduleInProof_2 _ (lieLeNorm (X α)) o) ≤ sc.τ := fun α => by
      refine (hValuePos_60 α).trans ?_
      rw [div_le_iff₀ (hq0Impl α)]
      push_cast
      nlinarith [hSumMemRange α, sc.valuePos_2, hq0Impl α]
    have hZModIdentity_10 : SubmoduleCondition_2 (rankLeMinpoly S) E (fun α => lieLeNorm (X α)) := ⟨squarefreeInProof_10, fun α => (hPeriodicIdentity α).trans hτ⟩
    have hIs : ∀ α, ZModCondition_2 sc.τ (E α) (lieLeNorm (X α)) := fun α => ⟨volumeIco squarefreeInProof_10 α, hPeriodicIdentity α⟩
    have h1 : dist (w.A.reduceFiltration P y) (w.lNeCard P sc.n (s P) E) ≤ f P := hfy P hP E hZModIdentity_10
    have h2 : dist (w.lNeCard P sc.n (s P) E) (w.lNeCard P sc.n a E) ≤ r₁ := by
      have hsq := w.distEqCone_2 naturalInProof_35 (hst P hP) (fun α => (J α).of_applyInProof) squarefreeInProof_10
      have hdist : dist (w.lNeCard P sc.n (s P) E) (w.lNeCard P sc.n a E) =
          Real.sqrt (∑ α, Cone.finrankZMod (P : ℕ) sc.n (s P α) (a α)) := by
        rw [← hsq, Real.sqrt_sq dist_nonneg]
      rw [hdist]
      refine le_min ?_ ?_
      · calc Real.sqrt (∑ α, Cone.finrankZMod (P : ℕ) sc.n (s P α) (a α)) ≤ Real.sqrt (r ^ 2) :=
              Real.sqrt_le_sqrt (hd P hP)
          _ = r := Real.sqrt_sq hr
      · refine Real.sqrt_le_sqrt ?_
        calc ∑ α, Cone.finrankZMod (P : ℕ) sc.n (s P α) (a α) ≤ ∑ _α : σ, (sc.n * Real.log (P : ℕ) : ℝ) :=
              Finset.sum_le_sum fun α _ => Cone.coneLeLog_2 _ _ (hs P α) (J α).le_one
          _ = N * (sc.n * Real.log (P : ℕ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ N * z := mul_le_mul_of_nonneg_left (hz P hP) (by positivity)
    have h3 : dist (w.lNeCard P sc.n a E) (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y (X α))) ≤ N * sc.e := by
      calc dist (w.lNeCard P sc.n a E) (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y (X α)))
          ≤ ∑ α ∈ Finset.univ, dist (w.coneImpl P sc.n (a α) (E α)) (w.A.reduceFiltration P ((J α).Y (X α))) :=
            distBound_7 _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [dist_comm]; exact hCardEqStep α (Finset.mem_univ α) (E α) (hIs α)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : dist (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y (X α))) (w.A.reduceFiltration P (w.spanUniv_2 J X)) ≤
        20 * N * sc.e + sc.e / 4 := by
      rw [dist_comm]; exact hcP
    calc dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P (w.spanUniv_2 J X))
        ≤ dist (w.A.reduceFiltration P y) (w.lNeCard P sc.n (s P) E) + dist (w.lNeCard P sc.n (s P) E) (w.lNeCard P sc.n a E) +
            dist (w.lNeCard P sc.n a E) (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y (X α))) +
            dist (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y (X α))) (w.A.reduceFiltration P (w.spanUniv_2 J X)) := by
          linarith [dist_triangle4 (w.A.reduceFiltration P y) (w.lNeCard P sc.n (s P) E) (w.lNeCard P sc.n a E)
            (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y (X α))),
            dist_triangle (w.A.reduceFiltration P y) (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J α).Y (X α)))
              (w.A.reduceFiltration P (w.spanUniv_2 J X))]
      _ ≤ η := by rw [hη]; linarith
  have hSumEqSumConst : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hExpBound_9 : e' / (2 * e' + sc.e) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hValuationIdentity := logBound_102 hG he0 he1 hN1 hMulBound_25 sc.hPowBound hB
  have hε : (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4) +
      (B + (N * sc.G + 2000 * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e)) +
        2000 * (2 * (N * (sc.G + 2)) + 1) * (2 * (2 * (N * (sc.G + 2)) + 1) / (sc.e / 64))) /
        (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) * sc.ω.Λ) < 1 := by
    rw [hSumEqSumConst]; linarith
  have hx : w.IsHomogeneousSubalgebraCondition y (S ^ 3) B 0 := ⟨y, hy, by simp⟩
  have frameInProof_2 : S ^ 3 + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by nlinarith
  have hPowIdentity_53 : 2 * (N * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) := by positivity
  have key := w.distLeSqrt hx hSpanUnivIdentity (by positivity) frameInProof_2 hPowIdentity_53 hK sc.ω parInProof_21 hε
  have hSqrt_2 : Real.sqrt (8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)))) =
      sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1))) = (sc.e / 8) ^ 2 by
      field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hSqrt_2] at key
  have hLeMinIdentity_2 : 0 ≤ r₁ := le_min hr (Real.sqrt_nonneg _)
  refine ⟨y, hy, ?_⟩
  calc dist y (w.spanUniv_2 J X) ≤ r₁ + (2 * e' + 63 * N * sc.e) := by
        have hk : dist y (w.spanUniv_2 J X) ≤ η + 2 * (0 + 20 * N * sc.e + 4 * (sc.e / 64)) + sc.e / 8 := key
        rw [hη] at hk
        have hMulEqLeMulOfOneLeLeft_5 : sc.e ≤ N * sc.e := by nlinarith
        linarith
    _ ≤ Real.sqrt (r ^ 2 + 10 ^ 4 * (N : ℝ) ^ 2 * (e' + sc.e) * z) :=
        addLeSqrt hLeMinIdentity_2 (min_le_left _ _) (min_le_right _ _) hN1 hz1Impl he0 he1 hNe he'0 heImpl

end PairMemDomUpperData

end ZeroFreeHalfPlane
