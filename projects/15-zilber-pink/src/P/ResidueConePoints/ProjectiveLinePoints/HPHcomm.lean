module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

theorem spanIdentity_65 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type} (c : ℝ≥0) (s : Finset ι)
    (u : ι → X) : c • boxSum s u = boxSum s fun i => c • u i := by
  unfold boxSum
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, boxIdentity, ih]

namespace PairMemDomUpperData
variable (w : PairMemDomUpperData)

theorem spanEqSum_4 {ι : Type} (s : Finset ι) (u : ι → w.A.M.F) :
    (boxSum s u).firstMoment = ∑ i ∈ s, (u i).firstMoment := by
  have key : ∀ l : List w.A.M.F, (l.foldr (· ⊞₂ ·) 0).firstMoment = (l.map L2Filtration.firstMoment).sum := by
    intro l
    induction l with
    | nil => simpa using L2Filtration.valueEqZero_6
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, L2Filtration.addIdentity, ih]
  unfold boxSum
  rw [key, List.map_map, Finset.sum_map_toList]
  rfl

theorem coneIdentity_14 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (c : ℝ≥0)
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    w.coneImpl P n (fun m μ => c * a m μ) E = c • w.coneImpl P n a E := by
  unfold PairMemDomUpperData.coneImpl
  split_ifs with h7
  · rw [show (fun m μ => c * a m μ) = c • a from rfl, Cone.matrixMatrixMembershipMem (w.sys P h7) ha c hE, Core.isometryDistEqEq]
  · exact (RadialMetricAction.valueEqZero_10 c).symm

theorem subringInProof_7.smul {σ : Type} [Fintype σ] [DecidableEq σ] {ω : TotalDegreeRegularCondition} {n : ℕ} {ε e τ : ℝ}
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, MeasurableCondition n (a α)) {V : σ → MixedSampleSpace → ℤ} {x : w.A.M.F}
    (h : w.subringInProof_7 ω n ε e τ a V x) (c : ℝ≥0) :
    w.subringInProof_7 ω n ε (c * e) τ (fun α m μ => c * a α m μ) V (c • x) := by
  unfold PairMemDomUpperData.subringInProof_7 at h ⊢
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ h le_rfl fun P _ hP E hE hτ => ?_
  have hP' := hP E hE hτ
  have hHyx : ∀ α, IsUniformLocal (E α) := (iffCardSubmoduleIndep.1 hE).1
  unfold PairMemDomUpperData.lNeCard at hP' ⊢
  have prodMulDistribHprod : (boxSum Finset.univ fun α => w.coneImpl P n (fun m μ => c * a α m μ) (E α)) =
      c • boxSum Finset.univ fun α => w.coneImpl P n (a α) (E α) := by
    rw [spanIdentity_65]
    congr 1
    funext α
    exact w.coneIdentity_14 P (ha α) c (hHyx α)
  rw [ArithmeticGaussianGeometry.resIdentity, prodMulDistribHprod, RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left hP' c.2

theorem spanEqIsRat {σ : Type} [Fintype σ] [DecidableEq σ] {ω : TotalDegreeRegularCondition} {n : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ} (J : ∀ α, w.NeZeroSubmoduleZModDigitsData ω (q α) n (a α) R B e τ ε) (ha : ∀ α, MeasurableCondition n (a α))
    (U : ∀ α, MixedSampleSpace → ZMod (q α)) (hU : ∀ α, IsUniformLocal (U α)) (c : σ → ℝ≥0) (hc : ∀ α, c α ≤ 1) {N : ℕ} (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hΛ : 8 * (N * (R + 2)) * N ^ 3 * (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) /
      δ ^ 3 ≤ ω.Λ) :
    (boxSum Finset.univ fun α => c α • (J α).Y (U α)).firstMoment = 0 ∧
    (∃ y, IsRat w.d y (2 * (N * (R + 2))) (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (boxSum Finset.univ fun α => c α • (J α).Y (U α)) ≤ 20 * N * e ∧
      w.subringInProof_7 ω n (N * ε + δ) (41 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => lieLeNorm (U α)) y) ∧
    w.subringInProof_7 ω n (N * ε + δ) (21 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => lieLeNorm (U α)) (boxSum Finset.univ fun α => c α • (J α).Y (U α)) := by
  have hs : (Finset.univ : Finset σ).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.spanGtDist Finset.univ hs hN1 (fun α => (J α).Y (U α)) c ω
    (fun α _ => (J α).mean (U α) (hU α)) (fun α _ => (J α).approx (U α) (hU α)) (fun α _ => hc α)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card σ : ℝ) ≤ N := by exact_mod_cast hN
  have spanUniv_33 : (boxSum Finset.univ fun α => c α • (J α).Y (U α)).firstMoment = 0 := by
    rw [w.spanEqSum_4]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [L2Filtration.mulIdentity_2, (J α).mean (U α) (hU α), mul_zero]
  have hCardEqStep := ω.inductionOnEmptyMem Finset.univ (fun _ => ε)
    (fun α P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n), ZModCondition_2 τ E (lieLeNorm (U α)) →
      dist (w.A.reduceFiltration P ((J α).Y (U α))) (w.coneImpl P n (a α) E) ≤ e)
    (fun α _ => (J α).names (U α) (hU α))
  have hSmoothHypersurfacesEqIdx : ∑ _α : σ, ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hε
    linarith
  have hEvalGtInl : w.subringInProof_7 ω n (N * ε + δ) (21 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => lieLeNorm (U α))
      (boxSum Finset.univ fun α => c α • (J α).Y (U α)) := by
    unfold PairMemDomUpperData.subringInProof_7
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt _ hCardEqStep hcomm) hSmoothHypersurfacesEqIdx fun P _ hP E hE hτ => ?_
    obtain ⟨hn, hc'⟩ := hP
    have hHyx : ∀ α, IsUniformLocal (E α) := (iffCardSubmoduleIndep.1 hE).1
    unfold PairMemDomUpperData.lNeCard
    have htermImpl : ∀ α, dist (c α • w.A.reduceFiltration P ((J α).Y (U α)))
        (w.coneImpl P n (fun m μ => c α * a α m μ) (E α)) ≤ e := by
      intro α
      rw [w.coneIdentity_14 P (ha α) (c α) (hHyx α), RadialMetricAction.distIdentity]
      have h1 := hn α (Finset.mem_univ α) (E α) ⟨hHyx α, hτ α⟩
      have h2 : (c α : ℝ) ≤ 1 := by exact_mod_cast hc α
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ α, dist (c α • w.A.reduceFiltration P ((J α).Y (U α)))
        (w.coneImpl P n (fun m μ => c α * a α m μ) (E α)) ≤ N * e := by
      calc _ ≤ ∑ _α : σ, e := Finset.sum_le_sum fun α _ => htermImpl α
        _ = Fintype.card σ * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.A.reduceFiltration P (boxSum Finset.univ fun α => c α • (J α).Y (U α)))
          (boxSum Finset.univ fun α => w.coneImpl P n (fun m μ => c α * a α m μ) (E α))
        ≤ dist (w.A.reduceFiltration P (boxSum Finset.univ fun α => c α • (J α).Y (U α)))
            (boxSum Finset.univ fun α => c α • w.A.reduceFiltration P ((J α).Y (U α))) +
          dist (boxSum Finset.univ fun α => c α • w.A.reduceFiltration P ((J α).Y (U α)))
            (boxSum Finset.univ fun α => w.coneImpl P n (fun m μ => c α * a α m μ) (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((distBound_7 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨spanUniv_33, ?_, hEvalGtInl⟩
  obtain ⟨y, hy, distInProof_13⟩ := happ
  refine ⟨y, hy, distInProof_13, ?_⟩
  unfold PairMemDomUpperData.subringInProof_7 at hEvalGtInl ⊢
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hEvalGtInl le_rfl fun P _ hP E hE hτ => ?_
  calc dist (w.A.reduceFiltration P y) (w.lNeCard P n (fun α m μ => c α * a α m μ) E)
      ≤ dist (w.A.reduceFiltration P y) (w.A.reduceFiltration P (boxSum Finset.univ fun α => c α • (J α).Y (U α))) +
        dist (w.A.reduceFiltration P (boxSum Finset.univ fun α => c α • (J α).Y (U α)))
          (w.lNeCard P n (fun α m μ => c α * a α m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) :=
        add_le_add ((ArithmeticProofFramework.ResidueGeometry.distBound_3 P _ _).trans distInProof_13) (hP E hE hτ)
    _ = 41 * N * e + δ := by ring

theorem spanGt_4 {σ : Type} [Fintype σ] [DecidableEq σ] (sc : UltrafilterTendstoAtTopRepData) {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ} (J : ∀ α, w.NeZeroSubmoduleZModDigitsData sc.ω (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, MeasurableCondition sc.n (a α))
    (U : ∀ α, MixedSampleSpace → ZMod (q α)) (hU : ∀ α, IsUniformLocal (U α)) (c : σ → ℝ≥0) (hc : ∀ α, c α ≤ 1) {N : ℕ} (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hΛ : 8 * (N * (R + 2)) * N ^ 3 * (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) /
      δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (hSmoothHypersurfacesEqIdx : N * ε + δ ≤ 1 / 10) (hErrBound : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (branchInProof_26 : N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.SubmoduleZModCondition sc (fun α m μ => c α * a α m μ) (fun α => lieLeNorm (U α)) (boxSum Finset.univ fun α => c α • (J α).Y (U α)) := by
  obtain ⟨spanUniv_33, ⟨y, hy, distInProof_13, _⟩, hEvalGtInl⟩ :=
    w.spanEqIsRat J ha U hU c hc hN hN1 hR hB he he1 hε hδ hΛ
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg inlInr he.le
  unfold PairMemDomUpperData.SubmoduleZModCondition
  refine ⟨spanUniv_33, ⟨y, hy.mono hG branchInProof_26, by linarith⟩, ?_⟩
  unfold PairMemDomUpperData.subringInProof_7 at hEvalGtInl
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hEvalGtInl hSmoothHypersurfacesEqIdx fun P _ hP E hE hCardLeG_2 => ?_
  unfold PairMemDomUpperData.lNeCard at hP
  exact (hP E hE fun α => (hCardLeG_2 α).trans hτ).trans (by linarith)

end PairMemDomUpperData

end ZeroFreeHalfPlane
