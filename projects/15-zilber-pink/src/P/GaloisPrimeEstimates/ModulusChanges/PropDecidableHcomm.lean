module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

private theorem spanIdentity_120 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type} (c : ℝ≥0)
    (s : Finset ι) (u : ι → X) : c • boxSum s u = boxSum s fun i => c • u i := by
  unfold boxSum
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, boxIdentity, ih]

private theorem coneIdentity_59 (finsuppStrictBound : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : MeasurableCondition n a) (c : ℝ≥0) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    finsuppStrictBound.coneImpl P n (fun m μ => c * a m μ) E = c • finsuppStrictBound.coneImpl P n a E := by
  unfold ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl
  split_ifs with h7
  · rw [show (fun m μ => c * a m μ) = c • a from rfl, ZeroFreeHalfPlane.Cone.matrixMatrixMembershipMem (finsuppStrictBound.sys P h7) ha c hE, Core.isometryDistEqEq]
  · exact (RadialMetricAction.valueEqZero_10 c).symm

private theorem measurableConditionGtMul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (c : ℝ≥0) :
    MeasurableCondition n fun m μ => c * a m μ := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun m => (hm m).const_mul c, ⟨c * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) c.2⟩,
    fun m μ => mul_le_mul_of_nonneg_left (hmono m μ) c.2, fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

private theorem measurableCondition_48 (n : ℕ) : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem spanEqSum_4 {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) :
    (boxSum s u).firstMoment = ∑ i ∈ s, (u i).firstMoment := by
  have key : ∀ l : List w.W.M.F, (l.foldr (· ⊞₂ ·) 0).firstMoment = (l.map L2Filtration.firstMoment).sum := by
    intro l
    induction l with
    | nil => simpa using L2Filtration.valueEqZero_6
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, L2Filtration.addIdentity, ih]
  unfold boxSum
  rw [key, List.map_map, Finset.sum_map_toList]
  rfl

theorem subringInProof_7.smul {ν : Type} [Fintype ν] [DecidableEq ν] {ω : TotalDegreeRegularCondition} {n : ℕ} {ε e τ : ℝ}
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, MeasurableCondition n (a i)) {V : ν → MixedSampleSpace → 𝓞 L} {x : w.W.M.F}
    (h : w.subringInProof_7 ω n ε e τ a V x) (c : ℝ≥0) :
    w.subringInProof_7 ω n ε (c * e) τ (fun i m μ => c * a i m μ) V (c • x) := by
  classical
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  unfold PairMemDomUpperData.subringInProof_7 at h ⊢
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ h le_rfl fun P _ hP E hE => ?_
  have hP' := hP E hE
  have hHyx : ∀ i, IsUniformLocal (E i) := (iffCardSubmoduleIndep.1 hE.1).1
  unfold ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard at hP' ⊢
  have prodMulDistribHprod : (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P n (fun m μ => c * a i m μ) (E i)) =
      c • boxSum Finset.univ fun i => w.derivationInProof.coneImpl P n (a i) (E i) := by
    rw [spanIdentity_120]
    congr 1
    funext i
    exact coneIdentity_59 w.derivationInProof P (ha i) c (hHyx i)
  rw [w.polynomialIdentityEqResidue, prodMulDistribHprod]
  erw [RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left hP' c.2

theorem spanEqIsRat {ν : Type} [Fintype ν] [DecidableEq ν] {ω : TotalDegreeRegularCondition} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData ω i.2 (q i.1) n (a i) R B e τ ε) (ha : ∀ i, MeasurableCondition n (a i))
    (U : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (hU : ∀ α, IsUniformLocal (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.subalgebraInProof ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.algebraMapInProof * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (boxSum Finset.univ fun i => c i • (J i).Y (U i.1)).firstMoment = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.algebraMapInProof * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (boxSum Finset.univ fun i => c i • (J i).Y (U i.1)) ≤ 20 * N * e ∧
      w.subringInProof_7 ω n (N * ε + δ) (41 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.submoduleInProof_5 1 (U α)) y) ∧
    w.subringInProof_7 ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.submoduleInProof_5 1 (U α))
      (boxSum Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  have hs : (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.spanGtDist Finset.univ hs hN1 (fun i => (J i).Y (U i.1)) c ω hω
    (fun i _ => PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eNNRealLeBall w (J i) (hU i.1)) (fun i _ => (J i).approx (U i.1) (hU i.1)) (fun i _ => hc i)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card (ν × (L ≃ₐ[ℚ] L)) : ℝ) ≤ N := by exact_mod_cast hN
  have spanUniv_33 : (boxSum Finset.univ fun i => c i • (J i).Y (U i.1)).firstMoment = 0 := by
    rw [w.spanEqSum_4]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [L2Filtration.mulIdentity_2, PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eNNRealLeBall w (J i) (hU i.1), mul_zero]
  have hn0Impl : ∀ i ∈ (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))), ω.EvalGtNcardCondition ε fun P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.DigitsCondition P n τ E (fun o => lieLeNorm (w.linearIndependentMemSubmodule i.2) (U i.1 o)) →
        dist (w.polynomialIdentity P ((J i).Y (U i.1))) (w.derivationInProof.coneImpl P n (a i) E) ≤ e :=
    fun i _ => (J i).names (U i.1) (hU i.1)
  have hCardEqStep := ω.inductionOnEmptyMem Finset.univ (fun _ => ε) _ hn0Impl
  have hSmoothHypersurfacesEqIdx : ∑ _i : ν × (L ≃ₐ[ℚ] L), ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hcard hε) δ
  have hEvalGtInl : w.subringInProof_7 ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.submoduleInProof_5 1 (U α))
      (boxSum Finset.univ fun i => c i • (J i).Y (U i.1)) := by
    unfold PairMemDomUpperData.subringInProof_7
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt _ hCardEqStep hcomm) hSmoothHypersurfacesEqIdx fun P _ hP E hE => ?_
    obtain ⟨hn, hc'⟩ := hP
    have hHyx : ∀ i, IsUniformLocal (E i) := by
      letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
      exact (iffCardSubmoduleIndep.1 hE.1).1
    unfold ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard
    have htermImpl : ∀ i, dist (c i • w.polynomialIdentity P ((J i).Y (U i.1)))
        (w.derivationInProof.coneImpl P n (fun m μ => c i * a i m μ) (E i)) ≤ e := by
      intro i
      rw [coneIdentity_59 w.derivationInProof P (ha i) (c i) (hHyx i)]
      erw [RadialMetricAction.distIdentity]
      have hpr : eventProbability (fun o => E i o ≠ w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule i.2) (U i.1 o))) ≤ τ := by
        have h := hE.2 i.1 i.2
        simp only [← w.toExtOneSmulEq] at h
        exact h
      have h1 := hn i (Finset.mem_univ i) (E i) ⟨hHyx i, hpr⟩
      have h2 : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ i, dist (c i • w.polynomialIdentity P ((J i).Y (U i.1)))
        (w.derivationInProof.coneImpl P n (fun m μ => c i * a i m μ) (E i)) ≤ N * e := by
      calc _ ≤ ∑ _i : ν × (L ≃ₐ[ℚ] L), e := Finset.sum_le_sum fun i _ => htermImpl i
        _ = Fintype.card (ν × (L ≃ₐ[ℚ] L)) * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.polynomialIdentity P (boxSum Finset.univ fun i => c i • (J i).Y (U i.1)))
          (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P n (fun m μ => c i * a i m μ) (E i))
        ≤ dist (w.polynomialIdentity P (boxSum Finset.univ fun i => c i • (J i).Y (U i.1)))
            (boxSum Finset.univ fun i => c i • w.polynomialIdentity P ((J i).Y (U i.1))) +
          dist (boxSum Finset.univ fun i => c i • w.polynomialIdentity P ((J i).Y (U i.1)))
            (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P n (fun m μ => c i * a i m μ) (E i)) :=
          dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((distBound_7 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨spanUniv_33, ?_, hEvalGtInl⟩
  obtain ⟨y, hy, distInProof_13⟩ := happ
  refine ⟨y, hy, distInProof_13, ?_⟩
  unfold PairMemDomUpperData.subringInProof_7 at hEvalGtInl ⊢
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hEvalGtInl le_rfl fun P _ hP E hE => ?_
  calc dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (fun i m μ => c i * a i m μ) E)
      ≤ dist (w.polynomialIdentity P y) (w.polynomialIdentity P (boxSum Finset.univ fun i => c i • (J i).Y (U i.1))) +
        dist (w.polynomialIdentity P (boxSum Finset.univ fun i => c i • (J i).Y (U i.1)))
          (w.derivationInProof.lNeCard P n (fun i m μ => c i * a i m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) := add_le_add ((w.distBound_52 P _ _).trans distInProof_13) (hP E hE)
    _ = 41 * N * e + δ := by ring

theorem spanGt_4 {ν : Type} [Fintype ν] [DecidableEq ν] (sc : UltrafilterTendstoAtTopRepData) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω i.2 (q i.1) sc.n (a i) R B e τ ε) (ha : ∀ i, MeasurableCondition sc.n (a i))
    (U : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (hU : ∀ α, IsUniformLocal (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.subalgebraInProof sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.algebraMapInProof * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (hSmoothHypersurfacesEqIdx : N * ε + δ ≤ 1 / 10) (hErrBound : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (branchInProof_26 : N * B + w.algebraMapInProof * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.SubmoduleZModCondition sc (fun i m μ => c i * a i m μ) (fun α => w.submoduleInProof_5 1 (U α))
      (boxSum Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  obtain ⟨spanUniv_33, ⟨y, hy, distInProof_13, _⟩, hEvalGtInl⟩ :=
    w.spanEqIsRat J ha U hU c hc hN hN1 hR hB he he1 hε hδ hω hΛ
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg inlInr he.le
  unfold PairMemDomUpperData.SubmoduleZModCondition
  refine ⟨spanUniv_33, ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans branchInProof_26⟩, by linarith⟩, ?_⟩
  unfold PairMemDomUpperData.subringInProof_7 at hEvalGtInl
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hEvalGtInl hSmoothHypersurfacesEqIdx fun P _ hP E hE => ?_
  unfold ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard at hP
  exact (hP E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩).trans (by linarith)

open Classical in
theorem derivationEqSpan {ν : Type} [Fintype ν] (β : (L ≃ₐ[ℚ] L)) (P : Nat.Primes) (n : ℕ)
    {b : ν → ℕ → ℝ → ℝ≥0} (hb : ∀ α, MeasurableCondition n (b α)) (E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : IsUniformLocal fun o i => E i o) :
    w.derivationInProof.lNeCard P n (mulSemiringActionInProof β b) E = boxSum Finset.univ fun α => w.derivationInProof.coneImpl P n (b α) (E (α, β)) := by
  unfold ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard
  have hst : ∀ i, MeasurableCondition n (mulSemiringActionInProof β b i) := by
    intro i
    unfold mulSemiringActionInProof
    split_ifs
    · exact hb _
    · exact measurableCondition_48 n
  rw [← w.derivationInProof.spanIdentity_20 P n (mulSemiringActionInProof β b) hst E hE Finset.univ (fun α => (α, β))
    (fun i _ j _ h => (Prod.ext_iff.1 h).1)
    (fun i hi => by
      unfold mulSemiringActionInProof
      rw [if_neg]
      intro h'
      exact hi i.1 (Finset.mem_univ _) (Prod.ext rfl h'.symm))]
  simp [mulSemiringActionInProof]

theorem spanEqIsRat_2 {ν : Type} [Fintype ν] [DecidableEq ν] {ω : TotalDegreeRegularCondition} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.NeZeroSubmoduleZModDigitsData ω β (q α) n (a α) R B e τ ε) (ha : ∀ α, MeasurableCondition n (a α))
    (U : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (hU : ∀ α, IsUniformLocal (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.subalgebraInProof ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.algebraMapInProof * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (boxSum Finset.univ fun α => c α • (J α).Y (U α)).firstMoment = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.algebraMapInProof * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (boxSum Finset.univ fun α => c α • (J α).Y (U α)) ≤ 20 * N * e ∧
      w.subringInProof_7 ω n (N * ε + δ) (41 * N * e + δ) τ (mulSemiringActionInProof β fun α m μ => c α * a α m μ) (fun α => w.submoduleInProof_5 1 (U α)) y) ∧
    w.subringInProof_7 ω n (N * ε + δ) (21 * N * e + δ) τ (mulSemiringActionInProof β fun α m μ => c α * a α m μ) (fun α => w.submoduleInProof_5 1 (U α))
      (boxSum Finset.univ fun α => c α • (J α).Y (U α)) := by
  classical
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  have hs : (Finset.univ : Finset ν).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.spanGtDist Finset.univ hs hN1 (fun α => (J α).Y (U α)) c ω hω
    (fun α _ => PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eNNRealLeBall w (J α) (hU α)) (fun α _ => (J α).approx (U α) (hU α)) (fun α _ => hc α)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card ν : ℝ) ≤ N := by exact_mod_cast hN
  have spanUniv_33 : (boxSum Finset.univ fun α => c α • (J α).Y (U α)).firstMoment = 0 := by
    rw [w.spanEqSum_4]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [L2Filtration.mulIdentity_2, PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eNNRealLeBall w (J α) (hU α), mul_zero]
  have hCardEqStep := ω.inductionOnEmptyMem Finset.univ (fun _ => ε)
    (fun α P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.DigitsCondition P n τ E (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (U α o)) →
      dist (w.polynomialIdentity P ((J α).Y (U α))) (w.derivationInProof.coneImpl P n (a α) E) ≤ e)
    (fun α _ => (J α).names (U α) (hU α))
  have hSmoothHypersurfacesEqIdx : ∑ _α : ν, ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hε
    linarith
  have hEvalGtInl : w.subringInProof_7 ω n (N * ε + δ) (21 * N * e + δ) τ (mulSemiringActionInProof β fun α m μ => c α * a α m μ)
      (fun α => w.submoduleInProof_5 1 (U α)) (boxSum Finset.univ fun α => c α • (J α).Y (U α)) := by
    unfold PairMemDomUpperData.subringInProof_7
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt _ hCardEqStep hcomm) hSmoothHypersurfacesEqIdx fun P _ hP E hE => ?_
    obtain ⟨hn, hc'⟩ := hP
    have hHyx : ∀ i, IsUniformLocal (E i) := (iffCardSubmoduleIndep.1 hE.1).1
    rw [w.derivationEqSpan β P n (fun α => measurableConditionGtMul (ha α) (c α)) E hE.1]
    have htermImpl : ∀ α, dist (c α • w.polynomialIdentity P ((J α).Y (U α)))
        (w.derivationInProof.coneImpl P n (fun m μ => c α * a α m μ) (E (α, β))) ≤ e := by
      intro α
      rw [coneIdentity_59 w.derivationInProof P (ha α) (c α) (hHyx (α, β))]
      erw [RadialMetricAction.distIdentity]
      have hpr : eventProbability (fun o => E (α, β) o ≠ w.fractionRingAlgebraMap P n (lieLeNorm (w.linearIndependentMemSubmodule β) (U α o))) ≤ τ := by
        have h := hE.2 α β
        simp only [← w.toExtOneSmulEq] at h
        exact h
      have h1 := hn α (Finset.mem_univ α) (E (α, β)) ⟨hHyx (α, β), hpr⟩
      have h2 : (c α : ℝ) ≤ 1 := by exact_mod_cast hc α
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ α, dist (c α • w.polynomialIdentity P ((J α).Y (U α)))
        (w.derivationInProof.coneImpl P n (fun m μ => c α * a α m μ) (E (α, β))) ≤ N * e := by
      calc _ ≤ ∑ _α : ν, e := Finset.sum_le_sum fun α _ => htermImpl α
        _ = Fintype.card ν * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.polynomialIdentity P (boxSum Finset.univ fun α => c α • (J α).Y (U α)))
          (boxSum Finset.univ fun α => w.derivationInProof.coneImpl P n (fun m μ => c α * a α m μ) (E (α, β)))
        ≤ dist (w.polynomialIdentity P (boxSum Finset.univ fun α => c α • (J α).Y (U α)))
            (boxSum Finset.univ fun α => c α • w.polynomialIdentity P ((J α).Y (U α))) +
          dist (boxSum Finset.univ fun α => c α • w.polynomialIdentity P ((J α).Y (U α)))
            (boxSum Finset.univ fun α => w.derivationInProof.coneImpl P n (fun m μ => c α * a α m μ) (E (α, β))) :=
          dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((distBound_7 _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨spanUniv_33, ?_, hEvalGtInl⟩
  obtain ⟨y, hy, distInProof_13⟩ := happ
  refine ⟨y, hy, distInProof_13, ?_⟩
  unfold PairMemDomUpperData.subringInProof_7 at hEvalGtInl ⊢
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hEvalGtInl le_rfl fun P _ hP E hE => ?_
  calc dist (w.polynomialIdentity P y) (w.derivationInProof.lNeCard P n (mulSemiringActionInProof β fun α m μ => c α * a α m μ) E)
      ≤ dist (w.polynomialIdentity P y) (w.polynomialIdentity P (boxSum Finset.univ fun α => c α • (J α).Y (U α))) +
        dist (w.polynomialIdentity P (boxSum Finset.univ fun α => c α • (J α).Y (U α)))
          (w.derivationInProof.lNeCard P n (mulSemiringActionInProof β fun α m μ => c α * a α m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) := add_le_add ((w.distBound_52 P _ _).trans distInProof_13) (hP E hE)
    _ = 41 * N * e + δ := by ring

theorem submoduleGt_29 {ν : Type} [Fintype ν] [DecidableEq ν] (sc : UltrafilterTendstoAtTopRepData) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.NeZeroSubmoduleZModDigitsData sc.ω β (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, MeasurableCondition sc.n (a α))
    (U : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (hU : ∀ α, IsUniformLocal (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.subalgebraInProof sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.algebraMapInProof * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (hSmoothHypersurfacesEqIdx : N * ε + δ ≤ 1 / 10) (hErrBound : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (branchInProof_26 : N * B + w.algebraMapInProof * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.SubmoduleZModCondition sc (mulSemiringActionInProof β fun α m μ => c α * a α m μ) (fun α => w.submoduleInProof_5 1 (U α))
      (boxSum Finset.univ fun α => c α • (J α).Y (U α)) := by
  obtain ⟨spanUniv_33, ⟨y, hy, distInProof_13, _⟩, hEvalGtInl⟩ :=
    w.spanEqIsRat_2 J ha U hU c hc hN hN1 hR hB he he1 hε hδ hω hΛ (τ := τ)
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg inlInr he.le
  unfold PairMemDomUpperData.SubmoduleZModCondition
  refine ⟨spanUniv_33, ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans branchInProof_26⟩, by linarith⟩, ?_⟩
  unfold PairMemDomUpperData.subringInProof_7 at hEvalGtInl
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hEvalGtInl hSmoothHypersurfacesEqIdx fun P _ hP E hE => ?_
  unfold ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard at hP
  exact (hP E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩).trans (by linarith)

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl

