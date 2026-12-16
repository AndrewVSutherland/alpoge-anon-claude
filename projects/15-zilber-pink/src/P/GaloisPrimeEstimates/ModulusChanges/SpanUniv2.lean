module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.RealHcone
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound2
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ModulusChanges.FoldrGtDist
public import P.GaloisPrimeEstimates.ModulusChanges.SpanIdentity
public import P.GaloisResidueFamilies.RationalApproximationBounds.AlgebraMapNonneg
public import P.GaloisPrimeEstimates.ModulusChanges.FoldrLeAdd
public import P.RationalPointApproximation.PlaceApproximation.IsRatExt
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv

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

private theorem stepConditionOnePos {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.IsHomogeneousSubalgebraCondition (0 : w.W.M.F) R B e := by
  have hr : StepCondition (0 : w.W.M.F) 0 := ⟨(unfoldKey one_pos).2.1, (unfoldKey one_pos).2.2⟩
  refine ⟨(0 : w.W.M.F).shiftByNegFirstMoment, (Ext.IsRat.isMaximalIffAlgebraMap (IntegralNonposBasicTheory.evalEqZero_20 _) hr).mono ?_ ?_, ?_⟩
  · simp [L2Filtration.valueEqZero_6]; linarith
  · rw [IntegralNonposBasicTheory.valueEqZero_65]; linarith
  · have hENNRealGt : ArithmeticProofFramework.totalRank (w.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact w.W.mass
    rw [TranscendentalAevalCondition.distIdentity_7 hENNRealGt, L2Filtration.valueEqZero_6, abs_zero];   exact he

private theorem spanEqZero_11 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} (u : σ → X) :
    boxSum (∅ : Finset σ) u = 0 := by
  unfold boxSum
  simp

private theorem spanEqZero_14 {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (n : ℕ)
    (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, MeasurableCondition n (a α)) (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (hE : IsUniformLocal fun ω α => E α ω) (ha0 : ∀ α, a α = 0) :
    (boxSum Finset.univ fun α => w.derivationInProof.coneImpl P n (a α) (E α)) = 0 := by
  rw [← w.spanIdentity_20 P n a ha E hE (∅ : Finset σ) id (fun i hi => absurd hi (Finset.notMem_empty i))
    fun α _ => ha0 α]
  exact spanEqZero_11 _

private theorem maxBoundValuePos_2 {ν : Type} [Fintype ν] [DecidableEq ν] {sc : UltrafilterTendstoAtTopRepData}
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hs : ∀ i, MeasurableCondition sc.n (a i)) (ha : ∀ i, a i = 0)
    (V : ν → MixedSampleSpace → 𝓞 L) : w.SubmoduleZModCondition sc a V 0 := by
  classical
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  refine ⟨L2Filtration.valueEqZero_6, stepConditionOnePos w (by linarith) (by linarith) sc.valuePos.le, ?_⟩
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := sc.ω) (TotalDegreeRegularCondition.arithmeticInProof_4 (ω := sc.ω) fun P _ => ?_) (by norm_num)
    fun P _ h => h
  intro E hE
  have hb := spanEqZero_14 w P sc.n a hs E (by convert hE.1) ha
  rw [w.polynomialIdentityEqZero]
  calc dist (0 : (w.A.res P).M.F) _ = dist (0 : (w.A.res P).M.F) 0 := by congr 1
    _ = 0 := dist_self _
    _ ≤ sc.e := sc.valuePos.le

private theorem foldrEqFilter {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} (l : List σ)
    (u : σ → X) (q : σ → Bool) (hu : ∀ i ∈ l, q i = false → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = ((l.filter q).map u).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ih' := ih fun j hj => hu j (List.mem_cons_of_mem _ hj)
    cases hq : q i
    · simp [List.filter_cons, hq, hu i List.mem_cons_self hq, ih']
    · simp [List.filter_cons, hq, ih']

private theorem distBound_177 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} (l : List σ)
    (u v : σ → X) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans (add_le_add le_rfl ih)

private theorem filterEqSum_2 {σ : Type} (l : List σ) (q : σ → Bool) (g : σ → ℝ) :
    ((l.filter q).map g).sum = (l.map fun i => if q i then g i else 0).sum := by
  induction l with
  | nil => simp
  | cons i l ih => cases hq : q i <;> simp [List.filter_cons, hq, ih]

private theorem toListEqFilter {σ : Type} [DecidableEq σ] (s : Finset σ) (q : σ → Bool) :
    (s.toList.filter q).length = (s.filter fun i => q i).card := by
  have hnd := (Finset.nodup_toList s).filter q
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

private theorem sumIdentity_229 {σ : Type} (l : List σ) (g : σ → ℝ) (c d : ℝ) :
    (l.map fun i => g i * c + d).sum = (l.map g).sum * c + l.length * d := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring


open Classical in
def spanUniv_11 {sc' : UltrafilterTendstoAtTopRepData} {ν : Type} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (inrInProof_2 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : inrInProof_2, w.AtTopMeasureCondition sc' i.1.2 (AlgebraicNumbersImpl i.1.1) (a i.1)) (γ : ν) (X : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) : w.W.M.F :=
  boxSum Finset.univ fun τ' => if h : (γ, τ') ∈ inrInProof_2 then (J ⟨(γ, τ'), h⟩).Y X else 0

set_option maxHeartbeats 800000 in
theorem submoduleGt_25 {sc sc' : UltrafilterTendstoAtTopRepData} (hω : w.subalgebraInProof sc.ω) {ν : Type} [Fintype ν] [DecidableEq ν]
    {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (inrInProof_2 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (ha0 : ∀ i ∉ inrInProof_2, a i = 0) (hs : ∀ i, MeasurableCondition sc.n (a i))
    (J : ∀ i : inrInProof_2, w.AtTopMeasureCondition sc' i.1.2 (AlgebraicNumbersImpl i.1.1) (a i.1)) (hScIdentity_10 : sc'.ω = sc.ω) (hn : sc'.n = sc.n)
    (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hε : inrInProof_2.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * inrInProof_2.card * sc'.e ≤ sc.e) (logSc : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (inrInProof_2.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.algebraMapInProof * (inrInProof_2.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G)
    (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (hX : ∀ γ, IsUniformLocal (X γ)) :
    w.SubmoduleZModCondition sc a (fun γ => w.submoduleInProof_5 1 (X γ)) (boxSum Finset.univ fun γ => w.spanUniv_11 inrInProof_2 J γ (X γ))  := by
  classical
  obtain ⟨ω', n', T', e', τ', G', lo', Y', hWi_2, hLeTransIdentity_3, hLoHT, hT', hMulEqLeMulOfOneLeRight_3, he'0, cardInProof_134, hScIdentity_8, hScEqPowLeOne, hValueNonneg_27⟩ := sc'
  simp only at hScIdentity_10 hn hτ hε he logSc hG
  subst hScIdentity_10 hn hτ
  obtain ⟨N, hXIdentity_2⟩ : ∃ N, N = inrInProof_2.card := ⟨_, rfl⟩
  rw [← hXIdentity_2] at hε he hN hG
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have hep := sc.valuePos
  have he1 := sc.addLeLog
  have hΛ := sc.hPowBound
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hOneBound_40 : (1 : ℝ) ≤ G' := by linarith
  have hDivLeOneIdentity_4 : e' ≤ 1 := cardInProof_134.trans (by rw [div_le_one (by linarith)]; linarith)
  let y : ν → (L ≃ₐ[ℚ] L) → w.W.M.F := fun γ τ' =>
    if h : (γ, τ') ∈ inrInProof_2 then (J ⟨(γ, τ'), h⟩).Y (X γ) else 0
  let lab : ν → List (L ≃ₐ[ℚ] L) := fun γ =>
    (Finset.univ : Finset (L ≃ₐ[ℚ] L)).toList.filter fun τ' => decide ((γ, τ') ∈ inrInProof_2)
  let nm : List ν := (Finset.univ : Finset ν).toList.filter fun γ => decide (∃ τ', (γ, τ') ∈ inrInProof_2)
  let spanUniv_35 : ν → w.W.M.F := fun γ => w.spanUniv_11 inrInProof_2 J γ (X γ)
  have hInrEqLab : ∀ γ τ', τ' ∈ lab γ → (γ, τ') ∈ inrInProof_2 := fun γ τ' h => by simpa [lab] using h
  have hLabIdentity : ∀ γ, (¬ ∃ τ', (γ, τ') ∈ inrInProof_2) → lab γ = [] := fun γ hγ =>
    List.filter_eq_nil_iff.2 fun τ' _ h => hγ ⟨τ', by simpa using h⟩
  have hxy : ∀ γ, spanUniv_35 γ = boxSum Finset.univ (y γ) := by
    intro γ
    show w.spanUniv_11 inrInProof_2 J γ (X γ) = _
    unfold PairMemDomUpperData.spanUniv_11
    congr 1
    funext τ'
    simp only [y]
  have hinImpl : ∀ γ, spanUniv_35 γ = ((lab γ).map (y γ)).foldr (· ⊞₂ ·) 0 := by
    intro γ
    rw [hxy γ]
    show ((Finset.univ.toList.map (y γ)).foldr (· ⊞₂ ·) 0) = _
    exact foldrEqFilter _ _ _ fun τ' _ h => dif_neg (by simpa using h)
  have hout : (boxSum Finset.univ fun γ => w.spanUniv_11 inrInProof_2 J γ (X γ)) = (nm.map spanUniv_35).foldr (· ⊞₂ ·) 0 := by
    show ((Finset.univ.toList.map spanUniv_35).foldr (· ⊞₂ ·) 0) = _
    exact foldrEqFilter _ _ _ fun γ _ hγ => by
      rw [hinImpl γ, hLabIdentity γ (by simpa using hγ)]; rfl
  have spanUniv_33 : ∀ γ, (spanUniv_35 γ).firstMoment = 0 := fun γ => by
    rw [hxy γ]
    refine w.spanEqZero_5 _ _ fun τ' _ => ?_
    by_cases h : (γ, τ') ∈ inrInProof_2
    · simp only [y, dif_pos h]; exact ((J _).topInProof_2 _ (hX γ)).eNNRealLeBall
    · simp only [y, dif_neg h]; exact L2Filtration.valueEqZero_6
  have hSpanIdentity_10 : (boxSum Finset.univ fun γ => w.spanUniv_11 inrInProof_2 J γ (X γ)).firstMoment = 0 :=
    w.spanEqZero_5 _ _ fun γ _ => spanUniv_33 γ
  rcases Nat.eq_zero_or_pos N with inlInr | hN1
  · have hlive : inrInProof_2 = ∅ := Finset.card_eq_zero.1 (hXIdentity_2 ▸ inlInr)
    have hnm : nm = [] := List.filter_eq_nil_iff.2 fun γ _ h => by
      obtain ⟨τ', hτ'⟩ := of_decide_eq_true h
      simp [hlive] at hτ'
    rw [hout, hnm]
    exact maxBoundValuePos_2 w a hs (fun α => ha0 α (by simp [hlive])) _
  have hLogBound : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hInlInrEqCard : (0 : ℝ) < N := by linarith
  obtain ⟨hFoldr_7, hFoldr_5, hEmptyIdentity, hFoldr_8, hFoldr_6⟩ :=
    NestShrinkNestData.algebraMapNonneg_3 hd1Impl hdc hLogBound hT hIndepGt hep he1 hΛ hOneBound_40 he'0 hDivLeOneIdentity_4 logSc hN hG
  have hlab : ∀ γ, (lab γ).length ≤ N := by
    intro γ
    rw [toListEqFilter, hXIdentity_2]
    refine Finset.card_le_card_of_injOn (fun τ' => (γ, τ')) ?_ ?_
    · intro τ' hτ'; simpa using hτ'
    · intro a _ b _ h; exact (Prod.mk.inj h).2
  have hnm : nm.length ≤ N := by
    rw [toListEqFilter, hXIdentity_2]
    calc _ ≤ (inrInProof_2.image Prod.fst).card := Finset.card_le_card (by
          intro γ hγ
          obtain ⟨τ', h⟩ := of_decide_eq_true (Finset.mem_filter.1 hγ).2
          exact Finset.mem_image.2 ⟨(γ, τ'), h, rfl⟩)
      _ ≤ inrInProof_2.card := Finset.card_image_le
  have hsum : (nm.map fun γ => ((lab γ).length : ℝ)).sum ≤ N := by
    rw [filterEqSum_2, Finset.sum_map_toList]
    calc _ ≤ ∑ γ, ((lab γ).length : ℝ) := Finset.sum_le_sum fun γ _ => by
          split_ifs <;> first | exact le_rfl | positivity
      _ = ∑ γ, ∑ τ' : L ≃ₐ[ℚ] L, (if (γ, τ') ∈ inrInProof_2 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [toListEqFilter, Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun τ' _ => ?_
          by_cases h : (γ, τ') ∈ inrInProof_2 <;> simp [h]
      _ = ∑ i : ν × (L ≃ₐ[ℚ] L), (if i ∈ inrInProof_2 then (1 : ℝ) else 0) := by
          rw [Fintype.sum_prod_type]
      _ = N := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hXIdentity_2]
  have hFoldr_2 : (nm.length : ℝ) ≤ N := by exact_mod_cast hnm
  have hinner : ∀ γ, w.IsHomogeneousSubalgebraCondition (spanUniv_35 γ) (2 * (N * (G' + 2)))
      (N * G' + w.algebraMapInProof * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
      ((lab γ).length * e' + 20 * N * (e' / N)) ∧
      sc.ω.EvalGtNcardCondition (sc.e / (4 * N)) fun P => dist (w.polynomialIdentity P (spanUniv_35 γ))
        (((lab γ).map fun τ' => w.polynomialIdentity P (y γ τ')).foldr (· ⊞₂ ·) 0) ≤
          2 * ((lab γ).length * e') + 20 * N * (e' / N) + sc.e / (4 * N) := by
    intro γ
    obtain ⟨h1, h2⟩ := NestShrinkNestData.foldrGtDist w (lab γ) (hlab γ) hN1 (y γ) (fun _ => e') sc.ω hω
      (R₀ := G') (B₀ := G') (e₀ := e' / N) (e₁ := sc.e / (4 * N)) (S := N * (G' + 2))
      (fun τ' h => by simp only [y, dif_pos (hInrEqLab γ τ' h)]; exact ((J _).topInProof_2 _ (hX γ)).eNNRealLeBall)
      (fun τ' h => by simp only [y, dif_pos (hInrEqLab γ τ' h)]; exact (J _).approx _ (hX γ))
      hOneBound_40 (by linarith) (div_pos he'0 hInlInrEqCard) (by rw [div_le_one hInlInrEqCard]; linarith) (by positivity) rfl hFoldr_5
    have hs : ((lab γ).map fun _ => e').sum = (lab γ).length * e' := by simp
    rw [hs] at h1 h2
    rw [hinImpl γ]
    exact ⟨h1, h2⟩
  let f : ν → ℝ := fun γ => ((lab γ).length : ℝ) * e' + 20 * N * (e' / N)
  obtain ⟨hPrimrecSuccEqZero_5, hOrderOfEqP⟩ := NestShrinkNestData.foldrGtDist w nm hnm hN1 spanUniv_35 f sc.ω hω
    (R₀ := 2 * (N * (G' + 2)))
    (B₀ := N * G' + w.algebraMapInProof * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
    (e₀ := e') (e₁ := sc.e / 4) (S := N * (2 * (N * (G' + 2)) + 2))
    (fun γ _ => spanUniv_33 γ) (fun γ _ => (hinner γ).1) (by nlinarith) hFoldr_7 he'0 hDivLeOneIdentity_4 (by positivity) rfl hEmptyIdentity
  have memComplSingletonIff : 20 * (N : ℝ) * (e' / N) = 20 * e' := by field_simp
  have hSupportIdentity : (nm.map f).sum =
      (nm.map fun γ => ((lab γ).length : ℝ)).sum * e' + nm.length * (20 * N * (e' / N)) :=
    sumIdentity_229 nm _ e' _
  have hMatrixNonneg : (nm.map fun γ => ((lab γ).length : ℝ)).sum * e' ≤ N * e' :=
    mul_le_mul_of_nonneg_right hsum he'0.le
  have hme : (nm.length : ℝ) * e' ≤ N * e' := mul_le_mul_of_nonneg_right hFoldr_2 he'0.le
  have hNe : 0 ≤ (N : ℝ) * e' := by positivity
  have hq : (nm.length : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 := by
    calc _ ≤ (N : ℝ) * (sc.e / (4 * N)) := mul_le_mul_of_nonneg_right hFoldr_2 (by positivity)
      _ = sc.e / 4 := by field_simp
  refine ⟨hSpanIdentity_10, ?_, ?_⟩
  · rw [hout]
    refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hPrimrecSuccEqZero_5 (by linarith) hFoldr_6 ?_
    rw [hSupportIdentity, memComplSingletonIff]
    nlinarith
  have hCardEqStep := TotalDegreeRegularCondition.inductionOnEmptyMem (ω := sc.ω) (Finset.univ : Finset inrInProof_2) (fun _ => e')
    (fun i P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.DigitsCondition P sc.n sc.τ E (fun o => lieLeNorm (w.linearIndependentMemSubmodule i.1.2) (X i.1.1 o)) →
        dist (w.polynomialIdentity P ((J i).Y (X i.1.1))) (w.derivationInProof.coneImpl P sc.n (a i.1) E) ≤ e')
    fun i _ => (J i).names (X i.1.1) (hX _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← hXIdentity_2] at hCardEqStep
  have hToFinsetIdentity := TotalDegreeRegularCondition.inductionOnEmptyMem (ω := sc.ω) nm.toFinset (fun _ => sc.e / (4 * N))
    (fun γ P => dist (w.polynomialIdentity P (spanUniv_35 γ)) (((lab γ).map fun τ' => w.polynomialIdentity P (y γ τ')).foldr (· ⊞₂ ·) 0) ≤
      2 * ((lab γ).length * e') + 20 * N * (e' / N) + sc.e / (4 * N))
    fun γ _ => (hinner γ).2
  simp only [Finset.sum_const, nsmul_eq_mul] at hToFinsetIdentity
  have hCardEqCardSubtypeLe : (nm.toFinset.card : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast List.toFinset_card_le nm) (by positivity)) hq
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := sc.ω)
    (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) hCardEqStep hToFinsetIdentity) hOrderOfEqP) (by linarith) ?_
  rintro P _ ⟨⟨hn, hi⟩, hm⟩ E hE
  have hHyx : ∀ i, IsUniformLocal (E i) := fun i => ZeroFreeHalfPlane.evalAddMonoidHomZMod (by convert hE.1) i
  let c : ν → (L ≃ₐ[ℚ] L) → (w.A.res P).M.F := fun γ τ' =>
    if (γ, τ') ∈ inrInProof_2 then w.derivationInProof.coneImpl P sc.n (a (γ, τ')) (E (γ, τ')) else 0
  have hcin : ∀ γ, (boxSum Finset.univ (c γ)) = ((lab γ).map (c γ)).foldr (· ⊞₂ ·) 0 := by
    intro γ
    show ((Finset.univ.toList.map (c γ)).foldr (· ⊞₂ ·) 0) = _
    exact foldrEqFilter _ _ _ fun τ' _ h => if_neg (by simpa using h)
  have hSpanIdentity_8 : (boxSum Finset.univ fun γ => ((lab γ).map (c γ)).foldr (· ⊞₂ ·) 0) =
      (nm.map fun γ => ((lab γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0 := by
    show ((Finset.univ.toList.map _).foldr (· ⊞₂ ·) 0) = _
    exact foldrEqFilter _ _ _ fun γ _ hγ => by rw [hLabIdentity γ (by simpa using hγ)]; rfl
  have hcnImpl := NestShrinkNestData.spanIdentity_66 w P sc.n a hs E (by convert hE.1) inrInProof_2 ha0
  have hcone : (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E i)) =
      (nm.map fun γ => ((lab γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0 := by
    rw [← hSpanIdentity_8, ← hcnImpl]
    congr 1
    funext γ
    rw [← hcin γ]
    rfl
  rw [hout]
  suffices distPolynomialIdentity_2 : dist (w.polynomialIdentity P ((nm.map spanUniv_35).foldr (· ⊞₂ ·) 0))
      ((nm.map fun γ => ((lab γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤ sc.e by
    calc _ = dist (w.polynomialIdentity P ((nm.map spanUniv_35).foldr (· ⊞₂ ·) 0))
          ((nm.map fun γ => ((lab γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) := by
          congr 1
      _ ≤ sc.e := distPolynomialIdentity_2
  have hLogIdentity_77 : ∀ γ τ', ∀ hl : (γ, τ') ∈ inrInProof_2,
      dist (w.polynomialIdentity P ((J ⟨(γ, τ'), hl⟩).Y (X γ))) (w.derivationInProof.coneImpl P sc.n (a (γ, τ')) (E (γ, τ'))) ≤ e' := by
    intro γ τ' hl
    refine hn ⟨(γ, τ'), hl⟩ (Finset.mem_univ _) (E (γ, τ')) ⟨hHyx (γ, τ'), ?_⟩
    have h1 := hE.2 γ τ'
    convert h1 using 4 with o
    exact congrArg (w.fractionRingAlgebraMap P sc.n) (w.toExtOneSmulEq τ' (X γ) o)
  have htermImpl : ∀ γ ∈ nm, ∀ τ' ∈ lab γ, dist (w.polynomialIdentity P (y γ τ')) (c γ τ') ≤ e' := by
    intro γ _ τ' hτ'
    have hl := hInrEqLab γ τ' hτ'
    have hy : y γ τ' = (J ⟨(γ, τ'), hl⟩).Y (X γ) := dif_pos hl
    have hc : c γ τ' = w.derivationInProof.coneImpl P sc.n (a (γ, τ')) (E (γ, τ')) := if_pos hl
    rw [hy, hc]
    exact hLogIdentity_77 γ τ' hl
  have hB : dist ((nm.map fun γ => ((lab γ).map fun τ' => w.polynomialIdentity P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0)
      ((nm.map fun γ => ((lab γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤
      (nm.map fun γ => ((lab γ).length : ℝ)).sum * e' + nm.length * 0 := by
    rw [← sumIdentity_229]
    refine (distBound_177 _ _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    refine (distBound_177 _ _ _).trans ?_
    calc ((lab γ).map fun τ' => dist (w.polynomialIdentity P (y γ τ')) (c γ τ')).sum ≤ ((lab γ).map fun _ => e').sum :=
          List.sum_le_sum fun τ' hτ' => htermImpl γ hγ τ' hτ'
      _ = ((lab γ).length : ℝ) * e' + 0 := by simp
  have hA : dist ((nm.map fun γ => w.polynomialIdentity P (spanUniv_35 γ)).foldr (· ⊞₂ ·) 0)
      ((nm.map fun γ => ((lab γ).map fun τ' => w.polynomialIdentity P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤
      (nm.map fun γ => ((lab γ).length : ℝ)).sum * (2 * e') + nm.length * (20 * e' + sc.e / (4 * N)) := by
    rw [← sumIdentity_229]
    refine (distBound_177 _ _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    have := hi γ (List.mem_toFinset.2 hγ)
    rw [memComplSingletonIff] at this
    linarith
  calc _ ≤ _ := dist_triangle4 _ ((nm.map fun γ => w.polynomialIdentity P (spanUniv_35 γ)).foldr (· ⊞₂ ·) 0)
        ((nm.map fun γ => ((lab γ).map fun τ' => w.polynomialIdentity P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) _
    _ ≤ (2 * (nm.map f).sum + 20 * N * e' + sc.e / 4) +
        ((nm.map fun γ => ((lab γ).length : ℝ)).sum * (2 * e') + nm.length * (20 * e' + sc.e / (4 * N))) +
        ((nm.map fun γ => ((lab γ).length : ℝ)).sum * e' + nm.length * 0) := add_le_add (add_le_add hm hA) hB
    _ ≤ sc.e := by
        rw [hSupportIdentity, memComplSingletonIff]
        nlinarith

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
