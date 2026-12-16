module
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv2
public import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.ResidueConePoints.PrimewiseSpans.CoeUnionPrimes
public import P.GaloisPrimeEstimates.ModulusChanges.MulEqAdd
public import P.RationalPointApproximation.PlaceApproximation.IsRatExt
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory.HconeSysTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

namespace LeDivSelfNonemptyOfSumNeZeroTheory

theorem algebraMapLePow_3 {d algebraMapInProof G e : ℝ} (hd : 1 ≤ d) (hDLeCard : d ≤ G) (hc1 : 1 ≤ algebraMapInProof) (rangeConst : algebraMapInProof ≤ G) (hG : 100 ≤ G)
    (he : 0 < e) (he1 : e ≤ 1) :
    d * (8 * (d * (G + 2)) * d ^ 3 * (d * G + algebraMapInProof * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) /
      e ^ 3 ≤ (G / e) ^ 20 := by
  have hG0Impl : 0 < G := by linarith
  have hd0Impl : 0 < d := by linarith
  have hS0 : 0 < d * (G + 2) := by positivity
  have hS : d * (G + 2) ≤ 2 * G ^ 2 := by nlinarith
  have hx0 : 0 < 2 * (d * (G + 2)) / e := by positivity
  have hx1 : 1 ≤ 2 * (d * (G + 2)) / e := by
    rw [le_div_iff₀ he]; nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * (d * (G + 2)) / e) := Real.log_nonneg hx1
  have differentiableOnEqExp : Real.log (2 * (d * (G + 2)) / e) ≤ 4 * G ^ 2 / e := by
    have h1 := Real.log_le_sub_one_of_pos hx0
    have h2 : 2 * (d * (G + 2)) / e ≤ 4 * G ^ 2 / e := by
      apply div_le_div_of_nonneg_right _ he.le; linarith
    linarith
  have liftInProof_38 : G * G ≤ G ^ 6 := by
    calc G * G = G ^ 2 := by ring
      _ ≤ G ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hMap_14 : G ^ 6 ≤ G ^ 6 / e := le_div_self (by positivity) he he1
  have hI0 : 0 ≤ d * G + algebraMapInProof * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) := by
    have : 0 ≤ algebraMapInProof * d * (d * (G + 2)) := by positivity
    have := mul_nonneg this hLogNonneg
    nlinarith
  have hI : d * G + algebraMapInProof * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) ≤ 9 * G ^ 6 / e := by
    have h1 : algebraMapInProof * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e) ≤
        G * G * (2 * G ^ 2) * (4 * G ^ 2 / e) := by
      apply mul_le_mul _ differentiableOnEqExp hLogNonneg (by positivity)
      apply mul_le_mul _ hS hS0.le (by positivity)
      exact mul_le_mul rangeConst hDLeCard hd0Impl.le (by linarith)
    have h2 : G * G * (2 * G ^ 2) * (4 * G ^ 2 / e) = 8 * (G ^ 6 / e) := by ring
    have h3 : d * G ≤ G * G := mul_le_mul_of_nonneg_right hDLeCard hG0Impl.le
    have h4 : 9 * G ^ 6 / e = 9 * (G ^ 6 / e) := by ring
    rw [h4]; linarith
  have hA : d * (8 * (d * (G + 2)) * d ^ 3 *
      (d * G + algebraMapInProof * d * (d * (G + 2)) * Real.log (2 * (d * (G + 2)) / e))) ≤
      G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) := by
    apply mul_le_mul hDLeCard _ (by positivity) hG0Impl.le
    apply mul_le_mul _ hI hI0 (by positivity)
    apply mul_le_mul _ (pow_le_pow_left₀ hd0Impl.le hDLeCard 3) (by positivity) (by positivity)
    linarith
  have hB : G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) / e ^ 3 = 144 * G ^ 12 / e ^ 4 := by
    field_simp; ring
  have hPowEqOneLePow_7 : (144 : ℝ) ≤ G ^ 8 := by
    calc (144 : ℝ) ≤ 100 ^ 8 := by norm_num
      _ ≤ G ^ 8 := pow_le_pow_left₀ (by norm_num) hG 8
  have hC : 144 * G ^ 12 ≤ G ^ 20 := by
    calc 144 * G ^ 12 ≤ G ^ 8 * G ^ 12 := mul_le_mul_of_nonneg_right hPowEqOneLePow_7 (by positivity)
      _ = G ^ 20 := by ring
  have hE2Nonneg : e ^ 20 ≤ e ^ 4 := pow_le_pow_of_le_one he.le he1 (by norm_num)
  calc _ ≤ G * (8 * (2 * G ^ 2) * G ^ 3 * (9 * G ^ 6 / e)) / e ^ 3 :=
        div_le_div_of_nonneg_right hA (by positivity)
    _ = 144 * G ^ 12 / e ^ 4 := hB
    _ ≤ G ^ 20 / e ^ 4 := div_le_div_of_nonneg_right hC (by positivity)
    _ ≤ G ^ 20 / e ^ 20 := div_le_div_of_nonneg_left (by positivity) (by positivity) hE2Nonneg
    _ = (G / e) ^ 20 := (div_pow G e 20).symm

theorem measurableCondition_3 (n : ℕ) : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem coneEqZero_4 (finsuppStrictBound : ZeroFreeHalfPlane.PairMemDomUpperData) (P : Nat.Primes) (n : ℕ) {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : IsUniformLocal E) : finsuppStrictBound.coneImpl P n 0 E = 0 := by
  unfold ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl
  split_ifs with h7
  · have h := ZeroFreeHalfPlane.Cone.matrixMatrixMembershipMem (finsuppStrictBound.sys P h7) (measurableCondition_3 n) 0 hE
    rw [zero_smul] at h
    rw [h, Core.isometryDistEqEq]
    exact RadialMetricAction.zero_smul' _
  · rfl

theorem spanEqZero_6 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} (s : Finset σ) :
    boxSum s (fun _ => (0 : X)) = 0 := by
  unfold boxSum
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, boxEqTop]

theorem spanEqZero_13 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} (u : σ → X) :
    boxSum (∅ : Finset σ) u = 0 := by
  unfold boxSum
  simp

end LeDivSelfNonemptyOfSumNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

open Classical in
theorem zModGt_59 {sc : UltrafilterTendstoAtTopRepData} {ν : Type} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (inrInProof_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ inrInProof_2, a i = 0)
    (J : ∀ i : inrInProof_2, w.AtTopMeasureCondition sc i.1.2 (AlgebraicNumbersImpl i.1.1) (a i.1)) (hc : w.algebraMapInProof ≤ sc.T) (γ : ν)
    {X : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hX : IsUniformLocal X) :
    ∃ P ∈ sc.ω.S, ∃ E : (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun o τ' => E τ' o) ∧
      |radius (w.spanUniv_11 inrInProof_2 J γ X) - radius (boxSum (Finset.univ.filter fun τ' => (γ, τ') ∈ inrInProof_2)
        fun τ' => w.derivationInProof.coneImpl P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  have he0 := sc.valuePos
  have hTBound_2 := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hRHSImpl : 0 ≤ 100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T :=
    mul_nonneg (mul_nonneg (by positivity) he0.le) hT0Impl.le
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.expLeAdd]; norm_num)
  by_cases hNeInProof : ∃ τ₀, (γ, τ₀) ∈ inrInProof_2
  swap
  · push_neg at hNeInProof
    obtain ⟨subalgebraInProof_4, -, -, hE0, -⟩ := finsuppIdentity ((L ≃ₐ[ℚ] L) → ZMod ((P₀ : ℕ) ^ sc.n)) ∅
    refine ⟨P₀, hP₀, fun τ' o => subalgebraInProof_4 o τ', hE0, ?_⟩
    have h1 : w.spanUniv_11 inrInProof_2 J γ X = 0 := by
      unfold PairMemDomUpperData.spanUniv_11
      rw [show (fun τ' => if h : (γ, τ') ∈ inrInProof_2 then (J ⟨(γ, τ'), h⟩).Y X else 0) = fun _ => 0 from
        funext fun τ' => dif_neg (hNeInProof τ')]
      exact LeDivSelfNonemptyOfSumNeZeroTheory.spanEqZero_6 _
    have h2 : (Finset.univ.filter fun τ' => (γ, τ') ∈ inrInProof_2) = ∅ := by
      ext τ'; simp [hNeInProof τ']
    rw [h1, h2, LeDivSelfNonemptyOfSumNeZeroTheory.spanEqZero_13]
    simpa [radius] using hRHSImpl
  obtain ⟨τ₀, h₀⟩ := hNeInProof
  have hω : w.subalgebraInProof sc.ω := (J ⟨(γ, τ₀), h₀⟩).subalgebraInProof_10
  have hOrderOfEqCard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, w.cardEqFinrank]; exact IsGalois.card_aut_eq_finrank ℚ L
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hEBound : sc.e * sc.T ≤ 1 := by
    have := sc.addLeLog; rw [le_div_iff₀ hT0Impl] at this; linarith
  have he1 : sc.e ≤ 1 / 100 := by nlinarith
  have hGT := sc.maxBound
  have hByIdentity_162 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ hT0Impl]; nlinarith
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
      _ ≤ sc.e / sc.T := pow_le_of_le_one h2 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := h1
  have hOneIdentity_12 : (2 : ℝ) ≤ sc.Y := by
    have h := (sc.existsComputableEffectiveCase P₀ hP₀).2
    have h2 : (2 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast P₀.2.two_le
    linarith
  have hSqrtBound_2 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have submoduleZMod_124 := (J ⟨(γ, τ₀), h₀⟩).hat
  have logInProof_150 := (J ⟨(γ, τ₀), h₀⟩).hCardBound
  have hq0Impl : (0 : ℝ) ≤ (AlgebraicNumbersImpl γ : ℝ) := Nat.cast_nonneg _
  have realInProof_66 : (8 : ℝ) ≤ (AlgebraicNumbersImpl γ : ℝ) := by
    have : 10 ≤ 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by nlinarith
    nlinarith
  have hLogIdentity_3 : 2 ≤ Real.log (AlgebraicNumbersImpl γ : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hde : (Fintype.card w.D : ℝ) * sc.e ≤ 1 / 2 := by
    have : (Fintype.card w.D : ℝ) * 2 ≤ sc.T := by nlinarith
    nlinarith
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun τ' => if h : (γ, τ') ∈ inrInProof_2 then (J ⟨(γ, τ'), h⟩).Y X else 0
  have hlpImpl : w.spanUniv_11 inrInProof_2 J γ X = boxSum Finset.univ x := rfl
  have hG0Impl : (0 : ℝ) ≤ sc.G := by linarith
  have hx0 : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x i).firstMoment = 0 := by
    intro i _
    by_cases h : (γ, i) ∈ inrInProof_2
    · simp only [x, dif_pos h]; exact PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eNNRealLeBall w (J ⟨(γ, i), h⟩).toNeZeroSubmoduleZModDigitsData hX
    · simp only [x, dif_neg h]; exact L2Filtration.valueEqZero_6
  have hxA : ∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), w.IsHomogeneousSubalgebraCondition (x i) sc.G sc.G sc.e := by
    intro i _
    by_cases h : (γ, i) ∈ inrInProof_2
    · simp only [x, dif_pos h]; exact (J ⟨(γ, i), h⟩).approx X hX
    · simp only [x, dif_neg h]
      exact ⟨0, IntegralNonposBasicTheory.mono IntegralNonposBasicTheory.aevalIff hG0Impl hG0Impl, by simp; exact he0.le⟩
  have hΛ := LeDivSelfNonemptyOfSumNeZeroTheory.algebraMapLePow_3 hd1Impl (hdc.trans (hc.trans hGT)) (hd1Impl.trans hdc) (hc.trans hGT)
    (hTBound_2.trans hGT) he0 (by linarith)
  obtain ⟨-, hcomm⟩ := w.spanGtDist Finset.univ (N := Fintype.card w.D)
    (by rw [Finset.card_univ, hOrderOfEqCard]) w.oneLeCard x (fun _ => 1) sc.ω hω hx0 hxA (fun _ _ => le_rfl)
    (by linarith) hG0Impl he0 (by linarith) he0 rfl (hΛ.trans sc.hPowBound)
  have hn : ∀ τ' ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ inrInProof_2), sc.ω.EvalGtNcardCondition sc.e fun P =>
      ∀ h : (γ, τ') ∈ inrInProof_2, ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
        w.DigitsCondition P sc.n sc.τ E (fun o => lieLeNorm (w.linearIndependentMemSubmodule τ') (X o)) →
          dist (w.polynomialIdentity P ((J ⟨(γ, τ'), h⟩).Y X)) (w.derivationInProof.coneImpl P sc.n (a (γ, τ')) E) ≤ sc.e := by
    intro τ' hτ'
    have h := (Finset.mem_filter.1 hτ').2
    exact TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ ((J ⟨(γ, τ'), h⟩).names X hX) le_rfl fun P _ hP _ E hE => hP E hE
  have hCardEqStep := sc.ω.inductionOnEmptyMem _ (fun _ => sc.e) _ hn
  have hallImpl := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt _ hCardEqStep hcomm
  have hUnivEqBy : ((Finset.univ.filter fun τ' => (γ, τ') ∈ inrInProof_2).card : ℝ) ≤ Fintype.card w.D := by
    rw [← hOrderOfEqCard]; exact_mod_cast Finset.card_filter_le _ _
  have hSmoothHypersurfacesEqIdx : ∑ rangeIoi_17 ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ inrInProof_2), sc.e + sc.e < 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hUnivEqBy he0.le
    linarith
  obtain ⟨P, errInProof_14, hSumMemRange, hPc⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists _ hallImpl hSmoothHypersurfacesEqIdx
  simp only [one_smul] at hPc
  have hMemCoeIdentity : P ∈ w.submoduleAddSubmonoid := hω (Finset.mem_coe.2 errInProof_14)
  have hPY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P errInProof_14).2
  have hPowEqPowLePowLeft_13 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) hPY _
  have hYDvdQ : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ (AlgebraicNumbersImpl γ : ℝ) / 10 := by nlinarith
  have hPQ : (P : ℕ) ^ sc.n ≤ AlgebraicNumbersImpl γ := by
    have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ (AlgebraicNumbersImpl γ : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hCastPosIdentity : (0 : ℝ) < (AlgebraicNumbersImpl γ : ℝ) := by linarith
  have hErrBound : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (AlgebraicNumbersImpl γ : ℝ) ≤ sc.τ := by
    rw [div_le_iff₀ hCastPosIdentity]; push_cast
    have h1 : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      mul_le_mul_of_nonneg_left hPowEqPowLePowLeft_13 (by linarith)
    nlinarith
  obtain ⟨optionInProof_2, idealSpan_49⟩ := w.zModGt_4 hMemCoeIdentity sc.n (q := fun _ : Unit => AlgebraicNumbersImpl γ) (AlgebraicNumbersImpl γ) hPQ (fun _ => le_rfl)
    (fun _ => X) (CoeUnionPrimesTheory.submoduleIndepEquivGt_2 hX)
  let E : (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n) := fun τ' => optionInProof_2 ((), τ')
  have hbij : Function.Bijective fun (g : Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) (τ' : L ≃ₐ[ℚ] L) =>
      g ((), τ') :=
    ⟨fun g₁ g₂ hg => funext fun i => congrFun hg i.2, fun g => ⟨fun i => g i.2, rfl⟩⟩
  have squarefreeInProof_10 : IsUniformLocal (fun o τ' => E τ' o) := by
    have h1 := idealSpan_49.1
    exact ModModOfDvdValNatCastTheory.equivOfBijective_2 (by convert h1) hbij
  have hPeriodicIdentity : ∀ τ', IsUniformLocal (E τ') := by
    intro τ'
    have h1 := idealSpan_49.1
    exact (iffCardSubmoduleIndep.1 (by convert h1)).1 ((), τ')
  have hDigitsConditionEqBy : ∀ τ', w.DigitsCondition P sc.n sc.τ (E τ') (fun o => lieLeNorm (w.linearIndependentMemSubmodule τ') (X o)) := by
    intro τ'
    refine ⟨hPeriodicIdentity τ', ?_⟩
    have h := idealSpan_49.2 () τ'
    simp only [← w.toExtOneSmulEq] at h
    exact h.trans hErrBound
  have htermImpl : ∀ τ', dist (w.polynomialIdentity P (x τ')) (w.derivationInProof.coneImpl P sc.n (a (γ, τ')) (E τ')) ≤ sc.e := by
    intro τ'
    by_cases h : (γ, τ') ∈ inrInProof_2
    · simp only [x, dif_pos h]
      exact hSumMemRange τ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) h (E τ') (hDigitsConditionEqBy τ')
    · simp only [x, dif_neg h, w.polynomialIdentityEqZero, ha0 _ h]
      rw [LeDivSelfNonemptyOfSumNeZeroTheory.coneEqZero_4 w.derivationInProof P sc.n (hPeriodicIdentity τ')]
      exact (le_of_eq (dist_self _)).trans he0.le
  have hsum : dist (boxSum Finset.univ fun τ' => w.polynomialIdentity P (x τ'))
      (boxSum Finset.univ fun τ' => w.derivationInProof.coneImpl P sc.n (a (γ, τ')) (E τ')) ≤ Fintype.card w.D * sc.e := by
    refine (distBound_7 _ _ _).trans ?_
    calc _ ≤ ∑ rangeIoi_17 : L ≃ₐ[ℚ] L, sc.e := Finset.sum_le_sum fun τ' _ => htermImpl τ'
      _ = Fintype.card w.D * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hOrderOfEqCard]
  have hst : ∀ α, MeasurableCondition sc.n (a (γ, α)) := by
    intro α
    by_cases h : (γ, α) ∈ inrInProof_2
    · exact (J ⟨(γ, α), h⟩).of_applyInProof
    · rw [ha0 _ h]; exact LeDivSelfNonemptyOfSumNeZeroTheory.measurableCondition_3 sc.n
  have hvan : ∀ α, (∀ i ∈ (Finset.univ.filter fun τ' => (γ, τ') ∈ inrInProof_2), id i ≠ α) → a (γ, α) = 0 := by
    intro α hα
    by_contra hne'
    refine hα α (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) rfl
    by_contra hl
    exact hne' (ha0 _ hl)
  have hcone : (boxSum (Finset.univ.filter fun τ' => (γ, τ') ∈ inrInProof_2)
      fun τ' => w.derivationInProof.coneImpl P sc.n (a (γ, τ')) (E τ')) =
      boxSum Finset.univ fun τ' => w.derivationInProof.coneImpl P sc.n (a (γ, τ')) (E τ') :=
    w.derivationInProof.spanIdentity_20 P sc.n (fun τ' => a (γ, τ')) hst E squarefreeInProof_10 _ id (fun i _ j _ h => h) hvan
  refine ⟨P, errInProof_14, E, squarefreeInProof_10, ?_⟩
  rw [hcone, hlpImpl, ← (w.polynomialIdentityIdentity_4 hMemCoeIdentity (boxSum Finset.univ x)).2]
  refine (TranscendentalAevalCondition.subLeDist_9 _ _).trans ?_
  refine (dist_triangle _ (boxSum Finset.univ fun τ' => w.polynomialIdentity P (x τ')) _).trans ?_
  have hfin : 20 * (Fintype.card w.D : ℝ) * sc.e + sc.e + Fintype.card w.D * sc.e ≤
      100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
    rw [hOrderOfEqCard]
    have h1 : 0 ≤ (Fintype.card w.D : ℝ) * sc.e := by positivity
    nlinarith
  exact (add_le_add hPc hsum).trans hfin

theorem zModGt_24 [DecidableEq (L ≃ₐ[ℚ] L)] {sc : UltrafilterTendstoAtTopRepData} {ν : Type} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (inrInProof_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ inrInProof_2, a i = 0)
    (J : ∀ i : inrInProof_2, w.AtTopMeasureCondition sc i.1.2 (AlgebraicNumbersImpl i.1.1) (a i.1)) (hc : w.algebraMapInProof ≤ sc.T) (γ : ν)
    {X : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hX : IsUniformLocal X) :
    ∃ P ∈ sc.ω.S, ∃ s : Finset (L ≃ₐ[ℚ] L), (∀ τ', τ' ∈ s ↔ (γ, τ') ∈ inrInProof_2) ∧
      ∃ E : (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun o τ' => E τ' o) ∧
      |radius (w.spanUniv_11 inrInProof_2 J γ X) - radius (boxSum s fun τ' => w.derivationInProof.coneImpl P sc.n (a (γ, τ')) (E τ'))| ≤
        100 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * sc.T := by
  obtain ⟨P, hP, E, hE, hb⟩ := zModGt_59 w inrInProof_2 ha0 J hc γ hX
  refine ⟨P, hP, _, ?_, E, by convert hE, hb⟩
  intro τ'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory.HconeSysTheory
