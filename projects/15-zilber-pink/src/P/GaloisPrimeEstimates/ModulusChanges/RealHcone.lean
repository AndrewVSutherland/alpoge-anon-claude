module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound2
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData}

private theorem addBound_297 {β γ : Type} (E : MixedSampleSpace → β) (f : γ → β) (V V' : MixedSampleSpace → γ) :
    eventProbability (fun o => E o ≠ f (V' o)) ≤ eventProbability (fun o => E o ≠ f (V o)) + eventProbability (fun o => V o ≠ V' o) := by
  unfold eventProbability
  calc productUniformMeasure.real {o | E o ≠ f (V' o)} ≤ productUniformMeasure.real ({o | E o ≠ f (V o)} ∪ {o | V o ≠ V' o}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro o ho
        by_contra hc
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc ho
        exact ho (by rw [hc.1, hc.2])
    _ ≤ productUniformMeasure.real {o | E o ≠ f (V o)} + productUniformMeasure.real {o | V o ≠ V' o} := measureReal_union_le _ _

open Classical in
private theorem PairMemDomUpperData.realInProof_28 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : ν → MixedSampleSpace → 𝓞 L} (h : w.ScCondition P n ε E V)
    (i : ν × (L ≃ₐ[ℚ] L)) : IsUniformLocal (E i) :=
  ZeroFreeHalfPlane.evalAddMonoidHomZMod h.1 i

open Classical in
private theorem PairMemDomUpperData.locGt_11 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : ν → MixedSampleSpace → 𝓞 L} (h : w.ScCondition P n ε E V) (g : mixedRenamingGroup) :
    IsUniformLocal fun o i => moveVar g⁻¹ (E i) o :=
  h.1.locInProof g⁻¹

theorem PairMemDomUpperData.spanGt {ν : Type} [Fintype ν] [DecidableEq ν] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → ν × (L ≃ₐ[ℚ] L)) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0)
    (ha : ∀ α, MeasurableCondition sc.n (a α)) {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.NeZeroSubmoduleZModDigitsData sc.ω (e i).2 (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.subalgebraInProof sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, MixedSampleSpace → expIdentity w.D (q i)) (hZImpl : ∀ i ∈ s, IsUniformLocal (Z i)) (V : ν → MixedSampleSpace → 𝓞 L)
    (hV : ∀ i ∈ s, V (e i).1 = w.submoduleInProof_5 1 (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10)
    (heImpl : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (logInProof_163 : Real.log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ Real.exp sc.T) (hG : 50 * w.algebraMapInProof * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.SubmoduleZModCondition sc a V (boxSum s fun i => (J i).Y (Z i)) := by
  rename_i hdec _
  clear hdec
  classical
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have hep := sc.valuePos
  have he1 : sc.e ≤ 1 / 100 := sc.addLeLog.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hc1 : (1 : ℝ) ≤ w.algebraMapInProof := hd1Impl.trans hdc
  have hLogBound : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hScInProof_2 : (0 : ℝ) < G₀ := by linarith
  have hNe : (0 : ℝ) ≤ N * e₀ := by positivity
  have hMulEqLeMulOfOneLeLeft_8 : e₀ ≤ N * e₀ := le_mul_of_one_le_left he₀.le hLogBound
  have hOneBound_35 : e₀ ≤ 1 := by linarith
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  have frameInProof_2 : S ≤ 3 * N * G₀ := by
    have h := mul_le_mul_of_nonneg_left hG₀ (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [hSdef]
    linarith
  have hPowEqLeRfl : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by rw [hSdef]; positivity
  have hL0Impl : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, hSdef]
    have h := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ G₀ + 2) (by positivity : (0 : ℝ) ≤ N)
    linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have hGLeLamIdentity : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log hNpos hN'
        _ = sc.T := Real.log_exp _
    have h6Impl : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos hPowEqLeRfl
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) hNpos).ne' (div_pos hScInProof_2 he₀).ne',
            Real.log_mul (by norm_num) hNpos.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨submoduleInProof_23, hLdef⟩ : ∃ submoduleInProof_23 : ℝ, submoduleInProof_23 = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← hLdef] at hL0Impl hL
  obtain ⟨matrixInProof_38, hMatrixAlgebraMap⟩ : ∃ matrixInProof_38 : ℝ, matrixInProof_38 = N * G₀ + w.algebraMapInProof * N * S * submoduleInProof_23 := ⟨_, rfl⟩
  have hSLImpl : S * submoduleInProof_23 ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul frameInProof_2 hL hL0Impl (by positivity)
  have hc0 : 0 ≤ w.algebraMapInProof := by linarith
  have hMatrixIdentity_11 : 0 ≤ matrixInProof_38 := by
    rw [hMatrixAlgebraMap]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have h2 : 0 ≤ w.algebraMapInProof * (N : ℝ) * (S * submoduleInProof_23) := mul_nonneg (by positivity) (mul_nonneg hS0 hL0Impl)
    nlinarith
  have cardInProof_125 : (1 : ℝ) ≤ N * sc.T := one_le_mul_of_one_le_of_one_le hLogBound (by linarith)
  have hClosedBallMembership : (0 : ℝ) ≤ N ^ 2 * sc.T * G₀ := by positivity
  have hA : (N : ℝ) * G₀ ≤ N ^ 2 * sc.T * G₀ := by
    have h := mul_le_mul_of_nonneg_left cardInProof_125 (by positivity : (0 : ℝ) ≤ N * G₀)
    calc (N : ℝ) * G₀ = N * G₀ * 1 := by ring
      _ ≤ N * G₀ * (N * sc.T) := h
      _ = N ^ 2 * sc.T * G₀ := by ring
  have hB : (1 : ℝ) ≤ N ^ 2 * sc.T * G₀ := le_trans (one_le_mul_of_one_le_of_one_le hLogBound hG₀) hA
  have hcXImpl : N ^ 2 * sc.T * G₀ ≤ w.algebraMapInProof * (N ^ 2 * sc.T * G₀) := le_mul_of_one_le_left hClosedBallMembership hc1
  have hCoeffMemSubring : 50 * (w.algebraMapInProof * (N ^ 2 * sc.T * G₀)) ≤ sc.G := by
    have e : 50 * (w.algebraMapInProof * (N ^ 2 * sc.T * G₀)) = 50 * w.algebraMapInProof * (N : ℝ) ^ 2 * sc.T * G₀ := by ring
    rw [e]; exact hG
  have hHt : matrixInProof_38 ≤ sc.G := by
    have h1 : w.algebraMapInProof * (N : ℝ) * (S * submoduleInProof_23) ≤ w.algebraMapInProof * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left hSLImpl (by positivity)
    have h2 : (N : ℝ) * G₀ ≤ w.algebraMapInProof * (N ^ 2 * sc.T * G₀) := hA.trans hcXImpl
    have h5 : w.algebraMapInProof * N * ((3 * N * G₀) * (3 * sc.T)) = 9 * (w.algebraMapInProof * (N ^ 2 * sc.T * G₀)) := by ring
    have h6Impl : w.algebraMapInProof * N * S * submoduleInProof_23 = w.algebraMapInProof * N * (S * submoduleInProof_23) := by ring
    rw [hMatrixAlgebraMap, h6Impl]
    linarith
  have hSLeSubmoduleCompletion : 2 * S ≤ sc.G := by linarith
  have hMulEqOneLeMulOfOneLeOfOneLe_5 : (1 : ℝ) ≤ N * sc.T * G₀ := one_le_mul_of_one_le_of_one_le cardInProof_125 hG₀
  have hNX : (N : ℝ) ≤ N ^ 2 * sc.T * G₀ := by
    have h := mul_le_mul_of_nonneg_left hMulEqOneLeMulOfOneLeOfOneLe_5 (by positivity : (0 : ℝ) ≤ N)
    calc (N : ℝ) = N * 1 := by ring
      _ ≤ N * (N * sc.T * G₀) := h
      _ = N ^ 2 * sc.T * G₀ := by ring
  have hMulBound_25 : (N : ℝ) ≤ sc.G := by linarith
  have rangeConst : w.algebraMapInProof ≤ w.algebraMapInProof * (N ^ 2 * sc.T * G₀) := le_mul_of_one_le_right hc0 hB
  have hDLeCard : (Fintype.card w.D : ℝ) ≤ sc.G := by linarith
  have hG : (100 : ℝ) ≤ sc.G := hT.trans hIndepGt
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * matrixInProof_38) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.hPowBound
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 2 ^ 3) = sc.G ^ 20 / (8 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have hPowEqPowLeOne_2 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have hGammaEqGammaPosOfPos : (64 : ℝ) ≤ sc.G ^ 14 :=
      calc (64 : ℝ) ≤ 100 ^ 14 := by norm_num
        _ ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
    have hPowBound_4 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) hMulBound_25 3
    have hReal : S ≤ sc.G := by linarith
    have hPowEqMulLeMul_2 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul hReal hPowBound_4 (by positivity) (by linarith)
    have hCsubN : S * N ^ 3 * matrixInProof_38 ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul hPowEqMulLeMul_2 hHt hMatrixIdentity_11 (by positivity)
    have hX : 0 ≤ S * N ^ 3 * matrixInProof_38 := mul_nonneg (mul_nonneg hS0 (by positivity)) hMatrixIdentity_11
    have hCardIdentity_73 : (Fintype.card w.D : ℝ) * (S * N ^ 3 * matrixInProof_38) ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) :=
      mul_le_mul hDLeCard hCsubN hX (by linarith)
    have hX' : 0 ≤ (Fintype.card w.D : ℝ) * (S * N ^ 3 * matrixInProof_38) := mul_nonneg (by positivity) hX
    have h8Impl : (Fintype.card w.D : ℝ) * (S * N ^ 3 * matrixInProof_38) * sc.e ^ 17 ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) * 1 :=
      mul_le_mul hCardIdentity_73 hPowEqPowLeOne_2 (by positivity) (by positivity)
    have hMap_14 : 0 ≤ sc.G ^ 6 := by positivity
    have hMDivisibility := mul_le_mul_of_nonneg_right hGammaEqGammaPosOfPos hMap_14
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * matrixInProof_38) * (8 * sc.e ^ 17) =
        64 * ((Fintype.card w.D : ℝ) * (S * N ^ 3 * matrixInProof_38) * sc.e ^ 17) := by ring
    have e2 : sc.G * (sc.G * sc.G ^ 3 * sc.G) * 1 = sc.G ^ 6 := by ring
    have e3Impl : sc.G ^ 14 * sc.G ^ 6 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at h8Impl
    rw [e3Impl] at hMDivisibility
    linarith
  have hValueNonneg_27 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * G₀ + w.algebraMapInProof * N * S * Real.log (2 * S / e₀))) /
      (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    rw [← hLdef, ← hMatrixAlgebraMap]; exact hΛ
  obtain ⟨hLamMembership, hOrderOfEqP⟩ := w.spanGtDist s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω hω
    (fun i hi => ((J i).topInProof_2 _ (hZImpl i hi)).eNNRealLeBall) (fun i hi => (J i).approx _ (hZImpl i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ hOneBound_35 (by positivity) hSdef hValueNonneg_27
  simp only [one_smul] at hLamMembership hOrderOfEqP
  rw [← hLdef, ← hMatrixAlgebraMap] at hLamMembership
  refine ⟨w.spanEqZero_5 s _ fun i hi => ((J i).topInProof_2 _ (hZImpl i hi)).eNNRealLeBall,
    PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hLamMembership hSLeSubmoduleCompletion hHt (by linarith), ?_⟩
  have hCardEqStep := TotalDegreeRegularCondition.inductionOnEmptyMem (ω := sc.ω) s (fun _ => ε₀)
    (fun i P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.DigitsCondition P sc.n sc.τ E (fun o => lieLeNorm (w.linearIndependentMemSubmodule (e i).2) (Z i o)) →
      dist (w.polynomialIdentity P ((J i).Y (Z i))) (w.derivationInProof.coneImpl P sc.n (a (e i)) E) ≤ e₀)
    fun i hi => (J i).names (Z i) (hZImpl i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at hCardEqStep
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have hPolynomialIdentity_3 : (s.card : ℝ) * ε₀ ≤ N * ε₀ := mul_le_mul_of_nonneg_right hsN hε₀
  have hSmoothHypersurfacesEqIdx : (s.card : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by linarith
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := sc.ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) hCardEqStep hOrderOfEqP) hSmoothHypersurfacesEqIdx ?_
  rintro P _ ⟨hn, hm⟩ E hE
  have hHyx := w.realInProof_28 hE
  have hci := w.spanIdentity_20 P sc.n a ha E hE.1 s e he ha0
  have submoduleZMod_124 : ∀ i ∈ s, eventProbability (fun o => E (e i) o ≠ w.fractionRingAlgebraMap P sc.n (lieLeNorm (w.linearIndependentMemSubmodule (e i).2) (Z i o))) ≤ sc.τ := by
    intro i hi
    have h1 := hE.2 (e i).1 (e i).2
    rw [hV i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.fractionRingAlgebraMap P sc.n) (w.toExtOneSmulEq (e i).2 (Z i) o)
  calc dist (w.polynomialIdentity P (boxSum s fun i => (J i).Y (Z i))) (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E i))
      = dist (w.polynomialIdentity P (boxSum s fun i => (J i).Y (Z i)))
          (boxSum s fun i => w.derivationInProof.coneImpl P sc.n (a (e i)) (E (e i))) :=
        congrArg (fun z => dist (w.polynomialIdentity P (boxSum s fun i => (J i).Y (Z i))) z) hci.symm
    _ ≤ dist (w.polynomialIdentity P (boxSum s fun i => (J i).Y (Z i))) (boxSum s fun i => w.polynomialIdentity P ((J i).Y (Z i))) +
          dist (boxSum s fun i => w.polynomialIdentity P ((J i).Y (Z i)))
            (boxSum s fun i => w.derivationInProof.coneImpl P sc.n (a (e i)) (E (e i))) := dist_triangle _ _ _
    _ ≤ (20 * N * e₀ + sc.e / 2) +
          ∑ i ∈ s, dist (w.polynomialIdentity P ((J i).Y (Z i))) (w.derivationInProof.coneImpl P sc.n (a (e i)) (E (e i))) :=
        add_le_add hm (distBound_7 _ _ _)
    _ ≤ (20 * N * e₀ + sc.e / 2) + ∑ i ∈ s, e₀ := by
        gcongr with i hi
        exact hn i hi (E (e i)) ⟨hHyx (e i), submoduleZMod_124 i hi⟩
    _ ≤ sc.e := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have constantZeroNumberField : (s.card : ℝ) * e₀ ≤ N * e₀ := mul_le_mul_of_nonneg_right hsN he₀.le
        linarith

theorem PairMemDomUpperData.SubmoduleZModCondition.g {ν : Type} [Fintype ν] [DecidableEq ν] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → MixedSampleSpace → 𝓞 L} {x : w.W.M.F} (h : w.SubmoduleZModCondition sc a V x) (hω : w.subalgebraInProof sc.ω)
    (ha : ∀ i, MeasurableCondition sc.n (a i)) (hV : ∀ α, Loc (V α)) (g : mixedRenamingGroup) :
    w.SubmoduleZModCondition sc a (fun α => moveVar g (V α)) (g • x) := by
  rename_i hdec
  clear hdec
  classical
  obtain ⟨hm, ⟨y, hy, hd⟩, hM⟩ := h
  refine ⟨?_, ⟨g • y, PairMemDomUpperData.IsRat.g w hy g, ?_⟩, ?_⟩
  · rw [(actIndEq g x).2]; exact hm
  · rw [_root_.dist_smul]; exact hd
  · refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := sc.ω) hM le_rfl ?_
    intro P errInProof_14 hQ E hE
    have hP : P ∈ w.submoduleAddSubmonoid := hω errInProof_14
    have hHyx : ∀ i, IsUniformLocal (E i) := w.realInProof_28 hE
    set E' : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n) := fun i => moveVar g⁻¹ (E i) with matrixDep_18
    have hgEImpl : ∀ i, moveVar g (E' i) = E i := fun i => ExportDependsOnTheory.zIdentity_4 g (E i)
    have hByIdentity_25 : w.ScCondition P sc.n sc.τ E' V := by
      refine ⟨w.locGt_11 hE g, fun α τ' => ?_⟩
      have hloc : Loc (fun o => E' (α, τ') o ≠ w.fractionRingAlgebraMap P sc.n (τ' • V α o)) :=
        (Loc.evalEqZero ((hHyx (α, τ')).1.locInProof g⁻¹) ((hV α).comp fun v : 𝓞 L => w.fractionRingAlgebraMap P sc.n (τ' • v))).comp
          fun p => p.1 ≠ p.2
      rw [← locIdentity_2 g hloc]
      have e1 : moveVar g (fun o => E' (α, τ') o ≠ w.fractionRingAlgebraMap P sc.n (τ' • V α o)) =
          fun o => moveVar g (E' (α, τ')) o ≠ w.fractionRingAlgebraMap P sc.n (τ' • moveVar g (V α) o) := rfl
      rw [e1, hgEImpl (α, τ')]
      exact hE.2 α τ'
    have h1 := hQ E' hByIdentity_25
    have hcone : ∀ i, w.derivationInProof.coneImpl P sc.n (a i) (E i) = g • w.derivationInProof.coneImpl P sc.n (a i) (E' i) := by
      intro i
      simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl]
      split_ifs with h7
      · rw [← (w.derivationInProof.core P).submoduleLocEq g,
          (ZeroFreeHalfPlane.Cone.spanRange_4 (w.derivationInProof.sys P h7) (ha i)).eqv g (E' i) ((hHyx i).locInProof g⁻¹), hgEImpl i]
      · exact (valueEqZero_4 g).symm
    have prodMulDistribHprod : (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E i)) =
        g • boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E' i) := by
      rw [spanIdentity_2]; simp only [hcone]
    rw [w.polynomialIdentityIdentity_6 hP g x]
    calc dist (g • w.polynomialIdentity P x) (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E i))
        = dist (g • w.polynomialIdentity P x) (g • boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E' i)) :=
          congrArg (fun z => dist (g • w.polynomialIdentity P x) z) prodMulDistribHprod
      _ = dist (w.polynomialIdentity P x) (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E' i)) :=
          _root_.dist_smul g _ _
      _ ≤ sc.e := h1

theorem PairMemDomUpperData.SubmoduleZModCondition.filterLeDist {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {V V' : ν → MixedSampleSpace → 𝓞 L} {x x' : w.W.M.F}
    (h : w.SubmoduleZModCondition sc a V x) (h' : w.SubmoduleZModCondition sc a V' x') (hω : w.subalgebraInProof sc.ω) (hc : w.algebraMapInProof ≤ sc.T)
    (hVV : ∀ α, eventProbability (fun o => V α o ≠ V' α o) ≤ sc.τ / 2)
    (expIdentityBound : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.ScCondition P sc.n (sc.τ / 4) E V) :
    dist x x' ≤ 20 * sc.e := by
  rename_i hdec
  clear hdec
  classical
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.valuePos_2
  have he := sc.valuePos
  have key : sc.ω.EvalGtNcardCondition (1 / 10 + 1 / 10) fun P => dist (w.polynomialIdentity P x) (w.polynomialIdentity P x') ≤ 2 * sc.e := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono (ω := sc.ω) (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt (ω := sc.ω) hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, squarefreeInProof_10, hEV⟩ := expIdentityBound P hP
    have h1 := hx E ⟨squarefreeInProof_10, fun α τ' => (hEV α τ').trans (by linarith)⟩
    have h2 := hx' E ⟨squarefreeInProof_10, fun α τ' =>
      (addBound_297 (E (α, τ')) (fun v => w.fractionRingAlgebraMap P sc.n (τ' • v)) (V α) (V' α)).trans
        (by linarith [hEV α τ', hVV α])⟩
    calc dist (w.polynomialIdentity P x) (w.polynomialIdentity P x')
        ≤ dist (w.polynomialIdentity P x) (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E i)) +
            dist (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n (a i) (E i)) (w.polynomialIdentity P x') :=
          dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add h1 ((dist_comm _ _).trans_le h2)
      _ = 2 * sc.e := by ring
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by have := sc.tEqLeSelfPowLe; have := sc.maxBound; linarith
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.distLeSqrt hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω hω key
    (by have := cardStrictBound w sc hc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
