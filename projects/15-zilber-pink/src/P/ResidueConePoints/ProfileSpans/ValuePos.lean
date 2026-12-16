module
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.PrimeDigitModels.GoodRuleTowers.LamLow
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

theorem spanRange_4 (ha : MeasurableCondition n a) : IsCenteredEquivariant (spanRange S n a) := by
  refine ⟨fun g E hE => ?_, fun E hE => ((S.coneMatrixCondition hE).2 _ (coneSpanRange_2 S ha)).1⟩
  rw [spanRangeEqSpan, spanRangeEqSpan, spanIdentity_2]
  exact spanIdentity fun m hm => (S.eqvReflSubmoduleMatrix (filterZMod ha m) (Finset.mem_range.1 hm)).eqv g E hE

theorem coneSpanRange (ha : MeasurableCondition n a) : Cone (S.rangeEqTop n E) (spanRange S n a E) := by
  exact coneSpanRange_2 S ha

theorem addEqCastAdd (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) (hE : IsUniformLocal E) :
    spanRange S n (a + b) E = spanRange S n a E ⊞₂ spanRange S n b E := by
  have hK := (S.coneMatrixCondition hE).1
  rw [spanRangeEqSpan, spanRangeEqSpan, spanRangeEqSpan, ← hK.spanIdentity_5 (fun m hm => coneZMod S ha (Finset.mem_range.1 hm))
    (fun m hm => coneZMod S hb (Finset.mem_range.1 hm))]
  refine spanIdentity fun m hm => ?_
  rw [zModIdentity_62 ha hb m]
  exact S.addIdentity_39 (filterZMod ha m) (filterZMod hb m) (Finset.mem_range.1 hm) hE

theorem matrixMatrixMembershipMem (ha : MeasurableCondition n a) (t : ℝ≥0) (hE : IsUniformLocal E) : spanRange S n (t • a) E = t • spanRange S n a E := by
  rw [spanRangeEqSpan, spanRangeEqSpan, spanIdentity_3]
  refine spanIdentity fun m hm => ?_
  rw [zModIdentity_61 t m]
  exact S.powIdentity_10 (filterZMod ha m) t (Finset.mem_range.1 hm) hE

theorem valueEqZero_37 (hE : IsUniformLocal E) : spanRange S n 0 E = 0 := by
  rw [spanRangeEqSpan]
  refine spanEqZero_3 fun m hm => ?_
  have : zMod_16 (0 : ℕ → ℝ → ℝ≥0) p m = 0 := by funext μ; simp [zMod_16, ZeroFreeHalfPlane.aevalEqRange]
  rw [this]
  exact valueEqZero_277 S _ (Finset.mem_range.1 hm) hE

theorem matrixIdentity_47 (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) (hE : IsUniformLocal E) :
    conePairing (spanRange S n a E) (spanRange S n b E) = cardEqT p n a b := by
  have hK := (S.coneMatrixCondition hE).1
  have eL : conePairing (spanRange S n a E) (spanRange S n b E) = ∑ m' ∈ Finset.range n, ∑ m ∈ Finset.range n,
      (((min (m' + 1) (m + 1) : ℕ) : ℝ) * weightInner p (zMod_16 b p m') (zMod_16 a p m)) := by
    rw [show spanRange S n b E = boxSum (Finset.range n) (fun m => S.G (zMod_16 b p m) n (m + 1) E) from rfl,
      hK.matrixBound_2 (coneSpanRange_2 S ha) (fun m hm => coneZMod S hb (Finset.mem_range.1 hm))]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    rw [matrixIdentity, spanRangeEqSpan, hK.matrixBound_2 (coneZMod S hb (Finset.mem_range.1 hm'))
      (fun m hm => coneZMod S ha (Finset.mem_range.1 hm))]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact S.gram _ _ n _ _ E (filterZMod hb m') (filterZMod ha m) (Finset.mem_range.1 hm') (Finset.mem_range.1 hm) hE
  rw [eL]
  simp only [weightInner, cardEqT]
  rw [← integral_finset_sum _ (fun i _ => integrableGtMeasure (filterInProof_9 ha i).1 (filterInProof_9 hb i).1)]
  have equivRefl : ∀ m' m, (((min (m' + 1) (m + 1) : ℕ) : ℝ) * ∫ μ, ((zMod_16 b p m' μ : ℝ) * zMod_16 a p m μ) ∂logMeasure p) =
      ∫ μ, (((min (m' + 1) (m + 1) : ℕ) : ℝ) * ((zMod_16 b p m' μ : ℝ) * zMod_16 a p m μ)) ∂logMeasure p := fun m' m =>
    (integral_const_mul _ _).symm
  simp only [equivRefl]
  rw [Finset.sum_congr rfl fun m' _ => (integral_finset_sum _ fun m _ =>
    (integrableGtMeasure (filterZMod hb m').1 (filterZMod ha m).1).const_mul _).symm]
  rw [← integral_finset_sum _ fun m' _ => integrable_finset_sum _ fun m _ =>
    (integrableGtMeasure (filterZMod hb m').1 (filterZMod ha m).1).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [zModEqAdd_5 ha, zModEqAdd_5 hb]
  have h := rangeIdentity_60 (fun i => (ZeroFreeHalfPlane.aevalEqRange p (b i) μ : ℝ)) (fun i => (ZeroFreeHalfPlane.aevalEqRange p (a i) μ : ℝ)) n
  simp only [valueEqZero_250 ha, valueEqZero_250 hb, NNReal.coe_zero, sub_zero] at h
  rw [← Finset.sum_congr rfl fun i _ => mul_comm _ _, ← h]
  refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m _ => ?_
  rw [Nat.succ_min_succ]
  push_cast
  ring

theorem distEqFinrankZMod (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) (hE : IsUniformLocal E) :
    dist (spanRange S n a E) (spanRange S n b E) ^ 2 = finrankZMod p n a b := by
  rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, matrixIdentity_47 S ha ha hE, matrixIdentity_47 S hb hb hE, matrixIdentity_47 S ha hb hE]
  simp only [cardEqT, finrankZMod]
  rw [Finset.sum_congr rfl fun i _ => measurePrimeIdentity_3 (filterInProof_9 ha i).1 (filterInProof_9 hb i).1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem matrixIdentity_119 (ha : MeasurableCondition n a) (hE : IsUniformLocal E) : conePairing (entropyFiltration W E) (spanRange S n a E) = eNNRealLeMetric p n a := by
  have hK := (S.coneMatrixCondition hE).1
  have hF : entropyFiltration W E ∈ yMemSubfield S n E := Cone.gen (Or.inr (Or.inr rfl))
  rw [spanRangeEqSpan, hK.matrixBound_2 hF (fun m hm => coneZMod S ha (Finset.mem_range.1 hm))]
  rw [Finset.sum_congr rfl fun m hm => S.matrixEqMul_2 (filterZMod ha m) (Finset.mem_range.1 hm) hE]
  simp only [weightMass, eNNRealLeMetric]
  rw [← integral_finset_sum _ (fun i _ => integrableGtMeasure_3 (filterInProof_9 ha i).1)]
  rw [Finset.sum_congr rfl fun m _ => (integral_const_mul (((m + 1 : ℕ) : ℝ)) _).symm]
  rw [← integral_finset_sum _ fun m _ => (integrableGtMeasure_3 (filterZMod ha m).1).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [zModEqAdd_5 ha]
  have h := rangeIdentity_72 (fun i => (ZeroFreeHalfPlane.aevalEqRange p (a i) μ : ℝ)) n
  simp only [valueEqZero_250 ha, NNReal.coe_zero, sub_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  ring

theorem matrixIdentity_72 {Δ : Type} {Z : MixedSampleSpace → Δ} (ha : MeasurableCondition n a) (hE : IsUniformLocal E) (hZImpl : Indep E Z) :
    conePairing (entropyFiltration W (pairVariables E Z)) (spanRange S n a E) = eNNRealLeMetric p n a := by
  have hx := (S.coneMatrixCondition hE).2 _ (coneSpanRange_2 S ha)
  have hF : Cone (S.rangeEqTop n E) (entropyFiltration W E) := Cone.gen (Or.inr (Or.inr rfl))
  have hxF := (S.coneMatrixCondition hE).2 _ (Cone.box (coneSpanRange_2 S ha) hF)
  have h := (distIdentity_2 hZImpl hx.1 (matrixCondition hE.1) hxF.1 hx.2 (submoduleMatrix_3 hE.1) ((submoduleMatrixIsClosed Z).1.zero)
    (submoduleMatrix_3 hZImpl.2.1)).2.1
  rw [boxEqTop, matrixEqZero_2, add_zero, ← (entropyFiltration_pair_and_orthogonal_of_indep hZImpl).1] at h
  rw [matrixIdentity, h, matrixIdentity, matrixIdentity_119 S ha hE]

theorem spanRangeIdentity_8 (ha : MeasurableCondition n a) (β : (ZMod (p ^ n))ˣ) (hE : IsUniformLocal E) :
    spanRange S n a (fun ω => β * E ω) = spanRange S n a E := by
  rw [spanRangeEqSpan, spanRangeEqSpan]
  exact spanIdentity fun m hm => S.mulIdentity_30 (j := m + 1) (filterZMod ha m) (Finset.mem_range.1 hm) β hE

theorem spanRangeIdentity_13 (ha : MeasurableCondition n a) (hE : IsUniformLocal E) : spanRange S n a (fun ω => -E ω) = spanRange S n a E := by
  have h := spanRangeIdentity_8 S ha (-1) hE
  simpa using h

theorem submoduleMatrixEqSpanRange {j : ℕ} (ha : MeasurableCondition j a) (hj : j ≤ n) (hE : IsUniformLocal E) :
    IsFixedByStabilizer (lowDigits p j ∘ E) (spanRange S n a E) ∧ spanRange S n a E = spanRange S j a (lowDigits p j ∘ E) := by
  have hEImpl : IsUniformLocal (lowDigits p j ∘ E) := PrimeCharPCondition_3.polynomialIdentity_4 hj hE
  have e : spanRange S n a E = spanRange S j a (lowDigits p j ∘ E) := by
    rw [spanRangeEqSpan, IndepIsDenseTheory.spanIdentity_44 (S.coneMatrixCondition hE).1 hj
      (fun m hm => Cone.gen (Or.inl ⟨_, _, filterZMod ha m, lt_of_lt_of_le hm hj, rfl⟩))]
    · refine spanIdentity fun m hm => ?_
      rw [← S.addIdentityFilterEq (Finset.mem_range.1 hm) hj]
    · intro m hm hmn
      have : zMod_16 a p m = 0 := by
        funext μ
        simp [zMod_16, ZeroFreeHalfPlane.aevalEqRange, ha.2.2.2 m hm, ha.2.2.2 (m + 1) (by omega)]
      rw [this]
      exact valueEqZero_277 S _ hmn hE
  refine ⟨?_, e⟩
  rw [e]
  exact ((S.coneMatrixCondition hEImpl).2 _ (coneSpanRange_2 S ha)).2

theorem spanRangeIdentity_9 {γ : ℝ → ℝ≥0} {j : ℕ} (measurableInProof_42 : Measurable γ) (hBBound_10 : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) (hj : j ≤ n)
    (hE : IsUniformLocal E) :
    spanRange S n (coneInProof_2 j γ) E = S.G (ZeroFreeHalfPlane.aevalEqRange p γ) n j E := by
  have hst := measurableConditionGt (n := n) measurableInProof_42 hBBound_10 hj
  obtain ⟨B, hB⟩ := hBBound_10
  have hpf : IsWindowRangeWeight p (ZeroFreeHalfPlane.aevalEqRange p γ) := filterInProof_7 measurableInProof_42 ⟨B, hB⟩
  rcases j with _ | k
  · rw [S.valueEqZero_21 hpf hE, spanRangeEqSpan]
    refine spanEqZero_3 fun m hm => ?_
    have : zMod_16 (coneInProof_2 0 γ) p m = 0 := by funext μ; simp [zMod_16, ZeroFreeHalfPlane.aevalEqRange, coneInProof_2]
    rw [this]
    exact valueEqZero_277 S _ (Finset.mem_range.1 hm) hE
  · rw [spanRangeEqSpan, (S.coneMatrixCondition hE).1.spanIdentity_9 (Finset.mem_range.2 hj) (coneZMod S hst hj)]
    · rw [zModIdentity_57, if_pos rfl]
    · intro m hm hmkImpl
      rw [zModIdentity_57, if_neg hmkImpl]
      exact valueEqZero_277 S _ (Finset.mem_range.1 hm) hE

theorem spanRangeEqIndicatorIdentity (ha : MeasurableCondition n a) (h1 : a 1 = 0) (hn : 1 ≤ n) (hE : IsUniformLocal E) :
    spanRange S n a E = D.weightedFiltration (ZeroFreeHalfPlane.aevalEqRange p (a 0)) (digitAt p 0 ∘ E) := by
  have hEImpl : IsUniformLocal (lowDigits p 1 ∘ E) := PrimeCharPCondition_3.polynomialIdentity_4 hn hE
  have hpf := filterInProof_9 (p := p) ha 0
  have hd : ∀ m, zMod_16 a p m = if m = 0 then ZeroFreeHalfPlane.aevalEqRange p (a 0) else 0 := by
    intro m
    funext μ
    rcases m with _ | m
    · simp [zMod_16, h1]
    · have h0 : ∀ i, 1 ≤ i → a i = 0 := by
        intro i hi
        induction i with
        | zero => omega
        | succ i ih =>
          rcases Nat.eq_zero_or_pos i with rfl | hi'
          · exact h1
          · funext x; exact le_antisymm ((ha.2.2.1 i x).trans (by rw [ih hi'])) bot_le
      simp [zMod_16, ZeroFreeHalfPlane.aevalEqRange, h0 (m + 1) (by omega), h0 (m + 2) (by omega)]
  rw [spanRangeEqSpan, (S.coneMatrixCondition hE).1.spanIdentity_9 (Finset.mem_range.2 hn) (coneZMod S ha hn)]
  · rw [hd, if_pos rfl]
    have valuationAlgebraMap_5 := S.isAsymptotic_digitFiltration (ZeroFreeHalfPlane.aevalEqRange p (a 0)) 1 (lowDigits p 1 ∘ E) hpf hEImpl
    have hX : truncEntropySum W 1 (lowDigits p 1 ∘ E) = 0 := by
      simp only [truncEntropySum, Finset.range_one, spanIdentity_8]
      haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      rw [show lowDigits p 0 ∘ (lowDigits p 1 ∘ E) = fun _ => (0 : ZMod (p ^ 0)) from funext fun _ => Subsingleton.elim _ _]
      exact valueEqZero_20 _
    rw [hX, iffDistMeasureHy] at valuationAlgebraMap_5
    change S.Z (ZeroFreeHalfPlane.aevalEqRange p (a 0)) 1 (lowDigits p 1 ∘ E) = _
    rw [valuationAlgebraMap_5]
    simp only [digitFiltration, Finset.range_one, spanIdentity_8]
    congr 1
    funext ω
    simp only [Function.comp, digitAt, lowDigits, pow_zero, Nat.div_one, ZMod.val_natCast]
    rw [pow_one, ZMod.natCast_mod]
  · intro m hm hm0
    rw [hd, if_neg hm0]
    exact valueEqZero_277 S _ (Finset.mem_range.1 hm) hE

theorem tendstoGtSingle (hW : IooCondition) {j : ℕ} (hj : j ≤ n) (hE : IsUniformLocal E) :
    spanRange S n (coneInProof_2 j 1) E = entropyFiltration W (lowDigits p j ∘ E) := by
  rw [spanRangeIdentity_9 S (γ := 1) measurable_const ⟨1, fun _ => le_rfl⟩ hj hE]
  have hEImpl : IsUniformLocal (lowDigits p j ∘ E) := PrimeCharPCondition_3.polynomialIdentity_4 hj hE
  rw [show ZeroFreeHalfPlane.aevalEqRange p 1 = indicatorPrime p from rfl, ← S.addIdentityFilterEq le_rfl hj]
  change S.G (indicatorPrime p) j j (lowDigits p j ∘ E) = entropyFiltration W (lowDigits p j ∘ E)
  have hpf := filterIndicatorPrime (p := p)
  have hpmImpl : weightInner p (indicatorPrime p) (indicatorPrime p) = weightMass p (indicatorPrime p) := by
    simp only [weightInner, weightMass]
    congr 1
    funext μ
    simp only [indicatorPrime, Set.indicator]
    split_ifs <;> simp
  have differentiableOnEqExp : weightMass p (indicatorPrime p) = Real.log p := by
    have h1 : ∀ᵐ μ ∂logMeasure p, μ ∉ (Set.Ico (1 : ℝ) p)ᶜ := measure_eq_zero_iff_ae_notMem.1 SubalgebraEndIdemSupportIdentityData_3.measureEqZero
    have h2 := SubalgebraEndIdemSupportIdentityData_3.sNotMem (p := p) (Set.countable_singleton (1 : ℝ))
    have hI : ∀ᵐ μ ∂logMeasure p, (indicatorPrime p μ : ℝ) = 1 := by
      filter_upwards [h1, h2] with μ hμ hμ'
      simp only [Set.mem_compl_iff, not_not] at hμ
      have hMvPolynomialIdentity_16 : μ ∈ windowRange p := by
        rw [hW.1 p]
        exact ⟨lt_of_le_of_ne hμ.1 (fun h => hμ' (Set.mem_singleton_iff.2 h.symm)), hμ.2⟩
      simp [indicatorPrime, Set.indicator_of_mem hMvPolynomialIdentity_16]
    simp only [weightMass]
    rw [integral_congr_ae hI, integral_const, smul_eq_mul, mul_one, ← D.measureIdentity_2 (by have := S.seven_le; omega)]
    exact D.isFiniteMeasureEqReal.2.2
  have hd : dist (S.G (indicatorPrime p) j j (lowDigits p j ∘ E)) (entropyFiltration W (lowDigits p j ∘ E)) ^ 2 = 0 := by
    rw [integrableOnEqIoi, ← matrixEqPow,
      show conePairing (S.G (indicatorPrime p) j j (lowDigits p j ∘ E)) (S.G (indicatorPrime p) j j (lowDigits p j ∘ E)) = _ from
        S.gram _ _ j j j _ hpf hpf le_rfl le_rfl hEImpl,
      matrixIdentity (S.G (indicatorPrime p) j j (lowDigits p j ∘ E)) (entropyFiltration W (lowDigits p j ∘ E)), S.matrixEqMul_2 hpf le_rfl hEImpl,
      radius_sq_entropyFiltration_eq_entropy hEImpl.1, hEImpl.H, ZMod.card, Nat.cast_pow, Real.log_pow, hpmImpl, differentiableOnEqExp, min_self]
    ring
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hd)

theorem valuePos_11 (ha : MeasurableCondition n a) (hE : IsUniformLocal E) {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) : 0 ≤ conePairing (spanRange S n a E) u := by
  rw [matrixIdentity]
  refine le_trans ?_ (matrixBound_2 u _ _)
  refine Finset.sum_nonneg fun m hm => ?_
  rw [matrixIdentity]
  have hj := Finset.mem_range.1 hm
  exact matrixNonneg (S.eqvReflSubmoduleMatrix (filterZMod ha m) hj) (S.diffHj (filterZMod ha m) (filterZMod ha m) le_rfl le_rfl hj) hE hu

end ZeroFreeHalfPlane.Cone
