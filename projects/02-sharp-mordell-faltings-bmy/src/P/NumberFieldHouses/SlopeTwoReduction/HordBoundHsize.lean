import P.NumberFieldHouses.SlopeTwoReduction.Place
import P.NumberFieldHouses.SlopeTwoReduction.MassLeMul

open scoped BigOperators
open Classical
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

open FactorialOrderCondition ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials in
theorem hordBoundHsize : FactorialOrderCondition := by
  intro h2 hloc hcc hfin hinf hsum idealSpan_48 hstepImpl hmono F _ _ x θ a b r hr hb hθ hFinrankIdentity hineq
  have hr2Impl : 2 ≤ r := by omega
  have habc : a * b * (a + b) ≠ 0 := hb.eq.2
  have hS : ∀ v, v ∈ idealNeZero a b habc ↔ a * b * (a + b) ∈ v.asIdeal := asIdealIff a b habc
  have hordBound := hsum F x θ a b (idealNeZero a b habc) (top a b) (integralIdentityCoeffIdentity a b) (low a b) hb hS
    (fun v _ => ⟨coeffLeTop a b v, valuationIdentityIdentity_34 a b v⟩) (lowBound a b)
  dsimp only at hordBound
  obtain ⟨A1, A2, BallEncardCondition, BallSigCondition, BallDifferentiableOnCondition⟩ := hordBound
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hENNRealGt : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ eNNRealLeMetric v := fun v => Real.log_nonneg (by
    have : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this)
  have ha0 : a ≠ 0 := fun h => habc (by rw [h]; ring)
  have hb0Impl : b ≠ 0 := fun h => habc (by rw [h]; ring)
  have hAlgebraMapNeHv : a + b ≠ 0 := fun h => habc (by rw [h]; ring)
  have hordImpl : ∀ v, ∀ i, valuationIdentity v (![a, b, a + b] i) ≤ valuationIdentity v (a * b * (a + b)) := by
    intro v i
    rw [orderIdentity_2 v (mul_ne_zero ha0 hb0Impl) hAlgebraMapNeHv, orderIdentity_2 v ha0 hb0Impl]
    fin_cases i <;> simp <;> omega
  have hex : ∀ v, integralIdentityCoeffIdentity a b v ≤ valuationIdentity v (a * b * (a + b)) := fun v => (Nat.sub_le _ _).trans (hordImpl v _)
  have hSumIdentity_84 : 0 ≤ ∑ v ∈ idealNeZero a b habc, (integralIdentityCoeffIdentity a b v : ℝ) * eNNRealLeMetric v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (hENNRealGt v)
  have hr' : (10 : ℝ) ≤ r := by exact_mod_cast hr
  have h4 : (4 * r : ℝ) ≤ θ := by
    have hSumBound_8 : ∑ v ∈ idealNeZero a b habc, (integralIdentityCoeffIdentity a b v : ℝ) * eNNRealLeMetric v ≤
        ∑ v ∈ idealNeZero a b habc, (valuationIdentity v (a * b * (a + b)) : ℝ) * eNNRealLeMetric v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hex v) (hENNRealGt v)
    have h1 : (finrank ℚ F : ℝ) * (3 * AbcStatement.ht x - 8) ≤ finrank ℚ F * (3 * θ) := by linarith
    have := le_of_mul_le_mul_left h1 hd
    nlinarith
  have hT := valuePos_73 r (by omega)
  have hk := expIff r (by omega)
  have hValuePos_26 : 0 ≤ θ := le_trans (valueNonneg_7 a) hb.le.1
  choose t ht using jLeFinrank hcc hr2Impl hfin hinf hb h4 (idealNeZero a b habc) hS
  refine ⟨⟨θ, expBound r, valuationIdentity_4 a b t, (fun f => f.hNeBoundedDegree), (fun f => f.lead ^ existsSubalgebraAlgebraicIndependent r),
      (fun f => existsSubalgebraAlgebraicIndependent r * f.shiftExpBound), (fun f ψ => ∏ s, f.natDegreeIdentity s ^ (ψ s : ℕ)),
      (fun f ψ => ∑ s, (ψ s : ℕ) * f.inlInProof_13 s), use hcc hr2Impl θ a b (idealNeZero a b habc) t,
      idealNeZero a b habc, idealInclusion hcc hr2Impl a b, up hcc hr2Impl θ a b t, (fun v => .inr (low a b v)),
      evalNeTop hcc hr2Impl θ a b t, 250000 * r + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun i => ?_, ?_⟩
  · refine ⟨hb.le.2.2.2, topLePow r (by omega), fun l => ?_⟩
    obtain ⟨hw0, hwk⟩ := (idealSpan_48 r (existsSubalgebraAlgebraicIndependent r) (numberFieldAbcStatement r) (.inr 0) hT hk).1 l
    refine ⟨hw0, hwk, ?_⟩
    rcases l with i | ⟨f, i⟩
    · fin_cases i
      · exact ⟨idealAbsNorm_9 h2 hloc hb.mem.1, by simpa [valuationIdentity_4, expBound] using hb.le.1⟩
      · exact ⟨idealAbsNorm_9 h2 hloc hb.mem.2, by simpa [valuationIdentity_4, expBound] using hb.le.2.1⟩
    · exact ⟨((ht f).1.flat.2 i).1, by simpa [valuationIdentity_4, expBound] using ((ht f).1.flat.2 i).2⟩
  · intro f
    refine ⟨(idealSpan_48 r (existsSubalgebraAlgebraicIndependent r) (numberFieldAbcStatement r) f hT hk).2.1, ?_⟩
    rw [aevalEqAlgebraMap_13 a b t f (renameIdentity_20 f)]
    exact (ht f).1.rel
  · intro f
    refine ⟨(idealSpan_48 r (existsSubalgebraAlgebraicIndependent r) (numberFieldAbcStatement r) f hT hk).2.2.1, ?_, ?_⟩
    · rw [map_pow]; exact pow_ne_zero _ (coeffNeZero_4 θ a b t (ht f).1)
    · rw [map_pow]
      calc varLocalHeight (aeval (valuationIdentity_4 a b t) f.lead ^ existsSubalgebraAlgebraicIndependent r) ≤ existsSubalgebraAlgebraicIndependent r * varLocalHeight (aeval (valuationIdentity_4 a b t) f.lead) := powEqMul_9 _ _
        _ ≤ existsSubalgebraAlgebraicIndependent r * (f.shiftExpBound * θ) := by gcongr; exact aevalLeMul_2 θ a b t (ht f).1 hValuePos_26
        _ = _ := by push_cast; ring
  · intro f ψ _
    refine ⟨(idealSpan_48 r (existsSubalgebraAlgebraicIndependent r) (numberFieldAbcStatement r) f hT hk).2.2.2.2 ψ, ?_⟩
    rw [map_prod]
    refine (prodEqSum_9 _ _).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [map_pow, aevalEqAlgebraMap_13 a b t f (renameIdentity_17 f s)]
    refine (powEqMul_9 _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ht f).1.form s).2 (by positivity)
  · intro v hvImpl ψ hψ
    show _ ∈ v.asIdeal ^ ⌈updateBoundMvPolynomial_2 hcc hr2Impl θ a b t (idealInclusion hcc hr2Impl a b v) (.inl v)⌉₊
    generalize hf : idealInclusion hcc hr2Impl a b v = f at hψ ⊢
    have hmem := (Finset.mem_filter.1 hψ).2 (.inl v) ⟨hvImpl, hf⟩
    have hNeInProof : ∀ s, aeval (elimValueValue a b (t f)) (f.natDegreeIdentity s) ≠ 0 := fun s => ((ht f).1.form s).1
    apply xMemAsIdeal
    have heq : aeval (valuationIdentity_4 a b t) (∏ s, f.natDegreeIdentity s ^ (ψ s : ℕ)) =
        ∏ s, aeval (elimValueValue a b (t f)) (f.natDegreeIdentity s) ^ (ψ s : ℕ) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun s _ => by rw [map_pow, aevalEqAlgebraMap_13 a b t f (renameIdentity_17 f s)]
    rw [heq, cardGt_6 v _ _ (fun s => pow_ne_zero _ (hNeInProof s))]
    simp only [orderIdentity_3 v (hNeInProof _)]
    rw [Nat.ceil_le]
    push_cast
    exact hmem
  · intro v ψ hψ
    show v _ * Real.exp (evalNeTop hcc hr2Impl θ a b t v + _) ≤ _
    unfold evalNeTop
    have hmem := (Finset.mem_filter.1 hψ).2 (.inr v) rfl
    generalize hj : low a b v = j at hψ hmem ⊢
    have hNeInProof : ∀ s, ((aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.natDegreeIdentity (Sum.inr j : FrameTopSideSideData r) s) : 𝓞 F) : F) ≠ 0 := fun s h =>
      ((ht (.inr j)).1.form s).1 (by exact_mod_cast h)
    have hpos : ∀ s, 0 < v ((aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.natDegreeIdentity (Sum.inr j : FrameTopSideSideData r) s) : 𝓞 F) : F) := fun s =>
      (InfinitePlace.pos_iff).2 (hNeInProof s)
    have heq : aeval (valuationIdentity_4 a b t) (∏ s, FrameTopSideSideData.natDegreeIdentity (Sum.inr j : FrameTopSideSideData r) s ^ (ψ s : ℕ)) =
        ∏ s, aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.natDegreeIdentity (Sum.inr j : FrameTopSideSideData r) s) ^ (ψ s : ℕ) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun s _ => by rw [map_pow, aevalEqAlgebraMap_13 a b t _ (renameIdentity_17 _ s)]
    have hlead : FrameTopSideSideData.lead (Sum.inr j : FrameTopSideSideData r) = FrameTopSideSideData.natDegreeIdentity (Sum.inr j : FrameTopSideSideData r) 5 := by
      simp [FrameTopSideSideData.lead, FrameTopSideSideData.mvPolynomialIdentity, FrameTopSideSideData.shift, FrameTopSideSideData.e, FrameTopSideSideData.natDegreeIdentity]
    have heq' : aeval (valuationIdentity_4 a b t) (FrameTopSideSideData.lead (Sum.inr j : FrameTopSideSideData r) ^ existsSubalgebraAlgebraicIndependent r) =
        aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.natDegreeIdentity (Sum.inr j : FrameTopSideSideData r) 5) ^ existsSubalgebraAlgebraicIndependent r := by
      rw [map_pow, aevalEqAlgebraMap_13 a b t _ (renameEqLead _), hlead]
    rw [heq, heq']
    push_cast
    rw [map_prod, map_pow]
    simp only [map_pow]
    have hA : 0 < ∏ s, v ((aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.natDegreeIdentity (Sum.inr j : FrameTopSideSideData r) s) : 𝓞 F) : F) ^ (ψ s : ℕ) :=
      Finset.prod_pos fun s _ => pow_pos (hpos s) _
    rw [← Real.exp_log hA, ← Real.exp_log (pow_pos (hpos 5) _), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
      Real.log_prod fun s _ => (pow_pos (hpos s) _).ne', Real.log_pow]
    simp only [Real.log_pow]
    have differentiableOnEqExp : ∀ s, Real.log (v ((aeval (elimValueValue a b (t (.inr j))) (FrameTopSideSideData.natDegreeIdentity (Sum.inr j : FrameTopSideSideData r) s) : 𝓞 F) : F)) =
        FrameTopSideSideData.inlInProof_13 (Sum.inr j : FrameTopSideSideData r) s * θ - updateBound θ a b t (.inr j) (.inr v) s := fun s => by
      show _ = _ - (_ - _); ring
    simp only [differentiableOnEqExp]
    have hlo : FrameTopSideSideData.leastShift (Sum.inr j : FrameTopSideSideData r) (updateBound θ a b t (.inr j) (.inr v)) = updateBound θ a b t (.inr j) (.inr v) 5 := by
      simp [FrameTopSideSideData.leastShift, FrameTopSideSideData.e]
    have valuationInProof_86 : (FrameTopSideSideData.shiftExpBound (Sum.inr j : FrameTopSideSideData r) : ℝ) = FrameTopSideSideData.inlInProof_13 (Sum.inr j : FrameTopSideSideData r) 5 := by
      simp [FrameTopSideSideData.shiftExpBound, FrameTopSideSideData.shift, FrameTopSideSideData.e, FrameTopSideSideData.inlInProof_13, FrameTopSideSideData.expBound]
    rw [hlo]
    push_cast
    rw [valuationInProof_86]
    have h2 : ∑ s, (ψ s : ℝ) * (FrameTopSideSideData.inlInProof_13 (Sum.inr j : FrameTopSideSideData r) s * θ - updateBound θ a b t (.inr j) (.inr v) s) =
        (∑ s, (ψ s : ℝ) * FrameTopSideSideData.inlInProof_13 (Sum.inr j : FrameTopSideSideData r) s) * θ - ∑ s, (ψ s : ℝ) * updateBound θ a b t (.inr j) (.inr v) s := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h2]
    push_cast at hmem
    nlinarith [hmem]
  · have hR : cfInProof F ≤ θ := by
      have h := hb.le.2.2.2
      unfold logFinrank_4 at h
      push_cast at h
      nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
    exact massLeMul _ hENNRealGt (fun v => by positivity) (logNonneg_44 hcc hr2Impl θ a b _ t ht)
      (fun v hvImpl => powBoundInProof_196 hcc hr2Impl θ a b _ t ht v hvImpl (oneLeValuationIdentity_2 v habc ((hS v).1 hvImpl)) (hex v))
      (logLow hcc hr2Impl θ a b _ t ht) (by exact_mod_cast InfinitePlace.sum_mult_eq) BallEncardCondition BallDifferentiableOnCondition hR h4
      (by exact_mod_cast valuePos_73 r (by omega)) (by positivity) hd.le (powBoundInProof_643 r (by omega))
  · have hP : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (logNonneg_44 hcc hr2Impl θ a b _ t ht v)
    have hT' : (existsSubalgebraAlgebraicIndependent r : ℝ) = 100000 * r := by unfold existsSubalgebraAlgebraicIndependent; push_cast; ring
    have hF := Finset.sum_le_sum fun v hvImpl => mul_le_mul_of_nonneg_right
      (valuationIdentityBound_6 hcc hr2Impl θ a b (idealNeZero a b habc) t ht v hvImpl) (hENNRealGt v)
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => mul_le_mul_of_nonneg_left
      (logBound_267 hcc hr2Impl θ a b (idealNeZero a b habc) t ht v) (by positivity : (0 : ℝ) ≤ v.mult)
    have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hL : (r : ℝ) * ∑ v ∈ idealNeZero a b habc, (logIdealInclusion hcc hr2Impl a b v : ℝ) * eNNRealLeMetric v ≤
        r * ∑ v ∈ idealNeZero a b habc, ((min (integralIdentityCoeffIdentity a b v) 1 : ℕ) : ℝ) * eNNRealLeMetric v +
        (r + 2) * ∑ v ∈ idealNeZero a b habc, (multiplicityAsIdeal v : ℝ) * eNNRealLeMetric v + ∑ v ∈ idealNeZero a b habc, (integralIdentityCoeffIdentity a b v : ℝ) * eNNRealLeMetric v := by
      have := Finset.sum_le_sum fun v (_ : v ∈ idealNeZero a b habc) => mul_le_mul_of_nonneg_right
        (by exact_mod_cast (matrixIdentity_209 hcc hr2Impl a b v).2.2 : (r : ℝ) * (logIdealInclusion hcc hr2Impl a b v : ℝ) ≤
          r * ((min (integralIdentityCoeffIdentity a b v) 1 : ℕ) : ℝ) + (r + 2) * (multiplicityAsIdeal v : ℝ) + (integralIdentityCoeffIdentity a b v : ℝ)) (hENNRealGt v)
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at this
      linarith [this]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hF
    simp only [← mul_assoc a b (a + b)] at hF
    have hI' : ∀ v : InfinitePlace F, (v.mult : ℝ) * ((100000 * r - 100003 : ℝ) *
        (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) - (600000 * r ^ 2 + 20 * r)) =
        (100000 * r - 100003 : ℝ) * ((v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)))) -
        (600000 * r ^ 2 + 20 * r) * (v.mult : ℝ) := fun v => by ring
    simp only [hI', Finset.sum_sub_distrib, ← Finset.mul_sum, hm] at hI
    set MatrixCondition_3 := ∑ v ∈ idealNeZero a b habc, (integralIdentityCoeffIdentity a b v : ℝ) * eNNRealLeMetric v with matrixCondition_103
    set OfAssociativeAlgebraOfAssociativeTheory_2 := ∑ v ∈ idealNeZero a b habc, (valuationIdentity v (![b, a, a] (top a b v)) : ℝ) * eNNRealLeMetric v with valuationIdentityTop_2
    set SL := ∑ v ∈ idealNeZero a b habc, (logIdealInclusion hcc hr2Impl a b v : ℝ) * eNNRealLeMetric v with leadInProof_17
    set valuationIdentity_254 := ∑ v ∈ idealNeZero a b habc, (valuationIdentity v (a * b * (a + b)) : ℝ) * eNNRealLeMetric v with valuationIdentity_255
    set PP := ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) with infinitePlaceMult_14
    have G := addLeMatrixCondition r (finrank ℚ F) (AbcStatement.ht x) θ (AbcStatement.logarithmicRadical x) (cfInProof F) _ _ _ _ _ _ _ hr' hd hθ hFinrankIdentity hineq
      hSumIdentity_84 hP hL BallSigCondition BallDifferentiableOnCondition A1 A2 BallEncardCondition
    rw [hT'] at hF
    beta_reduce
    push_cast
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (le_trans G (le_trans (le_of_eq ?_) (add_le_add hF hI)))
    · clear * -; ring
    · clear_value MatrixCondition_3 OfAssociativeAlgebraOfAssociativeTheory_2 SL valuationIdentity_254 PP
      clear * -
      ring
  · exact ⟨rfl, rfl⟩
  · intro p _ hp B A P hExpBound_9 hP
    have hk3 := coeffLeCard r (by omega)
    have hPowEqPolynomial : existsSubalgebraAlgebraicIndependent r * symbolInProof r < p := by have := addBound_105 r (by omega); omega
    have hp2 : p ≠ 2 := by have := addBound_105 r (by omega); unfold existsSubalgebraAlgebraicIndependent at this hPowEqPolynomial; omega
    have hNatDegreeLeN : P ∈ submoduleDep p _ (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 3 := by
      have h3 := (hstepImpl p r (.inr 0) Empty (fun e => e.elim) (fun e => e.elim) (B 0) (A 0) hp2
        (by have := addLeLog r (by omega) (.inr 0 : FrameTopSideSideData r); omega) (hExpBound_9 0) (fun e => e.elim)).1
      rw [← hP (.inr 0)]; exact h3
    refine ⟨?_, fun f => ?_⟩
    · have := powMemDep hNatDegreeLeN (existsSubalgebraAlgebraicIndependent r)
      rw [depIffSupport] at this ⊢
      intro m hm
      refine (this m hm).trans ?_
      have : (existsSubalgebraAlgebraicIndependent r : ℝ) * 3 ≤ numberFieldAbcStatement r := by exact_mod_cast (by
          have h8Impl : 3 ≤ symbolInProof r := by unfold symbolInProof; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
          have := addBound_105 r (by omega)
          have := Nat.mul_le_mul_left (existsSubalgebraAlgebraicIndependent r) h8Impl
          omega : existsSubalgebraAlgebraicIndependent r * 3 ≤ numberFieldAbcStatement r)
      exact_mod_cast this
    · have hO := hstepImpl p r f {w : PlaceImpl F // placeInProof_11 hcc hr2Impl a b (idealNeZero a b habc) f w}
        (fun w => updateBound θ a b t f w.1) (fun w => mvPolynomialInProof_4 hcc hr2Impl θ a b t f w.1) (B f.fieldIdentity) (A f.fieldIdentity) hp2
        (by have := addLeLog r (by omega) f; omega) (hExpBound_9 _) (fun w => updateBoundMvPolynomial hcc hr2Impl θ a b _ t ht f w.1 w.2)
      rw [hP f] at hO
      have hmem := Submodule.mem_inf.1 hO.2
      refine hmono p (IhCases r) (FrameTopSideSideData r) {w : PlaceImpl F // placeInProof_11 hcc hr2Impl a b (idealNeZero a b habc) f w} (expBound r)
        (fun f => f.hNeBoundedDegree) f.natDegreeIdentity f.inlInProof_13 (fun w => updateBound θ a b t f w.1) (symbolInProof r) (existsSubalgebraAlgebraicIndependent r) (numberFieldAbcStatement r)
        (250000 * r + 1 + existsSubalgebraAlgebraicIndependent r * f.shiftExpBound) (f.shiftExpBound + 5 / 2 + 1 / (2 * p))
        (fun w => f.leastShift (updateBound θ a b t f w.1) + mvPolynomialInProof_4 hcc hr2Impl θ a b t f w.1 +
          (1 / 2 - 1 / (2 * p)) * updateBound θ a b t f w.1 1) f.lead P (use hcc hr2Impl θ a b (idealNeZero a b habc) t f)
        (fun w s => (updateBoundMvPolynomial hcc hr2Impl θ a b _ t ht f w.1 w.2).nonneg s)
        (fun s => (idealSpan_48 r (existsSubalgebraAlgebraicIndependent r) (numberFieldAbcStatement r) f hT hk).2.2.2.1 s) hmem.1 hmem.2 ?_ hk3 ?_
      · have hp' : (existsSubalgebraAlgebraicIndependent r : ℝ) < p := by exact_mod_cast hPowEqPolynomial.trans_le' (Nat.le_mul_of_pos_right _ (by unfold symbolInProof; positivity))
        have h1 : (existsSubalgebraAlgebraicIndependent r : ℝ) * (1 / (2 * p)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith [(by positivity : (0 : ℝ) ≤ existsSubalgebraAlgebraicIndependent r)])]; linarith
        have hT' : (existsSubalgebraAlgebraicIndependent r : ℝ) = 100000 * r := by unfold existsSubalgebraAlgebraicIndependent; push_cast; ring
        have e1 : (existsSubalgebraAlgebraicIndependent r : ℝ) * (f.shiftExpBound + 5 / 2 + 1 / (2 * p)) =
            existsSubalgebraAlgebraicIndependent r * f.shiftExpBound + 250000    * r + existsSubalgebraAlgebraicIndependent r * (1 / (2 * p)) := by
          linear_combination (5 / 2 : ℝ) * hT'
        refine le_trans (le_of_eq e1) ?_
        push_cast
        linarith
      · intro ψ hψ
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w hw => ?_⟩
        have h := hψ ⟨w, hw⟩
        have hPrimrecSuccIdentity := (updateBoundMvPolynomial hcc hr2Impl θ a b _ t ht f w hw).nonneg 1
        have hp' : (existsSubalgebraAlgebraicIndependent r : ℝ) ≤ p := by
          exact_mod_cast (hPowEqPolynomial.trans_le' (Nat.le_mul_of_pos_right _ (by unfold symbolInProof; positivity))).le
        have hLtOfLtOfLeIdentity : (0 : ℝ) < existsSubalgebraAlgebraicIndependent r := by exact_mod_cast hT
        have hq : 1 / (2 * (p : ℝ)) ≤ 1 / (2 * existsSubalgebraAlgebraicIndependent r) := one_div_le_one_div_of_le (by linarith) (by linarith)
        have key : (existsSubalgebraAlgebraicIndependent r : ℝ) * ((1 / 2 - 1 / (2 * existsSubalgebraAlgebraicIndependent r)) * updateBound θ a b t f w 1) ≤
            existsSubalgebraAlgebraicIndependent r * ((1 / 2 - 1 / (2 * p)) * updateBound θ a b t f w 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hPrimrecSuccIdentity) hLtOfLtOfLeIdentity.le
        unfold updateBoundMvPolynomial_2
        simp only at h
        nlinarith [key, h]

end Arithmetic.Flat.SlopeTwoReduction
