module
public import P.GaussianGeometryEstimates.Ultralimits.IsBigOCompTendsto

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.IsBigOReflAsymptoticsTheory
variable {R : UltrafilterFilterAtTopUniformOnData}

theorem primeLtOne {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.filterPrimes, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra hNeInProof
  obtain ⟨p, hp, hq⟩ :=
    ((R.tendstoFilterPrimes.eventually (Ultrafilter.eventually_not.2 hNeInProof)).and h).exists
  exact hp ⟨p.2, hq⟩

theorem subsingletonElimInProof_3 {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → submoduleProjectiveVarieties} {E}
    (h : @UltrafilterFilterAtTopUniformOnData.FilterPrimesPrimesCondition R σ _ d Z E) : @UltrafilterFilterAtTopUniformOnData.FilterPrimesPrimesCondition R σ _ d' Z E := by
  obtain rfl := Subsingleton.elim d d'
  exact h

theorem tendstoGtLog_6 :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.filterPrimes (𝓝 0) := by
  have hJImpl := UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R)
  have hIcoInclusion : Tendsto (fun i => R.n * (Real.log (2 * R.J i ^ 10) / R.J i))
      (R.U : Filter ℕ) (𝓝 0) := by
    have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hJImpl
    have h2 : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hJImpl
    refine Tendsto.congr' ?_ (by simpa using (h2.add (hl.const_mul 10)).const_mul (R.n : ℝ))
    filter_upwards [hJImpl.eventually_gt_atTop 0] with i hi
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    push_cast
    ring
  have hmem : ∀ᶠ p in R.filterPrimes, (p.2 : ℕ) ∈ R.subInProof p.1 :=
    R.filterPrimesIffPrime.2 (R.aMembershipEventuallyMem.mono fun _ hp _ => hp)
  refine squeeze_zero' ?_ ?_ (hIcoInclusion.comp R.tendstoFilterPrimes)
  · filter_upwards [R.tendstoFilterPrimes.eventually (hJImpl.eventually_gt_atTop 0)] with p hp
    exact div_nonneg (Real.log_natCast_nonneg _) hp.le
  · filter_upwards [hmem, R.tendstoFilterPrimes.eventually (hJImpl.eventually_ge_atTop 1)] with p hp h1
    have hP := (R.primeLePow hp h1).2.2.1
    have hpos : (0 : ℝ) < (p.2 : ℕ) := by exact_mod_cast p.2.2.pos
    simp only [Function.comp_apply]
    rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.log_le_log hpos hP) (by linarith)) (Nat.cast_nonneg _)

theorem tendstoGtAtTop_18 {D : ∀ p : ℕ × Nat.Primes, MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.filterPrimes, Loc (D p))
    (h : (fun p => eventProbability fun ω => D p ω ≠ 0) =O[R.filterPrimes] fun p => 1 / R.J p.1) :
    Tendsto (fun p => ResidueGeometry.H (D p)) R.filterPrimes (𝓝 0) := by
  have hJ0Impl : Tendsto (fun p : ℕ × Nat.Primes => 1 / R.J p.1) R.filterPrimes (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp ((UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R)).comp R.tendstoFilterPrimes)
  have hε : Tendsto (fun p => eventProbability fun ω => D p ω ≠ 0) R.filterPrimes (𝓝 0) := h.trans_tendsto hJ0Impl
  have differentiableOnEqExp : Tendsto (fun p => (eventProbability fun ω => D p ω ≠ 0) * Real.log (((p.2 : ℕ) ^ R.n : ℕ) : ℝ))
      R.filterPrimes (𝓝 0) := by
    refine (h.mul (isBigO_refl
      (fun p : ℕ × Nat.Primes => Real.log (((p.2 : ℕ) ^ R.n : ℕ) : ℝ)) _)).trans_tendsto ?_
    exact (tendstoGtLog_6 (R := R)).congr fun p => by ring
  have hsum := ((Real.binEntropy_continuous.tendsto 0).comp hε).add differentiableOnEqExp
  rw [Real.binEntropy_zero, zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun p => ResidueGeometry.valueNonneg_20 _) ?_ hsum
  filter_upwards [l] with p hp
  have hF := ResidueGeometry.binEntropyBound_2 hp 0
  rw [ZMod.card] at hF
  exact hF

theorem tendstoGtFilterPrimes {Z : Unit → submoduleProjectiveVarieties} {E E'} (h : R.FilterPrimesPrimesCondition Z E) (h' : R.FilterPrimesPrimesCondition Z E') :
    Tendsto (fun p => ResidueGeometry.H fun ω => E p () ω - E' p () ω) R.filterPrimes (𝓝 0) := by
  refine tendstoGtAtTop_18 ?_ ?_
  · filter_upwards [h.1, h'.1] with p hp hp'
    exact (hp.1.evalEqZero hp'.1).comp fun x => x.1 () - x.2 ()
  refine (isBigO_of_le _ fun p => ?_).trans (h.2.add h'.2)
  have hle : (eventProbability fun ω => E p () ω - E' p () ω ≠ 0) ≤
      (eventProbability fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)) +
        eventProbability fun ω => ∃ α, E' p α ω ≠ (Z α p.1 ω : ZMod _) := by
    refine (measureReal_mono fun ω (hω : E p () ω - E' p () ω ≠ 0) => ?_).trans
      (measureReal_union_le _ _)
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
    exact hω (by rw [hn.1 (), hn.2 (), sub_self])
  have h0 : ∀ A : MixedSampleSpace → Prop, 0 ≤ eventProbability A := fun _ => measureReal_nonneg
  rw [Real.norm_of_nonneg (h0 _), Real.norm_of_nonneg (add_nonneg (h0 _) (h0 _))]
  exact hle

end ArithmeticProofFramework.Ultralimits.IsBigOReflAsymptoticsTheory
