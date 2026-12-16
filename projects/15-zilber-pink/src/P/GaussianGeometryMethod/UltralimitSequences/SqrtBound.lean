module
public import P.GaussianGeometryMethod.UltralimitSequences.MvPolynomialIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.AsymptoticsMeasureRealNonnegTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ}

noncomputable def subringIdentity (W : DistGtValuationSubringFilterDepth R a b c) (d : DistGtValuationSubringFilterDepth.BaseRedAlgebraMapOnFunData R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.detEqFromCols α = k} => d.Z α) fun p => top R.n 1 p.2

def sqrtBound (d : DistGtValuationSubringFilterDepth.BaseRedAlgebraMapOnFunData R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem unionEqNumberField (W : DistGtValuationSubringFilterDepth R a b c) (d : DistGtValuationSubringFilterDepth.BaseRedAlgebraMapOnFunData R) {N : ℕ → ℕ} (hN : R.FilterExpCondition_2 (coeffEqSupport N))
    (inlInr : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (valuationSubringInProof.fin (u β)).SubringLamCondition R ∧ (valuationSubringInProof.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set ProjectiveVarietiesImpl, UltrafilterFilterAtTopUniformOnData.ProjectiveVarietiesPairwiseCondition H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • subringIdentity W d (l β))) ≤ depthInProof_6 R.n r * r * √W.toConeActMulActionDepthData.z2Impl := by
  classical
  obtain ⟨𝒢, h𝒢, hDepGtIdentity, hgood⟩ := W.good (sqrtBound d) (Set.countable_range _)
  obtain ⟨Ps, hsub, hdisj, hN', hTendstoGtLog⟩ := R.pairwiseGtDisjoint_2 𝒢 h𝒢 hDepGtIdentity N hN inlInr m hw
  have hIcoInclusion : ∀ β i, Ps β i ⊆ R.subInProof i := fun β i => (hsub β i).trans (h𝒢 i)
  have hprime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (hIcoInclusion β i hP)).2
  set u : Fin m → ℕ → ℕ := fun β i => ∏ P ∈ Ps β i, P
  have vMemSubmodule_2 : ∀ β i, 0 < u β i := fun β i => Finset.prod_pos fun P hP => (hprime β i P hP).pos
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i) := fun i β β' hNeInProof =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun Q hQ =>
      (Nat.coprime_primes (hprime β i P hP) (hprime β' i Q hQ)).2 fun hPQ =>
        Finset.disjoint_left.1 (hdisj i hNeInProof) hP (hPQ ▸ hQ)
  obtain ⟨H, hH, edgeInProof_6⟩ := mulLeCard_2 d l vMemSubmodule_2 hw hTendstoGtLog hcop hr ht
  have hptImpl : ∀ β, ∃ p : W.B (.fin (u β)), (∀ g ∈ H β, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • subringIdentity W d (l β))) ≤ depthInProof_6 R.n r * r * √W.toConeActMulActionDepthData.z2Impl := by
    intro β
    obtain ⟨K, hK⟩ := hH.projectiveVarietiesIdentity β
    have fderivInProof_22 : ∀ g, g ∈ K ↔ g ∈ H β := fun g => by rw [← SetLike.mem_coe, hK]
    obtain ⟨p, fix, isOpenMemTarget⟩ := mvPolynomialIdentity_10 W.toConeActMulActionDepthData (Ps := Ps β) (hIcoInclusion β)
      (fun P hP => hgood P (hP.mono fun i hi => hsub β i hi)) (finInProof_6 hw (hTendstoGtLog β))
      (σ := {α // d.detEqFromCols α = l β}) (by rw [Fintype.card_subtype]; exact d.card _)
      (fun α => ⟨fun k => ⟨(α.1, k), rfl⟩, d.valuePos_32 α⟩) (d.hElimGt (l β)) hr K
      fun g hg α => edgeInProof_6 β g ((fderivInProof_22 g).1 hg) α α.2
    exact ⟨p, fun g hg => fix g ((fderivInProof_22 g).2 hg), isOpenMemTarget⟩
  choose pt hfix valuationAlgebraMap_5 using hptImpl
  refine ⟨u, pt, fun β => ⟨finInProof_6 hw (hTendstoGtLog β), UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity (hTendstoGtLog β)⟩, hcop, fun β i => ?_,
    fun β i => Nat.Coprime.prod_left fun P hP =>
      (Nat.Prime.coprime_iff_not_dvd (hprime β i P hP)).2 (hN' β i P hP),
    ⟨H, hH, hfix⟩, valuationAlgebraMap_5⟩
  exact Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP Q hQ hNeInProof =>
    Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hprime β i P hP) (hprime β i Q hQ)).2 hNeInProof))
    fun P hP => (hprime β i P hP).squarefree

theorem matrixBound_96 (W : ConeActMulActionDepthData R) {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (isOpenMemTarget : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * matrixInProof x ω - idealEqLog x * e ≤ W.limUnderAtTop 𝔭 x p := by
  have hb := W.matrixBound_9 𝔭 x (r • ω) h
  have hl := W.lamLeDist h x (W.ν 𝔭 (r • ω)) p
  rw [MetricSpaceZeroMulActionCombClass.matrixIdentity_90] at hb
  rw [dist_comm] at hl
  nlinarith [mul_le_mul_of_nonneg_left isOpenMemTarget (show 0 ≤ idealEqLog x from dist_nonneg)]

theorem distLeAdd_21 (W : ConeActMulActionDepthData R) {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (isOpenMemTarget : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * idealEqLog ω + e := by
  have ht := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.hDistIdentity_3 𝔭 (r • ω) h, MetricSpaceZeroMulActionCombClass.valuationIdentity_3] at ht
  linarith

theorem subringIdentityLeMatrix (W : DistGtValuationSubringFilterDepth R a b c) (d : DistGtValuationSubringFilterDepth.BaseRedAlgebraMapOnFunData R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.submoduleRatFunc d x - v * (∑ k, idealEqLog (subringIdentity W d k)) * idealEqLog x ≤ ∑ k, s k * matrixInProof x (subringIdentity W d k) := by
  have key : ∀ k, d.t k * matrixInProof x (subringIdentity W d k) - v * idealEqLog (subringIdentity W d k) * idealEqLog x ≤ s k * matrixInProof x (subringIdentity W d k) := fun k => by
    have h1 := (le_abs_self ((d.t k - s k) * matrixInProof x (subringIdentity W d k))).trans_eq (abs_mul _ _)
    have h2 := mul_le_mul (hs k) ((MetricSpaceZeroMulActionCombClass.matrixLeMul x (subringIdentity W d k)).trans_eq (mul_comm _ _)) (abs_nonneg _)
      ((abs_nonneg _).trans (hs k))
    nlinarith
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key k
  rw [Finset.sum_sub_distrib] at this
  simpa [DistGtValuationSubringFilterDepth.submoduleRatFunc, subringIdentity, Finset.sum_mul, Finset.mul_sum, mul_assoc] using this

theorem tNeZMod (W : DistGtValuationSubringFilterDepth R a b c) (d : DistGtValuationSubringFilterDepth.BaseRedAlgebraMapOnFunData R) {N : ℕ → ℕ} (hN : R.FilterExpCondition_2 (coeffEqSupport N))
    (inlInr : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (hvImpl : 0 < v) :
    ∃ τ : W.toConeActMulActionDepthData.CharZeroInjectiveCondition, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, idealEqLog (subringIdentity W d k) + depthInProof_6 R.n r * √W.toConeActMulActionDepthData.z2Impl) ∧
      ∀ x, W.submoduleRatFunc d x - (v * ∑ k, idealEqLog (subringIdentity W d k) + (∑ k, d.t k) * (depthInProof_6 R.n r * √W.toConeActMulActionDepthData.z2Impl)) * idealEqLog x ≤
        τ.mvPolynomialInProof_4 x := by
  classical
  choose B hB using fun k => expBound_23 (d.valuePos_5 k) hvImpl
  obtain ⟨m, l, hl⟩ := logPos_3 B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  set e := depthInProof_6 R.n r * √W.toConeActMulActionDepthData.z2Impl with measurableEquivPiFinSuccAbove
  have he : 0 ≤ e := by rw [measurableEquivPiFinSuccAbove, depthInProof_6]; positivity
  have ht : ∀ k, ∑ β with l β = k, (r : ℝ) * (v / r) < d.t k := fun k => by
    have := hl fun k' => if k' = k then (r : ℝ) * (v / r) else 0
    rw [Finset.sum_filter, this, mul_div_cancel₀ _ hr'.ne']
    simpa using (hB k).1
  obtain ⟨u, pt, hok, hcop, hArithmeticEqNorm, hN', hfix, valuationAlgebraMap_5⟩ := unionEqNumberField W d hN inlInr l (div_pos hvImpl hr') hr ht
  have hm : (m : ℝ) * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [this]
    exact Finset.sum_le_sum fun k _ => (hB k).1.le
  have hω : ∀ β, idealEqLog (subringIdentity W d (l β)) ≤ ∑ k, idealEqLog (subringIdentity W d k) := fun β =>
    Finset.single_le_sum (f := fun k => idealEqLog (subringIdentity W d k)) (fun k _ => dist_nonneg) (Finset.mem_univ _)
  refine ⟨⟨m, u, pt, fun β => (hok β).1, fun β β' hNeInProof => Eventually.of_forall fun i => hcop i hNeInProof, hArithmeticEqNorm, hfix,
      v * (∑ k, idealEqLog (subringIdentity W d k) + e), fun β => ?_⟩, hN', hm, rfl, fun x => ?_⟩
  ·
    have h1 := distLeAdd_21 W.toConeActMulActionDepthData (hok β).1 (subringIdentity W d (l β)) (r : ℝ≥0) (valuationAlgebraMap_5 β)
    push_cast at h1
    rw [(hok β).2, div_mul_eq_mul_div, div_le_iff₀ hr']
    nlinarith [mul_le_mul_of_nonneg_left h1 hvImpl.le, mul_le_mul_of_nonneg_left (hω β) (mul_nonneg hvImpl.le hr'.le)]
  ·
    have hx : 0 ≤ idealEqLog x := dist_nonneg
    have htermImpl : ∀ β, v * matrixInProof x (subringIdentity W d (l β)) - v * e * idealEqLog x ≤ (valuationSubringInProof.fin (u β)).depth R * W.limUnderAtTop _ x (pt β) := by
      intro β
      have h := matrixBound_96 W.toConeActMulActionDepthData (hok β).1 x (subringIdentity W d (l β)) (r : ℝ≥0) (valuationAlgebraMap_5 β)
      push_cast at h
      rw [(hok β).2, div_mul_eq_mul_div, le_div_iff₀ hr', measurableEquivPiFinSuccAbove]
      nlinarith [mul_le_mul_of_nonneg_left h hvImpl.le]
    have hsum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => htermImpl β
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hSLeUniv : ∑ β, v * matrixInProof x (subringIdentity W d (l β)) = ∑ k, (B k * v) * matrixInProof x (subringIdentity W d k) := by
      rw [hl fun k => v * matrixInProof x (subringIdentity W d k)]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hlam := subringIdentityLeMatrix W d (s := fun k => B k * v) (v := v)
      (fun k => abs_le.2 ⟨by linarith [(hB k).1], by linarith [(hB k).2]⟩) x
    have hmul := mul_le_mul_of_nonneg_right hm (mul_nonneg he hx)
    change _ ≤ ∑ β, (valuationSubringInProof.fin (u β)).depth R * W.limUnderAtTop _ x (pt β)
    nlinarith [hsum, hSLeUniv, hlam, hmul]

end ArithmeticProofFramework.Ultralimits.AsymptoticsMeasureRealNonnegTheory
