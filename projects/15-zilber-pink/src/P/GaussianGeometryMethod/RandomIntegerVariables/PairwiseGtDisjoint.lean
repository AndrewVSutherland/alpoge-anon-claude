module

public import P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIndepFun
import P.Framework.SubmoduleSystems.MeasuredSystems.Ultralimit
import P.ResidueGeometry.ScaleRegimes.IocFilter
import P.ResidueGeometry.PrimeErrorTerms.PairwiseLeLog

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace UltrafilterFilterAtTopUniformOnData
variable (R : UltrafilterFilterAtTopUniformOnData)

theorem powLeCard_13 : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.subInProof i).card := by
  filter_upwards [R.hJImpl.eventually_ge_atTop (361 ^ 2)] with i hi
  have hJ1 : (1 : ℝ) ≤ R.J i ^ 10 := one_le_pow₀ (by linarith)
  set n := ⌊R.J i ^ 10⌋₊
  have hn1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.2 hJ1
  have hlt : R.J i ^ 10 < n + 1 := Nat.lt_floor_add_one _
  have hle : (n : ℝ) ≤ R.J i ^ 10 := Nat.floor_le (by linarith)
  have hLeTransIdentity_3 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsub : ResidueGeometry.UltrafilterTendstoAtTopRepData.iocFilter n ⊆ R.subInProof i := by
    intro P hP
    simp only [ResidueGeometry.UltrafilterTendstoAtTopRepData.iocFilter, Finset.mem_filter, Finset.mem_Ioc] at hP
    have h1 : (n : ℝ) + 1 ≤ P := by exact_mod_cast hP.1.1
    have h2 : (P : ℝ) ≤ 2 * n := by exact_mod_cast hP.1.2
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), ?_⟩, hP.2⟩
    exact Nat.le_floor (by linarith)
  have h9Impl := ResidueGeometry.UltrafilterTendstoAtTopRepData.powLeIocFilter (n := n) hi (by linarith)
  have hc : ((ResidueGeometry.UltrafilterTendstoAtTopRepData.iocFilter n).card : ℝ) ≤ (R.subInProof i).card := by
    exact_mod_cast Finset.card_le_card hsub
  have h0 : 0 ≤ R.J i ^ 9 := pow_nonneg (by linarith) _
  linarith

private theorem oneLeCard_5 :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.subInProof i).card :=
  Filter.Eventually.and (R.hU (R.hJImpl.eventually_ge_atTop 1)) (R.hU R.powLeCard_13)

private theorem cardStrictBound_8 : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.subInProof i).card :=
  R.oneLeCard_5.mono fun i hi => lt_of_lt_of_le (by have := hi.1; positivity) hi.2

private theorem primeInProof_17 {i P : ℕ} (h : P ∈ R.subInProof i) : P.Prime :=
  (Finset.mem_filter.1 h).2

private theorem tendstoIff_5 {A : Set (ℕ × ℕ)} :
    A ∈ R.algebraMapGt ↔ Tendsto (R.ncardCard A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def filterInProof_10 (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ :=
  (R.subInProof i).filter fun P => (i, P) ∉ A

private theorem filterIff_17 {A : Set (ℕ × ℕ)} {i P : ℕ} :
    P ∈ R.filterInProof_10 A i ↔ P ∈ R.subInProof i ∧ (i, P) ∉ A := by
  classical
  simp [filterInProof_10]

private theorem ncardCardEqFilter (A : Set (ℕ × ℕ)) (i : ℕ) :
    R.ncardCard A i = ((R.filterInProof_10 A i).card : ℝ) / (R.subInProof i).card := by
  have e : ({P | P ∈ R.subInProof i ∧ (i, P) ∉ A} : Set ℕ) = ↑(R.filterInProof_10 A i) := by
    ext P
    simp [filterIff_17]
  rw [ncardCard, e, Set.ncard_coe_finset]

private theorem powNonneg (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.ncardCard A i := by
  unfold ncardCard
  positivity

private theorem aMembership_36 {A : Set (ℕ × ℕ)}
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.subInProof i, (i, P) ∈ A) : A ∈ R.algebraMapGt := by
  refine R.tendstoIff_5.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  rw [ncardCardEqFilter, Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun P hP =>
    (R.filterIff_17.1 hP).2 (hi P (R.filterIff_17.1 hP).1))]
  simp

instance : R.algebraMapGt.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.ncardCard ∅) (R.U : Filter ℕ) (𝓝 0) := R.tendstoIff_5.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.ncardCard ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.cardStrictBound_8.mono fun i hi => ?_)
    have hmiss : R.filterInProof_10 ∅ i = R.subInProof i := Finset.ext fun P => by simp [filterIff_17]
    rw [ncardCardEqFilter, hmiss, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

instance : R.filterPrimes.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.algebraMapGt :=
    R.aMembership_36 (Eventually.of_forall fun _ _ hP => R.primeInProof_17 hP)
  obtain ⟨p, hCoeffMemComap, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), hCoeffMemComap⟩

theorem tendstoFilter_4 : Tendsto Prod.fst R.algebraMapGt (R.U : Filter ℕ) :=
  fun _ hS => R.aMembership_36 (Eventually.mono hS fun _ hi _ _ => hi)

theorem tendstoFilterPrimes : Tendsto Prod.fst R.filterPrimes (R.U : Filter ℕ) :=
  R.tendstoFilter_4.comp tendsto_comap

theorem aMembershipEventuallyMem : ∀ᶠ p in R.algebraMapGt, p.2 ∈ R.subInProof p.1 :=
  R.aMembership_36 (Eventually.of_forall fun _ _ hP => hP)

theorem primeLePow {i P : ℕ} (h : P ∈ R.subInProof i) (hJImpl : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨hI, hP⟩ := Finset.mem_filter.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hI
  have hhi : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨hP, Nat.ceil_le.1 h1, hhi, ?_⟩
  have := Nat.le_ceil (R.J i ^ 10)
  exact_mod_cast (hhi.trans (by simp [P₀]; linarith) : (P : ℝ) ≤ 2 * (R.P₀ i : ℝ))

theorem filterPrimesIffPrime {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.filterPrimes, q p) ↔ ∀ᶠ p in R.algebraMapGt, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  refine eventually_comap.trans (eventually_congr (Eventually.of_forall fun b => ?_))
  refine ⟨fun H h => H _ rfl, ?_⟩
  rintro H ⟨i, P, hP⟩ rfl
  exact H hP

theorem tendstoIffSqueezeZeroNotMem (supportLeLog : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((supportLeLog i).card : ℝ) ≤ δ i * (R.subInProof i).card) :
    ∀ᶠ p in R.algebraMapGt, p.2 ∉ supportLeLog p.1 := by
  refine squeeze_zero' (Eventually.of_forall (R.powNonneg _)) ?_ hδ
  filter_upwards [h, R.cardStrictBound_8] with i hi hpos
  rw [ncardCardEqFilter, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.filterIff_17.1 hP).2

private theorem tendstoConstNhdsDivAtTopNotMem (supportLeLog : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((supportLeLog i).card : ℝ) ≤ C * R.J i ^ 8) :
    ∀ᶠ p in R.algebraMapGt, p.2 ∉ supportLeLog p.1 := by
  refine R.tendstoIffSqueezeZeroNotMem supportLeLog (fun i => 100 * C / R.J i)
    (tendsto_const_nhds.div_atTop (R.hJImpl.mono_left R.hU)) ?_
  filter_upwards [h, R.oneLeCard_5] with i hi ⟨hJImpl, hc⟩
  have hJ0Impl : 0 < R.J i := by linarith
  calc ((supportLeLog i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

theorem filterMembership_3 (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.algebraMapGt) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subInProof i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algebraMapGt ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => {p | ∀ k ≤ n, p ∈ A k}
  have hB : ∀ n, B n ∈ R.algebraMapGt := fun n =>
    (eventually_all_finite (Set.finite_le_nat n)).2 fun k _ => hA k
  obtain ⟨m, hm, hdiag⟩ := tendstoBound_2 R.U R.hU (fun n i => R.ncardCard (B n) i ≤ 1 / (n + 1))
    fun n => (R.tendstoIff_5.1 (hB n)).eventually (ge_mem_nhds (by positivity))
  refine ⟨fun i => (R.subInProof i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _,
    R.tendstoIff_5.2 ?_, fun k => ?_⟩
  · refine squeeze_zero' (Eventually.of_forall (R.powNonneg _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)
    refine hdiag.mono fun i hi => le_of_eq_of_le ?_ (hi (m i) le_rfl)
    unfold ncardCard
    congr 3
    ext P
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, not_and]
    tauto
  · filter_upwards [hm.eventually_ge_atTop k] with i hi P hP
    exact (Finset.mem_filter.1 hP).2 k hi

theorem powBoundInProof_579 (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.subInProof i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.algebraMapGt, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let supportLeLog : ℕ → Finset ℕ := fun i => (R.subInProof i).filter fun P => 1 / R.J i ^ 2 < f i P
  have valuationCondition_94 := R.tendstoConstNhdsDivAtTopNotMem supportLeLog (C := 2) (by norm_num) ?_
  · filter_upwards [valuationCondition_94, R.aMembershipEventuallyMem] with p h1 h2
    exact not_lt.1 fun hlt => h1 (Finset.mem_filter.2 ⟨h2, hlt⟩)
  filter_upwards [h, R.oneLeCard_5] with i hi ⟨hJImpl, _⟩
  have hJ0Impl : 0 < R.J i := by linarith
  have hc := PrimesCardCondition_2.filterLeMul_3 (R.subInProof i) (fun P hP => R.primeInProof_17 hP) (f i)
    (fun P _ => h0 i P) (by positivity : (0 : ℝ) < 1 / R.J i ^ 2) hi
  have e : 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
  rw [e] at hc
  nlinarith [pow_le_pow_right₀ hJImpl (by norm_num : 6 ≤ 8)]

theorem logLeSubmodule_2 (u : uniformOnInProof) (hu : R.FilterExpCondition_2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.algebraMapGt, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have valuationCondition_94 := R.tendstoConstNhdsDivAtTopNotMem (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|)
    (by positivity) ?_
  · filter_upwards [valuationCondition_94, R.aMembershipEventuallyMem, R.tendstoFilter_4.eventually h0] with p h1 h2 h3 hd
    exact h1 (Nat.mem_primeFactors.2 ⟨R.primeInProof_17 h2, Int.natCast_dvd.1 hd,
      Int.natAbs_ne_zero.2 h3⟩)
  filter_upwards [hC, h0, R.oneLeCard_5] with i hi hu0 ⟨hJImpl, _⟩
  have hc := PrimesCardCondition_2.primeFactorsBound hu0 hi
  have h8Impl : R.J i ≤ R.J i ^ 8 := le_self_pow₀ hJImpl (by norm_num)
  nlinarith [le_abs_self C, abs_nonneg C]

theorem powBoundInProof_58 (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.filterPrimes, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  classical
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg := R.powBoundInProof_579 g (fun i P => by unfold g; split_ifs <;> simp) ?_
  · refine R.filterPrimesIffPrime.2 (hg.mono fun p hp hP => ?_)
    rw [show g p.1 p.2 = max (f p.1 ⟨p.2, hP⟩) 0 by simp [g, hP]] at hp
    exact (le_max_left _ _).trans hp
  filter_upwards [h0, h] with i hi0Impl hi
  refine le_of_eq_of_le ?_ (hi ((R.subInProof i).subtype Nat.Prime))
  rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) (p := Nat.Prime)
    fun P hP => R.primeInProof_17 hP]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [g, P.2, ↓reduceDIte]
  congr 1
  exact max_eq_left (hi0Impl _)

theorem filterPrimes_2 (u : uniformOnInProof) (hu : R.FilterExpCondition_2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.filterPrimesIffPrime.2 ((R.logLeSubmodule_2 u hu h0).mono fun _ hp _ => hp)

private theorem powLeCard_10 (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.algebraMapGt) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [R.tendstoIff_5.1 hS |>.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    R.oneLeCard_5, R.cardStrictBound_8] with i hi ⟨_, hc⟩ hpos
  rw [ncardCardEqFilter, div_le_iff₀ hpos] at hi
  have hsub : R.subInProof i ⊆ S i ∪ R.filterInProof_10 {p | p.2 ∈ S p.1} i := fun P hP => by
    by_cases hS : P ∈ S i
    · exact Finset.mem_union_left _ hS
    · exact Finset.mem_union_right _ (R.filterIff_17.2 ⟨hP, hS⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h' : ((R.subInProof i).card : ℝ) ≤ (S i).card + (R.filterInProof_10 {p | p.2 ∈ S p.1} i).card := by
    exact_mod_cast this
  linarith

private theorem tendstoGtLog_24 :
    Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have hJImpl := R.hJImpl.mono_left R.hU
  have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hJImpl
  have h2 := (tendsto_const_nhds (x := Real.log 2)).div_atTop hJImpl
  have := h2.add (h1.const_mul 10)
  rw [mul_zero, add_zero] at this
  refine this.congr' ((hJImpl.eventually_gt_atTop 0).mono fun i hi => ?_)
  simp only [Function.comp, id]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  field_simp
  push_cast
  ring

private theorem addLePow_98 (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [(R.hJImpl.mono_left R.hU).eventually_ge_atTop (max 1 (200 * m * (2 * |w| + 1)))]
    with i hi
  have hJ1 : 1 ≤ R.J i := (le_max_left _ _).trans hi
  have e2 : 200 * (m * (2 * |w| + 1)) ≤ R.J i ^ 8 := by
    linarith [le_max_right 1 (200 * m * (2 * |w| + 1)), le_self_pow₀ hJ1 (by norm_num : 8 ≠ 0)]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hJ0Impl : 0 ≤ R.J i := by linarith
  linarith [mul_le_mul_of_nonneg_left e2 hJ0Impl, mul_le_mul_of_nonneg_left hJ1 hm,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self w) hJ0Impl) hm]

theorem pairwiseGtDisjoint_2 (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.subInProof i)
    (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algebraMapGt) (N : ℕ → ℕ) (hN : R.FilterExpCondition_2 (coeffEqSupport N))
    (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧
      (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧
      ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 w) := by
  classical
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.algebraMapGt := by
    have inlInr : ∀ᶠ i in (R.U : Filter ℕ), coeffEqSupport N i ≠ 0 :=
      Eventually.of_forall fun i => Int.natCast_ne_zero.2 (h0 i).ne'
    filter_upwards [hm, R.logLeSubmodule_2 (coeffEqSupport N) hN inlInr] with p h1 h2
    exact Finset.mem_filter.2 ⟨h1, fun hd => h2 (Int.natCast_dvd_natCast.2 hd)⟩
  have key : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧
      (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card →
        ∀ b, w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ)
          ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hc : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have hIcoInclusion : ∀ P ∈ S i, P ∈ R.subInProof i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by nlinarith [one_le_pow₀ (n := 10) hc.1])
      obtain ⟨B, hB1, hB2, frameInProof_3⟩ := PrimesCardCondition_2.pairwiseLeLog (S i)
        (fun P hP => R.primeInProof_17 (hIcoInclusion P hP)) (by nlinarith [hc.1]) hL
        (fun P hP => Real.log_le_log (by exact_mod_cast (R.primeInProof_17 (hIcoInclusion P hP)).pos)
          (R.primeLePow (hIcoInclusion P hP) hc.1).2.2.1) m hc.2
      exact ⟨B, hB1, hB2, fun _ => frameInProof_3⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h => (hc h).elim⟩
  choose B hB1 hB2 frameInProof_3 using key
  refine ⟨fun b i => B i b, fun b i => (hB1 i b).trans (Finset.filter_subset _ _), hB2,
    fun b i P hP => (Finset.mem_filter.1 (hB1 i b hP)).2, fun b => ?_⟩
  have logHeightLeFinrank : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card := by
    filter_upwards [R.oneLeCard_5, R.powLeCard_10 S hS, R.addLePow_98 m w] with i h1 h2 h3
    exact ⟨h1.1, h3.trans h2⟩
  have hlo : Tendsto (fun i => w - L i / R.J i) (R.U : Filter ℕ) (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).sub R.tendstoGtLog_24
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [logHeightLeFinrank] with i hi
    have hJ0Impl : 0 < R.J i := by linarith [hi.1]
    rw [le_div_iff₀ hJ0Impl, sub_mul, div_mul_cancel₀ _ hJ0Impl.ne']
    linarith [(frameInProof_3 i hi b).1]
  · filter_upwards [logHeightLeFinrank] with i hi
    exact (div_le_iff₀ (by linarith [hi.1])).2 (frameInProof_3 i hi b).2

end UltrafilterFilterAtTopUniformOnData

end ArithmeticProofFramework.Ultralimits
