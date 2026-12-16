module

public import P.GaussianGeometryEstimates.Ultralimits.SubLeDist
import P.GaussianGeometryEstimates.Ultralimits.DistLeLam
import P.GaussianGeometryEstimates.Ultralimits.CastAddEqV
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
private theorem valueNonneg_235 (τ : S.valuationLePow_3.CharZeroInjectiveCondition) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (τ.ok ⟨0, hm⟩).2.1.filterGtLog.2 dist_nonneg).trans (τ.hValuationSubringBound ⟨0, hm⟩)

private theorem boundNonneg (τ : S.valuationLePow_3.CharZeroInjectiveCondition) : 0 ≤ τ.bound := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  · simp [ConeActMulActionDepthData.CharZeroInjectiveCondition.bound, hm]
  · exact mul_nonneg (by positivity) (S.valueNonneg_235 τ hm)

private theorem pairwiseEqValuationBound (τ : S.valuationLePow_3.CharZeroInjectiveCondition) :
    ∃ (g : ProjectiveVarietiesImpl) (I : Fin τ.m → ℕ → Finset MixedAlphabetIndex) (n : Fin τ.m → S.MvPolynomialAevalCondition),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.IntegralIdentityFilterCondition (τ.u k) (n k) ∧
        S.mvPolynomialEqAeval (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ valueEqZero_7 (τ.u k i), ∀ h ∈ adjoinLeSubmodule (coordinatePartition (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  have one := fun k => S.existsLinkFin (τ.ok k)
    (fun i => (adjoinLeSubmodule (coordinatePartition (I k i))).comap (MulAut.conj (g i)).symm.toMonoidHom) (τ.pt k) fun h hh =>
      fix k h (hH k ▸ fun i ω m hm => congrFun (hh i ω) ⟨m, hm⟩)
  choose n valuationLePow e fixed using one
  refine ⟨g, I, n, hI, fun k => ⟨valuationLePow k, e k, fun i ℓ hℓ h hh => fixed k i ℓ hℓ _ ?_⟩⟩
  simpa [Subgroup.mem_comap, mul_assoc] using hh

theorem filterLeBound (τ : S.valuationLePow_3.CharZeroInjectiveCondition) : ∃ ν : ℕ → ArithmeticGaussianGeometry.CharZeroInjectiveCondition S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.InlCondition y x.1 → Tendsto (fun i => S.d.suppLog (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.mvPolynomialInProof_4 x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (y i) ∧
      BinaryForms.IsIntegerStepWithin (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ RadialMetricAction.radius (y i).shiftByNegFirstMoment ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.suppLog (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨fun _ => .triv S.A, fun i ℓ h => absurd h (Finset.notMem_empty ℓ), fun x y hy => ?_,
      fun y ρ c ε hε hy => ?_⟩
    · simpa [ArakelovDegree.trivIdentity, ConeActMulActionDepthData.CharZeroInjectiveCondition.mvPolynomialInProof_4] using (IntegralIdentityLogCondition.tendstoBound_3 hy.1).1
    · filter_upwards [hy, S.lamPos] with i hi pos
      simp only [ArakelovDegree.trivIdentity, ConeActMulActionDepthData.CharZeroInjectiveCondition.bound, hm]
      have := S.d.valueNonneg_4 hi.1
      have := mul_pos hε pos
      norm_num
      linarith
  obtain ⟨g, I, n, hI, hn⟩ := S.pairwiseEqValuationBound τ
  choose ν detEqFromCols mem pts sum using fun i =>
    suppEqSum hm (fun k => τ.u k i) (fun k => n k i) fun k => (hn k).1.1 i
  refine ⟨ν, fun i ℓ h => ⟨_, Nat.dvd_of_mem_primeFactors (primeFactorsIff.1 (mem i ℓ h))⟩, fun x y hy => ?_,
    fun y ρ c ε hε hy => ?_⟩
  · have isRelPrimeBind : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
      simp only [Pairwise, eventually_all]
      exact fun k k' h => τ.disjointSpan h
    have lim := (IntegralIdentityLogCondition.tendstoBound_3 hy.1).1.sub
      (tendsto_finsetSum Finset.univ fun k _ => S.tendstoGtLog_11 (τ.ok k) hy (hn k).1)
    simp only [fun k => (hn k).2.1] at lim
    refine lim.congr' ?_
    filter_upwards [isRelPrimeBind] with i hi
    rw [ArakelovDegree.suppLog, sum i hi fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p, sub_div, Finset.sum_div]
  ·
    obtain ⟨a, close, ha⟩ : ∃ a, 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c < τ.bound * c + ε / 2 ∧ τ.𝔞 < a := by
      have cont : ContinuousAt (fun a => 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c) τ.𝔞 := by fun_prop
      exact (((cont.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi τ.𝔞))).exists
    have a0 : 0 ≤ a := (S.valueNonneg_235 τ hm).trans ha.le
    have size := eventually_all.2 fun k => S.distLeLam_2 (τ.ok k) (hn k).1 (a := a)
      ((hn k).2.1 ▸ (τ.hValuationSubringBound k).trans_lt ha)
    filter_upwards [hy, size, S.oneLeLam_3, S.logBound_146 (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m)
      (mul_nonneg S.hA.nonneg (by positivity)) (Nat.cast_nonneg _) a0 (half_pos hε)]
      with i ⟨fin, int, hρ, hc⟩ size ⟨hl, hJImpl, _⟩ err
    have ssImpl := S.hA.clsInProof_5 τ.m (fun k => I k i) (g i) (ν i) (detEqFromCols i) (a * (S.lam i * R.J i)) (hI i)
      (fun ℓ hℓ h hh => pts i ℓ ▸ (hn _).2.2 i ℓ (mem i ℓ hℓ) h hh) (fun k => le_trans ?_ (size k)) _ _ fin int
    · have main := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (a * (S.lam i * R.J i)) by positivity)
      have := mul_le_mul_of_nonneg_right close.le (show 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i by positivity)
      linarith [err _ (Nat.cast_nonneg _) hρ]
    · rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [pts i ℓ, (Finset.mem_filter.1 hℓ).2]]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ =>
        mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
      exact (Finset.mem_filter.1 hℓ).2 ▸ mem i ℓ (Finset.mem_filter.1 hℓ).1

theorem ssImpl (τ : S.valuationLePow_3.CharZeroInjectiveCondition) (x : S.X) : -S.D x + τ.mvPolynomialInProof_4 x ≤ τ.bound * idealEqLog x := by
  obtain ⟨ν, -, lim, bound⟩ := S.filterLeBound τ
  obtain ⟨y, hy, least⟩ := S.inlConditionIdentity x
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨K, hK⟩ := hρ.bound
  have range : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) := by
    filter_upwards [hK, R.powBoundInProof_359 K (s := 1 / 10) (t := 1 / 2) (by norm_num) one_pos, S.oneLeLam_3] with i h₁ h₂ h
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h.2.1) _)] at h₁
    linarith
  have le : ∀ ε > 0, -(S.ht y - τ.mvPolynomialInProof_4 x) ≤ τ.bound * (idealEqLog x + ε) + ε := fun ε hε => by
    have norm := S.lamBound_33 hy.tendstoGtLam.2.1 (lt_add_of_pos_right _ hε)
    refine le_of_tendsto (lim x y hy).neg ?_
    filter_upwards [bound y ρ (idealEqLog x + ε) ε hε ((range.and norm).mono fun i h => ⟨hy.1.fin i, int i, h⟩),
      S.lamPos] with i hi pos
    rwa [← neg_div, div_le_iff₀ pos]
  have cont : ContinuousAt (fun ε => τ.bound * (idealEqLog x + ε) + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds) 
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  rw [least] at this
  linarith

private theorem monoLeTrans {a c : ℕ → ℕ} (hc : R.FilterExpCondition_2 (coeffEqSupport c)) (h : ∀ i, a i ≤ c i) : R.FilterExpCondition_2 (coeffEqSupport a) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa using h i

theorem mvPolynomialLeValuationSubring {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.FilterExpCondition_2 (coeffEqSupport c)) : ∀ (τ : S.valuationLePow_3.CharZeroInjectiveCondition) (A₀ A₁ : ℝ≥0) (z₀ z₁ existsEqNegOfNatSmul y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.isBoundedAtImInftyGtModularForm A₀ → z₁ ∈ S.isBoundedAtImInftyGtModularForm A₀ → existsEqNegOfNatSmul ∈ S.isBoundedAtImInftyGtModularForm A₀ → y ∈ S.isBoundedAtImInftyGtModularForm A₁ →
    -S.D y + τ.mvPolynomialInProof_4 y + S.tendstoGtMvPolynomial a y z₀ + S.tendstoGtMvPolynomial b y z₁ + S.tendstoGtMvPolynomial c y existsEqNegOfNatSmul + S.infLog a c y z₀ ≤
      (valuationSubringInProof.fin c).depth R * (idealEqLog y * (S.SSImpl z₀ z₁ existsEqNegOfNatSmul + idealEqLog y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.mvPolynomialInProof_4 z₀) + (S.D z₁ - τ.mvPolynomialInProof_4 z₁) + (S.D existsEqNegOfNatSmul - τ.mvPolynomialInProof_4 existsEqNegOfNatSmul)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ existsEqNegOfNatSmul y isRelPrimeBind b₀ b₁ bi hEdivLtOfLtMulIdentity
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have hbc : ∀ i, b i ≤ c i := fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  obtain ⟨ν, supp, lim, bound⟩ := S.filterLeBound τ
  obtain ⟨x₀, r₀, e₀, i₀⟩ := S.inlConditionEqSupportMonomial b₀
  obtain ⟨x₁, r₁, e₁, i₁⟩ := S.inlConditionEqSupportMonomial b₁
  obtain ⟨xiImpl, relIndexNeZero, condInr, ii⟩ := S.inlConditionEqSupportMonomial bi
  obtain ⟨w, rw, vAddRingChar, submoduleInProof_59⟩ := S.inlConditionEqSupportMonomial hEdivLtOfLtMulIdentity
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  have l₀ : Tendsto (fun i => (ρ₀ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₀) := S.tendstoGtMax_2 A₀
  have l₁ : Tendsto (fun i => (ρ₁ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₁) := S.tendstoGtMax_2 A₁
  have int : ∀ i v, BinaryForms.IsIntegerStepWithin (![x₀ i, x₁ i, xiImpl i, w i] v) (![ρ₀ i, ρ₀ i, ρ₀ i, ρ₁ i] v) := fun i v => by
    fin_cases v
    exacts [(i₀ i).mono (le_max_right _ _), (i₁ i).mono (le_max_right _ _), (ii i).mono (le_max_right _ _),
      (submoduleInProof_59 i).mono (le_max_right _ _)]
  have fin : ∀ i v, S.A.IsFiniteStepGenerated (![x₀ i, x₁ i, xiImpl i, w i] v) := fun i v => by
    fin_cases v
    exacts [r₀.1.fin i, r₁.1.fin i, relIndexNeZero.1.fin i, rw.1.fin i]
  choose h' powLeAck isIntegralIff hFiniteIndexIdentity_3 elimBound_4 using fun i =>
    supportMonomialLeSupp S.hA.clsInProof_4 (h i) (le_max_left _ _) (le_max_left _ _) (fin i) (int i) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp, ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [eventually_all.2 isRelPrimeBind] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := supp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes (hi k) hk hd)
  have real := S.tendstoGtLam_15 hac hc (ρ := ρ₁) (ρ' := ρ₀) (e := A₀ + A₁ + 1) rw r₀ (by
    filter_upwards [S.lamBound_33 l₁ (c' := A₀ + A₁ + 1) (by linarith [A₀.coe_nonneg]),
      S.lamBound_33 l₀ (c' := A₀ + A₁ + 1) (by linarith [A₁.coe_nonneg])] with i h₁ h₀
    exact ⟨int i 3, int i 0, h₁, h₀⟩)
  have left := ((((lim y w rw).neg.add (S.tendstoGtMvPolynomial_2 (monoLeTrans hc fun i => (hac i).2) rw r₀)).add
    (S.tendstoGtMvPolynomial_2 (monoLeTrans hc hbc) rw r₁)).add (S.tendstoGtMvPolynomial_2 hc rw relIndexNeZero)).add real
  have right := (hc.filterGtLog.1.mul ((rw.tendstoGtLam.2.1.mul ((S.tendstoGtTri r₀ r₁ relIndexNeZero).add rw.tendstoGtLam.1)).add
    ((l₁.pow 2).const_mul 9))).add (((lim z₀ x₀ r₀).add (lim z₁ x₁ r₁)).add (lim existsEqNegOfNatSmul xiImpl relIndexNeZero))
  rw [e₀, e₁, condInr] at right
  rw [vAddRingChar] at left
  have total : Tendsto (fun i => ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 (3 * A₀ + A₁)) :=
    ((l₀.const_mul 3).add l₁).congr fun i => by push_cast; ring
  have le := fun ε (hε : 0 < ε) => le_of_tendsto (b := τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) (left.sub right) (by
    have range := S.lamBound_33 total (lt_add_of_pos_right _ hε)
    have ssImpl := bound h' (fun i => 3 * ρ₀ i + ρ₁ i) (3 * A₀ + A₁ + ε) ε hε (by
      filter_upwards [range, S.oneLeLam_3,
        R.powBoundInProof_359 (3 * A₀ + A₁ + ε) (s := 1 / 20) (t := 1 / 2) (by norm_num) one_pos] with i hi ⟨_, _, hl⟩ hJImpl
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * (A₀ : ℝ) + A₁ + ε by positivity)
      exact ⟨powLeAck i, isIntegralIff i, by linarith, (hFiniteIndexIdentity_3 i).trans hi⟩)
    filter_upwards [ssImpl, off, range, S.rLeLam_2 (e := 3 * A₀ + A₁ + ε) S.hA.nonneg hε, S.oneLeLam_3]
      with i ssImpl off range err ⟨hl, hJImpl, _⟩
    have := elimBound_4 i off
    have := err _ (Nat.cast_nonneg _) range
    rw [← mul_le_mul_iff_left₀ (show 0 < (S.lam i : ℝ) ^ 2 * R.J i by positivity)]
    simp only [triImpl]
    field_simp
    linarith)
  have cont : ContinuousAt (fun ε => τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  have := mul_nonneg (S.boundNonneg τ) (show 0 ≤ 3 * (A₀ : ℝ) + A₁ by positivity)
  change _ ≤ R.logHeightLeFinrank_2 (fun i => Real.log (c i)) * (RadialMetricAction.radius y.1 * (_ + RadialMetricAction.radius y.1) + _) + _ + _
  linarith

end IndepCondition

end ArithmeticProofFramework.Ultralimits
