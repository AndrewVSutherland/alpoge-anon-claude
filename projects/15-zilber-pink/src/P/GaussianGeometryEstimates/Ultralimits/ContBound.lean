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
  (mul_nonneg (UltrafilterFilterAtTopUniformOnData.FilterExpCondition_2.filterGtLog (τ.ok ⟨0, hm⟩).2.1).2 dist_nonneg).trans (τ.hValuationSubringBound ⟨0, hm⟩)

private theorem boundNonneg (τ : S.valuationLePow_3.CharZeroInjectiveCondition) : 0 ≤ τ.bound := by
  rcases Nat.eq_zero_or_pos τ.m with hm | hm
  · simp [ConeActMulActionDepthData.CharZeroInjectiveCondition.bound, hm]
  · exact mul_nonneg (by positivity) (valueNonneg_235 S τ hm)

private theorem pairwiseEqValuationBound (τ : S.valuationLePow_3.CharZeroInjectiveCondition) :
    ∃ (g : ProjectiveVarietiesImpl) (I : Fin τ.m → ℕ → Finset MixedAlphabetIndex) (n : Fin τ.m → S.MvPolynomialAevalCondition),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.IntegralIdentityFilterCondition (τ.u k) (n k) ∧
        S.mvPolynomialEqAeval (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ valueEqZero_7 (τ.u k i), ∀ h ∈ adjoinLeSubmodule (coordinatePartition (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  let Γ : Fin τ.m → ℕ → Subgroup subgroupEquiv := fun k i =>
    (adjoinLeSubmodule (coordinatePartition (I k i))).map (MulAut.conj (g i)).toMonoidHom
  choose n valuationLePow hptImpl hn using fun k => S.existsLinkFin (τ.ok k) (Γ k) (τ.pt k) fun h hh => by
    refine fix k h ?_
    rw [hH k]
    intro i ω m hm
    obtain ⟨x, hx, e⟩ := Subgroup.mem_map.1 (hh i)
    have : (g i)⁻¹ * h i * g i = x := by
      rw [← e]
      simp [mul_assoc]
    rw [this]
    exact ElimCondition.valuationBoundIff.1 (hx ω) m hm
  exact ⟨g, I, n, hI, fun k => ⟨valuationLePow k, hptImpl k,
    fun i ℓ hℓ h hh => hn k i ℓ hℓ _ (Subgroup.mem_map.2 ⟨h, hh, rfl⟩)⟩⟩

private theorem monoLeTrans {a c : ℕ → ℕ} (hc : R.FilterExpCondition_2 (coeffEqSupport c)) (h : ∀ i, a i ≤ c i) :
    R.FilterExpCondition_2 (coeffEqSupport a) := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C, hC.mono fun i hi => le_trans (by simpa using h i) hi⟩

private theorem rLePow_8 (e : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ r : ℝ, r ≤ e * S.lam i → r ≤ R.J i ^ (1 / 2 : ℝ) := by
  filter_upwards [S.oneLeLam_3, R.powBoundInProof_359 (|e| + 1) (show (1 / 20 : ℝ) < 1 / 2 by norm_num) one_pos]
    with i hs hr r h
  have hJImpl : 0 ≤ R.J i ^ (1 / 20 : ℝ) := Real.rpow_nonneg (by linarith [hs.2.1]) _
  have := mul_le_mul_of_nonneg_left hs.2.2 (abs_nonneg e)
  nlinarith [le_abs_self e, hs.1]

theorem filterLeBound (τ : S.valuationLePow_3.CharZeroInjectiveCondition) : ∃ ν : ℕ → ArithmeticGaussianGeometry.CharZeroInjectiveCondition S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.InlCondition y x.1 → Tendsto (fun i => S.d.suppLog (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.mvPolynomialInProof_4 x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (y i) ∧
      BinaryForms.IsIntegerStepWithin (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ RadialMetricAction.radius (y i).shiftByNegFirstMoment ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.suppLog (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  classical
  obtain ⟨g, I, n, hI, hn⟩ := pairwiseEqValuationBound S τ
  rcases Nat.eq_zero_or_pos τ.m with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstance
    have e : ∀ y, S.d.suppLog (ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv S.A) y = S.d.D y := fun y => by
      simp [ArakelovDegree.suppLog, ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv]
    have hMvPolynomialIdentity_143 : ∀ x, τ.mvPolynomialInProof_4 x = 0 := fun x => by simp [ConeActMulActionDepthData.CharZeroInjectiveCondition.mvPolynomialInProof_4]
    have hBoundIdentity_2 : τ.bound = 0 := by simp [ConeActMulActionDepthData.CharZeroInjectiveCondition.bound, hm]
    refine ⟨fun _ => ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv S.A, fun i ℓ hℓ => absurd hℓ (Finset.notMem_empty _),
      fun x y rep => ?_, fun y ρ c ε hε h => ?_⟩
    · simpa [e, hMvPolynomialIdentity_143] using (IntegralIdentityLogCondition.tendstoBound_3 rep.1).1
    · filter_upwards [S.lamPos, h] with i hs hi
      rw [e, hBoundIdentity_2, zero_mul, zero_add]
      nlinarith [S.d.valueNonneg_4 hi.1]
  choose ν cbImpl hsupp hPolynomialIdentity_32 hsum using fun i =>
    suppEqSum hm (fun k => τ.u k i) (fun k => n k i) fun k ℓ => (hn k).1.1 i ℓ
  have isRelPrimeBind : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
    have powNeZero : ∀ k k' : Fin τ.m, ∀ᶠ i in (R.U : Filter ℕ), k ≠ k' →
        Nat.Coprime (τ.u k i) (τ.u k' i) := fun k k' => by
        by_cases e : k = k'
        · exact .of_forall fun _ h' => absurd e h'
        · exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (τ.u k' i) from τ.disjointSpan e).mono
            fun _ hi _ => hi
    filter_upwards [Filter.eventually_all.2 fun k => Filter.eventually_all.2 (powNeZero k)]
      with i hi k k' e
    exact hi k k' e
  refine ⟨ν, fun i ℓ hℓ => ⟨cbImpl i ℓ, Nat.dvd_of_mem_primeFactors (primeFactorsIff.1 (hsupp i ℓ hℓ))⟩,
    fun x y rep => ?_, fun y ρ c ε hε h => ?_⟩
  ·
    have powNeZero : ∀ k, Tendsto
        (fun i => (∑ ℓ ∈ valueEqZero_7 (τ.u k i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n k i ℓ)) /
          ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
        (𝓝 ((valuationSubringInProof.fin (τ.u k)).depth R * S.valuationLePow_3.limUnderAtTop _ x (τ.pt k))) := fun k => by
      rw [← (hn k).2.1]
      exact S.tendstoGtLog_11 (τ.ok k) rep (hn k).1
    have lim := (IntegralIdentityLogCondition.tendstoBound_3 rep.1).1.sub (tendsto_finsetSum Finset.univ fun k _ => powNeZero k)
    unfold ConeActMulActionDepthData.CharZeroInjectiveCondition.mvPolynomialInProof_4
    refine lim.congr' (isRelPrimeBind.mono fun i hi => ?_)
    have split := hsum i hi (fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p)
    dsimp only
    unfold ArakelovDegree.suppLog
    rw [split, sub_div, Finset.sum_div]
  ·
    have hValuationSubringBound := valueNonneg_235 S τ hm
    have hK : 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| := by positivity
    obtain ⟨η, hη, hKBound_6⟩ : ∃ η : ℝ, 0 < η ∧ η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c|) ≤ ε / 2 := by
      refine ⟨ε / 2 / (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1), by positivity, ?_⟩
      have := div_mul_cancel₀ (ε / 2) (show 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1 ≠ 0 by linarith)
      nlinarith [show 0 < ε / 2 / (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1) by positivity]
    have sizes : ∀ᶠ i in (R.U : Filter ℕ), ∀ k,
        ∑ ℓ ∈ valueEqZero_7 (τ.u k i), dist (n k i ℓ) L2Point.o * Real.log ℓ ≤
          (τ.𝔞 + η) * (S.lam i * R.J i) :=
      Filter.eventually_all.2 fun k => S.distLeLam_2 (τ.ok k) (hn k).1
        (by rw [(hn k).2.1]; exact lt_of_le_of_lt (τ.hValuationSubringBound k) (by linarith))
    filter_upwards [sizes, h, S.oneLeLam_3, S.lamPos,
      S.logBound_146 (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m) (a := τ.𝔞 + η) (ε := ε / 2)
        (mul_nonneg S.hA.nonneg (by positivity)) (by positivity) (by linarith) (by linarith)]
      with i heightLeFinrank hi hscImpl hs hErrBound
    have fix : ∀ ℓ ∈ (ν i).supp, ∀ h ∈ adjoinLeSubmodule (coordinatePartition (I (cbImpl i ℓ) i)),
        (g i * h * (g i)⁻¹) • (ν i).n ℓ = (ν i).n ℓ := fun ℓ hℓ h hh => by
      rw [hPolynomialIdentity_32 i ℓ]
      exact (hn _).2.2 i ℓ (hsupp i ℓ hℓ) h hh
    have size : ∀ k, ∑ ℓ ∈ (ν i).supp with cbImpl i ℓ = k, dist ((ν i).n ℓ) L2Point.o * Real.log ℓ ≤
        (τ.𝔞 + η) * (S.lam i * R.J i) := fun k => by
      calc _ = ∑ ℓ ∈ (ν i).supp with cbImpl i ℓ = k, dist (n k i ℓ) L2Point.o * Real.log ℓ :=
            Finset.sum_congr rfl fun ℓ hℓ => by rw [hPolynomialIdentity_32 i ℓ, (Finset.mem_filter.1 hℓ).2]
        _ ≤ ∑ ℓ ∈ valueEqZero_7 (τ.u k i), dist (n k i ℓ) L2Point.o * Real.log ℓ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2 ▸ hsupp i ℓ (Finset.mem_filter.1 hℓ).1)
              fun ℓ _ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
        _ ≤ _ := heightLeFinrank k
    have law := S.hA.clsInProof_5 τ.m (fun k => I k i) (g i) (ν i) (cbImpl i)
      ((τ.𝔞 + η) * (S.lam i * R.J i)) (hI i) fix size (y i) (ρ i) hi.1 hi.2.1
    have err := hErrBound (ρ i) (Nat.cast_nonneg _) hi.2.2.1
    have hLamEqDivEqMulInv : 0 ≤ (S.lam i : ℝ) * R.J i := mul_nonneg (Nat.cast_nonneg _) (by linarith [hscImpl.2.1])
    have t1 := mul_le_mul_of_nonneg_left hi.2.2.2
      (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * ((τ.𝔞 + η) * (S.lam i * R.J i)) by positivity)
    have t2 : η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * c) ≤ ε / 2 :=
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)) hη.le) hKBound_6
    have t3Impl := mul_le_mul_of_nonneg_right t2 hs.le
    have univPiFinset : 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * ((τ.𝔞 + η) * (S.lam i * R.J i)) * (c * S.lam i) =
        τ.bound * c * ((S.lam i : ℝ) ^ 2 * R.J i) +
          η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * c) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
      simp only [ConeActMulActionDepthData.CharZeroInjectiveCondition.bound]
      ring
    nlinarith

theorem ssImpl (τ : S.valuationLePow_3.CharZeroInjectiveCondition) (x : S.X) : -S.D x + τ.mvPolynomialInProof_4 x ≤ τ.bound * idealEqLog x := by
  obtain ⟨ν, -, lim, le⟩ := S.filterLeBound τ
  have hb := boundNonneg S τ
  have bdd : ∀ (A : ℝ≥0) (x : S.X), x ∈ S.isBoundedAtImInftyGtModularForm A → -S.D x + τ.mvPolynomialInProof_4 x ≤ τ.bound * idealEqLog x := by
    intro A x hx
    obtain ⟨y, rep, ht, lab⟩ := S.inlConditionEqSupportMonomial hx
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hδ : 0 < η / (τ.bound + 1) := by positivity
    have hc : idealEqLog x < idealEqLog x + η / (τ.bound + 1) := lt_add_of_pos_right _ hδ
    have ev := le y (fun i => ⌈(A : ℝ) * S.lam i⌉₊) (idealEqLog x + η / (τ.bound + 1))
      (η / (τ.bound + 1)) hδ (by
      filter_upwards [S.rLePow_8 (A + 1), S.lamBound_33 (InlCondition.tendstoGtLam rep).2.1 hc, S.oneLeLam_3]
        with i hr hn hs
      refine ⟨rep.1.fin i, lab i, hr _ ?_, hn⟩
      have := Nat.ceil_lt_add_one (show 0 ≤ (A : ℝ) * S.lam i by positivity)
      nlinarith [hs.1])
    have lim' := le_of_tendsto (lim x y rep).neg (by
      filter_upwards [ev, S.lamPos] with i hi hs
      rw [← neg_div, div_le_iff₀ hs]
      exact hi)
    have e : τ.bound * (η / (τ.bound + 1)) + η / (τ.bound + 1) = η := by
      field_simp
    rw [ht] at lim'
    nlinarith
  have cont : Continuous τ.mvPolynomialInProof_4 := by
    unfold ConeActMulActionDepthData.CharZeroInjectiveCondition.mvPolynomialInProof_4
    refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
    have L := S.bGt (τ.ok a)
    refine (LipschitzWith.of_dist_le' (K := dist (τ.pt a) ((S.surjectiveIffValuation _).ν 0))
      fun x z => ?_).continuous
    have h1 := L.subLeDist_3 x z (τ.pt a) ((S.surjectiveIffValuation _).ν 0)
    have h2 := L.subLeDist_3 z x (τ.pt a) ((S.surjectiveIffValuation _).ν 0)
    rw [L.valueEqZero_54, L.valueEqZero_54] at h1 h2
    change dist ((S.surjectiveIffValuation (valuationSubringInProof.fin (τ.u a))).limUnderAtTop x (τ.pt a))
      ((S.surjectiveIffValuation (valuationSubringInProof.fin (τ.u a))).limUnderAtTop z (τ.pt a)) ≤ _
    rw [Real.dist_eq, abs_le]
    rw [dist_comm z x] at h2
    constructor <;> linarith
  have key : ∀ a : ℝ≥0, -S.D x + τ.mvPolynomialInProof_4 x ≤
      τ.bound * idealEqLog x + (τ.mvPolynomialInProof_4 x - τ.mvPolynomialInProof_4 (S.inlConditionLeDist a x)) := fun a => by
    have := bdd _ _ (show S.inlConditionLeDist a x ∈ S.isBoundedAtImInftyGtModularForm (2 * a) from S.filterMemLam a x.1 x.2)
    nlinarith [S.repLeastLe a x, mul_le_mul_of_nonneg_left (S.shortLipschitzWithLe a x) hb]
  have addBound_87 : Tendsto (fun a : ℝ≥0 => τ.bound * idealEqLog x + (τ.mvPolynomialInProof_4 x - τ.mvPolynomialInProof_4 (S.inlConditionLeDist a x))) atTop
      (𝓝 (τ.bound * idealEqLog x)) := by
    have := (tendsto_const_nhds (x := τ.bound * idealEqLog x)).add
      ((tendsto_const_nhds (x := τ.mvPolynomialInProof_4 x)).sub ((cont.tendsto x).comp (S.tendstoGtAtTop_11 x)))
    rw [sub_self, add_zero] at this
    exact this
  exact ge_of_tendsto addBound_87 (.of_forall key)

theorem mvPolynomialLeValuationSubring {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.FilterExpCondition_2 (coeffEqSupport c)) : ∀ (τ : S.valuationLePow_3.CharZeroInjectiveCondition) (A₀ A₁ : ℝ≥0) (z₀ z₁ existsEqNegOfNatSmul y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.isBoundedAtImInftyGtModularForm A₀ → z₁ ∈ S.isBoundedAtImInftyGtModularForm A₀ → existsEqNegOfNatSmul ∈ S.isBoundedAtImInftyGtModularForm A₀ → y ∈ S.isBoundedAtImInftyGtModularForm A₁ →
    -S.D y + τ.mvPolynomialInProof_4 y + S.tendstoGtMvPolynomial a y z₀ + S.tendstoGtMvPolynomial b y z₁ + S.tendstoGtMvPolynomial c y existsEqNegOfNatSmul + S.infLog a c y z₀ ≤
      (valuationSubringInProof.fin c).depth R * (idealEqLog y * (S.SSImpl z₀ z₁ existsEqNegOfNatSmul + idealEqLog y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.mvPolynomialInProof_4 z₀) + (S.D z₁ - τ.mvPolynomialInProof_4 z₁) + (S.D existsEqNegOfNatSmul - τ.mvPolynomialInProof_4 existsEqNegOfNatSmul)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ existsEqNegOfNatSmul y hcop h₀ h₁ hi hy
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have ha : R.FilterExpCondition_2 (coeffEqSupport a) := monoLeTrans hc fun i => (hac i).2
  have hb : R.FilterExpCondition_2 (coeffEqSupport b) := monoLeTrans hc fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  have hbdImpl := boundNonneg S τ
  obtain ⟨ν, hsupp, lim, le⟩ := S.filterLeBound τ
  obtain ⟨w₀, r₀, e₀, l₀⟩ := S.inlConditionEqSupportMonomial h₀
  obtain ⟨w₁, r₁, e₁, l₁⟩ := S.inlConditionEqSupportMonomial h₁
  obtain ⟨wi, relIndexNeZero, condInr, li⟩ := S.inlConditionEqSupportMonomial hi
  obtain ⟨v, zMod_7, ev, lv⟩ := S.inlConditionEqSupportMonomial hy
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  choose h' powLeAck lab' hFiniteIndexIdentity_3 bound using fun i =>
    supportMonomialLeSupp S.hA.clsInProof_4 (h i) (le_max_left 1 _) (le_max_left 1 _)
      (z₀ := w₀ i) (z₁ := w₁ i) (existsEqNegOfNatSmul := wi i) (y := v i) (ρ₀ := ρ₀ i) (ρ₁ := ρ₁ i)
      (fun k => by fin_cases k; exacts [r₀.1.fin i, r₁.1.fin i, relIndexNeZero.1.fin i, zMod_7.1.fin i])
      (fun k => by
        fin_cases k
        exacts [BinaryForms.IsIntegerStepWithin.mono (l₀ i) (le_max_right _ _),
          BinaryForms.IsIntegerStepWithin.mono (l₁ i) (le_max_right _ _),
          BinaryForms.IsIntegerStepWithin.mono (li i) (le_max_right _ _), BinaryForms.IsIntegerStepWithin.mono (lv i) (le_max_right _ _)]) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp,
      ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [Filter.eventually_all.2 hcop] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := hsupp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hk (hi k)) hd)
  have hρ : ∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (v i) (ρ₁ i) ∧ BinaryForms.IsIntegerStepWithin (w₀ i) (ρ₀ i) ∧
      (ρ₁ i : ℝ) ≤ (A₀ + A₁ + 1 : ℝ) * S.lam i ∧ (ρ₀ i : ℝ) ≤ (A₀ + A₁ + 1 : ℝ) * S.lam i := by
    filter_upwards [S.lamBound_33 (S.tendstoGtMax_2 A₁)
        (show (A₁ : ℝ) < A₀ + A₁ + 1 by linarith [A₀.coe_nonneg]),
      S.lamBound_33 (S.tendstoGtMax_2 A₀) (show (A₀ : ℝ) < A₀ + A₁ + 1 by linarith [A₁.coe_nonneg])]
      with i h1 h2
    exact ⟨BinaryForms.IsIntegerStepWithin.mono (lv i) (le_max_right _ _), BinaryForms.IsIntegerStepWithin.mono (l₀ i) (le_max_right _ _),
      h1, h2⟩
  have sF : Tendsto (fun i => (-S.d.suppLog (ν i) (v i) + S.A.mvPolynomialInProof_4 (a i) (v i) (w₀ i) +
      S.A.mvPolynomialInProof_4 (b i) (v i) (w₁ i) + S.A.mvPolynomialInProof_4 (c i) (v i) (wi i) +
      S.d.logBound_16 (v i) (w₀ i) (ρ₁ i) (ρ₀ i) (c i / a i)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (-(S.ht v - τ.mvPolynomialInProof_4 y) + S.tendstoGtMvPolynomial a y z₀ + S.tendstoGtMvPolynomial b y z₁ +
        S.tendstoGtMvPolynomial c y existsEqNegOfNatSmul + S.infLog a c y z₀)) :=
    (((((lim y v zMod_7).neg.add (S.tendstoGtMvPolynomial_2 ha zMod_7 r₀)).add (S.tendstoGtMvPolynomial_2 hb zMod_7 r₁)).add
      (S.tendstoGtMvPolynomial_2 hc zMod_7 relIndexNeZero)).add (S.tendstoGtLam_15 hac hc zMod_7 r₀ hρ)).congr fun i => by ring
  have inner : Tendsto (fun i => RadialMetricAction.radius (v i).shiftByNegFirstMoment / S.lam i *
      (RadialMetricAction.radius (S.triImpl (w₀ i) (w₁ i) (wi i)) / S.lam i + RadialMetricAction.radius (v i) / S.lam i) +
      9 * ((ρ₁ i : ℝ) / S.lam i) ^ 2) (R.U : Filter ℕ)
      (𝓝 (idealEqLog y * (S.SSImpl z₀ z₁ existsEqNegOfNatSmul + idealEqLog y) + 9 * (A₁ : ℝ) ^ 2)) :=
    ((InlCondition.tendstoGtLam zMod_7).2.1.mul ((S.tendstoGtTri r₀ r₁ relIndexNeZero).add (InlCondition.tendstoGtLam zMod_7).1)).add
      (((S.tendstoGtMax_2 A₁).pow 2).const_mul 9)
  have monoMvPolynomial : Tendsto (fun i => (Real.log (c i) * (RadialMetricAction.radius (v i).shiftByNegFirstMoment *
      (RadialMetricAction.radius (S.triImpl (w₀ i) (w₁ i) (wi i)) + RadialMetricAction.radius (v i)) + 9 * (ρ₁ i : ℝ) ^ 2) +
      (S.d.suppLog (ν i) (w₀ i) + S.d.suppLog (ν i) (w₁ i) + S.d.suppLog (ν i) (wi i))) /
      ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((valuationSubringInProof.fin c).depth R * (idealEqLog y * (S.SSImpl z₀ z₁ existsEqNegOfNatSmul + idealEqLog y) + 9 * (A₁ : ℝ) ^ 2) +
        ((S.ht w₀ - τ.mvPolynomialInProof_4 z₀) + (S.ht w₁ - τ.mvPolynomialInProof_4 z₁) + (S.ht wi - τ.mvPolynomialInProof_4 existsEqNegOfNatSmul)))) := by
    refine (((UltrafilterFilterAtTopUniformOnData.FilterExpCondition_2.filterGtLog hc).1.mul inner).add
      (((lim z₀ w₀ r₀).add (lim z₁ w₁ r₁)).add (lim existsEqNegOfNatSmul wi relIndexNeZero))).congr' ?_
    filter_upwards [S.oneLeLam_3] with i hs
    have : (S.lam i : ℝ) ≠ 0 := by linarith [hs.1]
    have : R.J i ≠ 0 := by linarith [hs.2.1]
    field_simp
  refine le_of_forall_pos_le_add fun η hη => ?_
  set K := 3 * (A₀ : ℝ) + A₁
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨δ, hδ, hSubNeValuation⟩ : ∃ δ : ℝ, 0 < δ ∧ τ.bound * δ ≤ η / 4 := by
    refine ⟨η / 4 / (τ.bound + 1), by positivity, ?_⟩
    have := div_mul_cancel₀ (η / 4) (show τ.bound + 1 ≠ 0 by linarith)
    nlinarith [show 0 < η / 4 / (τ.bound + 1) by positivity]
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) ≤ (K + δ) * S.lam i :=
    S.lamBound_33 ((((S.tendstoGtMax_2 A₀).const_mul 3).add (S.tendstoGtMax_2 A₁)).congr fun i => by
      simp only [ρ₀, ρ₁]
      push_cast
      ring) (by linarith)
  have optionInProof_2 := le h' (fun i => 3 * ρ₀ i + ρ₁ i) (K + δ) (η / 4) (by positivity) (by
    filter_upwards [range, S.rLePow_8 (K + δ)] with i hr hJImpl
    exact ⟨powLeAck i, lab' i, hJImpl _ hr, (hFiniteIndexIdentity_3 i).trans hr⟩)
  have lim' := le_of_tendsto_of_tendsto sF
      ((monoMvPolynomial.add_const (τ.bound * (K + δ) + η / 4)).add_const (η / 4)) (by
    filter_upwards [off, optionInProof_2, S.rLeLam_2 (C := S.c₀) (e := K + δ) S.hA.nonneg
        (show 0 < η / 4 by positivity), range, S.lamPos]
      with i ho he hE hr hs
    have key := bound i ho
    have err := hE _ (Nat.cast_nonneg _) hr
    rw [div_le_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne']
    refine le_trans key ?_
    unfold IndepCondition.triImpl
    linarith)
  rw [ev, e₀, e₁, condInr] at lim'
  nlinarith [mul_nonneg hbdImpl hK0]

end IndepCondition

end ArithmeticProofFramework.Ultralimits
