module
public import P.GaussianGeometryEstimates.Ultralimits.Factorization
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework
open RadialMetricAction

theorem ArakelovDegree.logBound_292 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).integralIdentity (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : BinaryForms.IsIntegerStepWithin y ρ) (hz : BinaryForms.IsIntegerStepWithin z ρ) :
    d.primesLog y z ≤ d.D y + d.D z - d.D (y ⊞₂ z) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ)) := by
  classical
  have my := supportMonomialIff.2 hy
  have idealMvPolynomial := supportMonomialIff.2 hz
  have adjoinIff_4 : ∀ a, ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) +
      ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) - ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ) ≤
      ∑ ℓ ∈ s a, Real.log ℓ * A.scalarColumnImage ℓ y z := fun a => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hb := d.scalarColumnImageBound_3 one_pos xEqZero subringInProof_8 my idealMvPolynomial ℓ (n a ℓ) (hn a ℓ)
    have hl : 0 ≤ Real.log (ℓ : ℕ) := Real.log_natCast_nonneg _
    nlinarith
  have disjointSpan : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint s := fun a _ a' _ h => hs h
  have tot := (d.summableGtLog_2 one_pos xEqZero subringInProof_8 my idealMvPolynomial).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticGaussianGeometry.scalarColumnImageNonneg ℓ y z)
  rw [Finset.sum_biUnion disjointSpan] at tot
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => adjoinIff_4 a
  simp only [ArakelovDegree.primesLog]
  linarith

namespace Ultralimits

def valuationSubringInProof.idealNeZero : valuationSubringInProof → ℕ → Finset Nat.Primes
  | .fin u, i => IndepCondition.valueEqZero_7 (u i)
  | .inf _, _ => ∅
def valuationSubringInProof.finInf_6 : valuationSubringInProof → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem valuationSubringInProof.LinearIndependentCondition_2.filterDisjoint {R : UltrafilterFilterAtTopUniformOnData} : ∀ {𝔭 𝔮 : valuationSubringInProof}, 𝔭.LinearIndependentCondition_2 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.idealNeZero i) (𝔮.idealNeZero i)
  | .fin _, .fin _, hd => hd.mono fun i hi => by
      simp only [valuationSubringInProof.idealNeZero]
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      exact Finset.disjoint_left.1 (Nat.Coprime.disjoint_primeFactors hi) (IndepCondition.primeFactorsIff_2.1 h1)
        (IndepCondition.primeFactorsIff_2.1 h2)
  | .fin _, .inf _, _ => .of_forall fun _ => by simp [valuationSubringInProof.idealNeZero]
  | .inf _, _, _ => .of_forall fun _ => by simp [valuationSubringInProof.idealNeZero]

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

theorem tendstoGtLog_23 : ∀ {𝔭 : valuationSubringInProof}, 𝔭.SubringLamCondition R → ∀ p : (S.surjectiveIffValuation 𝔭).B, ∃ n : S.MvPolynomialAevalCondition,
    (∀ i ℓ, (S.A.pl ℓ).integralIdentity (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.InlCondition y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.idealNeZero i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.finInf_6 * (𝔭.depth R * (S.surjectiveIffValuation 𝔭).limUnderAtTop x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.finInProof_3 h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    simpa [valuationSubringInProof.finInf_6, valuationSubringInProof.idealNeZero] using S.tendstoGtLam_14 h ((S.finInProof_3 h).hTendstoGt x y n hy hn)
  | .inf _, _, _ => ⟨fun _ ℓ => (S.A.pl ℓ).isUnitIffEval 0, fun _ ℓ => ((S.A.pl ℓ).integralIdentityIdentity 0 0).2.1,
      fun _ _ _ => by simp [valuationSubringInProof.finInf_6, valuationSubringInProof.idealNeZero]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem eNonneg_3 (hy : S.InlCondition y x.1) (hy' : S.InlCondition y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, BinaryForms.IsIntegerStepWithin (y i) (c * S.lam i)) (isIntegralIff : ∀ i, BinaryForms.IsIntegerStepWithin (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.primesLog (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have low : ∀ᶠ i in (R.U : Filter ℕ),
      -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹) ≤ E i / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [hE, S.lamBound_22] with i hi ⟨hl, hJImpl⟩
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have hr : (1 : ℝ) ≤ ((c * S.lam i : ℕ) : ℝ) := by push_cast; nlinarith
    have box := S.hA.box (y i) (y' i) 1 _ one_pos hr (hy.1.fin i) (hy'.1.fin i)
      (supportMonomialIff.2 (int i)) (supportMonomialIff.2 (isIntegralIff i))
    push_cast at box hr
    rw [div_one] at box
    have differentiableOnEqExp : Real.log (2 * (c * S.lam i)) ≤ 2 * (c * S.lam i) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have c0 := S.hA.nonneg
    have bound : -(2 * S.c₀ * (c * S.lam i) ^ 2) ≤ E i := by
      nlinarith [mul_le_mul_of_nonneg_left differentiableOnEqExp
        (mul_nonneg c0 (by linarith : (0 : ℝ) ≤ c * S.lam i))]
    have pos : 0 < (S.lam i : ℝ) ^ 2 * R.J i := mul_pos (pow_pos (by linarith) 2) (by linarith)
    rw [le_div_iff₀ pos]
    have : -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹) * ((S.lam i : ℝ) ^ 2 * R.J i) =
        -(2 * S.c₀ * (c * S.lam i) ^ 2) := by field_simp
    linarith
  have zero : Tendsto (fun i => -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (((R.hJImpl.mono_left R.hU).inv_tendsto_atTop).const_mul (2 * S.c₀ * (c : ℝ) ^ 2)).neg
  exact le_of_tendsto_of_tendsto zero he low

theorem depthLeE {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) {u} (hu : 𝔭 = .inf u) (p : (S.surjectiveIffValuation 𝔭).B)
    (hy : S.InlCondition y x.1) (hy' : S.InlCondition y' z.1)
    (int : ∀ i, BinaryForms.IsIntegerStepWithin (y i) (c * S.lam i)) (isIntegralIff : ∀ i, BinaryForms.IsIntegerStepWithin (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.primesLog (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.surjectiveIffValuation 𝔭).limUnderAtTop x p + (S.surjectiveIffValuation 𝔭).limUnderAtTop z p - (S.surjectiveIffValuation 𝔭).limUnderAtTop (x ⊞ z) p) ≤ e := by
  subst hu
  have finrankStrictBound_6 : 0 < (valuationSubringInProof.inf u).depth R := h.2.2 u rfl
  have lim := S.tendstoGtLam_17 h finrankStrictBound_6 he
  have completionIdentity : (S.surjectiveIffValuation (.inf u)).limUnderAtTop x p + (S.surjectiveIffValuation (.inf u)).limUnderAtTop z p -
      (S.surjectiveIffValuation (.inf u)).limUnderAtTop (x ⊞ z) p ≤ e / (valuationSubringInProof.inf u).depth R := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have ev := lim.eventually (gt_mem_nhds (lt_add_of_pos_right (e / (valuationSubringInProof.inf u).depth R) hε))
    have hb := (S.infInProof_3 h).col x z y y' c (e / (valuationSubringInProof.inf u).depth R + ε) hy hy' ?_ p
    · linarith
    filter_upwards [hE, ev, h.logPos_7, S.lamBound_22] with i hi logHeightLeFinrank differentiableOnEqExp hs
    refine ⟨int i, isIntegralIff i, hi.trans ?_⟩
    have pos : 0 < (S.lam i : ℝ) ^ 2 * Real.log ((valuationSubringInProof.inf u).u i) :=
      mul_pos (pow_pos (by linarith [hs.1]) 2) differentiableOnEqExp
    exact ((div_lt_iff₀ pos).1 logHeightLeFinrank).le
  calc _ ≤ (valuationSubringInProof.inf u).depth R * (e / (valuationSubringInProof.inf u).depth R) := mul_le_mul_of_nonneg_left completionIdentity finrankStrictBound_6.le
    _ = e := by field_simp

theorem sumLeFinInf {ι : Type} [Fintype ι] {𝔭 : ι → valuationSubringInProof} (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCondition_2 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).finInf_6 * f a := by
  classical
  by_cases hex : ∃ a₀ u₀, 𝔭 a₀ = .inf u₀
  ·
    obtain ⟨a₀, u₀, h₀'⟩ := hex
    have pt : ∀ a, f a ≤ (𝔭 a).finInf_6 * f a + if a = a₀ then e else 0 := fun a => by
      split_ifs with ha
      · rw [ha, h₀']
        simp only [valuationSubringInProof.finInf_6, zero_mul, zero_add]
        exact h₁ a₀ u₀ h₀'
      · have hd' : (𝔭 a).LinearIndependentCondition_2 R (𝔭 a₀) := hd ha
        rw [h₀'] at hd'
        cases hp : 𝔭 a with
        | fin u => simp [valuationSubringInProof.finInf_6]
        | inf u =>
          rw [hp] at hd'
          exact (hd' : False).elim
    calc ∑ a, f a ≤ ∑ a, ((𝔭 a).finInf_6 * f a + if a = a₀ then e else 0) :=
          Finset.sum_le_sum fun a _ => pt a
      _ = e + ∑ a, (𝔭 a).finInf_6 * f a := by simp [Finset.sum_add_distrib, add_comm]
  ·
    push Not at hex
    have one : ∀ a, (𝔭 a).finInf_6 = 1 := fun a => by
      cases hp : 𝔭 a with
      | fin u => rfl
      | inf u => exact (hex a u hp).elim
    simp only [one, one_mul]
    linarith

variable {ι : Type} [Fintype ι] {𝔭 : ι → valuationSubringInProof} (h : ∀ a, (𝔭 a).SubringLamCondition R)
  (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCondition_2 R (𝔭 a')) (p : ∀ a, (S.surjectiveIffValuation (𝔭 a)).B)
include h hd

theorem depthLeAdd_2 {a₀ : ℝ≥0} (hx : x ∈ S.isBoundedAtImInftyGtModularForm a₀) (hz : z ∈ S.isBoundedAtImInftyGtModularForm a₀) :
    ∑ a, (𝔭 a).depth R * ((S.surjectiveIffValuation _).limUnderAtTop x (p a) + (S.surjectiveIffValuation _).limUnderAtTop z (p a) - (S.surjectiveIffValuation _).limUnderAtTop (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  classical
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℕ, a₀ ≤ c ∧ 1 ≤ c :=
    ⟨⌈a₀⌉₊ + 1, (Nat.le_ceil a₀).trans (by exact_mod_cast Nat.le_succ _), Nat.le_add_left _ _⟩
  obtain ⟨y, hy, intermediateFieldAdjoin_54, isIntegralZMod⟩ := S.inlConditionEqSupportMonomial_2 hx hc
  obtain ⟨y', hy', hMulIdentityIdentity_4, finiteIndexInProof_41⟩ := S.inlConditionEqSupportMonomial_2 hz hc
  have hb : S.InlCondition (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (IndepCondition.InlCondition.box hy hy').1
  choose n hn0Impl depthInProof_22 using fun a => S.tendstoGtLog_23 (h a) (p a)
  let G : ι → (ℕ → S.A.M.F) → ℕ → ℝ := fun a w i =>
    ∑ ℓ ∈ (𝔭 a).idealNeZero i, Real.log ℓ * (S.A.pl ℓ).b (w i) (n a i ℓ)
  let E : ℕ → ℝ := fun i => S.d.D (y i) + S.d.D (y' i) - S.d.D (y i ⊞₂ y' i) -
    ∑ a, (G a y i + G a y' i - G a (fun j => y j ⊞₂ y' j) i)
  have hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.primesLog (y i) (y' i) ≤ E i := by
    have disjointSpan : ∀ᶠ i in (R.U : Filter ℕ), ∀ a a', a ≠ a' →
        Disjoint ((𝔭 a).idealNeZero i) ((𝔭 a').idealNeZero i) := by
      simp only [Filter.eventually_all]
      intro a a' haaImpl
      exact (hd haaImpl).filterDisjoint
    filter_upwards [disjointSpan] with i hi
    exact S.d.logBound_292 hi (fun a => n a i) (fun a => hn0Impl a i) (hy.1.fin i) (hy'.1.fin i)
      (isIntegralZMod i) (finiteIndexInProof_41 i)
  let f : ι → ℝ := fun a => (𝔭 a).depth R *
    ((S.surjectiveIffValuation _).limUnderAtTop x (p a) + (S.surjectiveIffValuation _).limUnderAtTop z (p a) - (S.surjectiveIffValuation _).limUnderAtTop (x ⊞ z) (p a))
  have lim : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.ht y + S.ht y' - S.ht (fun i => y i ⊞₂ y' i) - ∑ a, (𝔭 a).finInf_6 * f a)) := by
    have t1 := (IndepCondition.IntegralIdentityLogCondition.tendstoBound_3 hy.1).1
    have t2 := (IndepCondition.IntegralIdentityLogCondition.tendstoBound_3 hy'.1).1
    have t3Impl := (IndepCondition.IntegralIdentityLogCondition.tendstoBound_3 hb.1).1
    have existsSubalgebraIsAlgebraic := tendsto_finsetSum (M := ℝ) Finset.univ fun a (_ : a ∈ Finset.univ) =>
      ((depthInProof_22 a x y hy).add (depthInProof_22 a z y' hy')).sub (depthInProof_22 a (x ⊞ z) _ hb)
    convert ((t1.add t2).sub t3Impl).sub existsSubalgebraIsAlgebraic using 2
    · simp only [E, G, sub_div, add_div, Finset.sum_div]
    · congr 1
      exact Finset.sum_congr rfl fun a _ => by simp only [f]; ring
  have e0 := eNonneg_3 hy hy' hc1 isIntegralZMod finiteIndexInProof_41 hE lim
  have real := fun a u (hu : 𝔭 a = .inf u) =>
    depthLeE (h a) hu (p a) hy hy' isIntegralZMod finiteIndexInProof_41 hE lim
  have tot := sumLeFinInf hd f e0 real
  have least := S.csInfLeInlConditionLe hb
  rw [intermediateFieldAdjoin_54, hMulIdentityIdentity_4] at tot
  have key : ∑ a, f a ≤ S.D x + S.D z - S.D (x ⊞ z) := by linarith
  exact key

theorem depthLeAdd (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.surjectiveIffValuation _).limUnderAtTop x (p a) + (S.surjectiveIffValuation _).limUnderAtTop z (p a) - (S.surjectiveIffValuation _).limUnderAtTop (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have ofRealIdentity := S.tendstoGtAtTop_11 x
  have zeroLocusGt := S.tendstoGtAtTop_11 z
  have hTendstoIdentity_18 : Tendsto (fun t => S.inlConditionLeDist t x ⊞ S.inlConditionLeDist t z) atTop (𝓝 (x ⊞ z)) :=
    (MetricSpaceZeroMulActionCombClass.continuousGt.tendsto (x, z)).comp (f := fun t : ℝ≥0 => (S.inlConditionLeDist t x, S.inlConditionLeDist t z))
      (ofRealIdentity.prodMk_nhds zeroLocusGt)
  have lim : Tendsto (fun t => ∑ a, (𝔭 a).depth R * ((S.surjectiveIffValuation _).limUnderAtTop (S.inlConditionLeDist t x) (p a) +
      (S.surjectiveIffValuation _).limUnderAtTop (S.inlConditionLeDist t z) (p a) - (S.surjectiveIffValuation _).limUnderAtTop (S.inlConditionLeDist t x ⊞ S.inlConditionLeDist t z) (p a))) atTop
      (𝓝 (∑ a, (𝔭 a).depth R * ((S.surjectiveIffValuation _).limUnderAtTop x (p a) + (S.surjectiveIffValuation _).limUnderAtTop z (p a) -
        (S.surjectiveIffValuation _).limUnderAtTop (x ⊞ z) (p a)))) :=
    tendsto_finsetSum _ fun a _ => ((((S.bGt (h a)).tendstoGtLam_9 ofRealIdentity tendsto_const_nhds).add
      ((S.bGt (h a)).tendstoGtLam_9 zeroLocusGt tendsto_const_nhds)).sub
      ((S.bGt (h a)).tendstoGtLam_9 hTendstoIdentity_18 tendsto_const_nhds)).const_mul _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have rankBound_2 := S.lowerSemicontinuousInProof (x ⊞ z) (S.D (x ⊞ z) - ε) (by linarith)
  refine le_of_tendsto lim ((hTendstoIdentity_18.eventually rankBound_2).mono fun t ht => ?_)
  have hb := depthLeAdd_2 h hd p (S.mulMembership_8 t x) (S.mulMembership_8 t z)
  have := S.repLeastLe t x
  have := S.repLeastLe t z
  linarith

end IndepCondition
end Ultralimits
end ArithmeticProofFramework
