module

public import P.Framework.PointHyperplaneModels.CellDecompositions.WideSupInfAssocOfLe
public import P.Framework.PointHyperplaneModels.CellDecompositions.IteratedPreimage

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
open Set
private def depInProof_6 (J i : ℕ) : Set (ℝ × ℝ) :=
  {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}
private theorem measurableSetDep_2 (J i : ℕ) : MeasurableSet (depInProof_6 J i) := by
  have fl : Measurable fun q : ℝ × ℝ => ((⌊(J : ℝ) * (q.1 - q.2)⌋ : ℤ) : ℝ) :=
    (measurable_of_countable _).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl
private theorem mulLtAdd_3 {J i : ℕ} (hJImpl : 0 < J) {q : ℝ × ℝ} (h : q ∈ depInProof_6 J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 hJImpl
  set d := (J : ℝ) * (q.1 - q.2)
  have completionIdentity : q.1 + (i - ⌊d⌋) / J - (q.2 + i / J) = (d - ⌊d⌋) / J := by
    simp only [d]; field_simp; ring
  have g₀ : 0 ≤ (d - ⌊d⌋) / J := div_nonneg (sub_nonneg.2 (Int.floor_le d)) hJ'.le
  have g₁ : (d - ⌊d⌋) / J < 1 / J :=
    div_lt_div_of_pos_right (by linarith [Int.lt_floor_add_one d]) hJ'
  set k := ⌊q.1 + (i - ⌊d⌋) / J⌋
  have up : ⌊q.2 + i / J⌋ < k :=
    lt_of_le_of_ne (Int.floor_mono (by linarith)) (Ne.symm h)
  have lo : q.2 + i / J < k := Int.floor_lt.1 up
  have hi : (k : ℝ) < q.2 + i / J + 1 / J := by linarith [Int.floor_le (q.1 + (i - ⌊d⌋) / J)]
  have e₁ : (J : ℝ) * (i / J) = i := mul_div_cancel₀ _ hJ'.ne'
  have e₂ : (J : ℝ) * (1 / J) = 1 := mul_one_div_cancel hJ'.ne'
  refine ⟨k, ?_, ?_⟩ <;> push_cast <;>
    nlinarith [mul_lt_mul_of_pos_left lo hJ', mul_lt_mul_of_pos_left hi hJ']
private theorem pairwiseGtDep {J : ℕ} :
    Pairwise (Function.onFun Disjoint fun i : Fin J => depInProof_6 J i) := by
  intro i i' ne
  refine Set.disjoint_left.2 fun q h h' => ne ?_
  obtain ⟨k, hk, hk'⟩ := mulLtAdd_3 i.pos h
  obtain ⟨l, hl, hl'⟩ := mulLtAdd_3 i.pos h'
  push_cast at hk hk' hl hl'
  have a := Int.cast_lt.1 (show ((J * k - i : ℤ) : ℝ) < ((J * l - i' + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have b := Int.cast_lt.1 (show ((J * l - i' : ℤ) : ℝ) < ((J * k - i + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have hi := And.intro i.2 i'.2
  rcases lt_trichotomy k l with kl | rfl | prodEqZero
  · nlinarith
  · exact Fin.ext (by omega)
  · nlinarith
private theorem submoduleIdentity_20 {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q)
    (hR' : (R' : ℝ) = 2 * J * R) (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1)
    (h : (Q * a, Q * -b) ∉ depInProof_6 J i) {m : ℤ} (hm : m = maxMin_11 R' (Q * J * (a + b) + 0)) :
    maxMin_11 R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      maxMin_11 R (Q * -b + (i : ℕ) / J) := by
  have hJImpl : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  obtain ⟨a₁, a₂⟩ := abs_le.1 ha
  obtain ⟨b₁, b₂⟩ := abs_le.1 hb
  have inrInProof_38 : (0 : ℝ) ≤ Q := by linarith
  have pa := And.intro (mul_nonneg inrInProof_38 (sub_nonneg.2 a₂)) (mul_nonneg inrInProof_38 (sub_nonneg.2 a₁))
  have pb := And.intro (mul_nonneg inrInProof_38 (sub_nonneg.2 b₂)) (mul_nonneg inrInProof_38 (sub_nonneg.2 b₁))
  have hm' : m = ⌊Q * J * (a + b)⌋ := by
    rw [hm, add_zero, maxMinIdentity_3]; rw [hR', hR, abs_le]
    constructor <;> nlinarith [mul_nonneg pa.1 hJImpl.le, mul_nonneg pb.1 hJImpl.le,
      mul_nonneg pa.2 hJImpl.le, mul_nonneg pb.2 hJImpl.le]
  set y := (((i : ℕ) : ℝ) - m) / J
  have y₀ := And.intro (Int.fract_nonneg y) (Int.fract_lt_one y)
  have i₀ := And.intro (by positivity : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / J)
    ((div_lt_one hJImpl).2 (by exact_mod_cast i.2) : ((i : ℕ) : ℝ) / J < 1)
  rw [maxMinIdentity_3 (abs_le.2 ⟨by nlinarith [pa.2, y₀.1], by nlinarith [pa.1, y₀.2]⟩),
    maxMinIdentity_3 (abs_le.2 ⟨by nlinarith [pb.1, i₀.1], by nlinarith [pb.2, i₀.2]⟩),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor]
  simp only [depInProof_6, mem_ofPred_eq, not_not] at h
  rwa [show (J : ℝ) * (Q * a - Q * -b) = Q * J * (a + b) by ring, ← hm'] at h
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] {Λ : Frobenius K}
  {α α' β β' : M.F}
omit [Infinite K] in
theorem ComapBoundStepData.matrixIdentityHnEq (H : ComapBoundStepData α α' β β') : L2Filtration.IsOpposite (α ⊞₂ β) (α' ⊞₂ β') ∧
    L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') α ∧ L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') α' := by
  obtain ⟨hMulLeMulIdentity, hStepComapBound⟩ := H.stepInProof_3.matrixNonposMatrixIdentity_2 H.hValueEqZero_2 H.comapBound.1 H.comapBound.2
  have par := fun z hz => (H.stepInProof_3.sEqStep z).1 hz
  obtain ⟨o, sum⟩ := RadialMetricAction.matrixIdentityHnEq H.stepInProof_3 H.hValueEqZero_2 (par _ hMulLeMulIdentity) (par _ hStepComapBound)
  refine ⟨o, (L2Filtration.IsOpposite.sEqStep o _).2 (sum _ (par _ hMulLeMulIdentity) ?_),
    (L2Filtration.IsOpposite.sEqStep o _).2 (sum _ (par _ hStepComapBound) ?_)⟩
  exacts [(H.hValueEqZero_2.sEqStep _).1 H.hValueEqZero_2.constSmul, (H.hValueEqZero_2.sEqStep _).1 H.hValueEqZero_2.constSmulConst]
omit [Infinite K] in
theorem ComapBoundStepData.supportMonomial_6 (H : ComapBoundStepData α α' β β') {κ θ R e}
    (he : SupportMonomialTopRangeKyData (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    L2Filtration.PairingsCancelOnSteps e.z e.z' (supportMonomial_3 p H.hValueEqZero_2 j τ ϱ).z ∧ L2Filtration.PairingsCancelOnSteps e.z e.z' (supportMonomial_3 p H.hValueEqZero_2 j τ ϱ).z' := by
  obtain ⟨o, k, k'⟩ := H.matrixIdentityHnEq
  obtain ⟨c, c'⟩ := (supportMonomialGe p H.hValueEqZero_2 j τ ϱ).topComapBound o k k'
  exact ⟨he.comapBound c, he.comapBound c'⟩
section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : L2Filtration.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}
private def matrixAckMembership (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω :=
  {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}
private theorem measurableSetInProof_17 (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) :
    MeasurableSet (matrixAckMembership a b ϱ) :=
  (measurableSet_lt measurable_const ha.abs).union (measurableSet_lt measurable_const hb.abs)
private theorem tendstoGtReal_4 (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (matrixAckMembership a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (matrixAckMembership a b) := fun m n hmn ω hω => by
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    simp only [matrixAckMembership, mem_union, mem_ofPred_eq] at hω ⊢
    exact hω.imp (by intro; linarith) (by intro; linarith)
  have empty : ⋂ ϱ, matrixAckMembership a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_gt (|a ω| + |b ω| + 1)
    have := mem_iInter.1 hω n
    simp only [matrixAckMembership, mem_union, mem_ofPred_eq] at this
    rcases this with h | h <;> linarith [abs_nonneg (a ω), abs_nonneg (b ω)]
  have lim := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (measurableSetInProof_17 ha hb n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  rw [empty, measure_empty] at lim
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
  rwa [ENNReal.toReal_zero] at this
private theorem stepLeReal_2 (H : ComapBoundStepData α α' β β') (hβ : L2Filtration.IsOpposite β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β')
    (ξ : submonoidEnd Λ M) (hξ : ∀ t, L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.ringHomBound t)) (s : OnePoint K) {J : ℕ}
    (ϱ j : ℕ) (i : Fin J) {e c : BinaryForms.TopIntSmulSubData M}
    (he : SupportMonomialTopRangeKyData (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : SupportMonomialComapBoundStepStep e c fun m => supportMonomial_3 p H.hValueEqZero_2 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    RealValuedLattice.rankDistance ((ξ.subInProof_12 j s c).step t) ((ξ.subInProof_12 j s (supportMonomial_3 p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (matrixAckMembership a b ϱ ∪
        (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' depInProof_6 J i) := by
  set cs := fun m : ℤ => supportMonomial_3 p H.hValueEqZero_2 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  set k : ℤ → ℤ := fun m => if m ∈ mulMemLinearMap e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  have hLe_87 : ∀ m, (k m).natAbs ≤ (mulMemLinearMap e).sup fun m => (k m).natAbs := fun m => by
    by_cases hm : m ∈ mulMemLinearMap e
    exacts [Finset.le_sup (f := fun m => (k m).natAbs) hm, by simp [k, hm]]
  have toSubringInProof := fun m : ℤ => H.supportMonomial_6 (p := p) he j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  obtain ⟨c', hc'⟩ := existsIntMono e (fun m => supportMonomial_11 (cs m) (k m))
    (fun m => add_le_add (supportMonomialGe p H.hValueEqZero_2 j _ ϱ).range.le (hLe_87 m))
    fun m => supportMonomial_12 (toSubringInProof m) _
  rw [← topHcEq j s hc hc' ξ (fun t => he.comapBound (hξ t)) toSubringInProof]
  have hAlgOfSize : ∀ x, maxMin_11 (2 * J * (ϱ * p ^ j)) x ∈ mulMemLinearMap e := fun x => by
    rw [mulMemLinearMap, he.range]; exact maxMinMemIcc _ x
  have lv := hc'.maxIdentity (he.maxIdentity (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb'))
    (fun ω => hAlgOfSize _) fun m => ((supportMonomialGe p H.hValueEqZero_2 j _ ϱ).maxIdentity ha ha').shift (k m)
  have natAbsInProof_2 := (supportMonomialGe p hβ j ((i : ℕ) / J) ϱ).maxIdentity hb' (by simpa only [neg_neg] using hb)
  refine lv.stepLeReal natAbsInProof_2 ((measurableSetInProof_17 (Φ.measurableGtENNReal ha) (Φ.measurableGtENNReal hb) ϱ).union
    ((measurableSetDep_2 J i).preimage (by have := Φ.measurableGtENNReal ha; have := Φ.measurableGtENNReal hb; fun_prop)))
    (fun ω hω => ?_) ξ j s t
  simp only [matrixAckMembership, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, hAlgOfSize, ite_true]; push_cast
  exact submoduleIdentity_20 (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; ring)
    (by push_cast; ring) i hω.1.1 hω.1.2 hω.2 rfl
end Flat
private theorem tBound_3 {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  have e : x / τ * τ = x := div_mul_cancel₀ x hτ.ne'
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (x / τ - τ)]⟩
theorem supportMonomialDistinct (hM : M.mass = 1) (H : ComapBoundStepData α α' β β') (hβ : L2Filtration.IsOpposite β' β)
    (ξ : submonoidEnd Λ M) (hξ : ∀ t, L2Filtration.PairingsCancelOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.ringHomBound t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ realInProof_75 J : ℕ, 0 < J ∧ ∀ ϱ ≥ realInProof_75, ∀ j, ∃ (e : BinaryForms.TopIntSmulSubData M) (c : Fin J → BinaryForms.TopIntSmulSubData M) (κ : ℝ≥0)
      (R : ℕ), κ ≠ 0 ∧ SupportMonomialTopRangeKyData (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, SupportMonomialComapBoundStepStep e (c i) fun m => supportMonomial_3 p H.hValueEqZero_2 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.subInProof_12 j s (c i)) (ξ.subInProof_12 j s (supportMonomial_3 p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have comm : L2Filtration.TopComapBoundConstData (fun i : Bool => cond i α β) fun i => cond i α' β' := by
    refine ⟨fun i => by cases i; exacts [H.stepInProof_3, H.hValueEqZero_2], fun i i' => ?_⟩
    cases i <;> cases i'
    exacts [⟨H.stepInProof_3.constSmul, H.stepInProof_3.constSmulConst⟩,
      H.stepInProof_3.matrixNonposMatrixIdentity_2 H.hValueEqZero_2 H.comapBound.1 H.comapBound.2, H.comapBound,
      ⟨H.hValueEqZero_2.constSmul, H.hValueEqZero_2.constSmulConst⟩]
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.repGt_2
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := And.intro (rep true) (rep false)
  obtain ⟨A, hA⟩ := ((L2Filtration.tendstoGtDist_2 ξ).eventually_le_const
    (by positivity : 0 < ε / 4)).exists
  set τ := ε / 12 / (A + 1)
  have hτ : 0 < τ := by positivity
  have hArithmeticActionMemA : A * τ ≤ ε / 12 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨J, hJImpl⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJImpl
  obtain ⟨realInProof_75, hEventuallyAtTop⟩ := eventually_atTop.1 ((tendstoGtReal_4 (ν := ν) (Φ.measurableGtENNReal ha)
    (Φ.measurableGtENNReal hb)).eventually_le_const (by positivity : 0 < τ ^ 2))
  refine ⟨realInProof_75, J, Nat.cast_pos.1 hJ₀, fun ϱ hLamBound_3 j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := existsCellIffInvNeZero H.matrixIdentityHnEq.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => existsIntMono e
    (fun m => supportMonomial_3 p H.hValueEqZero_2 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ)
    (fun m => (supportMonomialGe p H.hValueEqZero_2 j _ ϱ).range.le) fun m => H.supportMonomial_6 he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  set B := fun i : Fin J => (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹'
    depInProof_6 J i
  have mBImpl : ∀ i, MeasurableSet (B i) := fun i =>
    (measurableSetDep_2 J i).preimage (by have := Φ.measurableGtENNReal ha; have := Φ.measurableGtENNReal hb; fun_prop)
  have total : ∑ i, ν.real (B i) ≤ 1 := by
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => mBImpl i) fun i _ i' _ ne => (pairwiseGtDep ne).preimage _
    rwa [Φ.realEqRank, show totalRank (M.Sub Unit) = 1 from hM] at this
  have powNeZero : ∀ i, dist (ξ.subInProof_12 j s (c i)) (ξ.subInProof_12 j s (supportMonomial_3 p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have d := L2Filtration.distBound_77 (stepLeReal_2 H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [L2Filtration.distIdentity_58 (ξ.matrixIdentityMatrixEq_2 j s _), L2Filtration.distIdentity_58 (ξ.matrixIdentityMatrixEq_2 j s _),
      NNReal.coe_natCast] at d
    have sh : ν.real (matrixAckMembership (f true) (f false) ϱ ∪ B i) ≤ τ ^ 2 + ν.real (B i) :=
      (measureReal_union_le _ _).trans (add_le_add_left (hEventuallyAtTop ϱ hLamBound_3) _)
    have r := (tBound_3 measureReal_nonneg hτ).trans (add_le_add_left (div_le_div_of_nonneg_right
      sh hτ.le) τ)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at r
    nlinarith [mul_le_mul_of_nonneg_left r (by positivity : (0 : ℝ) ≤ 2 * A)]
  refine (Finset.sum_le_sum fun i _ => powNeZero i).trans ?_
  have hB : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]; rw [div_le_iff₀ (by positivity)] at hJImpl; nlinarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 * A),
    mul_le_mul_of_nonneg_left hArithmeticActionMemA hJ₀.le]
end ArithmeticProofFramework.ResidueGeometry
