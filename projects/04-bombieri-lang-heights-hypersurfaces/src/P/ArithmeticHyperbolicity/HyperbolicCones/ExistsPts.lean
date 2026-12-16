import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HyperbolicCones.MvPolynomialIdentity
import P.ArithmeticHyperbolicity.HyperbolicCones.EqnConditionIffEqn

noncomputable section

open Metric Set Filter Topology Module

namespace Arithmetic.Hyperbolic.Log

variable {N n : ℕ}

private def spaceInProof_13 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space N) :
    Space R →ₗ[ℂ] Space P where
  toFun := sumEqRange σ y
  map_add' c d := by
    funext l
    simp [sumEqRange, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    funext l
    simp [sumEqRange, Finset.mul_sum, mul_assoc]

private lemma spaceIdentity_6 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space N) (c : Space R) :
    spaceInProof_13 σ y c = sumEqRange σ y c := rfl

private def submoduleSpace_2 (C : Cone N n) (y : Space N) : Submodule ℂ (Space N) where
  carrier := {V | C.EqnCondition y V}
  add_mem' {V W} hV hW j := by
    have h1 : evalLeUniv (C.eqn j) y ⬝ᵥ V = 0 := hV j
    have h2 : evalLeUniv (C.eqn j) y ⬝ᵥ W = 0 := hW j
    show evalLeUniv (C.eqn j) y ⬝ᵥ (V + W) = 0
    rw [dotProduct_add, h1, h2, add_zero]
  zero_mem' j := dotProduct_zero _
  smul_mem' a V hV j := by
    have h1 : evalLeUniv (C.eqn j) y ⬝ᵥ V = 0 := hV j
    show evalLeUniv (C.eqn j) y ⬝ᵥ (a • V) = 0
    rw [dotProduct_smul, h1, smul_zero]

private lemma linearIndependentGt_11 {V W₁ W₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W₁]
    [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] (f : V →ₗ[ℂ] W₁) (g : V →ₗ[ℂ] W₂)
    (h : LinearMap.ker f ≤ LinearMap.ker g) {ι : Type} [Fintype ι] (d : ι → V)
    (hg : LinearIndependent ℂ fun i => g (d i)) : LinearIndependent ℂ fun i => f (d i) := by
  rw [Fintype.linearIndependent_iff] at hg ⊢
  intro w hw
  refine hg w ?_
  have h1 : f (∑ i, w i • d i) = 0 := by
    rw [map_sum]
    simp_rw [map_smul]
    exact hw
  have h2 := LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr h1))
  rw [map_sum] at h2
  simp_rw [map_smul] at h2
  exact h2

namespace Pair
variable (C : Pair N n)

private lemma linearMapBound_2 {y : Space N} (hy : y ∈ C.pts) :
    LinearMap.ker (spaceInProof_13 C.value y) ≤ LinearMap.ker (spaceInProof_13 C.field y) := by
  intro c hc
  rw [LinearMap.mem_ker, spaceIdentity_6] at hc ⊢
  exact (C.fibre y hy).2.2.1 c hc

private lemma finrankEqAdd_6 {y : Space N} (hy : y ∈ C.pts) :
    finrank ℂ (LinearMap.range (spaceInProof_13 C.value y)) = n + 1 := by
  have h : spaceInProof_13 C.value y =
      Fintype.linearCombination ℂ (Matrix.of fun i a => MvPolynomial.eval y (C.value i a)).row := by
    refine LinearMap.ext fun c => funext fun l => ?_
    rw [Fintype.linearCombination_apply, spaceIdentity_6, Finset.sum_apply]
    simp [sumEqRange, Matrix.row]
  rw [h, Fintype.range_linearCombination, ← Matrix.rank_eq_finrank_span_row]
  exact (C.fibre y hy).2.1

private lemma linearMapLeTangent {y : Space N} (hy : y ∈ C.pts) :
    LinearMap.range (spaceInProof_13 C.field y) ≤ submoduleSpace_2 C.toCone y := by
  rintro V ⟨c, rfl⟩
  exact (C.fibre y hy).1 c

private lemma finrankEqAdd (hC : ConeIsCompactCondition) {y : Space N} (hy : y ∈ C.pts) :
    finrank ℂ (submoduleSpace_2 C.toCone y) = n + 1 := by
  obtain ⟨-, ⟨V, hV⟩, hspanImpl, -⟩ := ((hC N n C.toCone).2.2 y hy)
  have h : submoduleSpace_2 C.toCone y = Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space N)) :=
    le_antisymm (fun W hW => hspanImpl _ hV W hW)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => hV.2.1 a))
  rw [h, finrank_span_eq_card hV.2.2, Fintype.card_fin]

private lemma linearMapEqTangent {y : Space N} (hy : y ∈ C.valuationBound_6) :
    LinearMap.range (spaceInProof_13 C.field y) = submoduleSpace_2 C.toCone y := by
  refine le_antisymm (C.linearMapLeTangent hy.1) fun V hV => ?_
  obtain ⟨c, hc⟩ := (C.fibre y hy.1).2.2.2.2.mpr hy.2 V hV
  exact ⟨c, hc⟩

private lemma yMemValuationBound {y : Space N} (hy : y ∈ C.pts)
    (h : submoduleSpace_2 C.toCone y ≤ LinearMap.range (spaceInProof_13 C.field y)) : y ∈ C.valuationBound_6 := by
  refine ⟨hy, (C.fibre y hy).2.2.2.2.mp fun V hV => ?_⟩
  obtain ⟨c, hc⟩ := h hV
  exact ⟨c, hc⟩

private lemma linearMapBound_3 (hC : ConeIsCompactCondition) {y : Space N} (hy : y ∈ C.valuationBound_6) :
    LinearMap.ker (spaceInProof_13 C.field y) ≤ LinearMap.ker (spaceInProof_13 C.value y) := by
  have hf := LinearMap.finrank_range_add_finrank_ker (spaceInProof_13 C.field y)
  have hvImpl := LinearMap.finrank_range_add_finrank_ker (spaceInProof_13 C.value y)
  rw [C.linearMapEqTangent hy, C.finrankEqAdd hC hy.1] at hf
  rw [C.finrankEqAdd_6 hy.1] at hvImpl
  exact (Submodule.eq_of_le_of_finrank_eq (C.linearMapBound_2 hy.1) (by omega)).symm.le

private lemma fieldEqValue {y : Space N} (hy : y ∈ C.pts) : ∃ d : Space C.R,
    sumEqRange C.field y d = y ∧ sumEqRange C.value y d = fun a => MvPolynomial.eval y (C.euler a) :=
  (C.fibre y hy).2.2.2.1

private lemma valueCons {y : Space N} {d : Space C.R}
    (hd : sumEqRange C.value y d = fun a => MvPolynomial.eval y (C.euler a)) (c : Fin n → Space C.R) :
    C.finrankEqLogHeight y c = fun a => sumEqRange C.value y ((Fin.cons d c : Fin (n + 1) → Space C.R) a) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [Pair.finrankEqLogHeight, hd]

private lemma consField {y : Space N} {d : Space C.R} (hd : sumEqRange C.field y d = y)
    (c : Fin n → Space C.R) : (Fin.cons y fun j => sumEqRange C.field y (c j) : Fin (n + 1) → Space N) =
      fun a => sumEqRange C.field y ((Fin.cons d c : Fin (n + 1) → Space C.R) a) := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [hd]

private lemma fieldIdentity_10 {y : Space N} (hy : y ∈ C.pts) {m : ℕ} (d d' : Fin m → Space C.R)
    (M : Matrix (Fin m) (Fin m) ℂ) (h : ∀ a, sumEqRange C.value y (d a) = ∑ b, M a b • sumEqRange C.value y (d' b)) (a : Fin m) :
    sumEqRange C.field y (d a) = ∑ b, M a b • sumEqRange C.field y (d' b) := by
  have h1 : spaceInProof_13 C.value y (d a - ∑ b, M a b • d' b) = 0 := by
    rw [map_sub, map_sum]
    simp_rw [map_smul, spaceIdentity_6]
    rw [h a, sub_self]
  have h2 := LinearMap.mem_ker.mp (C.linearMapBound_2 hy (LinearMap.mem_ker.mpr h1))
  rw [map_sub, map_sum] at h2
  simp_rw [map_smul, spaceIdentity_6] at h2
  exact sub_eq_zero.mp h2

private lemma submoduleEqLinearMap_2 {y : Space N} {c : Fin n → Space C.R} (hc : C.BijectiveOfRealCondition y c) :
    Submodule.span ℂ (Set.range (C.finrankEqLogHeight y c)) = LinearMap.range (spaceInProof_13 C.value y) := by
  obtain ⟨d, -, hd⟩ := C.fieldEqValue hc.1
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => ?_)) ?_
  · rw [C.valueCons hd]
    exact ⟨_, rfl⟩
  · rw [finrank_span_eq_card hc.2, Fintype.card_fin, C.finrankEqAdd_6 hc.1]

private lemma existsValueLinearMap {y : Space N} (hy : y ∈ C.pts) : ∃ c, C.BijectiveOfRealCondition y c := by
  obtain ⟨d₀, hf, hvImpl⟩ := C.fieldEqValue hy
  have he : sumEqRange C.value y d₀ ≠ 0 := by
    intro h0
    have hk : d₀ ∈ LinearMap.ker (spaceInProof_13 C.value y) := h0
    have := C.linearMapBound_2 hy hk
    rw [LinearMap.mem_ker, spaceIdentity_6, hf] at this
    exact hy.1 this
  have key : ∀ m ≤ n, ∃ c : Fin m → Space C.R,
      LinearIndependent ℂ fun a => sumEqRange C.value y ((Fin.cons d₀ c : Fin (m + 1) → Space C.R) a) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_⟩
      have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
      refine linearIndependent_unique_iff.mpr ?_
      have h0 : ∀ i : Fin (0 + 1), (Fin.cons d₀ Fin.elim0 : Fin (0 + 1) → Space C.R) i = d₀ := fun i => by
        rw [Subsingleton.elim i 0, Fin.cons_zero]
      rw [h0]
      exact he
    | succ m ih =>
      intro hm
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hm)
      set W := LinearMap.range (spaceInProof_13 C.value y)
      let v : Fin (m + 1) → W := fun a => ⟨sumEqRange C.value y ((Fin.cons d₀ c : Fin (m + 1) → Space C.R) a),
        LinearMap.mem_range_self (spaceInProof_13 C.value y) _⟩
      have hv' : LinearIndependent ℂ v := LinearIndependent.of_comp W.subtype hc
      have hlt : m + 1 < finrank ℂ W := by rw [C.finrankEqAdd_6 hy]; omega
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hv' hlt
      obtain ⟨d, hd⟩ := LinearMap.mem_range.mp x.2
      refine ⟨Fin.snoc c d, ?_⟩
      have hmapImpl := hx.map' W.subtype (Submodule.ker_subtype W)
      convert hmapImpl using 1
      funext a
      rw [Fin.cons_snoc_eq_snoc_cons]
      refine Fin.lastCases ?_ (fun i => ?_) a
      · simp [Fin.snoc_last, ← hd, spaceIdentity_6]
      · simp [Fin.snoc_castSucc, v]
  obtain ⟨c, hc⟩ := key n le_rfl
  exact ⟨c, hy, by rw [C.valueCons hvImpl c]; exact hc⟩

private lemma analyticOnNhdLeDeriv {y : Space N} {c : Fin n → Space C.R} (hc : C.BijectiveOfRealCondition y c) (b : Space C.R) :
    ∃ (a₀ : ℂ) (a : Fin n → ℂ), sumEqRange C.value y b = a₀ • C.finrankEqLogHeight y c 0 + ∑ j, a j • sumEqRange C.value y (c j) ∧
      sumEqRange C.field y b = a₀ • y + ∑ j, a j • sumEqRange C.field y (c j) := by
  obtain ⟨d₀, hf, hvImpl⟩ := C.fieldEqValue hc.1
  have hb : sumEqRange C.value y b ∈ Submodule.span ℂ (Set.range (C.finrankEqLogHeight y c)) := by
    rw [C.submoduleEqLinearMap_2 hc]
    exact LinearMap.mem_range_self (spaceInProof_13 C.value y) b
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hb
  have hvalImpl : ∀ a : Fin (n + 1), sumEqRange C.value y ((fun _ => b) a) =
      ∑ b', (Matrix.of fun (_ : Fin (n + 1)) b' => l b') a b' •
        sumEqRange C.value y ((Fin.cons d₀ c : Fin (n + 1) → Space C.R) b') := by
    intro a
    simp only [Matrix.of_apply]
    rw [← hl, C.valueCons hvImpl c]
  have hfieldImpl := C.fieldIdentity_10 hc.1 (fun _ => b) (Fin.cons d₀ c) _ hvalImpl 0
  refine ⟨l 0, fun j => l j.succ, ?_, ?_⟩
  · rw [← hl, Fin.sum_univ_succ]
    simp [Pair.finrankEqLogHeight]
  · rw [hfieldImpl, Fin.sum_univ_succ]
    simp [hf]

private lemma valuationBoundIffCons (hC : ConeIsCompactCondition) {y : Space N} {c : Fin n → Space C.R} (hc : C.BijectiveOfRealCondition y c) :
    y ∈ C.valuationBound_6 ↔ C.OrthonormalCondition y (Fin.cons y fun j => sumEqRange C.field y (c j)) := by
  obtain ⟨d₀, hf, hvImpl⟩ := C.fieldEqValue hc.1
  rw [C.consField hf c]
  constructor
  · intro hi
    refine ⟨hc.1, fun a => C.linearMapLeTangent hc.1 (LinearMap.mem_range_self _ _), ?_⟩
    have hli := hc.2
    rw [C.valueCons hvImpl c] at hli
    exact linearIndependentGt_11 (spaceInProof_13 C.field y) (spaceInProof_13 C.value y) (C.linearMapBound_3 hC hi)
      (Fin.cons d₀ c) hli
  · intro hF
    apply C.yMemValuationBound hc.1
    have hle : Submodule.span ℂ (Set.range fun a => sumEqRange C.field y ((Fin.cons d₀ c : Fin (n + 1) → Space C.R) a))
        ≤ submoduleSpace_2 C.toCone y := Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => hF.2.1 a)
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by
      rw [finrank_span_eq_card hF.2.2, Fintype.card_fin, C.finrankEqAdd hC hc.1])
    rw [← heq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun a => LinearMap.mem_range_self (spaceInProof_13 C.field y) _)

private lemma ptsToConeMem (hC : ConeIsCompactCondition) {y : Space N} (hy : y ∈ C.valuationBound_6) {a : ℂ} (ha : a ≠ 0) :
    a • y ∈ C.valuationBound_6 := by
  have hs := ((hC N n C.toCone).2.2 y hy.1).1
  have hay : a • y ∈ C.pts := (hs a ha).1
  apply C.yMemValuationBound hay
  intro V hV
  have hOneIdentity_21 : C.EqnCondition y V := by
    have := ((hC N n C.toCone).2.2 (a • y) hay).1 a⁻¹ (inv_ne_zero ha)
    have h2 := this.2 V hV
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
  have hmem : V ∈ LinearMap.range (spaceInProof_13 C.field y) := by
    rw [C.linearMapEqTangent hy]
    exact hOneIdentity_21
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hmem
  refine ⟨(a ^ C.e)⁻¹ • c, ?_⟩
  funext l
  have hpowImpl : a ^ C.e ≠ 0 := pow_ne_zero _ ha
  simp only [spaceIdentity_6, sumEqRange, Pi.smul_apply, smul_eq_mul,
    Arithmetic.Hyperbolic.EvalContinuousLinearMapHasStrictTheory.mvPolynomialIdentity_13 (C.degrees.1 _ l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private lemma spaceGt {k M : ℕ} : Continuous (cardEqT : (Fin k → Space M) → ℝ) := by
  unfold cardEqT
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun B : Fin k → Space M => star (B a) ⬝ᵥ B b
  exact (continuous_apply a).star.dotProduct (continuous_apply b)

private lemma continuousDetIdentity {M : ℕ} : Continuous (detIdentity : Space M → ℝ) := by
  unfold detIdentity
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma arithmeticPos_2 {M : ℕ} {y : Space M} (hy : y ≠ 0) : 0 < detIdentity y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  unfold detIdentity
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma continuousGt_5 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (c : Space R) :
    Continuous fun y : Space N => sumEqRange σ y c := by
  unfold sumEqRange
  exact continuous_pi fun l => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (MvPolynomial.continuous_eval _)

private lemma continuousGt_4 (c : Fin n → Space C.R) : Continuous fun x => C.finrankEqLogHeight x c := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Pair.finrankEqLogHeight, Fin.cons_zero]
    exact continuous_pi fun l => MvPolynomial.continuous_eval _
  · simp only [Pair.finrankEqLogHeight, Fin.cons_succ]
    exact continuousGt_5 _ _

private lemma continuousCons (c : Fin n → Space C.R) :
    Continuous fun x => (Fin.cons x fun j => sumEqRange C.field x (c j) : Fin (n + 1) → Space N) := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simp only [Fin.cons_zero]
    exact continuous_id'
  · simpa using continuousGt_5 C.field (c j)

private lemma existsPts_2 (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) {y : Space N} (hy : y ∈ C.valuationBound_6) :
    ∃ A, ∀ᶠ x in 𝓝[C.pts] y, C.MatrixSubCondition x A := by
  obtain ⟨c, hc⟩ := C.existsValueLinearMap hy.1
  set F : Space N → Fin (n + 1) → Space N := fun x => Fin.cons x fun j => sumEqRange C.field x (c j)
  have hFc : Continuous F := C.continuousCons c
  have hVc : Continuous fun x => C.finrankEqLogHeight x c := C.continuousGt_4 c
  have hq : Continuous fun x => detIdentity x ^ ((n + 1) * C.k) * cardEqT (F x) :=
    (continuousDetIdentity.pow _).mul (spaceGt.comp hFc)
  have hMvPolynomialEqZero_3 : 0 < cardEqT (F y) := ((hG N (n + 1)).1 (F y)).2.1.mpr ((C.valuationBoundIffCons hC hc).mp hy).2.2
  have hOneIdentity_21 : 0 < cardEqT (C.finrankEqLogHeight y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  have hny : 0 < detIdentity y := arithmeticPos_2 hy.1.1
  set g := cardEqT (C.finrankEqLogHeight y c)
  set q := detIdentity y ^ ((n + 1) * C.k) * cardEqT (F y)
  have hCastPosIdentity : 0 < q := mul_pos (pow_pos hny _) hMvPolynomialEqZero_3
  refine ⟨Real.log (2 * (|g| + 1) / q), ?_⟩
  have hexpImpl : Real.exp (Real.log (2 * (|g| + 1) / q)) = 2 * (|g| + 1) / q := Real.exp_log (by positivity)
  have h1 : ∀ᶠ x in 𝓝 y, 0 < cardEqT (C.finrankEqLogHeight x c) :=
    continuousAt_const.eventually_lt (spaceGt.comp hVc).continuousAt hOneIdentity_21
  have h2 : ∀ᶠ x in 𝓝 y, cardEqT (C.finrankEqLogHeight x c) <
      Real.exp (Real.log (2 * (|g| + 1) / q)) * (detIdentity x ^ ((n + 1) * C.k) * cardEqT (F x)) := by
    refine (spaceGt.comp hVc).continuousAt.eventually_lt (continuousAt_const.mul hq.continuousAt) ?_
    show g < Real.exp (Real.log (2 * (|g| + 1) / q)) * q
    rw [hexpImpl, div_mul_cancel₀ _ hCastPosIdentity.ne']
    linarith [le_abs_self g]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with x hx h1x hMulMemLattice
  intro b
  obtain ⟨d, hdfImpl, hRangeNotMem⟩ := C.fieldEqValue hx
  have hbx : C.BijectiveOfRealCondition x c := ⟨hx, ((hG C.P (n + 1)).1 _).2.1.mp h1x⟩
  have hmem : ∀ a, C.finrankEqLogHeight x b a ∈ Submodule.span ℂ (Set.range (C.finrankEqLogHeight x c)) := by
    intro a
    rw [C.submoduleEqLinearMap_2 hbx, C.valueCons hRangeNotMem b]
    exact LinearMap.mem_range_self _ _
  choose M hM using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hmem a)
  have hvalImpl : C.finrankEqLogHeight x b = fun a => ∑ e, M a e • C.finrankEqLogHeight x c e := funext fun a => (hM a).symm
  have hfieldImpl : (Fin.cons x fun j => sumEqRange C.field x (b j) : Fin (n + 1) → Space N) =
      fun a => ∑ e, M a e • F x e := by
    have hF' : F x = fun a => sumEqRange C.field x ((Fin.cons d c : Fin (n + 1) → Space C.R) a) :=
      C.consField hdfImpl c
    rw [C.consField hdfImpl b, hF']
    funext a
    refine C.fieldIdentity_10 hx _ _ M (fun a' => ?_) a
    have h := hM a'
    rw [C.valueCons hRangeNotMem b, C.valueCons hRangeNotMem c] at h
    exact h.symm
  rw [hvalImpl, hfieldImpl, ((hG C.P (n + 1)).1 _).2.2 M, ((hG N (n + 1)).1 _).2.2 M]
  calc ‖Matrix.det M‖ ^ 2 * cardEqT (C.finrankEqLogHeight x c)
      ≤ ‖Matrix.det M‖ ^ 2 * (Real.exp (Real.log (2 * (|g| + 1) / q)) * (detIdentity x ^ ((n + 1) * C.k) * cardEqT (F x))) :=
        mul_le_mul_of_nonneg_left hMulMemLattice.le (by positivity)
    _ = _ := by ring

private lemma analyticAtGtDet_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {M : E → Matrix (Fin k) (Fin k) ℂ} {t₀ : E} (hM : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀) :
    AnalyticAt ℂ (fun t => (M t).det) t₀ := by
  simp only [Matrix.det_apply']
  exact Finset.univ.analyticAt_fun_sum fun σ _ => analyticAt_const.mul
    (Finset.univ.analyticAt_fun_prod fun i _ => hM _ _)

private lemma analyticAtGt_11 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {k : ℕ}
    {M : E → Matrix (Fin k) (Fin k) ℂ} {t₀ : E} (hM : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀)
    (h₀ : (M t₀).det ≠ 0) (a b : Fin k) : AnalyticAt ℂ (fun t => (M t)⁻¹ a b) t₀ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((analyticAtGtDet_2 hM).inv h₀).mul (analyticAtGtDet_2 fun i j => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact analyticAt_const
  · exact hM i j

private lemma spaceEqFderiv (hC : ConeIsCompactCondition) (χ : Space n → Space N) (t₀ : Space n)
    (hχ : AnalyticAt ℂ χ t₀) (hy : χ t₀ ∈ C.valuationBound_6) (hF : ∀ᶠ t in 𝓝 t₀, C.OrthonormalCondition (χ t) (spaceInProof χ t)) :
    ∃ c : Space n → Fin n → Space C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.BijectiveOfRealCondition (χ t) (c t) ∧ ∀ j, sumEqRange C.field (χ t) (c t j) = fderiv ℂ χ t (tendstoGtAtTop_3 j) := by
  have hF₀ : C.OrthonormalCondition (χ t₀) (spaceInProof χ t₀) := hF.self_of_nhds
  have logHeightLeFinrank : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (χ t) p) t₀ :=
    fun p => (EvalContinuousLinearMapHasStrictTheory.analyticAtGtMvPolynomial p (χ t₀)).comp hχ
  have hcs : ∀ a, ∃ d : Space C.R, sumEqRange C.field (χ t₀) d = spaceInProof χ t₀ a := by
    intro a
    have hmem : spaceInProof χ t₀ a ∈ submoduleSpace_2 C.toCone (χ t₀) := hF₀.2.1 a
    rw [← C.linearMapEqTangent hy] at hmem
    obtain ⟨d, hd⟩ := LinearMap.mem_range.1 hmem
    exact ⟨d, hd⟩
  choose cs hcs using hcs
  set B : Space n → Fin (n + 1) → Space N := fun t a => sumEqRange C.field (χ t) (cs a) with hB
  have hB₀ : B t₀ = spaceInProof χ t₀ := funext hcs
  obtain ⟨β, hβ⟩ := RankMatrixHcolsTheory.matrixNeSubmodule (B t₀) (hB₀ ▸ hF₀.2.2)
  set M : Space n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun t => Matrix.of fun a b => B t a (β b) with hM
  have hMLtA : ∀ a b, AnalyticAt ℂ (fun t => M t a b) t₀ := by
    intro a b
    simp only [hM, hB, Matrix.of_apply, sumEqRange]
    exact Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.mul (logHeightLeFinrank _)
  have hdetImpl : ∀ᶠ t in 𝓝 t₀, (M t).det ≠ 0 := (analyticAtGtDet_2 hMLtA).continuousAt.eventually_ne hβ
  set w : Fin n → Space n → Fin (n + 1) → ℂ := fun j t b => fderiv ℂ χ t (tendstoGtAtTop_3 j) (β b) with hw
  have hwa : ∀ j b, AnalyticAt ℂ (fun t => w j t b) t₀ := by
    intro j b
    have h1 : AnalyticAt ℂ (fun t => fderiv ℂ χ t (tendstoGtAtTop_3 j)) t₀ :=
      ((ContinuousLinearMap.apply ℂ (Space N) (tendstoGtAtTop_3 j)).analyticAt _).comp hχ.fderiv
    exact analyticAt_pi_iff.1 h1 (β b)
  set m : Fin n → Space n → Fin (n + 1) → ℂ := fun j t => Matrix.vecMul (w j t) (M t)⁻¹ with hm
  refine ⟨fun t j => ∑ a, m j t a • cs a, ?_, ?_⟩
  · refine analyticAt_pi_iff.2 fun j => analyticAt_pi_iff.2 fun i => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hm, Matrix.vecMul, dotProduct]
    exact Finset.univ.analyticAt_fun_sum fun a _ => (Finset.univ.analyticAt_fun_sum fun b _ =>
      (hwa j b).mul (analyticAtGt_11 hMLtA hβ b a)).mul analyticAt_const
  · filter_upwards [hF, hdetImpl] with t hFtImpl hdt
    have hptImpl : χ t ∈ C.pts := hFtImpl.1
    have hli : LinearIndependent ℂ (B t) := RankMatrixHcolsTheory.linearIndependentInProof_4 (B t) β hdt
    have hspanImpl : Submodule.span ℂ (Set.range (B t)) = submoduleSpace_2 C.toCone (χ t) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact C.linearMapLeTangent hptImpl (LinearMap.mem_range_self _ _)
      · rw [finrank_span_eq_card hli, Fintype.card_fin, C.finrankEqAdd hC hptImpl]
    have hfieldImpl : ∀ j, sumEqRange C.field (χ t) (∑ a, m j t a • cs a) = fderiv ℂ χ t (tendstoGtAtTop_3 j) := by
      intro j
      have hmem : fderiv ℂ χ t (tendstoGtAtTop_3 j) ∈ Submodule.span ℂ (Set.range (B t)) := by
        rw [hspanImpl]
        have h1 := hFtImpl.2.1 j.succ
        simp only [spaceInProof, Fin.cons_succ] at h1
        exact h1
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
      have hGLeM : Matrix.vecMul g (M t) = w j t := by
        funext b
        have h1 := congrFun hg (β b)
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, hM, hw] using h1
      have hgm : m j t = g := by
        simp only [hm]
        rw [← hGLeM, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdt), Matrix.vecMul_one]
      rw [← spaceIdentity_6, map_sum]
      simp only [map_smul, spaceIdentity_6]
      rw [hgm]
      exact hg
    refine ⟨⟨hptImpl, ?_⟩, hfieldImpl⟩
    obtain ⟨d, hd₁, hd₂⟩ := C.fieldEqValue hptImpl
    rw [C.valueCons hd₂]
    have h2 := C.consField hd₁ (fun j => ∑ a, m j t a • cs a)
    have h3 : (Fin.cons (χ t) fun j => sumEqRange C.field (χ t) (∑ a, m j t a • cs a) : Fin (n + 1) → Space N) =
        spaceInProof χ t := by
      simp only [hfieldImpl]
      rfl
    rw [h3] at h2
    exact linearIndependentGt_11 (spaceInProof_13 C.value (χ t)) (spaceInProof_13 C.field (χ t)) (C.linearMapBound_2 hptImpl)
      (Fin.cons d (fun j => ∑ a, m j t a • cs a) : Fin (n + 1) → Space C.R) (h2 ▸ hFtImpl.2.2)

end Pair

theorem existsPts : ArithmeticHyperbolicCondition_22 := by
  intro hG hC N n C y hy
  refine ⟨C.existsValueLinearMap hy, fun c hc => ⟨C.analyticOnNhdLeDeriv hc, C.valuationBoundIffCons hC hc⟩,
    fun hi => ⟨fun a ha => C.ptsToConeMem hC hi ha, C.existsPts_2 hG hC hi⟩, ?_⟩
  intro χ t₀ hχ h0 hi hF
  exact C.spaceEqFderiv hC χ t₀ hχ (h0 ▸ hi) hF

end Arithmetic.Hyperbolic.Log
