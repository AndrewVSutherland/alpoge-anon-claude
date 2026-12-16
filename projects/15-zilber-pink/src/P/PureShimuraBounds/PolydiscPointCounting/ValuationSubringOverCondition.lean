import P.PureShimuraBounds.PolydiscPointCounting.SumElimOptionEquivLeft
import P.PureShimuraBounds.PolydiscPointCounting.ValuationSubringInProofMono

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.TendstoPureDiagonalApplyNeTheory
open MvPolynomial Filter Topology
open scoped Classical
variable {s a k r T T₀ x y : ℕ} {ζ : V s} {F : ℕ → ℕ} {ρ : ℝ} {𝒮 : Finset (MvPolynomial (Option (Fin r)) ℂ)}

theorem valueNeZero_103 {X ι : Type} [TopologicalSpace X] [Fintype ι] {S : Set X} (c : IsPreconnected S) {g : ι → X → ℂ}
    (h : ∀ i, ContinuousOn (g i) S)
    (n : ∀ x ∈ S, ∀ y ∈ S, (Finset.univ.filter (g · x = 0)).card = (Finset.univ.filter (g · y = 0)).card) (i : ι) :
    (∀ x ∈ S, g i x = 0) ∨ ∀ x ∈ S, g i x ≠ 0 := by
  let _ : TopologicalSpace (Finset ι) := ⊥
  have : DiscreteTopology (Finset ι) := ⟨rfl⟩
  have k : ContinuousOn (fun x => Finset.univ.filter (g · x = 0)) S := fun x m => by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    have e : ∀ᶠ y in 𝓝[S] x, ∀ j, g j x ≠ 0 → g j y ≠ 0 := eventually_all.2 fun j => by
      by_cases z : g j x = 0
      · simp [z]
      · exact (Tendsto.eventually_ne (h j x m) z).mono fun _ p _ => p
    filter_upwards [e, self_mem_nhdsWithin] with y p q
    refine Finset.eq_of_subset_of_card_le (fun j l => ?_) (n x m y q).le
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, not_not.1 fun z => p j z (Finset.mem_filter.1 l).2⟩
  by_contra! H
  obtain ⟨⟨x, m, p⟩, y, m', q⟩ := H
  have e : Finset.univ.filter (g · y = 0) = Finset.univ.filter (g · x = 0) := c.constant k m' m
  exact p (Finset.mem_filter.1 (e.le (Finset.mem_filter.2 ⟨Finset.mem_univ i, q⟩))).2

theorem relIntermediateField (o : SubmoduleCompletionMvPolynomialData ζ F) {j : ℕ} (p : x ≤ A j T) (l : j ≤ 9 := by decide) : x ≤ F^[1] T := p.trans ((ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe l).trans (o.grImpl.le T))
theorem sNeMass (o : SubmoduleCompletionMvPolynomialData ζ F) (b : ContainsSpecialLinearImpl T) (p : x ≤ T) (q : y ≤ T) : x * y ≤ F^[1] T := relIntermediateField o (ValInvImpTheory.evalGtIdentity b (j := 0) p q)
theorem aevalEqPolynomial_2 (o : SubmoduleCompletionMvPolynomialData ζ F) (b : ContainsSpecialLinearImpl T) (p : x ≤ T) : x + 1 ≤ F^[1] T := relIntermediateField o (ValInvImpTheory.ad b (j := 0) p (ValInvImpTheory.coeffEqSupport b (by norm_num)))

theorem logGtRec (cmp : IntermediateFieldGeneralType) (o : SubmoduleCompletionMvPolynomialData ζ F) (b : ContainsSpecialLinearImpl T) {h : V a → V k} {β : V a → V r} (p : Lst ζ T ρ h) (q : Lst ζ T ρ β) (i : Fin k) :
    Lst ζ (F^[4] T) ρ fun x => (Fin.cons (h x i) (β x) : V (r + 1)) := by
  have u := (cmp _ ζ F T o b _ _ _ _ p).2.2.2.1 _ _ q
  refine u.existsEncArr (le_trans (by have := i.2; omega) u.2.1) fun j => ?_
  induction j using Fin.cases with
  | zero => exact ⟨Fin.castAdd r i, fun x _ => by simp⟩
  | succ j => exact ⟨Fin.natAdd k j, fun x _ => by simp⟩

variable (𝒮) in
def TwoFamGenSymData (a : ℕ) (ψ : V a → V (r + 1)) : Prop := ∀ P ∈ 𝒮, (∀ x ∈ RangeIsAlgClosedCondition 1000 a, (ringHomBound P (Fin.tail (ψ x))).eval (ψ x 0) = 0) ∨
  ∀ x ∈ RangeIsAlgClosedCondition 1000 a, (ringHomBound P (Fin.tail (ψ x))).eval (ψ x 0) ≠ 0
variable (𝒮 ρ) in
def ValuationSubringOverCondition (β : V a → V r) (h : V a → V k) : Prop := ∀ P ∈ 𝒮, (∀ x ∈ RangeIsAlgClosedCondition ρ a, ringHomBound P (β x) = 0) ∨
  ((∀ x ∈ RangeIsAlgClosedCondition ρ a, ∀ Y, (ringHomBound P (β x)).eval Y = 0 → Y ∈ Set.range (h x)) ∧
    ∀ i, (∀ x ∈ RangeIsAlgClosedCondition ρ a, (ringHomBound P (β x)).eval (h x i) = 0) ∨ ∀ x ∈ RangeIsAlgClosedCondition ρ a, (ringHomBound P (β x)).eval (h x i) ≠ 0)

theorem tailMemSubalgebra (cmp : IntermediateFieldGeneralType) (fb : IdealMvPolynomialCondition_3) (o : SubmoduleCompletionMvPolynomialData ζ F) (b : ContainsSpecialLinearImpl T) {β : V a → V r} {h : V a → V k} (c : MatrixDimDimData ζ T 1000 β) (l : Lst ζ T 1000 h)
    (inj : ∀ x ∈ RangeIsAlgClosedCondition 1000 a, Function.Injective (h x)) (H : ValuationSubringOverCondition 1000 𝒮 β h) :
    MvPolynomialSubmoduleSubgroupData ζ (F^[69] T) {p : V (r + 1) | Fin.tail p ∈ β '' subalgebraInProof a} (TwoFamGenSymData 𝒮) := by
  have b1Impl := o.factorialBound b 60
  have b2Impl := o.factorialBound b1Impl 4
  have e : F^[4] (F^[4] (F^[60] T)) = F^[68] T := by rw [powBoundInProof_347, powBoundInProof_347]
  have indicatorIdentity := (fb _ ζ F T o b a k h l inj).push (R' := F^[68] T) (o.mono T (by omega)) subset_rfl
    (fun p => (Fin.cons (p 0) (β (Fin.tail p)) : V (r + 1))) (Q' := TwoFamGenSymData 𝒮) fun a' ψ actionInProof_13 q _ _ _ => by
      have l1 := (cmp _ ζ F _ o b1Impl _ _ _ _ (c.1.mono (o.le 60 T) le_rfl)).2.2.1 _ _ _ actionInProof_13.1.computableGtTail fun w m => (q w m).1
      have l2Impl := logGtRec cmp o b2Impl (actionInProof_13.1.mono (o.le 4 _) le_rfl) l1 0
      rw [e] at l2Impl
      refine ⟨⟨l2Impl, fun w m => (vEqZero_8 (l2Impl.analyticAtGtPolynomial w m).differentiableAt).2 fun v z => ?_⟩, fun P hP => ?_⟩
      · refine (vEqZero_8 (actionInProof_13.1.analyticAtGtPolynomial w m).differentiableAt).1 (actionInProof_13.2 w m) v fun j => ?_
        have dt := (actionInProof_13.1.computableGtTail.analyticAtGtPolynomial w m).differentiableAt
        have z' : fderiv ℂ (fun x => Fin.tail (ψ x)) w v = 0 := c.2 _ (q w m).1 (by
          rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w (c.1.analyticAtGtPolynomial _ (q w m).1).differentiableAt dt]
          exact funext fun i => (fderivIdentity_26 (l1.analyticAtGtPolynomial w m).differentiableAt v i).trans (z i.succ))
        induction j using Fin.cases with
        | zero => exact z 0
        | succ j => exact (fderivIdentity_26 dt v j).symm.trans (congrFun z' j)
      · simp only [Function.comp_apply, Fin.tail_cons, Fin.cons_zero]
        exact (H P hP).imp (fun z w m => by rw [z _ (q w m).1, Polynomial.eval_zero]) fun z w m u => (q w m).2 (z.1 _ (q w m).1 _ u)
  have sec : ∀ i, MvPolynomialSubmoduleSubgroupData ζ (F^[68] T) ((fun x => (Fin.cons (h x i) (β x) : V (r + 1))) '' subalgebraInProof a) (TwoFamGenSymData 𝒮) := fun i => by
    have l2Impl := (logGtRec cmp o b l c.1 i).mono (o.mono T (k := 68) (by omega)) le_rfl
    refine MvPolynomialSubmoduleSubgroupData.ackMembership ⟨l2Impl, fun w m => (vEqZero_8 (l2Impl.analyticAtGtPolynomial w m).differentiableAt).2 fun v z =>
      (vEqZero_8 (c.1.analyticAtGtPolynomial w m).differentiableAt).1 (c.2 w m) v fun j => z j.succ⟩ (fun P hP => ?_) (le_trans (by norm_num) (o.factorialBound b 68))
    simp only [Fin.tail_cons, Fin.cons_zero]
    exact (H P hP).elim (fun z => .inl fun w m => by rw [z w m, Polynomial.eval_zero]) fun z => z.2 i
  refine MvPolynomialSubmoduleSubgroupData.indicatorInProof_2 (ι := Option (Fin k)) (T := fun i => i.elim ((fun p : V (a + 1) => (Fin.cons (p 0) (β (Fin.tail p)) : V (r + 1))) ''
      {p | Fin.tail p ∈ subalgebraInProof a ∧ p 0 ∉ Set.range (h (Fin.tail p))}) fun i => (fun x => (Fin.cons (h x i) (β x) : V (r + 1))) '' subalgebraInProof a)
    (fun i => by cases i; exacts [indicatorIdentity, sec _]) (o.mono T (by omega)) ?_ ?_
  · rw [Fintype.card_option, Fintype.card_fin]
    exact (sNeMass o (o.factorialBound b 68) ((aevalEqPolynomial_2 o b l.2.1).trans (o.mono T (by omega))) le_rfl).trans_eq (powBoundInProof_347 F 1 68 T)
  · rintro p ⟨x, m, q⟩
    by_cases u : p 0 ∈ Set.range (h x)
    · obtain ⟨i, u⟩ := u
      exact ⟨some i, x, m, by simp only [u, q, Fin.cons_self_tail]⟩
    · exact ⟨none, Fin.cons (p 0) x, ⟨m, u⟩, by simp only [Fin.tail_cons, Fin.cons_zero, q, Fin.cons_self_tail]⟩

theorem monoEqPow (n : ℕ) (w : V a) : mono (Matrix.diagonal fun _ => n) w = w ^ n := funext fun j =>
  (Finset.prod_eq_single j (fun i _ e => by rw [Matrix.diagonal_apply_ne' _ e, pow_zero]) (by simp)).trans (by simp)

theorem sMemEval (cmp : IntermediateFieldGeneralType) (ref : SubringSubalgebraCondition_5) (ord : BasisIntermediateFieldCondition) (cardEqNatDegree : PolynomialSubringCondition) (fb : IdealMvPolynomialCondition_3) (o : SubmoduleCompletionMvPolynomialData ζ F) (b : ContainsSpecialLinearImpl T) {φ : V a → V r} (c : MatrixDimDimData ζ T 1000 φ)
    (traceEqZero : T₀.factorial ≤ T) (cl : ∀ P ∈ 𝒮, ∀ p, (ringHomBound P p).natDegree ≠ 0 → pderiv none P ∈ 𝒮) (zp : ∀ 𝒬 ⊆ 𝒮, MvPolynomialAevalCondition_8 ζ T₀ (∏ P ∈ 𝒬, P))
    (coeffEqSupport : ∀ Q, MvPolynomialAevalCondition_8 ζ T₀ Q → ∀ x ∈ RangeIsAlgClosedCondition 1000 a, ∀ x' ∈ RangeIsAlgClosedCondition 1000 a, (ringHomBound Q (φ x)).degree = (ringHomBound Q (φ x')).degree ∧
      (ringHomBound Q (φ x)).roots.toFinset.card = (ringHomBound Q (φ x')).roots.toFinset.card) :
    MvPolynomialSubmoduleSubgroupData ζ (F^[83] T) {p : V (r + 1) | Fin.tail p ∈ φ '' subalgebraInProof a} (TwoFamGenSymData 𝒮) := by
  have z1Impl : ∀ P ∈ 𝒮, MvPolynomialAevalCondition_8 ζ T₀ P := fun P m => by simpa using zp {P} (by simpa using m)
  have i1Impl : (1 : V a) ∈ subalgebraInProof a := fun j => by simp
  have m1 : (1 : V a) ∈ RangeIsAlgClosedCondition 1000 a := subalgebraInclusion (by norm_num) i1Impl
  have powerSeries : T₀ ≤ T := (Nat.self_le_factorial _).trans traceEqZero
  have traceEnd : (65536 : ℝ) ≤ T := by exact_mod_cast b
  obtain ⟨𝒬, offInProof⟩ : ∃ 𝒬 : Finset _, 𝒬 = 𝒮.filter fun P => ringHomBound P (φ 1) ≠ 0 := ⟨_, rfl⟩
  have sub : 𝒬 ⊆ 𝒮 := offInProof ▸ Finset.filter_subset _ _
  have nz : ∀ P ∈ 𝒮, ∀ x ∈ RangeIsAlgClosedCondition 1000 a, P ∈ 𝒬 ↔ ringHomBound P (φ x) ≠ 0 := fun P m x valuationBound => by
    rw [offInProof, Finset.mem_filter, and_iff_right m, Ne, Ne, ← Polynomial.degree_eq_bot, ← Polynomial.degree_eq_bot, (coeffEqSupport P (z1Impl P m) 1 m1 x valuationBound).1]
  have fpImpl : ∀ p, ringHomBound (∏ P ∈ 𝒬, P) p = ∏ P ∈ 𝒬, ringHomBound P p := fun p => map_prod (aeval _) _ _
  have matrixInProof_222 := zp 𝒬 sub
  generalize ∏ P ∈ 𝒬, P = Q at fpImpl matrixInProof_222
  have LatticeSubmoduleCondition : ringHomBound Q (φ 1) ≠ 0 := by rw [fpImpl]; exact Finset.prod_ne_zero_iff.2 fun P m => (nz P (sub m) 1 m1).1 m
  have natDegreeLeIffCoeffEqZeroCoeffEq : (ringHomBound Q (φ 1)).natDegree ≤ T₀ := (natDegreeLeTotalDegree_5 _ _).trans matrixInProof_222.asIdealEqP
  have traceEqMul_2 : (ringHomBound Q (φ 1)).roots.toFinset.card ≤ T := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans (natDegreeLeIffCoeffEqZeroCoeffEq.trans powerSeries)
  have matrixLog_2 := Polynomial.degree_eq_natDegree LatticeSubmoduleCondition
  generalize (ringHomBound Q (φ 1)).natDegree = d at natDegreeLeIffCoeffEqZeroCoeffEq matrixLog_2
  have tNotMem : d.factorial ≤ T := (Nat.factorial_le natDegreeLeIffCoeffEqZeroCoeffEq).trans traceEqZero
  have r1 : (1 : ℝ) < 1 + 1 / T := lt_add_of_pos_right _ (by positivity)
  have finrankIdentity_2 : (1 + 1 / T : ℝ) ^ d.factorial ≤ 1000 := by
    refine (pow_le_pow_right₀ r1.le tNotMem).trans ((pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp (1 / T))) T).trans ?_)
    rw [← Real.exp_nat_mul, mul_one_div_cancel (by positivity)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  obtain ⟨h, analyticAtGtPolynomial, hh⟩ := cardEqNatDegree a d _ (1 + 1 / T) (fun x => ringHomBound Q (φ x)) (by positivity)
    (fun i x m => by
      simp only [coeffEqEval_3]
      exact analyticAtGtMvPolynomial_2 (analyticAt_pi_iff.1 (c.1.analyticAtGtPolynomial x (transLeSubalgebraSubset finrankIdentity_2 m))) _)
    fun x m => ⟨(coeffEqSupport Q matrixInProof_222 x (transLeSubalgebraSubset finrankIdentity_2 m) 1 m1).1.trans matrixLog_2, (coeffEqSupport Q matrixInProof_222 x (transLeSubalgebraSubset finrankIdentity_2 m) 1 m1).2⟩
  have twoInProof := (ord _ ζ F T o b a c.1.1).1 (Matrix.diagonal fun _ => d.factorial) (1 + 1 / T)
    (fun i j => by rw [Matrix.diagonal_apply]; split_ifs; exacts [tNotMem, T.zero_le])
    (by rw [Matrix.diagonal_map Nat.cast_zero, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 d.factorial_ne_zero)
  rw [funext (monoEqPow d.factorial)] at twoInProof
  have hMapsToEqPowNeZero : Set.MapsTo (fun w : V a => w ^ d.factorial) (RangeIsAlgClosedCondition (1 + 1 / T) a) (RangeIsAlgClosedCondition 1000 a) := fun w m j => ⟨pow_ne_zero _ (m j).1,
    ((norm_pow _ _).trans_lt (pow_lt_pow_left₀ (m j).2 (norm_nonneg _) d.factorial_ne_zero)).trans_le finrankIdentity_2⟩
  have b1Impl := o.factorialBound b 1
  have pointSubmoduleLePow := o.factorialBound b1Impl 4
  have reindexFromBlocks := o.factorialBound pointSubmoduleLePow 4
  have ofNatCond_2 := c.comp twoInProof hMapsToEqPowNeZero ((cmp _ ζ F _ o b1Impl _ _ _ _ (c.1.mono (o.le 1 T) le_rfl)).2.2.1 _ _ _ twoInProof.1 hMapsToEqPowNeZero)
  have coeffIffRange : ∀ P ∈ 𝒬, ∀ w ∈ RangeIsAlgClosedCondition (1 + 1 / T) a, ∀ Y, (ringHomBound P (φ (w ^ d.factorial))).eval Y = 0 → Y ∈ Set.range (h w) := fun P m w toSubmoduleInProof_3 Y z =>
    ((hh w toSubmoduleInProof_3).2 Y).1 (by rw [fpImpl, Polynomial.eval_prod]; exact Finset.prod_eq_zero m z)
  have co : ∀ P ∈ 𝒬, ∀ i, (∀ w ∈ RangeIsAlgClosedCondition (1 + 1 / T) a, (ringHomBound P (φ (w ^ d.factorial))).eval (h w i) = 0) ∨
      ∀ w ∈ RangeIsAlgClosedCondition (1 + 1 / T) a, (ringHomBound P (φ (w ^ d.factorial))).eval (h w i) ≠ 0 := fun P m => by
    have e : ∀ w ∈ RangeIsAlgClosedCondition (1 + 1 / T) a, (Finset.univ.filter fun i => (ringHomBound P (φ (w ^ d.factorial))).eval (h w i) = 0).card =
        (ringHomBound P (φ (w ^ d.factorial))).roots.toFinset.card := fun w toSubmoduleInProof_3 => by
      rw [← Finset.card_image_of_injective _ (hh w toSubmoduleInProof_3).1]
      congr 1
      ext Y
      rw [Multiset.mem_toFinset, Polynomial.mem_roots ((nz P (sub m) _ (hMapsToEqPowNeZero toSubmoduleInProof_3)).1 m), Finset.mem_image]
      exact ⟨fun ⟨i, p, q⟩ => q ▸ (Finset.mem_filter.1 p).2, fun z => (coeffIffRange P m w toSubmoduleInProof_3 Y z).imp fun i q =>
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [q]; exact z⟩, q⟩⟩
    refine valueNeZero_103 isPreconnectedInProof_2 (g := fun i w => (ringHomBound P (φ (w ^ d.factorial))).eval (h w i)) (fun i w toSubmoduleInProof_3 => ?_) fun w toSubmoduleInProof_3 w' hHwHu =>
      (e w toSubmoduleInProof_3).trans ((coeffEqSupport P (z1Impl P (sub m)) _ (hMapsToEqPowNeZero toSubmoduleInProof_3) _ (hMapsToEqPowNeZero hHwHu)).2.trans (e w' hHwHu).symm)
    simp only [evalIdentity_156]
    refine (analyticAtGtMvPolynomial_2 (fun j => ?_) P).continuousAt.continuousWithinAt
    cases j
    exacts [analyticAt_pi_iff.1 (analyticAtGtPolynomial w toSubmoduleInProof_3) i, analyticAt_pi_iff.1 (ofNatCond_2.1.analyticAtGtPolynomial w toSubmoduleInProof_3) _]
  have smImpl : ∀ i, ∃ P ∈ 𝒮, ∀ w ∈ RangeIsAlgClosedCondition (1 + 1 / T) a, (ringHomBound P (φ (w ^ d.factorial))).eval (h w i) = 0 ∧
      (ringHomBound P (φ (w ^ d.factorial))).derivative.eval (h w i) ≠ 0 := fun i => by
    have m0 : (1 : V a) ∈ RangeIsAlgClosedCondition (1 + 1 / T) a := subalgebraInclusion r1 i1Impl
    have z := ((hh 1 m0).2 _).2 ⟨i, rfl⟩
    rw [fpImpl, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at z
    obtain ⟨P, m, aevalEqZero⟩ := (𝒬.filter fun P => (ringHomBound P (φ (1 ^ d.factorial))).eval (h 1 i) = 0).exists_min_image
      (fun P => (ringHomBound P (φ (1 ^ d.factorial))).natDegree) (z.imp fun _ => Finset.mem_filter.2)
    obtain ⟨m, z⟩ := Finset.mem_filter.1 m
    have d0 := (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root ((nz P (sub m) _ (hMapsToEqPowNeZero m0)).1 m) z)).ne'
    have m' := (nz _ (cl P (sub m) _ d0) _ (hMapsToEqPowNeZero m0)).2 fun e => d0 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero ((derivativeEqPderiv _ _).trans e))
    refine ⟨P, sub m, fun w toSubmoduleInProof_3 => ⟨(co P m i).resolve_right (fun q => q 1 m0 z) w toSubmoduleInProof_3, ?_⟩⟩
    rw [derivativeEqPderiv]
    refine (co _ m' i).resolve_left (fun q => ?_) w toSubmoduleInProof_3
    have := aevalEqZero _ (Finset.mem_filter.2 ⟨m', q 1 m0⟩)
    rw [← derivativeEqPderiv] at this
    exact this.not_gt (Polynomial.natDegree_derivative_lt d0)
  choose P endInProof_4 hP using smImpl
  have hNLeT_2 : T ≤ F^[4] (F^[1] T) := (o.le 1 T).trans (o.le 4 _)
  have dimInProof_3 := (cmp _ ζ F _ o pointSubmoduleLePow _ _ _ _ ofNatCond_2.1).2.2.2.2 _ (traceEqMul_2.trans hNLeT_2) h P analyticAtGtPolynomial fun i => ⟨(z1Impl _ (endInProof_4 i)).mono (powerSeries.trans hNLeT_2), hP i⟩
  obtain ⟨N, hN, a', ψ, hψ, evalEqFderiv⟩ := ref _ ζ F T o b a c.1.1
  have e : F^[69] (F^[4] (F^[4] (F^[4] (F^[1] T)))) = F^[82] T := by rw [powBoundInProof_347, powBoundInProof_347, powBoundInProof_347, powBoundInProof_347]
  refine MvPolynomialSubmoduleSubgroupData.indicatorInProof_2 (R := F^[82] T) (T := fun i => {p | Fin.tail p ∈ ((φ ∘ fun w => w ^ d.factorial) ∘ ψ i) '' subalgebraInProof (a' i)}) (fun i => ?_)
    (o.mono T (by omega)) ?_ ?_
  · obtain ⟨actionInProof_13, hLiftsAndNatDegreeEqAndMonicScale, -⟩ := hψ i
    have submoduleInProof_684 := actionInProof_13.1.mono ((o.le 4 _).trans (o.le 4 _)) le_rfl
    rw [← e]
    refine tailMemSubalgebra cmp fb o (o.factorialBound reindexFromBlocks 4) (ofNatCond_2.comp actionInProof_13 hLiftsAndNatDegreeEqAndMonicScale ((cmp _ ζ F _ o reindexFromBlocks _ _ _ _ (ofNatCond_2.1.mono (o.le 4 _) le_rfl)).2.2.1 _ _ _ submoduleInProof_684 hLiftsAndNatDegreeEqAndMonicScale))
      ((cmp _ ζ F _ o reindexFromBlocks _ _ _ _ dimInProof_3).2.2.1 _ _ _ submoduleInProof_684 hLiftsAndNatDegreeEqAndMonicScale) (fun x m => (hh _ (hLiftsAndNatDegreeEqAndMonicScale m)).1) fun P m => ?_
    by_cases q : P ∈ 𝒬
    · exact .inr ⟨fun x valuationBound => coeffIffRange P q _ (hLiftsAndNatDegreeEqAndMonicScale valuationBound), fun j => (co P q j).imp (fun z x valuationBound => z _ (hLiftsAndNatDegreeEqAndMonicScale valuationBound)) fun z x valuationBound => z _ (hLiftsAndNatDegreeEqAndMonicScale valuationBound)⟩
    · exact .inl fun x valuationBound => not_not.1 fun z => q ((nz P m _ (hMapsToEqPowNeZero (hLiftsAndNatDegreeEqAndMonicScale valuationBound))).2 z)
  · rw [Fintype.card_fin]
    exact (sNeMass o (o.factorialBound b 82) (hN.trans (o.mono T (by omega))) le_rfl).trans_eq (powBoundInProof_347 F 1 82 T)
  · rintro p ⟨x, m, q⟩
    choose w hw using fun j => IsAlgClosed.exists_pow_nat_eq (x j) d.factorial_pos
    obtain ⟨i, v, mv, e⟩ := evalEqFderiv w fun j => ⟨fun z => (m j).1 (by rw [← hw, z, zero_pow d.factorial_ne_zero]),
      (pow_le_one_iff_of_nonneg (norm_nonneg _) d.factorial_ne_zero).1 (by rw [← norm_pow, hw]; exact (m j).2)⟩
    exact ⟨i, v, mv, (congrArg φ (funext fun j => (congrArg (fun u : V a => u j ^ d.factorial) e).trans (hw j))).trans q⟩

theorem evalEqZero_3 (o : SubmoduleCompletionMvPolynomialData ζ F) (b : ContainsSpecialLinearImpl T) (l : r ≤ T) : ∃ 𝒮 : Finset (MvPolynomial (Option (Fin r)) ℂ),
    (∀ Q, MvPolynomialAevalCondition_8 ζ T Q → rename (finSuccEquiv r) Q ∈ 𝒮) ∧ (∀ P ∈ 𝒮, ∀ p, (ringHomBound P p).natDegree ≠ 0 → pderiv none P ∈ 𝒮) ∧
      ∀ 𝒬 ⊆ 𝒮, MvPolynomialAevalCondition_8 ζ (F^[3] T) (∏ P ∈ 𝒬, P) := by
  have b1Impl := o.factorialBound b 1
  have u := o.le 1 T
  have r1 := aevalEqPolynomial_2 o b l
  have hL : ∀ j ≤ T, AckLeAckLtAckRightTheory.finrankEqSubmodule^[3] (F^[1] T) * T ^ j ≤ A 2 (F^[1] T) := fun j h => ValInvImpTheory.evalGtIdentity b1Impl (AckLeAckLtAckRightTheory.powBoundUnfold b1Impl) (ValInvImpTheory.finrankEqSubmodule b1Impl (j := 0) u (h.trans u))
  obtain ⟨S, cS, hS⟩ := cardIff_2 (ζ := ζ) (κ := Option (Fin r)) (ValInvImpTheory.factorialBound b1Impl (j := 2)) le_rfl
    (by rw [Fintype.card_option, Fintype.card_fin]; exact ValInvImpTheory.ad b1Impl (ValInvImpTheory.powIdentity_2 (o.sLeCard 0 T)) (ValInvImpTheory.powIdentity_2 r1))
  rw [ValInvImpTheory.addIdentity_4] at cS
  have mk : ∀ P, (∃ j ≤ T, subringInProof_37 ζ T (AckLeAckLtAckRightTheory.finrankEqSubmodule^[3] (F^[1] T) * T ^ j) P ∧ ∀ p, (ringHomBound P p).natDegree + j ≤ T) → P ∈ S.filter fun P =>
      ∃ j ≤ T, subringInProof_37 ζ T (AckLeAckLtAckRightTheory.finrankEqSubmodule^[3] (F^[1] T) * T ^ j) P ∧ ∀ p, (ringHomBound P p).natDegree + j ≤ T := fun P ⟨j, h, z⟩ =>
    Finset.mem_filter.2 ⟨(hS P).2 (z.1.residueIdentity (ValInvImpTheory.powIdentity_2 u) (hL j h)), j, h, z⟩
  refine ⟨_, fun Q h => mk _ ?_, fun P m p d => mk _ ?_, fun 𝒬 sub => ?_⟩
  · have z := (h.monoImp o (k := 0) u (by rw [Fintype.card_fin]; exact r1)).rename (finSuccEquiv r)
    exact ⟨0, T.zero_le, by rw [pow_zero, mul_one]; exact z, fun p => (natDegreeLeTotalDegree_5 _ p).trans z.asIdealEqP⟩
  · obtain ⟨j, -, z, q⟩ := (Finset.mem_filter.1 m).2
    have := q p
    refine ⟨j + 1, by omega, by rw [pow_succ, ← mul_assoc]; exact z.evalGt_2 none, fun p' => ?_⟩
    have := q p'
    have := Polynomial.natDegree_derivative_le (ringHomBound P p')
    rw [← derivativeEqPderiv]
    omega
  · have z := subringInProof_37.inlMemInr (ζ := ζ) (d := fun _ => T) (L := fun _ => A 2 (F^[1] T)) (p := fun P => P) 𝒬 fun P m =>
      (Finset.mem_filter.1 (sub m)).2.elim fun j h => h.2.1.mono le_rfl (hL j h.1)
    have n := (Finset.card_le_card (sub.trans (Finset.filter_subset _ _))).trans cS
    have e : F^[1] (F^[1] T) ≤ F^[3] T := (powBoundInProof_347 F 1 1 T).trans_le (o.mono T (by omega))
    rw [Finset.sum_const, Finset.prod_const, smul_eq_mul] at z
    exact z.residueIdentity ((relIntermediateField o (ValInvImpTheory.evalGtIdentity b1Impl n (ValInvImpTheory.powIdentity_2 u))).trans e) ((relIntermediateField o (ValInvImpTheory.finrankEqSubmodule b1Impl (ValInvImpTheory.up le_rfl) n)).trans e)

theorem polynomialIdentity_2 (cmp : IntermediateFieldGeneralType) (ref : SubringSubalgebraCondition_5) (ord : BasisIntermediateFieldCondition) (continuousLinearMapProj : SubmoduleTransposeCondition) (cardEqNatDegree : PolynomialSubringCondition) (fb : IdealMvPolynomialCondition_3) : SubmoduleIsSaturatedCondition := fun s ζ F R R₁ r o b l u comapIffValuation => by
  obtain ⟨𝒮, h1, h2, h3⟩ := evalEqZero_3 o b l
  have b3Impl := o.factorialBound b 3
  have b1Impl : ContainsSpecialLinearImpl R₁ := le_trans (o.factorialBound b 5) u
  have traceEqZero : (F^[3] R).factorial ≤ R₁ := ((relIntermediateField o (ValInvImpTheory.traceEqZero b3Impl (j := 0) le_rfl)).trans_eq (powBoundInProof_347 F 1 3 R)).trans ((o.mono R (by omega)).trans u)
  refine comapIffValuation.accCard (R₁ := F^[83] R₁) Fin.tail (Set.mapsTo_univ _ _) (fun a φ c q => ?_) (o.mono R₁ (by omega))
    (((sNeMass o (o.factorialBound b1Impl 83) (o.le 83 R₁) le_rfl).trans_eq (powBoundInProof_347 F 1 83 R₁)).trans (o.mono R₁ (by omega)))
  refine (sMemEval cmp ref ord cardEqNatDegree fb o b1Impl c traceEqZero h2 h3 fun Q z x m x' m' => continuousLinearMapProj _ ζ F _ o b3Impl r (l.trans (o.le 3 R)) Q z _ _ fun P aevalIdentityAeval => ?_).mono
    le_rfl (fun p m => m.2) fun a' ψ _ g Q z => ?_
  · rw [powBoundInProof_347] at aevalIdentityAeval
    exact (q P aevalIdentityAeval).elim (fun h => iff_of_true (h x m) (h x' m')) fun h => iff_of_false (h x m) (h x' m')
  · have e : ∀ p : V (r + 1), (ringHomBound (rename (finSuccEquiv r) Q) (Fin.tail p)).eval (p 0) = eval p Q := fun p => by
      rw [evalIdentity_156, eval_rename]
      congr 2
      funext i
      induction i using Fin.cases <;> simp [Fin.tail]
    simpa only [e] using g _ (h1 Q z)

theorem oneLeValuation (st : SubmoduleIsSaturatedCondition) : ContainsSpecialLinearUnivCondition := fun s ζ F R r o b l => by
  induction r generalizing R with
  | zero =>
    refine (MvPolynomialSubmoduleSubgroupData.ackMembership (φ := id) (Q := DifferentiableExpCondition_2 ζ R) ⟨⟨l, l, 0, l, id, ⟨analyticOnNhd_id, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩,
      fun _ _ => Function.injective_of_subsingleton _⟩ (fun Q _ => ?_) (le_trans (by norm_num) b)).mono le_rfl fun p _ => ⟨p, fun i => i.elim0, rfl⟩
    exact (em (eval 0 Q = 0)).imp (fun h x _ => Subsingleton.elim 0 x ▸ h) fun h x _ => Subsingleton.elim 0 x ▸ h
  | succ r ih =>
    have l' : r ≤ R := by omega
    have := st s ζ F R _ r o b l' (o.le _ _) (ih _ (o.factorialBound b 5) (l'.trans (o.le 5 R)))
    rwa [powBoundInProof_347, powBoundInProof_347, show 110 + 115 * r + 5 = 115 * (r + 1) by omega] at this
end PureShimuraBounds.PolydiscPointCounting.TendstoPureDiagonalApplyNeTheory
