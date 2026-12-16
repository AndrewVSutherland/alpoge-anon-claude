import P.SiegelModularVarieties.ThetaSeriesAnalysis.ContainsSpecialLinear

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ProjectiveVarietiesImpl
open Matrix Complex MvPolynomial Filter Topology

section
variable {σ m n o : Type}
def divisorsImageImage (k : ℕ) (F : (σ → ℂ) → Matrix m n ℂ) : Prop :=
  ∀ i j, ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ k ∧ ∀ x, eval x P = F x i j
variable {k k' : ℕ} {F F' : (σ → ℂ) → Matrix m n ℂ}
theorem divisorsImageImage.const (A : Matrix m n ℂ) : divisorsImageImage k fun _ : σ → ℂ => A := fun i j => ⟨C (A i j), by simp, by simp⟩
theorem divisorsImageImage.existsArithmeticAbelianHeights (e : m → n → σ) : divisorsImageImage 1 fun x => of fun i j => x (e i j) := fun i j => ⟨X (e i j), by simp, by simp⟩
theorem divisorsImageImage.natDegreeNeEval (a : σ) (A B : Matrix m n ℂ) : divisorsImageImage 1 fun x => A + x a • B := fun i j =>
  ⟨C (A i j) + B i j • X a, (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_smul_le _ _).trans (by simp))),
    by simp [mul_comm]⟩
theorem divisorsImageImage.mono (h : divisorsImageImage k F) (e : k ≤ k' := by norm_num) : divisorsImageImage k' F := fun i j => (h i j).imp fun _ h => ⟨h.1.trans e, h.2⟩
theorem divisorsImageImage.add (h : divisorsImageImage k F) (h' : divisorsImageImage k F') : divisorsImageImage k fun x => F x + F' x := fun i j =>
  let ⟨P, a, b⟩ := h i j; let ⟨Q, c, d⟩ := h' i j
  ⟨P + Q, (totalDegree_add _ _).trans (max_le a c), by simp [b, d]⟩
theorem divisorsImageImage.smul (h : divisorsImageImage k F) (c : ℂ) : divisorsImageImage k fun x => c • F x := fun i j =>
  let ⟨P, a, b⟩ := h i j; ⟨c • P, (totalDegree_smul_le _ _).trans a, by simp [b]⟩
theorem divisorsImageImage.existsCharZeroIsAlgClosed (h : divisorsImageImage k F) : divisorsImageImage k fun x => -F x := by simpa using h.smul (-1)
theorem divisorsImageImage.algebraicIndependentEqZero (h : divisorsImageImage k F) : divisorsImageImage k fun x => (F x)ᵀ := fun i j => h j i
theorem divisorsImageImage.mul [Fintype n] {H : (σ → ℂ) → Matrix n o ℂ} (h : divisorsImageImage k F) (h' : divisorsImageImage k' H) :
    divisorsImageImage (k + k') fun x => F x * H x := fun i j => by
  choose P a b using h i
  choose Q c d using fun l => h' l j
  exact ⟨∑ l, P l * Q l, totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans (add_le_add (a l) (c l)),
    by simp [b, d, mul_apply]⟩
def CutOutInWeightImpl (k : ℕ) (Z : Set (σ → ℂ)) : Prop :=
  ∀ x, (∀ P : MvPolynomial σ ℂ, P.totalDegree ≤ k → (∀ y ∈ Z, eval y P = 0) → eval x P = 0) → x ∈ Z
theorem divisorsImageImage.aevalEqRange (h : divisorsImageImage k F) (h' : divisorsImageImage k F') : CutOutInWeightImpl k {x | F x = F' x} := fun x H => Matrix.ext fun i j => by
  obtain ⟨P, a, b⟩ := h.add h'.existsCharZeroIsAlgClosed i j
  simpa [b, add_neg_eq_zero] using H P a fun y (hy : _ = _) => by simp [b, hy]
theorem CutOutInWeightImpl.depGt {p q : (σ → ℂ) → Prop} (h : CutOutInWeightImpl k {x | p x}) (h' : CutOutInWeightImpl k {x | q x}) : CutOutInWeightImpl k {x | p x ∧ q x} :=
  fun x H => ⟨h x fun P a b => H P a fun y hy => b y hy.1, h' x fun P a b => H P a fun y hy => b y hy.2⟩

theorem constantCoeffEqAlgebraMap {p : ℂ → Prop} {d : ℂ → ℂ} (hd : AnalyticAt ℂ d 0) {s : ℝ} (e : d 0 = s) (h : ∀ᶠ z in 𝓝 0, p (d z))
    (n : ¬ ∀ᶠ z in 𝓝 0, d z = d 0) : ∀ᶠ s' : ℝ in 𝓝 s, p s' :=
  continuous_ofReal.continuousAt.eventually (e ▸ hd.eventually_constant_or_nhds_le_map_nhds.resolve_left n h)

theorem famInProof_23 (withReducibleInProof_6 : SiegelOptimalBounds.AnalyticAtNhdsCondition) [Fintype σ] (a : σ) {Z U K : Set (σ → ℂ)} (hZImpl : CutOutInWeightImpl k Z) (hK : IsCompact K)
    {f : (σ → ℂ) → ℂ} (hU : ∀ x ∈ K, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, y ∈ Z → y ∈ U) {s : ℝ}
    (h : ∃ᶠ s' : ℝ in 𝓝[≠] s, ∃ x ∈ K, x a = s' ∧ x ∈ Z ∧ f x = 0) :
    ∀ᶠ s' : ℝ in 𝓝 s, ∃ x ∈ U, x a = s' ∧ x ∈ Z ∧ f x = 0 := by
  obtain ⟨l, l1, l2Impl⟩ := exists_seq_forall_of_frequently (h.and_eventually self_mem_nhdsWithin)
  choose x x1 x2Impl powBoundInProof_2 using fun i => (l2Impl i).1
  obtain ⟨y, y1Impl, φ, y2, hRLeY⟩ := hK.tendsto_subseq x1
  have e : y a = s := tendsto_nhds_unique (tendsto_pi_nhds.1 hRLeY a) (by
    simpa only [Function.comp_def, x2Impl] using (continuous_ofReal.tendsto s).comp
      ((l1.mono_right nhdsWithin_le_nhds).comp y2.tendsto_atTop))
  have sh : AnalyticAt ℂ (fun z : σ → ℂ => z + y) 0 := analyticAt_id.add analyticAt_const
  have pa : ∀ z, AnalyticAt ℂ (fun z : σ → ℂ => z a) z := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) a).analyticAt
  obtain ⟨γ, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := withReducibleInProof_6 σ (Option {P : MvPolynomial σ ℂ // ∀ y ∈ Z, eval y P = 0})
    (fun o z => o.elim (f (z + y)) fun P => eval (z + y) P.1) (· a) (by
      rintro (_ | P)
      exacts [(hU y y1Impl).1.comp_of_eq sh (zero_add y), (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp sh]) (pa 0)
    ((tendsto_sub_nhds_zero_iff.2 hRLeY).frequently (Frequently.of_forall fun i => ⟨by
      simpa [x2Impl, e, sub_eq_zero] using (l2Impl _).2, by
      rintro (_ | P)
      exacts [by simpa using (powBoundInProof_2 _).2, by simpa using P.2 _ (powBoundInProof_2 _).1]⟩))
  have c : Tendsto (fun z => γ z + y) (𝓝 0) (𝓝 y) := by simpa [g2] using g1.continuousAt.tendsto.add_const y
  obtain ⟨ρ, ackBound_4, hρ⟩ := g1.exists_ball_analyticOnNhd
  refine constantCoeffEqAlgebraMap (p := fun d => ∃ x ∈ U, x a = d ∧ x ∈ Z ∧ f x = 0) (d := fun z => γ z a + y a)
    (((pa _).comp g1).add analyticAt_const) (by simp [g2, e]) ?_ (by simpa [g2] using subgroupInProof_2)
  filter_upwards [c.eventually (hU y y1Impl).2, continuousLinearMapInProof none, Metric.ball_mem_nhds 0 ackBound_4] with z z1Impl z2Impl powMemAddSubmonoid
  have := hZImpl (γ z + y) fun P _ hP => AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (f := fun z => eval (γ z + y) P) (fun w hw => (AnalyticOnNhd.eval_mvPolynomial P _ trivial).comp
      (f := fun z => γ z + y) ((hρ w hw).add analyticAt_const)) (convex_ball 0 ρ).isPreconnected
    (Metric.mem_ball_self ackBound_4) (continuousLinearMapInProof (some ⟨P, hP⟩)) powMemAddSubmonoid
  exact ⟨_, z1Impl this, rfl, this, z2Impl⟩

theorem intermediateFieldIdentity {Z : Set ℝ} (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, (∃ᶠ s' in 𝓝[≠] s, s' ∈ Z ∧ s' ∈ Set.Ioo 0 1) →
    ∀ᶠ s' in 𝓝 s, s' ∈ Z) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (h0 : ∀ᶠ s' in 𝓝 s, s' ∈ Z) : Set.Icc 0 1 ⊆ Z := by
  have k : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ∈ closure (interior Z ∩ Set.Ioo 0 1) → x ∈ interior Z := fun x hx c =>
    by_contra fun n => n (mem_interior_iff_mem_nhds.2 (h x hx (frequently_nhdsWithin_iff.2
      ((mem_closure_iff_frequently.1 c).mono fun y hy => ⟨⟨interior_subset hy.1, hy.2⟩, fun e => n (e ▸ hy.1)⟩))))
  obtain ⟨y, y1Impl, y2⟩ := mem_closure_iff.1 ((closure_Ioo zero_ne_one).ge hs) _ isOpen_interior
    (mem_interior_iff_mem_nhds.2 h0)
  exact fun x hx => interior_subset (k x hx (closure_mono (isPreconnected_Ioo.subset_of_closure_inter_subset
    (isOpen_interior.inter isOpen_Ioo) ⟨y, y2, y1Impl, y2⟩ fun z hz => ⟨k z (Set.Ioo_subset_Icc_self hz.2) hz.1, hz.2⟩)
    ((closure_Ioo zero_ne_one).ge hx)))

theorem matrixPosDef_4 [Fintype n] {A : Matrix n n ℝ} (h : A.PosDef) : ∀ᶠ B in 𝓝 A, Bᵀ = B → B.PosDef := by
  have := (isCompact_sphere (0 : n → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := A)
    (P := fun B x => 0 < x ⬝ᵥ B *ᵥ x) fun x hx => (continuousAt_const.eventually_lt (f := fun _ => 0)
      (g := fun p : Matrix n n ℝ × (n → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2) (Continuous.continuousAt (by fun_prop))
      (h.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨x, hx⟩)))
  refine this.mono fun B hB s => posDef_iff_dotProduct_mulVec.2 ⟨s, fun x hx => ?_⟩
  have := hB (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct] at this
  have p := inv_pos.2 (norm_pos_iff.2 hx)
  exact (mul_pos_iff_of_pos_left p).1 ((mul_pos_iff_of_pos_left p).1 this)

theorem linearIndependentGtSubmodule {P : MvPolynomial σ ℂ} {e : ℕ} (h : P.IsHomogeneous e) (s : ℂ) (x : σ → ℂ) :
    eval (s • x) P = s ^ e * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support hm]
  ring

theorem rangeEqTop [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : U ≤ Submodule.span ℚ
    {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A}) :
    ∃ k ≤ Fintype.card m * Fintype.card n, ∃ B : Fin k → Matrix m n ℤ, (∀ l i j, |(B l i j : ℝ)| ≤ N) ∧
      ∀ (K : Type) [Field K] [CharZero K] Y, Y ∈ Submodule.span K ((fun A => A.map (Rat.cast : ℚ → K)) '' (U : Set (Matrix m n ℚ))) ↔
        ∃ c : Fin k → K, ∑ l, c l • (B l).map (Int.cast : ℤ → K) = Y := by
  obtain ⟨f, f1, f2, f3Impl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A}
  choose a B b e using f1
  refine ⟨_, (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]), B, fun l i j => by exact_mod_cast b l i j,
    fun K _ _ Y => Iff.trans (Eq.to_iff (congrArg (Y ∈ ·) (le_antisymm (Submodule.span_le.2 ?_)
      (Submodule.span_mono ?_)))) (Submodule.mem_span_range_iff_exists_fun K)⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (f2.ge (h hA))
    exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨fun l => c l, by ext; simp [Matrix.sum_apply, ← e]⟩
  · rintro _ ⟨l, rfl⟩
    exact ⟨_, a l, by ext; simp [← e]⟩

theorem sumLeCard_3 {ι : Type} [Fintype ι] {c : ι → ℝ} {B : ι → Matrix m n ℝ} {b : ℝ} (hc : ∀ l, |c l| ≤ 1)
    (h : ∀ l i j, |B l i j| ≤ b) (i j) : |(∑ l, c l • B l) i j| ≤ Fintype.card ι * b := by
  rw [Matrix.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
    ((mul_le_of_le_one_left (abs_nonneg _) (hc l)).trans (h l i j))).trans_eq (by simp))

theorem heightLogHeight {k : IntermediateField ℚ ℂ} [NumberField k] {x : k} (hx : IsIntegral ℤ x) {η : ℝ} (h0 : 0 ≤ η)
    (h : ∀ φ : k →+* ℂ, ‖φ x‖ ≤ Real.exp η) : Height.logHeight₁ x ≤ Module.finrank ℚ k * η := by
  rw [NumberField.logHeight₁_eq, finsum_eq_zero_of_forall_eq_zero fun v => ?_, add_zero,
    ← NumberField.InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
  · refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (max_le h0 ?_) (Nat.cast_nonneg _)
    rw [← v.norm_embedding_eq]
    rcases (norm_nonneg (v.embedding x)).eq_or_lt with e | e
    exacts [by rwa [← e, Real.log_zero], (Real.log_le_iff_le_exp e).2 (h _)]
  · rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _), ← NumberField.FinitePlace.norm_embedding_eq]
    exact NumberField.FinitePlace.norm_le_one (R := NumberField.RingOfIntegers k) _ _ ⟨x, hx⟩

theorem degBoundInProof {ι : Type} (k : ι → IntermediateField ℚ ℂ) {d : ℕ} (h : ∀ i, FiniteDimensional ℚ (k i) ∧
    Module.finrank ℚ (k i) ≤ d) (s : Finset ι) : FiniteDimensional ℚ ↥(s.sup k) ∧ Module.finrank ℚ ↥(s.sup k) ≤ d ^ s.card := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sup_empty]; exact ⟨inferInstance, by simp⟩
  | cons i s _ ih =>
    have := ih.1
    have := (h i).1
    rw [Finset.sup_cons, Finset.card_cons, pow_succ']
    exact ⟨inferInstance, (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul (h i).2 ih.2)⟩

theorem expIdentity {ι : Type} [Fintype ι] [DecidableEq ι] {Z : Set (ι → ℝ)} {Γ I : Set ℝ} (hΓ : Γ ⊆ I) {a : ℝ} (ha : a ∈ I)
    (h : ∀ (x : ι → ℝ) i, (∀ j, x j ∈ I) → x i = a → (∀ s ∈ Γ, Function.update x i s ∈ Z) →
      ∀ s ∈ I, Function.update x i s ∈ Z) (h0 : ∀ x, (∀ j, x j ∈ Γ) → x ∈ Z) (x : ι → ℝ) (hx : ∀ j, x j ∈ I) : x ∈ Z := by
  suffices ∀ S : Finset ι, ∀ x : ι → ℝ, (∀ j, x j ∈ I) → (∀ j ∉ S, x j ∈ Γ) → x ∈ Z from this .univ x hx (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun x _ h => h0 x (by simpa using h)
  | insert i S _ ih =>
    intro x h1 h2
    simpa using h (Function.update x i a) i (fun j => by rcases eq_or_ne j i with rfl | e <;> simp [*]) (by simp)
      (fun s hs => ih _ (fun j => by rcases eq_or_ne j i with rfl | e <;> simp [*, hΓ hs])
        fun j hj => by rcases eq_or_ne j i with rfl | e <;> simp [*]) (x i) (h1 i)

theorem spanLeCard_2 [Fintype n] {A : Matrix m n ℝ} {B : Matrix n o ℝ} {a b : ℝ} (h : ∀ i j, |A i j| ≤ a)
    (h' : ∀ i j, |B i j| ≤ b) (i j) : |(A * B) i j| ≤ Fintype.card n * (a * b) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (h _ _) (h' _ _) (abs_nonneg _) ((abs_nonneg _).trans (h i l)))).trans_eq (by simp))

theorem adjugateEqPerm {ι κ : Type} [Fintype ι] [Fintype κ] (p : ι → κ → ℂ) (x : κ → ℂ) {P : MvPolynomial κ ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) (h0 : ∀ j, eval (p j) P = 0) (hx : eval x P ≠ 0) : ∃ (n : ℕ) (j : Fin n → ι)
      (β : Fin (n + 1) → κ →₀ ℕ), n ≤ Fintype.card ι ∧ (∀ l, (β l).degree = e) ∧
      (∀ i, (of fun a l => eval (Fin.cons (α := fun _ => κ → ℂ) (p i) (p ∘ j) a) (monomial (β l) 1)).det = 0) ∧
      (of fun a l => eval (Fin.cons (α := fun _ => κ → ℂ) x (p ∘ j) a) (monomial (β l) 1)).det ≠ 0 := by
  classical
  let D : ∀ n, (Fin n → κ → ℂ) → (Fin n → κ →₀ ℕ) → ℂ := fun n y β => (of fun a l => eval (y a) (monomial (β l) 1)).det
  let Q : ℕ → Prop := fun n => ∃ (j : Fin n → ι) (β : Fin n → κ →₀ ℕ), (∀ l, (β l).degree = e) ∧ D n (p ∘ j) β ≠ 0
  have q : ∀ n, Q n → n ≤ Fintype.card ι := fun n ⟨j, β, _, h⟩ => by
    simpa using Fintype.card_le_of_injective j fun a b e => by_contra fun ne =>
      h (det_zero_of_row_eq ne (by ext l; simp [e]))
  obtain ⟨j, β, b1Impl, b2Impl⟩ : Q (Nat.findGreatest Q (Fintype.card ι)) :=
    Nat.findGreatest_spec (Nat.zero_le _) ⟨Fin.elim0, Fin.elim0, by simp, by simp [D]⟩
  have valuationBound : ¬ Q (Nat.findGreatest Q (Fintype.card ι) + 1) := fun h =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (q _ h) h
  have le := Nat.findGreatest_le (P := Q) (Fintype.card ι)
  generalize Nat.findGreatest Q (Fintype.card ι) = n at *
  obtain ⟨m, hm, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := P.support)
    (f := fun m => P.coeff m * D _ (Fin.cons x (p ∘ j)) (Fin.cons m β)) (by
    simp only [D, det_succ_column_zero, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun (a : Fin (n + 1)) _ => show _ = (-1) ^ (a : ℕ) * eval (Fin.cons (α := fun _ => κ → ℂ)
      x (p ∘ j) a) P * D n (Fin.cons (α := fun _ => κ → ℂ) x (p ∘ j) ∘ a.succAbove) β by
        rw [eval_eq, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by
          simp only [of_apply, Fin.cons_zero, eval_monomial, one_mul, Finsupp.prod, D, mul_assoc, mul_left_comm]; rfl,
      Fin.sum_univ_succ]
    simpa [h0, hx] using b2Impl)
  have zilberPinkConjectureEqToL : ∀ l, (Fin.cons (α := fun _ => κ →₀ ℕ) m β l).degree = e :=
    Fin.cases (hP.degree_eq_sum_deg_support hm).symm b1Impl
  exact ⟨n, j, _, le, zilberPinkConjectureEqToL, fun i => by_contra fun ne => valuationBound ⟨Fin.cons i j, _, zilberPinkConjectureEqToL, by rwa [Fin.comp_cons]⟩,
    right_ne_zero_of_mul h⟩
end

end MixedSiegelBounds.ProjectiveVarietiesImpl
