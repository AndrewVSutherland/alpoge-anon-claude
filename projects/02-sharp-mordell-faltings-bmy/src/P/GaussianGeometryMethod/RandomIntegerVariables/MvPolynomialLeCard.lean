import P.AbcPolynomialMethod.GeneralPosition.ValConditionCondition
import P.GaussianGeometryMethod.RandomIntegerVariables.PairwiseGtDisjoint
import P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIndepFun

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.B
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.G
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 matrixInProof_7 UltrafilterTendstoAtTopRepData)

theorem sumNil {α : Type} (l : List α) (F G : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x - G x| ≤ e) :
    |(l.map F).sum - (l.map G).sum| ≤ l.length * e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e1 : (List.map F (a :: l)).sum - (List.map G (a :: l)).sum =
        (F a - G a) + ((l.map F).sum - (l.map G).sum) := by
      simp only [List.map_cons, List.sum_cons]; ring
    rw [e1, List.length_cons]
    push_cast
    calc _ ≤ |F a - G a| + |(l.map F).sum - (l.map G).sum| := abs_add_le _ _
      _ ≤ e + l.length * e := add_le_add h1 h2
      _ = (l.length + 1) * e := by ring

theorem sumSumNil {α : Type} (l : List α) (F : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x| ≤ e) :
    |(l.map F).sum| ≤ l.length * e := by
  have := sumNil l F (fun _ => 0) e fun x hx => by rw [sub_zero]; exact h x hx
  have e0 : (l.map fun _ => (0 : ℝ)).sum = 0 := by simp
  rwa [e0, sub_zero] at this

theorem sumIdentity_516 {α : Type} (l : List α) (F : α → ℝ) (c : ℝ) :
    (l.map fun f => F f / c).sum = (l.map F).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

theorem mulBoundInProof_496 {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem mulBoundInProof_341 {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) : |x * y * z| ≤ X * Y * Z :=
  mulBoundInProof_496 (mulBoundInProof_496 hx hy) hz

theorem subBound_55 {L D ℓ δ : ℝ} (hℓ : 0 < ℓ) (h : |L - ℓ * D| ≤ δ * ℓ) : |D - L / ℓ| ≤ δ := by
  have e : D - L / ℓ = (ℓ * D - L) / ℓ := by rw [sub_div, mul_div_cancel_left₀ _ hℓ.ne']
  rw [e, abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ, abs_sub_comm]
  exact h

theorem mulLeSum_7 {α : Type} (l : List α) (c SubMembershipMemPtsCondition LT : α → ℝ) (A SubgroupZModCondition ℓ : ℝ) (hℓ : 0 < ℓ)
    (h : A * SubgroupZModCondition ≤ (l.map fun f => c f * (SubMembershipMemPtsCondition f + LT f)).sum) :
    A * (SubgroupZModCondition / ℓ) ≤ (l.map fun f => c f * (SubMembershipMemPtsCondition f / ℓ + LT f / ℓ)).sum := by
  have e : (l.map fun f => c f * (SubMembershipMemPtsCondition f / ℓ + LT f / ℓ)) = l.map fun f => c f * (SubMembershipMemPtsCondition f + LT f) / ℓ :=
    List.map_congr_left fun f _ => by ring
  rw [e, sumIdentity_516, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hℓ.le

theorem sumBound_207 {α : Type} (l : List α) (F : α → ℕ) (a : α) (h : a ∈ l) : F a ≤ (l.map F).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem sumBound_76 {α : Type} (l : List α) (a a' g mvPolynomialGt_4 sqrtInProof_3 MvPolynomialDerivationCarrier DualSubmoduleDepCarrier : α → ℝ) (γ algebraMapRatFunc algebraicClosureInProof_4 k ε η : ℝ)
    (hg : ∀ f ∈ l, 0 ≤ g f ∧ g f ≤ k) (ha : ∀ f ∈ l, 0 ≤ a f ∧ a f ≤ 2) (ha' : ∀ f ∈ l, |a' f - a f| ≤ ε)
    (hP : ∀ f ∈ l, |MvPolynomialDerivationCarrier f - mvPolynomialGt_4 f| ≤ η) (hT : ∀ f ∈ l, |DualSubmoduleDepCarrier f - sqrtInProof_3 f| ≤ η)
    (hP1 : ∀ f ∈ l, |MvPolynomialDerivationCarrier f| ≤ 1) (coefficientNormInProof : ∀ f ∈ l, |DualSubmoduleDepCarrier f| ≤ 1) (hK1 : |algebraicClosureInProof_4| ≤ 1) (hK : |algebraicClosureInProof_4 - algebraMapRatFunc| ≤ η)
    (hγ : 0 ≤ γ ∧ γ ≤ k) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h : ((l.map fun f => a f * g f).sum - γ) * algebraMapRatFunc ≤ (l.map fun f => a f * g f * (mvPolynomialGt_4 f + sqrtInProof_3 f)).sum) :
    ((l.map fun f => a' f * g f).sum - γ) * algebraicClosureInProof_4 ≤ (l.map fun f => a' f * g f * (MvPolynomialDerivationCarrier f + DualSubmoduleDepCarrier f)).sum +
      ((l.length : ℝ) * (ε * k) + ((l.length : ℝ) * (2 * k) + k) * η +
        (l.length : ℝ) * (ε * k * 2 + 2 * k * (η + η))) := by
  have hk : 0 ≤ k := hγ.1.trans hγ.2
  have e1 : |(l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum| ≤ l.length * (ε * k) :=
    sumNil l _ _ _ fun f hf => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hg f hf).1]
      exact mul_le_mul (ha' f hf) (hg f hf).2 (hg f hf).1 hε
  have e2 : |(l.map fun f => a f * g f).sum| ≤ l.length * (2 * k) :=
    sumSumNil l _ _ fun f hf => by
      rw [abs_of_nonneg (mul_nonneg (ha f hf).1 (hg f hf).1)]
      exact mul_le_mul (ha f hf).2 (hg f hf).2 (hg f hf).1 (by norm_num)
  have e4 := sumNil l (fun f => a' f * g f * (MvPolynomialDerivationCarrier f + DualSubmoduleDepCarrier f)) (fun f => a f * g f * (mvPolynomialGt_4 f + sqrtInProof_3 f))
    (ε * k * 2 + 2 * k * (η + η)) fun f hf => by
      have eeImpl : a' f * g f * (MvPolynomialDerivationCarrier f + DualSubmoduleDepCarrier f) - a f * g f * (mvPolynomialGt_4 f + sqrtInProof_3 f) =
          (a' f - a f) * g f * (MvPolynomialDerivationCarrier f + DualSubmoduleDepCarrier f) + a f * g f * ((MvPolynomialDerivationCarrier f - mvPolynomialGt_4 f) + (DualSubmoduleDepCarrier f - sqrtInProof_3 f)) := by ring
      have hg' : |g f| ≤ k := by rw [abs_of_nonneg (hg f hf).1]; exact (hg f hf).2
      have ha2Impl : |a f| ≤ 2 := by rw [abs_of_nonneg (ha f hf).1]; exact (ha f hf).2
      have hs : |MvPolynomialDerivationCarrier f + DualSubmoduleDepCarrier f| ≤ 2 := (abs_add_le _ _).trans (by linarith [hP1 f hf, coefficientNormInProof f hf])
      have hd : |(MvPolynomialDerivationCarrier f - mvPolynomialGt_4 f) + (DualSubmoduleDepCarrier f - sqrtInProof_3 f)| ≤ η + η := (abs_add_le _ _).trans (add_le_add (hP f hf) (hT f hf))
      rw [eeImpl]
      exact (abs_add_le _ _).trans (add_le_add (mulBoundInProof_341 (ha' f hf) hg' hs) (mulBoundInProof_341 ha2Impl hg' hd))
  have inlIdentity_61 : |((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * algebraicClosureInProof_4| ≤ l.length * (ε * k) * 1 :=
    mulBoundInProof_496 e1 hK1
  have hSumEqBy_4 : |(l.map fun f => a f * g f).sum - γ| ≤ l.length * (2 * k) + k := by
    rw [abs_le] at e2 ⊢; constructor <;> linarith [hγ.1, hγ.2]
  have inlEqInr_2 := mulBoundInProof_496 hSumEqBy_4 hK
  have hSumIdentity_46 : ((l.map fun f => a' f * g f).sum - γ) * algebraicClosureInProof_4 - ((l.map fun f => a f * g f).sum - γ) * algebraMapRatFunc =
      ((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * algebraicClosureInProof_4 +
        ((l.map fun f => a f * g f).sum - γ) * (algebraicClosureInProof_4 - algebraMapRatFunc) := by ring
  rw [abs_le] at inlIdentity_61 inlEqInr_2 e4
  nlinarith [inlIdentity_61.1, inlIdentity_61.2, inlEqInr_2.1, inlEqInr_2.2, e4.1, e4.2]

def hyperfilterCofiniteEqAtTop (J : ℕ → ℝ) (hJImpl : Tendsto J atTop atTop) (n : ℕ) : UltrafilterFilterAtTopUniformOnData :=
  ⟨hyperfilter ℕ, by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite, J, hJImpl, n⟩

def uniformOnInProof_2 {V ι : Type} (y : ℕ → V → ι → ℤ) : V → ι → uniformOnInProof := fun v l i => y i v l

theorem tendstoBound_28 {R : UltrafilterFilterAtTopUniformOnData} {z : ℕ → ℝ} {b c : ℝ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), b * R.J i ≤ z i ∧ z i ≤ c * R.J i) (hb : 0 ≤ b) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 z)) ∧ b ≤ R.logHeightLeFinrank_2 z ∧ R.logHeightLeFinrank_2 z ≤ c := by
  have hb' : ∀ᶠ i in (R.U : Filter ℕ), b ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h, (UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R)).eventually_gt_atTop 0] with i hi hJImpl
    exact ⟨(le_div_iff₀ hJImpl).2 hi.1, (div_le_iff₀ hJImpl).2 hi.2⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logHeightLeFinrank_2 z)) :=
    UltrafilterFilterAtTopUniformOnData.tendstoFilter_2 (C := c) (hb'.mono fun i hi => (abs_of_nonneg (hb.trans hi.1)).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb'.mono fun _ hi => hi.1), le_of_tendsto ht (hb'.mono fun _ hi => hi.2)⟩

theorem valueEqZero_1116 {R : UltrafilterFilterAtTopUniformOnData} {z : ℕ → ℝ} (h0 : ∀ i, 0 ≤ z i) (h : ∀ i : ℕ, (i : ℝ) * z i ≤ R.J i)
    (hJImpl : ∀ i : ℕ, (i : ℝ) ≤ R.J i) : R.logHeightLeFinrank_2 z = 0 := by
  unfold UltrafilterFilterAtTopUniformOnData.logHeightLeFinrank_2
  refine UltrafilterFilterAtTopUniformOnData.limsupENNRealIdentity ?_
  have extInProof : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ i := (eventually_ge_atTop 1).filter_mono R.hU
  refine squeeze_zero' ?_ ?_ (tendsto_one_div_atTop_nhds_zero_nat.mono_left R.hU)
  · filter_upwards [extInProof] with i hi
    exact div_nonneg (h0 i) ((Nat.cast_nonneg i).trans (hJImpl i))
  · filter_upwards [extInProof] with i hi
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hJ' : 0 < R.J i := lt_of_lt_of_le (by linarith) (hJImpl i)
    rw [div_le_div_iff₀ hJ' (by linarith)]
    linarith [h i]

theorem expBound_31 (x : ℤ) : |(x : ℝ)| ≤ Real.exp (intLogHeight x) := by
  rw [intLogHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]; exact le_max_right _ _

theorem eventuallyOfForall_3 {R : UltrafilterFilterAtTopUniformOnData} (u : uniformOnInProof) (C : ℝ) (h : ∀ i, intLogHeight (u i) ≤ C * R.J i) : R.FilterExpCondition_2 u :=
  ⟨C, Eventually.of_forall fun i => by
    have := (expBound_31 (u i)).trans (Real.exp_le_exp.2 (h i))
    simpa [Int.cast_abs] using this⟩

theorem logIdentity_231 {x : ℤ} (hx : 0 < x) : Real.log ((x.toNat : ℕ) : ℝ) = intLogHeight x := by
  have h1 : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.le
  have h1Impl : (1 : ℤ) ≤ x := by omega
  have h2 : (1 : ℝ) ≤ x := by exact_mod_cast h1Impl
  rw [h1, intLogHeight, abs_of_pos (by linarith), max_eq_right h2]

theorem comapLeOne {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' : submoduleInProof_6 (IhCases ι V)) : |comapInProof p dep N y x x'| ≤ 1 := by
  unfold comapInProof
  generalize x.eval (submoduleSubfield_11 p dep N y) = A
  generalize x'.eval (submoduleSubfield_11 p dep N y) = B
  have h1 : Module.finrank (ResidueGeometry.PrimeFieldClosure p) B ≤ Module.finrank (ResidueGeometry.PrimeFieldClosure p) ↥(A ⊔ B) :=
    Submodule.finrank_mono le_sup_right
  have h2 := Submodule.finrank_le (A ⊔ B)
  have h1Impl := (Nat.cast_le (α := ℝ)).2 h1
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  have h0 := Nat.cast_nonneg (α := ℝ) (Module.finrank (ResidueGeometry.PrimeFieldClosure p) B)
  rw [abs_le, PrimePowerModules.finrankInProof]
  constructor
  · exact le_trans (by norm_num) (div_nonneg (by linarith) (Nat.cast_nonneg _))
  · exact div_le_one_of_le₀ (by linarith) (Nat.cast_nonneg _)

theorem nilEventuallyMem {α β : Type} {F : Filter β} (l : List α) {P : α → β → Prop}
    (h : ∀ a ∈ l, ∀ᶠ x in F, P a x) : ∀ᶠ x in F, ∀ a ∈ l, P a x := by
  induction l with
  | nil => exact Eventually.of_forall fun _ a ha => by simp at ha
  | cons b l ih =>
    filter_upwards [h b List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)] with x hb hl
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [hb, hl a ha]

theorem pairwiseGt {α β : Type} {l : List α} {P : β → α → α → Prop} (h : ∀ b, l.Pairwise (P b)) :
    l.Pairwise (fun x x' => ∀ b, P b x x') := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    exact List.pairwise_cons.2 ⟨fun x hx b => (List.pairwise_cons.1 (h b)).1 x hx,
      ih fun b => (List.pairwise_cons.1 (h b)).2⟩

def mvPolynomialLeCard (T : FinDecDepRulesData) : List (submoduleInProof_6 (IhCases T.ι T.V) × submoduleInProof_6 (IhCases T.ι T.V)) :=
  T.rules.flatMap fun r => (r.S, r.K T.o) :: r.pl.flatMap fun f => [(r.S, f.P), (r.S, .atom (.t r.z {f.ϖ} r.θ))]

theorem memFlatMapMemConsSelfMem {T : FinDecDepRulesData} {r : SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) : (r.S, r.K T.o) ∈ mvPolynomialLeCard T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩
theorem memFlatMapMemConsOfMemMem {T : FinDecDepRulesData} {r : SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) {f : MatrixSubmoduleArithmeticAction T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, f.P) ∈ mvPolynomialLeCard T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, List.mem_cons_self⟩)⟩
theorem submoduleMembership_156 {T : FinDecDepRulesData} {r : SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) {f : MatrixSubmoduleArithmeticAction T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, submoduleInProof_6.atom (IhCases.t r.z {f.ϖ} r.θ)) ∈ mvPolynomialLeCard T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf,
    List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩

theorem forAllDataLeAdd {T : FinDecDepRulesData} (hT : T.ArithmeticBoundConditionCondition) {r : SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) :
    (0 ≤ r.γ ∧ r.γ ≤ T.k) ∧ ∀ f ∈ r.pl, f.P.ForAllDataInProof (IhCases.SubringLamCondition T.k) ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ T.k := by
  obtain ⟨-, hK, -⟩ := hT.rule r hr
  obtain ⟨h0, hl⟩ := (submoduleInProof_6.forAllData _ _ _).1 hK
  refine ⟨⟨h0.1.2.2.1, h0.1.2.2.2⟩, fun f hf => ?_⟩
  have h := hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  exact ⟨h.1.mono fun a ha => ha.1, h.2.1.2.1, h.2.1.2.2⟩

theorem forAllData_5 {T : FinDecDepRulesData} (hT : T.ArithmeticBoundConditionCondition) :
    ∀ q ∈ mvPolynomialLeCard T, q.1.ForAllDataInProof (IhCases.SubringLamCondition T.k) ∧ q.2.ForAllDataInProof (IhCases.SubringLamCondition T.k) := by
  intro q hq
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨hS, hK, -⟩ := hT.rule r hr
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨hS, hK.mono fun a ha => ha.1⟩
  · obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨hS, ((forAllDataLeAdd hT hr).2 f hf).1⟩
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨hS, ⟨Finset.singleton_nonempty _, hS.2⟩⟩

section MvPolynomialAevalCondition
variable {T : FinDecDepRulesData} (hT : T.ArithmeticBoundConditionCondition) {J : ℕ → ℝ} (hJImpl : Tendsto J atTop atTop) {y : ℕ → T.V → T.ι → ℤ}
  (hV : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i))
include hT hV

theorem mulBoundInProof_123 (i : ℕ) (v : T.V) (l : T.ι) : intLogHeight (y i v l) ≤ 2 * J i := by
  have hk0Impl : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hJ0Impl : 0 ≤ J i := (Nat.cast_nonneg i).trans (hV i).1
  have ht := (hT.tau l).2
  have hk1Impl : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0Impl
  exact ((hV i).2.adm v l).trans (mul_le_mul_of_nonneg_right (by linarith) hJ0Impl)

theorem cardOneDivPos_2 (v : T.V) : NatAbsMinCondition (hyperfilterCofiniteEqAtTop J hJImpl T.n) T.τ (uniformOnInProof_2 y v) := by
  intro l
  have hk0Impl : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hk1Impl : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0Impl
  refine ⟨eventuallyOfForall_3 _ 2 fun i => mulBoundInProof_123 hT hV i v l, ?_⟩
  have := (tendstoBound_28 (R := hyperfilterCofiniteEqAtTop J hJImpl T.n) (z := fun i => intLogHeight (y i v l)) (b := 0) (c := T.τ l - 1 / T.k)
    (Eventually.of_forall fun i => ⟨by rw [zero_mul]; exact Real.log_nonneg (le_max_left _ _),
      (hV i).2.adm v l⟩) le_rfl).2.2
  exact lt_of_le_of_lt this (by linarith)

theorem mulBoundLogNonneg (v : T.V) (hvImpl : v ∈ T.small) : G.LogMaxCondition (hyperfilterCofiniteEqAtTop J hJImpl T.n) (uniformOnInProof_2 y v) := fun l =>
  ⟨eventuallyOfForall_3 _ 2 fun i => mulBoundInProof_123 hT hV i v l,
    valueEqZero_1116 (fun i => Real.log_nonneg (le_max_left _ _)) (fun i => (hV i).2.small v hvImpl l) fun i => (hV i).1⟩

theorem uniformOnEqZero : uniformOnInProof_2 y T.o = 0 := by
  funext l i
  show y i T.o l = 0
  rw [(hV i).2.zero]
  rfl

theorem inlInrEq_5 {r : SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) (l : T.ι) :
    r.ω l = T.τ l ∨ r.ω l = 0 ∧ uniformOnInProof_2 y r.z l = 0 := by
  by_cases h : r.ω l = T.τ l
  · exact Or.inl h
  · exact Or.inr ⟨(((hV 0).2.wt r hr l).resolve_left h).1,
      funext fun i => (((hV i).2.wt r hr l).resolve_left h).2⟩

theorem valuePos_249 {r : SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) {f : MatrixSubmoduleArithmeticAction T.ι T.V} (hf : f ∈ r.pl) (i : ℕ) :
    0 < y i r.z f.ϖ :=
  (((hV i).2.mvPolynomialIffValuation r hr).1 f hf).1

theorem tendstoLeValuationSubring {r : SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) {f : MatrixSubmoduleArithmeticAction T.ι T.V} (hf : f ∈ r.pl) :
    Tendsto (fun i => intLogHeight (y i r.z f.ϖ) / J i) ((hyperfilterCofiniteEqAtTop J hJImpl T.n).U : Filter ℕ)
        (𝓝 ((valuationSubringInProof.fin (toNatInProof_3 (uniformOnInProof_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJImpl T.n))) ∧
      1 / (T.k : ℝ) ≤ (valuationSubringInProof.fin (toNatInProof_3 (uniformOnInProof_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJImpl T.n) ∧
      (valuationSubringInProof.fin (toNatInProof_3 (uniformOnInProof_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJImpl T.n) ≤ (T.τ f.ϖ - 1 / T.k) / 2 := by
  have hk0Impl : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have e : (valuationSubringInProof.fin (toNatInProof_3 (uniformOnInProof_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJImpl T.n) = (hyperfilterCofiniteEqAtTop J hJImpl T.n).logHeightLeFinrank_2 fun i => intLogHeight (y i r.z f.ϖ) := by
    unfold valuationSubringInProof.depth
    congr 1
    funext i
    exact logIdentity_231 (valuePos_249 hT hV hr hf i)
  have hb : ∀ i, 1 / (T.k : ℝ) * (hyperfilterCofiniteEqAtTop J hJImpl T.n).J i ≤ intLogHeight (y i r.z f.ϖ) ∧
      intLogHeight (y i r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) / 2 * (hyperfilterCofiniteEqAtTop J hJImpl T.n).J i := by
    intro i
    obtain ⟨-, h1, h2⟩ := ((hV i).2.mvPolynomialIffValuation r hr).1 f hf
    show 1 / (T.k : ℝ) * J i ≤ _ ∧ _ ≤ (T.τ f.ϖ - 1 / T.k) / 2 * J i
    constructor
    · rw [one_div_mul_eq_div]; exact h1
    · linarith
  rw [e]
  exact tendstoBound_28 (Eventually.of_forall hb) (one_div_pos.2 hk0Impl).le

theorem valuationSubringFin {r : SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) {f : MatrixSubmoduleArithmeticAction T.ι T.V} (hf : f ∈ r.pl) :
    (valuationSubringInProof.fin (toNatInProof_3 (uniformOnInProof_2 y) r.z f.ϖ)).SubringLamCondition (hyperfilterCofiniteEqAtTop J hJImpl T.n) := by
  have hk0Impl : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  refine ⟨?_, ?_, fun _ h => by cases h⟩
  · filter_upwards [(eventually_ge_atTop 1).filter_mono (hyperfilterCofiniteEqAtTop J hJImpl T.n).hU] with i hi
    show 2 ≤ (y i r.z f.ϖ).toNat
    have hp := valuePos_249 hT hV hr hf i
    obtain ⟨-, h1, -⟩ := ((hV i).2.mvPolynomialIffValuation r hr).1 f hf
    by_contra hlt
    have h1Impl : y i r.z f.ϖ = 1 := by omega
    rw [h1Impl] at h1
    have e1 : intLogHeight 1 = 0 := by simp [intLogHeight]
    rw [e1] at h1
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have : 0 < J i / T.k := div_pos (by linarith [(hV i).1]) hk0Impl
    linarith
  · refine eventuallyOfForall_3 _ 2 fun i => ?_
    show intLogHeight (((y i r.z f.ϖ).toNat : ℕ) : ℤ) ≤ 2 * J i
    rw [Int.toNat_of_nonneg (valuePos_249 hT hV hr hf i).le]
    exact mulBoundInProof_123 hT hV i _ _

theorem pairwiseGtValuationSubring {r : SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) :
    r.pl.Pairwise (fun f f' => (valuationSubringInProof.fin (toNatInProof_3 (uniformOnInProof_2 y) r.z f.ϖ)).LinearIndependentCondition_2 (hyperfilterCofiniteEqAtTop J hJImpl T.n) (.fin (toNatInProof_3 (uniformOnInProof_2 y) r.z f'.ϖ))) := by
  have hAevalEqPow := pairwiseGt (fun i => ((hV i).2.mvPolynomialIffValuation r hr).2)
  refine hAevalEqPow.imp_of_mem @fun f f' hf hf' h => ?_
  show ∀ᶠ i in ((hyperfilterCofiniteEqAtTop J hJImpl T.n).U : Filter ℕ), Nat.Coprime (toNatInProof_3 (uniformOnInProof_2 y) r.z f.ϖ i) (toNatInProof_3 (uniformOnInProof_2 y) r.z f'.ϖ i)
  refine Eventually.of_forall fun i => ?_
  show Nat.Coprime (y i r.z f.ϖ).toNat (y i r.z f'.ϖ).toNat
  rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (valuePos_249 hT hV hr hf i).le,
    Int.toNat_of_nonneg (valuePos_249 hT hV hr hf' i).le]
  exact h i

end MvPolynomialAevalCondition

theorem sumLeAtom {T : FinDecDepRulesData} (hT : T.ArithmeticBoundConditionCondition) {r : SubmoduleAtomRulesData T.ι T.V} (hr : r ∈ T.rules) {𝔏 : Type} [CompleteRankLattice 𝔏]
    (ev : submoduleInProof_6 (IhCases T.ι T.V) → 𝔏) (D : submoduleInProof_6 (IhCases T.ι T.V) → submoduleInProof_6 (IhCases T.ι T.V) → ℝ)
    (hD : ∀ x x', |D x x'| ≤ 1) (a a' : MatrixSubmoduleArithmeticAction T.ι T.V → ℝ) {ℓ δ : ℝ} {m : ℕ} (hℓ : 0 < ℓ)
    (hp : ∀ q ∈ mvPolynomialLeCard T, |RealValuedLattice.rel (ev q.1) (ev q.2) - ℓ * D q.1 q.2| ≤ δ * ℓ)
    (hrule : ((r.pl.map fun f => a f * f.g).sum - r.γ) * RealValuedLattice.rel (ev r.S) (ev (r.K T.o)) ≤
      (r.pl.map fun f => a f * f.g *
        (RealValuedLattice.rel (ev r.S) (ev f.P) + RealValuedLattice.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))))).sum)
    (hd : ∀ f ∈ r.pl, |a' f - a f| ≤ δ)
    (ha : ∀ f ∈ r.pl, 1 / (T.k : ℝ) ≤ a f ∧ a f ≤ (T.τ f.ϖ - 1 / T.k) / 2)
    (hAddIdentity_8 : δ = 1 / (10 * T.k * T.k * (m + 1))) (hm : m = (T.rules.map fun r => r.pl.length).sum) :
    ((r.pl.map fun f => a' f * f.g).sum - r.γ) * D r.S (r.K T.o) ≤
      (r.pl.map fun f => a' f * f.g * (D r.S f.P + D r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k := by
  have hk0Impl : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hk1Impl : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0Impl
  have hδ : 0 < δ := by rw [hAddIdentity_8]; positivity
  have hlen : (r.pl.length : ℝ) ≤ m := by rw [hm]; exact_mod_cast sumBound_207 T.rules (fun r => r.pl.length) r hr
  have hKpImpl := forAllDataLeAdd hT hr
  have hθ := (hT.rule r hr).1.2
  have ap : ∀ q ∈ mvPolynomialLeCard T, |D q.1 q.2 - RealValuedLattice.rel (ev q.1) (ev q.2) / ℓ| ≤ δ := fun q hq => subBound_55 hℓ (hp q hq)
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have key := sumBound_76 r.pl a a' (fun f => f.g) (fun f => RealValuedLattice.rel (ev r.S) (ev f.P) / ℓ)
    (fun f => RealValuedLattice.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))) / ℓ)
    (fun f => D r.S f.P) (fun f => D r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RealValuedLattice.rel (ev r.S) (ev (r.K T.o)) / ℓ) (D r.S (r.K T.o)) T.k δ δ
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).2, by linarith [((hKpImpl.2 f hf).2.2), hθ.1]⟩)
    (fun f hf => ⟨hk1Impl.le.trans (ha f hf).1, by linarith [(ha f hf).2, hτ2 f.ϖ]⟩)
    hd (fun f hf => ap _ (memFlatMapMemConsOfMemMem hr hf)) (fun f hf => ap _ (submoduleMembership_156 hr hf))
    (fun f hf => hD _ _) (fun f hf => hD _ _) (hD _ _)
    (ap _ (memFlatMapMemConsSelfMem hr)) hKpImpl.1 hδ.le hδ.le
    (mulLeSum_7 r.pl (fun f => a f * f.g) _ _ _ _ ℓ hℓ hrule)
  refine key.trans (add_le_add le_rfl ?_)
  have e1 : (r.pl.length : ℝ) * (δ * T.k) + ((r.pl.length : ℝ) * (2 * T.k) + T.k) * δ +
      (r.pl.length : ℝ) * (δ * T.k * 2 + 2 * T.k * (δ + δ)) = δ * (T.k * (9 * r.pl.length + 1)) := by ring
  have e2 : δ * (T.k * (10 * ((m : ℝ) + 1))) = 1 / T.k := by
    rw [hAddIdentity_8]; field_simp
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hk0Impl.le) hδ.le

theorem cardOneDivPos (X : matrixInProof_7) : ValConditionCondition_2 X := by
  intro hL hA hR T hT J y M hV
  have hk0Impl : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hk1Impl : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0Impl
  have hV' : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) := fun i => ⟨(hV i).1, (hV i).2.1⟩
  have hJImpl : Tendsto J atTop atTop := tendsto_atTop_mono (fun i => (hV i).1) tendsto_natCast_atTop_atTop
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have hτ' : ∀ l, 0 < T.τ l ∧ T.τ l < 2 := fun l =>
    ⟨by exact_mod_cast lt_of_lt_of_le (by positivity) (hT.tau l).1, by exact_mod_cast hτ2 l⟩
  obtain ⟨W⟩ := hL (hyperfilterCofiniteEqAtTop J hJImpl T.n) T.dep T.τ hT.ne (fun l => hT.dep l) hτ'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (T.rules.map fun r => r.pl.length).sum := ⟨_, rfl⟩
  obtain ⟨δ, hAddIdentity_8⟩ : ∃ δ : ℝ, δ = 1 / (10 * T.k * T.k * (m + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hAddIdentity_8]; positivity
  obtain ⟨s, hs⟩ := hA (hyperfilterCofiniteEqAtTop J hJImpl T.n) T.dep T.τ W T.k (uniformOnInProof_2 y) (mvPolynomialLeCard T) δ hT.ne (fun l => hT.dep l)
    (fun l => (hτ' l).1) (cardOneDivPos_2 hT hJImpl hV') (forAllData_5 hT) hδ
  have hrlImpl := fun r (hr : r ∈ T.rules) => hR (hyperfilterCofiniteEqAtTop J hJImpl T.n) T.dep T.τ W s T.k (uniformOnInProof_2 y) T.o T.small r hT.ne
    (fun l => hT.dep l) hτ' (cardOneDivPos_2 hT hJImpl hV') (uniformOnEqZero hT hV') (mulBoundLogNonneg hT hJImpl hV') (hT.rule r hr).1
    (hT.rule r hr).2.1 (inlInrEq_5 hT hV' hr)
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).1, ((hT.rule r hr).2.2 f hf).2, valuePos_249 hT hV' hr hf,
      valuationSubringFin hT hJImpl hV' hr hf, lt_of_lt_of_le hk1Impl (tendstoLeValuationSubring hT hJImpl hV' hr hf).2.1,
      by linarith [(tendstoLeValuationSubring hT hJImpl hV' hr hf).2.2]⟩) (pairwiseGtValuationSubring hT hJImpl hV' hr)
  have hU : ∀ᶠ i in ((hyperfilterCofiniteEqAtTop J hJImpl T.n).U : Filter ℕ), ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      |intLogHeight (y i r.z f.ϖ) / J i - (valuationSubringInProof.fin (toNatInProof_3 (uniformOnInProof_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJImpl T.n)| ≤ δ := by
    refine nilEventuallyMem T.rules (P := fun r i => ∀ f ∈ r.pl,
      |intLogHeight (y i r.z f.ϖ) / J i - (valuationSubringInProof.fin (toNatInProof_3 (uniformOnInProof_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJImpl T.n)| ≤ δ) fun r hr => ?_
    refine nilEventuallyMem r.pl (P := fun f i =>
      |intLogHeight (y i r.z f.ϖ) / J i - (valuationSubringInProof.fin (toNatInProof_3 (uniformOnInProof_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJImpl T.n)| ≤ δ) fun f hf => ?_
    exact (Metric.tendsto_nhds.1 (tendstoLeValuationSubring hT hJImpl hV' hr hf).1 δ hδ).mono fun i hi => by
      rw [Real.dist_eq] at hi; exact hi.le
  have hDerivativeEqEvalEval := (hyperfilterCofiniteEqAtTop J hJImpl T.n).tendstoFilterPrimes.eventually hU
  have hnd := (hyperfilterCofiniteEqAtTop J hJImpl T.n).filterPrimes_2 M (eventuallyOfForall_3 M T.k fun i => (hV i).2.2.2)
    (Eventually.of_forall fun i => (hV i).2.2.1)
  have hbig := (W.factorialBound.const_mul_atTop s.valuePos_7).eventually_ge_atTop ((T.k : ℝ) + 1)
  obtain ⟨p, ⟨ℓ, hℓ, hp⟩, hd, hInjectiveDistinct_2, hsmImpl, hbg⟩ := (hs.and (hDerivativeEqEvalEval.and (hnd.and ((W.small s.N).and hbig)))).exists
  have hN1 : (1 : ℝ) ≤ s.N * W.σ p := by linarith
  have hpk : (T.k : ℝ) + 1 ≤ ((p.2 : ℕ) : ℝ) := hbg.trans ((le_self_pow₀ hN1 three_ne_zero).trans hsmImpl)
  refine ⟨p.1, (p.2 : ℕ), ⟨p.2.2⟩, s.N * W.σ p, hInjectiveDistinct_2, ?_, by linarith, hsmImpl, ?_⟩
  · have : (T.k : ℝ) < ((p.2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  intro r hr
  exact sumLeAtom hT hr (W.eval s (uniformOnInProof_2 y)) (comapInProof (p.2 : ℕ) T.dep (s.N * W.σ p) (y p.1)) (fun x x' => comapLeOne _ _ _ _ _ _)
    (fun f => (valuationSubringInProof.fin (toNatInProof_3 (uniformOnInProof_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJImpl T.n)) (fun f => intLogHeight (y p.1 r.z f.ϖ) / J p.1) hℓ hp
    (hrlImpl r hr) (fun f hf => hd r hr f hf) (fun f hf => (tendstoLeValuationSubring hT hJImpl hV' hr hf).2) hAddIdentity_8 hm

end Arithmetic.B
