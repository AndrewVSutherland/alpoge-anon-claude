import P.TranscendenceValuations.CurveOrbitPoints.TransitionMap2
import P.TranscendenceValuations.ProjectiveEndomorphisms.ArithmeticAction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ValuationHeightToolkit (affineHeightImpl)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition)
noncomputable section
variable {τ : Type}

theorem existsEpsilonMono_2 {X : ℕ → Type} [∀ n, Nonempty (X n)] {p : ∀ n, X n → Prop} (h : ∀ᶠ n in filterInProof_6, ∃ x, p n x) :
    ∃ x : ∀ n, X n, ∀ᶠ n in filterInProof_6, p n (x n) := ⟨fun n => Classical.epsilon (p n), h.mono fun _ => Classical.epsilon_spec⟩
theorem aDvdB_2 {K L : Type} [Field K] [Field L] [Infinite K] (s : K →+* L) {a b : MvPolynomial τ K}
    (h : map s a ∣ map s b) : a ∣ b := by
  obtain ⟨r, e⟩ := h
  obtain ⟨φ, Φ, mvPolynomialInProof, k1Impl, k2Impl⟩ := isHomogeneousEqEval_4 (σ := τ) s one_ne_zero
  refine ⟨C (φ 1)⁻¹ * Φ r, MvPolynomial.funext fun x => ?_⟩
  have : φ (1 * eval (s ∘ x) (map s b)) = φ (eval (s ∘ x) r * eval (s ∘ x) (map s a)) := by
    rw [e, one_mul, map_mul (eval _), mul_comm]
  rw [evalEqAeval, evalEqAeval, k1Impl, k1Impl, ← (k2Impl r).2.2] at this
  rw [map_mul, map_mul, eval_C, mul_left_comm, mul_comm (eval x a), ← this, inv_mul_cancel_left₀ mvPolynomialInProof]
theorem primeInProof_29 {K L : Type} [Field K] [Field L] [Infinite K] (s : K →+* L) {q : MvPolynomial τ K}
    (h : Prime (map s q)) : Prime q :=
  ⟨fun z => h.ne_zero (by rw [z, map_zero]), fun u => h.not_unit (u.map _), fun a b d =>
    (h.dvd_or_dvd (by rw [← map_mul]; exact _root_.map_dvd _ d)).imp (aDvdB_2 s) (aDvdB_2 s)⟩
theorem existsSuccMulSucc {K V : Type} [SMul K V] {Φ : V → V} {Z : V → Prop} {l : ℕ} (analyticAtInProof : 0 < l) (inv : ∀ y, Z y ↔ Z (Φ^[l] y))
    (smImpl : ∀ (c : K) y, Z y → Z (c • y)) (hΦ : ∀ (c : K) y, ∃ c' : K, Φ (c • y) = c' • Φ y) {x y : V} {a b : ℕ} {c : K}
    (hx : Z x) (e : Φ^[a] y = c • Φ^[b] x) : ∃ r < l, Z (Φ^[r] y) := by
  have it : ∀ u y, Z y ↔ Z (Φ^[l * u] y) := fun u y => by
    induction u with
    | zero => rfl
    | succ u ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ← inv, ih]
  have st : ∀ k, ∃ c' : K, Φ^[a + k] y = c' • Φ^[b + k] x := fun k => by
    induction k with
    | zero => exact ⟨c, e⟩
    | succ k ih =>
      obtain ⟨c', ih⟩ := ih
      rw [← add_assoc, ← add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hΦ _ _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left b analyticAtInProof)
  obtain ⟨c', e'⟩ := st k
  refine ⟨(a + k) % l, Nat.mod_lt _ analyticAtInProof, (it ((a + k) / l) _).2 ?_⟩
  rw [← Function.iterate_add_apply, Nat.div_add_mod, e', ← hk]
  exact smImpl _ _ ((it b x).1 hx)

namespace SequenceOfBlowups_2
variable {δ : ℕ} (S : SequenceOfBlowups_2 δ)
abbrev comapIffValuation_3 (n : ℕ) (y : τ → S.AlgebraicClosureMvPolynomialCarrier) : τ → AlgebraicClosureCarrier := inlIdentity n fun i => (y i : Q)
theorem evalIdentity_456 (y : τ → S.AlgebraicClosureMvPolynomialCarrier) (A : MvPolynomial τ S.AlgebraicClosureMvPolynomialCarrier) :
    ∀ᶠ n in filterInProof_6, residueEqZero ((eval y A : S.AlgebraicClosureMvPolynomialCarrier) : Q) n = eval (S.comapIffValuation_3 n y) (S.comapIffValuation_2 n A) := by
  rw [S.evalEqPolynomial]; exact S.aevalEqEval_9 _ A
theorem evalIff_58 {y : τ → S.AlgebraicClosureMvPolynomialCarrier} {A : MvPolynomial τ S.AlgebraicClosureMvPolynomialCarrier} : eval y A = 0 ↔ ∀ᶠ n in filterInProof_6, eval (S.comapIffValuation_3 n y) (S.comapIffValuation_2 n A) = 0 := by
  rw [← S.aevalIffEval, ← S.evalEqPolynomial]; exact ZeroMemClass.coe_eq_zero.symm
theorem yIdentity_64 {y y' : τ → S.AlgebraicClosureMvPolynomialCarrier} (h : ∀ᶠ n in filterInProof_6, S.comapIffValuation_3 n y = S.comapIffValuation_3 n y') : y = y' :=
  _root_.funext fun i => Subtype.ext (filterIff_5.2 (h.mono fun _ a => congrFun a i))
theorem yMembership_8 {y : τ → S.AlgebraicClosureMvPolynomialCarrier} (h : y ≠ 0) : ∀ᶠ n in filterInProof_6, S.comapIffValuation_3 n y ≠ 0 :=
  valueNeZero_10 fun z => h (_root_.funext fun i => Subtype.ext (congrFun z i))
theorem existsMonoEvalIdentity [Finite τ] (x : ∀ n, τ → (S.d n).K) : ∃ y : τ → S.AlgebraicClosureMvPolynomialCarrier, ∀ᶠ n in filterInProof_6, S.comapIffValuation_3 n y = (S.d n).σ ∘ x n := by
  obtain ⟨y, h⟩ := germIdentity fun n => (S.d n).σ ∘ x n
  exact ⟨fun i => ⟨y i, S.aMemAlgebraicClosure_3 (h.mono fun n a => ⟨x n i, (congrFun a i).symm⟩)⟩, h⟩
theorem evalIdentity_218 {τ' : Type} [Finite τ'] {F : τ' → MvPolynomial τ S.AlgebraicClosureMvPolynomialCarrier} {G : ℕ → τ' → MvPolynomial τ AlgebraicClosureCarrier}
    (h : ∀ᶠ n in filterInProof_6, ∀ i, S.comapIffValuation_2 n (F i) = G n i) (t : τ → S.AlgebraicClosureMvPolynomialCarrier) :
    ∀ᶠ n in filterInProof_6, S.comapIffValuation_3 n (fun i => eval t (F i)) = fun i => eval (S.comapIffValuation_3 n t) (G n i) := by
  filter_upwards [h, eventually_all.2 fun i => S.evalIdentity_456 t (F i)] with n a b
  exact _root_.funext fun i => (b i).trans (congrArg _ (a i))
theorem existsNeIffRoot {t t' : τ → S.AlgebraicClosureMvPolynomialCarrier} (t0 : t ≠ 0) (h : ∀ᶠ n in filterInProof_6, ∃ c : AlgebraicClosureCarrier, S.comapIffValuation_3 n t' = c • S.comapIffValuation_3 n t) :
    ∃ c : S.AlgebraicClosureMvPolynomialCarrier, t' = c • t := by
  obtain ⟨i, i0⟩ := Function.ne_iff.1 t0
  refine ⟨t' i / t i, _root_.funext fun l => ?_⟩
  have : t' l * t i = t' i * t l := Subtype.ext (filterIff_5.2 (by
    filter_upwards [h, mulIdentity_94 (t' l : Q) (t i), mulIdentity_94 (t' i : Q) (t l)] with n ⟨c, a⟩ x y
    have u : residueEqZero (t' l : Q) n = c * residueEqZero (t l : Q) n := congrFun a l
    have v : residueEqZero (t' i : Q) n = c * residueEqZero (t i : Q) n := congrFun a i
    exact x.trans ((by rw [u, v]; ring : _ = _).trans y.symm)))
  exact ((eq_div_iff i0).2 this).trans (div_mul_eq_mul_div _ _ _).symm
theorem affineHeightIdentity_13 : ∀ᶠ n in filterInProof_6, ∀ x : MvPolynomialCarrier (S.d n).K 1, affineHeightImpl ((S.d n).σ ∘ x) = ht x := by
  obtain ⟨_, E, h, -⟩ := S.fin ∅
  exact h.mono fun n a x => (ValuationHeightToolkit.affineHeightEqLogHeight_2 (E n) ((S.d n).σ.codRestrict (E n).F a.1 ∘ x)).trans (divEqDivIffNeEq _ x)
theorem subfieldIdentity_2 [Fintype τ] {t : τ → S.AlgebraicClosureMvPolynomialCarrier} (h : ∀ᶠ n in filterInProof_6, affineHeightImpl (S.comapIffValuation_3 n t) ≤ (S.d n).τ) :
    ∃ (c : S.AlgebraicClosureMvPolynomialCarrier) (y : τ → S.subfieldInProof_5), t = c • S.subfieldInProof_5.subtype ∘ y := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact ⟨0, 0, (zero_smul _ _).symm⟩
  obtain ⟨i, i0⟩ := Function.ne_iff.1 t0
  have k : AffineHeightInlIdentityCondition (fun n => (S.d n).D) (fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) fun i => (t i : Q) :=
    ⟨1, (h.and S.powGt_23).mono fun n a => by
      rw [Nat.cast_one, one_mul, pow_one]
      exact a.1.trans ((le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (S.d n).one.2) (by positivity))).trans
        (le_mul_of_one_le_left (zero_le_one.trans a.2.2) (Nat.one_le_cast.2 a.2.1)))⟩
  exact ⟨t i, fun l => ⟨t l / t i, Subfield.mem_comap.2 (by rw [map_div₀]; exact (iffSubfieldSubsetClosure S.powGt_23).2 (k.evalLePow S.powGt_23 l i))⟩,
    _root_.funext fun l => (mul_div_cancel₀ _ i0).symm⟩
theorem subMembershipLtMul (j : ℤ) : ∀ᶠ n in filterInProof_6, S.subMembership n j < 3 * (S.d n).J := (S.subMembershipIdentity_8 j 1).mono fun n h => by omega
theorem subMembershipEqAdd_6 (n j : ℕ) : S.subMembership n j = S.j₀ n + j := by simp only [subMembership]; omega
theorem subMembershipEqInl {j : ℤ} {z : ContainsSpecialLinearCardCondition_6 → S.AlgebraicClosureMvPolynomialCarrier} (h : z ∈ S.Y j) : ∀ᶠ n in filterInProof_6, ∃ x ∈ (S.d n).C.X (S.subMembership n j),
    S.comapIffValuation_3 n (z ∘ .inr) = (S.d n).σ ∘ x ∧ S.comapIffValuation_3 n (z ∘ .inl) = fun i => eval (S.comapIffValuation_3 n (z ∘ .inr)) (S.ι n j i) :=
  h.mono fun n ⟨x, a, b⟩ => by
    have k : S.comapIffValuation_3 n (z ∘ .inr) = (S.d n).σ ∘ x := _root_.funext fun i => congrFun b (.inr i)
    exact ⟨x, a, k, k ▸ _root_.funext fun i => congrFun b (.inl i)⟩
theorem comapEqValuation (j : ℤ) (H : ℕ → addSubmonoidInProof AlgebraicClosureCarrier 1) (h : ∀ᶠ n in filterInProof_6, H n ≠ 0 ∧ ∃ e ≤ n * (S.d n).D, (H n).IsHomogeneous e) :
    ∃ z ∈ S.Y j, ∀ᶠ n in filterInProof_6, eval (S.comapIffValuation_3 n (z ∘ .inr)) (H n) ≠ 0 := by
  obtain ⟨x, hx⟩ := existsEpsilonMono_2 (p := fun n (x : MvPolynomialCarrier (S.d n).K 1) => x ∈ (S.d n).C.X (S.subMembership n j) ∧
      eval ((S.d n).σ ∘ x) (H n) ≠ 0) (by
    filter_upwards [h, S.subMembershipLtMul j, cLeI 1] with n ⟨a, e, b, c⟩ l n1
    by_contra z
    refine a (gEqZero.1 ((evalEqMonomial (S.d n).σ).2 ((S.d n).C.gen _ l.le).1) _ e c (b.trans (Nat.mul_le_mul_left _
      ((Nat.le_mul_of_pos_left _ finrank_pos).trans (Nat.le_self_pow (by omega) _)))) ?_)
    rintro _ ⟨x, u, rfl⟩
    exact by_contra fun v => z ⟨x, u, v⟩)
  obtain ⟨z, hz⟩ := S.existsMonoEvalIdentity fun n => Sum.elim (fun i => eval (x n) (((S.d n).C.C (S.subMembership n j)).ι i)) (x n)
  refine ⟨z, (hx.and hz).mono fun n a => ⟨x n, a.1.1, a.2.trans (_root_.funext fun i => ?_)⟩, (hx.and hz).mono fun n a => ?_⟩
  · cases i
    exacts [(evalEqAeval _ _ _).symm, rfl]
  · rw [show S.comapIffValuation_3 n (z ∘ .inr) = (S.d n).σ ∘ x n from _root_.funext fun i => congrFun a.2 (.inr i)]
    exact a.1.2
theorem denseInProof_3 (aevalDistinct_2 : SpanAdjoinCondition) (u : S.TendstoAtTopCondition_2) : SubmoduleCondition_10 (S.Y 0) := fun G g => by
  obtain ⟨z, a, b⟩ := S.comapEqValuation 0 (fun n => bind₁ (S.ι n 0) (S.comapIffValuation_2 n G)) (by
    filter_upwards [S.valueNeZero_223 g.1, u.eventually_gt_atTop G.totalDegree, S.subMembershipLtMul 0, cLeI G.totalDegree] with n a b c d
    obtain ⟨k1Impl, k2Impl⟩ := SubfieldWittVectorCondition.totalDegreeEqM (S.isHomogeneousInProof_8 g.2 n) a
    have p := S.degreeOfEqMinpoly n 0
    refine ⟨fun z => b.not_ge ?_, _, (mul_comm _ _).le.trans (Nat.mul_le_mul d ((S.d n).C.le _ c.le)),
      (S.isHomogeneousInProof_8 g.2 n).aeval _ p.hom.1⟩
    rw [← k2Impl, ← p.hom.2.totalDegree p.prime.ne_zero]
    exact totalDegree_le_of_dvd_of_isDomain (((aevalDistinct_2 _ _ _ _ p).1 _ k1Impl).1 z) a)
  refine ⟨z, a, fun e => ((S.evalIff_58.1 e).and ((S.subMembershipEqInl a).and b)).exists.elim fun n ⟨x, ⟨_, _, _, y⟩, w⟩ => w ?_⟩
  rw [evalIdentity_8, ← y, x]
theorem evalNeZero_18 (j : ℤ) (G : addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 1) (g : SubfieldWittVectorCondition G) : ∃ z ∈ S.Y j, eval (z ∘ .inr) G ≠ 0 := by
  obtain ⟨z, a, b⟩ := S.comapEqValuation j (fun n => S.comapIffValuation_2 n G) (((S.valueNeZero_223 g.1).and (cLeI G.totalDegree)).mono fun n a =>
    ⟨a.1, _, a.2.trans (Nat.le_mul_of_pos_right _ (S.d n).logBound_2), S.isHomogeneousInProof_8 g.2 n⟩)
  exact ⟨z, a, fun e => ((S.evalIff_58.1 e).and b).exists.elim fun n x => x.2 x.1⟩

theorem evalIffAeval (j : ℤ) {b : ℕ} (h : ∀ᶠ n in filterInProof_6, S.m n j ≤ b) : ∃ (m : ℕ) (ι : Fin 3 → addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 1) (q : addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 2),
    (m ≤ b ∧ PrImpl m ι q) ∧ (∀ᶠ n in filterInProof_6, ∀ i, S.comapIffValuation_2 n (ι i) = S.ι n j i) ∧
      ∀ᶠ n in filterInProof_6, S.comapIffValuation_2 n q = map (S.d n).σ ((S.d n).C.C (S.subMembership n j)).q := by
  obtain ⟨m, submoduleInProof_8, hm⟩ := constEqC h
  choose ι hι using fun i => S.existsFinAnd (fun n => ((S.d n).C.C (S.subMembership n j)).ι i)
    (h.mono fun n a => (((S.d n).C.C _).hom.1 i).totalDegree_le.trans a)
  obtain ⟨q, hq⟩ := S.existsFinAnd (fun n => ((S.d n).C.C (S.subMembership n j)).q)
    (h.mono fun n a => ((S.d n).C.C _).hom.2.totalDegree_le.trans a)
  replace hι : ∀ᶠ n in filterInProof_6, ∀ i, S.comapIffValuation_2 n (ι i) = S.ι n j i := eventually_all.2 hι
  refine ⟨m, ι, q, ⟨submoduleInProof_8, ⟨fun i => S.isHomogeneousInProof_56 ((hι.and hm).mono fun n a => ?_), S.isHomogeneousInProof_56 ((hq.and hm).mono fun n a => ?_)⟩,
    fun t z => by_contra fun t0 => ?_, primeInProof_29 (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) (primeIffFilter.2 (hq.mono fun n a => ?_)), S.iffMapInjectiveAlgebraMap.2 ?_⟩,
    hι, hq⟩
  · rw [a.1, ← a.2]; exact (S.degreeOfEqMinpoly n j).hom.1 i
  · rw [a.1, ← a.2]; exact (S.degreeOfEqMinpoly n j).hom.2
  · obtain ⟨n, a, c, d⟩ := ((S.yMembership_8 t0).and (hι.and (eventually_all.2 fun i => S.evalIff_58.1 (z i)))).exists
    exact a ((S.degreeOfEqMinpoly n j).nz _ fun i => by rw [← c]; exact d i)
  · change Prime (S.comapIffValuation_2 n q)
    rw [a]; exact (S.degreeOfEqMinpoly n j).prime
  · filter_upwards [hι, hq, S.bindIdentity ι q] with n a c d
    rw [d, _root_.funext a, c, (S.degreeOfEqMinpoly n j).on, comapIffValuation_2, map_zero, aevalIdentityEqZero_6]

theorem existsMatrixTrace (j : ℤ) : ∃ (φ φ' : FunctionFieldHeights.EncPrimrecCondition S.AlgebraicClosureMvPolynomialCarrier 1) (r : S.AlgebraicClosureMvPolynomialCarrier), (∀ i, subalgebraInProof S.subfieldInProof_5 (φ'.F i)) ∧ (φ'.F = fun i => C r * φ.F i) ∧
    ∀ᶠ n in filterInProof_6, ∀ i, S.comapIffValuation_2 n (φ.F i) = map (S.d n).σ (((S.d n).C.φ (S.subMembership n j)).F i) := by
  have st := (S.subMembershipLtMul j).mono fun n => (S.d n).C.step _
  obtain ⟨e, -, he⟩ := constEqC (st.mono fun n a => a.2.1)
  have e0 : 0 < e := (st.and he).exists.elim fun n a => a.2 ▸ Nat.pos_of_mul_pos_right
    (a.1.1 ▸ Nat.mul_pos (zero_lt_two.trans_le S.two) (S.degreeOfEqMinpoly n j).aIdentity)
  obtain ⟨φ, -, hφ⟩ := S.existsMonoTotalDegreeLe e0 he fun n => (S.d n).C.φ (S.subMembership n j)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : EncPrimrecCondition S.AlgebraicClosureMvPolynomialCarrier 1 φ.d, ψ.F = φ.F :=
    ⟨⟨φ.F, φ.hom, fun x h => by_contra fun x0 => φ.valueNeZero_29 x0 (_root_.funext h)⟩, rfl⟩
  have g : GeneralPositionImpl (2 * φ.d) ((· ∘ Sum.inr) '' S.Y j : Set (MvPolynomialCarrier S.AlgebraicClosureMvPolynomialCarrier 1)) := gEqZero.2 fun G m a _ c => by_contra fun z =>
    (S.evalNeZero_18 j G (SubfieldWittVectorCondition.totalDegreeEqM a z).1).elim fun y w => w.2 (c _ ⟨y, w.1, rfl⟩)
  obtain ⟨f₁, r, tendstoGtAtTop, hr⟩ := ψ.sizeBound S.subfieldInProof_5.subtype (X := {x | ∃ (c : S.AlgebraicClosureMvPolynomialCarrier) (y : MvPolynomialCarrier S.subfieldInProof_5 1),
      ψ.arithmeticActionImpl (S.subfieldInProof_5.subtype ∘ x) = c • S.subfieldInProof_5.subtype ∘ y}) ((evalEqMonomial S.subfieldInProof_5.subtype).1 (g.smul (by
    rintro _ ⟨z, hz, rfl⟩
    have k : ∀ᶠ n in filterInProof_6, S.comapIffValuation_3 n (z ∘ .inr) ≠ 0 ∧ affineHeightImpl (S.comapIffValuation_3 n (z ∘ .inr)) ≤ (S.d n).τ ∧
        affineHeightImpl (S.comapIffValuation_3 n fun i => eval (z ∘ .inr) (φ.F i)) ≤ (S.d n).τ := by
      filter_upwards [S.subMembershipEqInl hz, S.subMembershipLtMul j, st, S.affineHeightIdentity_13, S.evalIdentity_218 hφ (z ∘ .inr)] with n ⟨x, a1, a2, _⟩ a3 a4Impl ackBound_2 ackBound_3
      obtain ⟨c, c0, hc⟩ := a4Impl.2.2.1 x a1
      have lo := (S.d n).low _ a3.le x a1
      rw [ackBound_3, a2]
      refine ⟨fun w => lo.1 (_root_.funext fun i => (map_eq_zero _).1 (congrFun w i)), (ackBound_2 x).trans_le lo.2, ?_⟩
      exact ((congrArg affineHeightImpl (EncPrimrecCondition.wittVectorEqArithmeticAction _ (S.d n).σ x)).trans ((ackBound_2 _).trans (logHeightSmulEqLogHeightLogHeightEq _ c0).symm)).trans_le
        ((S.d n).low _ a3 _ hc).2
    obtain ⟨c, y, e1⟩ := S.subfieldIdentity_2 (k.mono fun _ a => a.2.1)
    obtain ⟨c', y', e2⟩ := S.subfieldIdentity_2 (k.mono fun _ a => a.2.2)
    have c0 : c ≠ 0 := fun w => (k.and (cardInProof_23 (K := AlgebraicClosureCarrier))).exists.elim fun n a => a.1.1 (by
      rw [e1, w, zero_smul]; exact _root_.funext fun _ => a.2)
    have e3Impl : S.subfieldInProof_5.subtype ∘ y = c⁻¹ • (z ∘ .inr) := by rw [e1, inv_smul_smul₀ c0]
    rw [← hψ] at e2
    exact ⟨c⁻¹, inv_ne_zero c0, y, ⟨c⁻¹ ^ φ.d * c', y', by rw [e3Impl, EncPrimrecCondition.actIdentity, mul_smul, ← e2]; rfl⟩, e3Impl⟩))) fun _ h => h
  rw [hψ] at hr
  exact ⟨φ, ⟨fun i => C r * φ.F i, φ.d, φ.d_pos, fun i => (φ.hom i).C_mul r, fun y h => φ.hYEqZero y fun i =>
    (mul_eq_zero.1 (by simpa only [map_mul, eval_C] using h i)).resolve_left tendstoGtAtTop⟩, r,
    fun i α => by change (C r * φ.F i).coeff α ∈ _; rw [← hr, coeff_map]; exact Subtype.mem _, rfl, hφ⟩

variable {S} {f : FunctionFieldHeights.EncPrimrecCondition S.AlgebraicClosureMvPolynomialCarrier 2} (hf : S.SubMembershipInlIdentityCondition f)
include hf
theorem SubMembershipInlIdentityCondition.polynomialIdentity_2 (j : ℕ) {ι ι' : Fin 3 → addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 1} {m : ℕ} (hm : ∀ i, (ι' i).IsHomogeneous m)
    (h : ∀ᶠ n in filterInProof_6, ∀ i, S.comapIffValuation_2 n (ι i) = S.ι n j i) (h' : ∀ᶠ n in filterInProof_6, ∀ i, S.comapIffValuation_2 n (ι' i) = S.ι n (j + 1 : ℕ) i) :
    ∃ φ : FunctionFieldHeights.EncPrimrecCondition S.AlgebraicClosureMvPolynomialCarrier 1, (∀ i, subalgebraInProof S.subfieldInProof_5 (φ.F i)) ∧ ∃ c : S.AlgebraicClosureMvPolynomialCarrier, ∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i) := by
  obtain ⟨φ, φ', r, a1, a2, a3⟩ := S.existsMatrixTrace j
  obtain ⟨c, hc⟩ := existsEpsilonMono_2 ((S.subMembershipLtMul j).mono fun n a => ((S.d n).C.step _ a).2.2.2)
  obtain ⟨γ, hγ⟩ := S.existsMonoEvalIdentity fun n (_ : Unit) => c n
  refine ⟨φ', a1, r ^ m * γ (), fun i => ?_⟩
  have k : bind₁ φ.F (ι' i) = C (γ ()) * bind₁ ι (f.F i) := S.iffMapInjectiveAlgebraMap.2 (by
    filter_upwards [h, h', a3, hc, hγ, hf.2, S.bindIdentity φ.F (ι' i), S.mulEqVecMulVec (C (γ ())) (bind₁ ι (f.F i)),
      S.mvPolynomialIdentity_165 (τ := Fin (1 + 1)) (γ ()), S.bindIdentity ι (f.F i)] with n b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow phiInProof phiInProof_2 aclInProof reindexFromBlocks hMulEqMulLeMul_2
    have := congrArg (map (S.d n).σ) (b4Impl i)
    rw [map_mul, map_bind₁, map_bind₁, map_C] at this
    rw [phiInProof_2, aclInProof, reindexFromBlocks, hMulEqMulLeMul_2, _root_.funext b1Impl, b2Impl, _root_.funext b3Impl, phiInProof, show residueEqZero (γ () : Q) n = (S.d n).σ (c n) from congrFun pointSubmoduleLePow (),
      SequenceOfBlowups_2.ι, show S.subMembership n (j + 1 : ℕ) = S.subMembership n j + 1 by rw [subMembershipEqAdd_6, subMembershipEqAdd_6, add_assoc]]
    exact this)
  rw [FunctionFieldHeights.EncPrimrecCondition.pull, a2, map_mul, map_pow, mul_assoc, ← k]
  exact FunctionFieldHeights.mvPolynomialIdentity_14 (hm i) (C r) φ.F
theorem SubMembershipInlIdentityCondition.evalInProof_2 {l : ℕ} {Z : Finset (addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 2)} (analyticAtInProof : 0 < l) (ne : Z.Nonempty) (isHomogeneousIdentity : ∀ G ∈ Z, SubfieldWittVectorCondition G)
    (inv : ∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).eNNRealIdentity y) G = 0) : ∀ᶠ n in filterInProof_6, ∀ x,
      (∀ G ∈ Z, eval x (S.comapIffValuation_2 n G) = 0) → PushLamCondition (S.d n).f (S.d n).σ n x := by
  classical
  obtain ⟨G₀, g0Impl⟩ := ne
  obtain ⟨H, h1, h2⟩ : ∃ H, SubfieldWittVectorCondition H ∧ ∀ r ∈ Finset.range l, (f.pow r).pull G₀ ∣ H :=
    ⟨_, Finset.prod_induction (fun r => (f.pow r).pull G₀) SubfieldWittVectorCondition (fun _ _ => SubfieldWittVectorCondition.mul)
      (SubfieldWittVectorCondition.totalDegreeEqM (isHomogeneous_one _ _) one_ne_zero).1 fun r _ => ((f.pow r).pullEqTotalDegree (isHomogeneousIdentity _ g0Impl)).1,
      fun r => Finset.dvd_prod_of_mem _⟩
  have ap : ∀ (y : Fin 3 → S.AlgebraicClosureMvPolynomialCarrier) G, eval y ((f.pow l).pull G) = eval ((f.pow l).eNNRealIdentity y) G := fun y G => (f.pow l).aevalIdentity_22 y G
  filter_upwards [S.valueNeZero_223 h1.1, cLeI H.totalDegree, (eventually_all_finset Z).2 fun G _ => hf.pull l G,
    (eventually_all_finset _).2 fun r (_ : r ∈ Finset.range l) => hf.pull r G₀,
    (eventually_all_finset _).2 fun r s => filterIff_19.1 (_root_.map_dvd (map (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q)) (h2 r s)),
    (eventually_all_finset Z).2 fun G s => S.transitionMapImpl (Z := Z) (A := (f.pow l).pull G) fun y h => (ap y G).trans ((inv y).1 h G s),
    (eventually_all_finset Z).2 fun G s => S.transitionMapImpl (Z := Z.image (f.pow l).pull) (A := G) fun y h =>
      (inv y).2 (fun G' s' => (ap y G').symm.trans (h _ (Finset.mem_image_of_mem _ s'))) G s] with n b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow phiInProof phiInProof_2 x hx g
  refine g ⟨_, _, b1Impl, S.isHomogeneousInProof_8 h1.2 n, b2Impl, fun y ⟨_, a, b, c, e⟩ nz => nz ?_⟩
  obtain ⟨r, r1, r2⟩ := existsSuccMulSucc (Z := fun y => ∀ G ∈ Z, eval y (S.comapIffValuation_2 n G) = 0) analyticAtInProof
    (fun y => ⟨fun h G s => (b3Impl G s y).symm.trans (phiInProof G s y h), fun h G s => phiInProof_2 G s y
      (Finset.forall_mem_image.2 fun G' s' => (b3Impl G' s' y).trans (h G' s'))⟩)
    (fun c y h G s => by rw [mvPolynomialIdentity_13 (S.isHomogeneousInProof_8 (isHomogeneousIdentity G s).2 n), h G s, mul_zero])
    (fun c y => ⟨c ^ δ, _root_.funext fun i => by
      have := mvPolynomialIdentity_13 (((S.d n).f.hom i).map (S.d n).σ) c y
      rw [eval_map, eval_map] at this
      exact this⟩) hx e
  exact zero_dvd_iff.1 (((b4Impl r (Finset.mem_range.2 r1) y).trans (r2 _ g0Impl)).symm.dvd.trans
    (_root_.map_dvd (eval y) (pointSubmoduleLePow r (Finset.mem_range.2 r1))))
theorem SubMembershipInlIdentityCondition.ackMembership (j : ℤ) {ι : Fin 3 → addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 1} (h : ∀ᶠ n in filterInProof_6, ∀ i, S.comapIffValuation_2 n (ι i) = S.ι n j i) : One f ι := by
  intro l Z analyticAtInProof ne isHomogeneousIdentity inv t t' t0 z
  rcases eq_or_ne t' 0 with rfl | t1
  · exact ⟨0, (zero_smul _ _).symm⟩
  have k : ∀ t : Fin 2 → S.AlgebraicClosureMvPolynomialCarrier, (∀ G ∈ Z, eval (fun i => eval t (ι i)) G = 0) → ∀ᶠ n in filterInProof_6,
      PushLamCondition (S.d n).f (S.d n).σ n (((S.d n).C.C (S.subMembership n j)).mvPolynomialEqAeval (S.comapIffValuation_3 n t)) := fun t z => by
    filter_upwards [hf.evalInProof_2 analyticAtInProof ne isHomogeneousIdentity inv, S.evalIdentity_218 h t, (eventually_all_finset Z).2 fun G s => S.evalIff_58.1 (z G s)] with n a b c
    rw [b] at c
    rw [← S.wittVectorIdentity]
    exact a _ c
  refine S.existsNeIffRoot t0 ?_
  filter_upwards [S.subMembershipLtMul j, S.yMembership_8 t0, S.yMembership_8 t1, k t fun G s => (z G s).1, k t' fun G s => (z G s).2] with n a b c d e
  exact (S.d n).C.one _ a.le _ _ b c d e
end SequenceOfBlowups_2

theorem aevalDistinctDense : AevalConditionCondition := fun aevalDistinct_2 fx δ S f hf => by
  refine ⟨S.denseInProof_3 aevalDistinct_2, fun u => ?_⟩
  obtain ⟨b, hb⟩ := not_forall.1 (mt tendsto_atTop.2 u)
  choose m ι q a1 a2 a3 using fun j : ℕ => S.evalIffAeval j (b := δ * b) (((S.subInProof j).and (filterInProof_14 hb)).mono fun n a => by
    have := (not_le.1 a.2).le
    rw [SequenceOfBlowups_2.m, show S.subMembership n 0 = S.j₀ n from S.subMembershipEqAdd_6 n 0] at this
    rw [SequenceOfBlowups_2.m, S.subMembershipEqAdd_6]
    exact a.1.2.2.trans (Nat.mul_le_mul_left _ this))
  choose φ b1Impl b2Impl using fun j => hf.polynomialIdentity_2 j (a1 (j + 1)).2.hom.1 (a2 j) (a2 (j + 1))
  refine ⟨δ * b, m, ι, q, φ, ⟨a1, fun j => (b2Impl j).imp fun c e i => (e i).trans
    (congrArg (fun A => C c * bind₁ (ι j) A) (map_id _).symm)⟩, b1Impl, fun i j d => ?_, fun j => hf.ackMembership j (a2 j),
    fun j => ⟨fun z hz => S.yIdentity_64 ?_, S.evalNeZero_18 j⟩, fun j => fx δ S f hf j⟩
  · obtain ⟨n, c1, ⟨c2, c3Impl⟩, ofNatCond, ofNatCond_2⟩ := ((filterIff_19.1 (_root_.map_dvd (map (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q)) d)).and
      (((a3 i).and (a3 j)).and ((S.subMembershipLtMul i).and (S.subMembershipLtMul j)))).exists
    have := (S.d n).C.ne _ ofNatCond.le _ ofNatCond_2.le (aDvdB_2 (S.d n).σ (by rw [← c2, ← c3Impl]; exact c1))
    rw [S.subMembershipEqAdd_6, S.subMembershipEqAdd_6] at this
    omega
  · filter_upwards [S.subMembershipEqInl hz, S.evalIdentity_218 (a2 j) (z ∘ .inr)] with n ⟨_, _, _, x⟩ y using x.trans y.symm

end
end ProjectiveDynamics.CurveOrbitUltraproduct
