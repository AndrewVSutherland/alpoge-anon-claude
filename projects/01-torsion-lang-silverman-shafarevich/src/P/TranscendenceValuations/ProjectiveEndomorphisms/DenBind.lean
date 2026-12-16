import P.TranscendenceValuations.ProjectiveEndomorphisms.DenTotalDegree
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.K
open MvPolynomial Module
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open ValuationHeightToolkit.D
variable {N : ℕ} {ι κ Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] {E : IntermediateField ℚ AlgebraicClosureCarrier}
def subringMvPolynomial_6 (E : IntermediateField ℚ AlgebraicClosureCarrier) (ι : Type) : Subring (MvPolynomial ι AlgebraicClosureCarrier) where
  carrier := {A | subringMvPolynomial_3 E A}
  zero_mem' := fun _ => zero_mem E
  one_mem' := fun m => by classical rw [coeff_one]; split_ifs; exacts [one_mem E, zero_mem E]
  add_mem' := fun h k m => add_mem (h m) (k m)
  neg_mem' := fun h m => neg_mem (h m)
  mul_mem' := fun h k m => by classical rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (h _) (k _)
theorem coeffCExactsMem {c : AlgebraicClosureCarrier} (h : c ∈ E) : C c ∈ subringMvPolynomial_6 E ι := fun m => by
  classical rw [coeff_C]; split_ifs; exacts [h, zero_mem E]
theorem coeffMonomialExactsMem (i : ι) : X i ∈ subringMvPolynomial_6 E ι := fun m => by
  classical rw [X, coeff_monomial]; split_ifs; exacts [one_mem E, zero_mem E]
theorem bindInProof_2 {u : ι → MvPolynomial κ AlgebraicClosureCarrier} {q : MvPolynomial ι AlgebraicClosureCarrier} (h : subringMvPolynomial_3 E q) (k : ∀ i, subringMvPolynomial_3 E (u i)) :
    subringMvPolynomial_3 E (bind₁ u q) := by
  rw [bind₁, aeval_def, eval₂_eq]
  exact sum_mem (S := subringMvPolynomial_6 E κ) fun m _ => mul_mem (coeffCExactsMem (h m)) (prod_mem fun i _ => pow_mem (k i) _)
theorem evalMemE {q : MvPolynomial ι AlgebraicClosureCarrier} (h : subringMvPolynomial_3 E q) {a : ι → AlgebraicClosureCarrier} (k : ∀ i, a i ∈ E) : eval a q ∈ E := by
  rw [eval_eq]; exact sum_mem fun m _ => mul_mem (h m) (prod_mem fun i _ => pow_mem (k i) _)
theorem supportBound_16 {u : ι → MvPolynomial κ AlgebraicClosureCarrier} {δ : ℕ} (h : ∀ i, (u i).totalDegree ≤ δ) (c : AlgebraicClosureCarrier) (m : ι →₀ ℕ) :
    (C c * ∏ i ∈ m.support, u i ^ m i).totalDegree ≤ (∑ i ∈ m.support, m i) * δ := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finset.sum_mul]
  exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i)))
theorem bindLeTotalDegree_4 {u : ι → MvPolynomial κ AlgebraicClosureCarrier} {δ : ℕ} (h : ∀ i, (u i).totalDegree ≤ δ) (q : MvPolynomial ι AlgebraicClosureCarrier) :
    (bind₁ u q).totalDegree ≤ q.totalDegree * δ := by
  rw [bind₁, aeval_def, eval₂_eq]
  exact totalDegree_finsetSum_le fun m hm => (supportBound_16 h _ m).trans (Nat.mul_le_mul_right _ (le_totalDegree hm))
theorem valuationEqAeval (u : ι → MvPolynomial κ AlgebraicClosureCarrier) (w : MvPolynomial κ AlgebraicClosureCarrier) (q : MvPolynomial ι AlgebraicClosureCarrier) {t δ : ℕ}
    (hq : q.totalDegree ≤ t) (hu : ∀ i, (u i).totalDegree ≤ δ) (hw : w.totalDegree ≤ δ) : ∃ p : MvPolynomial κ AlgebraicClosureCarrier,
    p.totalDegree ≤ t * δ ∧ (∀ E, subringMvPolynomial_3 E q → (∀ i, subringMvPolynomial_3 E (u i)) → subringMvPolynomial_3 E w → subringMvPolynomial_3 E p) ∧ ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω]
      (y : κ → Ω), aeval y w ≠ 0 → aeval y p = aeval y w ^ t * aeval (fun i => aeval y (u i) / aeval y w) q := by
  have h : ∀ m ∈ q.support, ∑ i ∈ m.support, m i ≤ t := fun m hm => (le_totalDegree hm).trans hq
  refine ⟨∑ m ∈ q.support, C (q.coeff m) * (∏ i ∈ m.support, u i ^ m i) * w ^ (t - ∑ i ∈ m.support, m i),
    totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ((add_le_add (supportBound_16 hu _ m)
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hw))).trans_eq ?_), fun E a b c => sum_mem (S := subringMvPolynomial_6 E κ)
      fun m _ => mul_mem (mul_mem (coeffCExactsMem (a m)) (prod_mem fun i _ => pow_mem (b i) _)) (pow_mem c _), fun Ω _ _ y hy => ?_⟩
  · rw [← add_mul, Nat.add_sub_cancel' (h m hm)]
  · rw [aeval_def (p := q), eval₂_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (h m hm)
    simp only [map_mul, map_prod, map_pow, aeval_C, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      Nat.add_sub_cancel_left, pow_add]
    field_simp
def detIsHomogeneous (Φ : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (i : Fin (N + 1)) : colIdentityMemValuationSubring N := bind₁ (mvPolynomialIsHomogeneous_2 X) (Φ.F i)
theorem evalIdentity_41 (Φ : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (i) (a : Fin N → Ω) : aeval a (detIsHomogeneous Φ i) = Φ.eNNRealIdentity (mvPolynomialIsHomogeneous_2 a) i := by
  rw [detIsHomogeneous, aeval_bind₁, show (fun i => aeval a (mvPolynomialIsHomogeneous_2 (X : Fin N → colIdentityMemValuationSubring N) i)) = mvPolynomialIsHomogeneous_2 a from
    funext fun i => by cases i using Fin.cases <;> simp [mvPolynomialIsHomogeneous_2]]
  rfl
theorem aevalLeP (Φ : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (i) : (detIsHomogeneous Φ i).totalDegree ≤ Φ.d :=
  (bindLeTotalDegree_4 (δ := 1) (fun i => by cases i using Fin.cases <;> simp [mvPolynomialIsHomogeneous_2]) _).trans (by simpa using (Φ.hom i).totalDegree_le)
theorem bindExacts {Φ : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N} (h : ∀ i, subringMvPolynomial_3 E (Φ.F i)) (i) : subringMvPolynomial_3 E (detIsHomogeneous Φ i) := bindInProof_2 (h i) fun i => by
  cases i using Fin.cases
  exacts [one_mem (subringMvPolynomial_6 E _), coeffMonomialExactsMem _]
theorem denNeAeval_2 (Φ : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (q : colIdentityMemValuationSubring N) {t : ℕ} (hq : q.totalDegree ≤ t) : ∃ p : colIdentityMemValuationSubring N, p.totalDegree ≤ t * Φ.d ∧
    (∀ E, subringMvPolynomial_3 E q → (∀ i, subringMvPolynomial_3 E (Φ.F i)) → subringMvPolynomial_3 E p) ∧ ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (y : Fin N → Ω), den Φ y ≠ 0 →
      aeval y p = den Φ y ^ t * aeval (arithmeticActionImpl Φ y) q := by
  obtain ⟨p, a, b, c⟩ := valuationEqAeval (fun l => detIsHomogeneous Φ l.succ) (detIsHomogeneous Φ 0) q hq (fun _ => aevalLeP _ _) (aevalLeP _ _)
  simp only [evalIdentity_41] at c
  exact ⟨p, a, fun E h k => b E h (fun _ => bindExacts k _) (bindExacts k _), c⟩
theorem renameLeMul {d : ℕ} {A B : colIdentityMemValuationSubring N} (a : A.totalDegree ≤ d) (b : B.totalDegree ≤ d) (e e' : Fin N → ι) :
    (rename e A * rename e' B).totalDegree ≤ 2 * d :=
  (totalDegree_mul _ _).trans (by have := totalDegree_rename_le e A; have := totalDegree_rename_le e' B; omega)
theorem denNeAeval {Φ Φ' : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N} (h : Φ'.d = Φ.d) (q : BinaryPolynomialImpl N) : ∃ p : BinaryPolynomialImpl N, p.totalDegree ≤ q.totalDegree * (2 * Φ.d) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (x y : Fin N → Ω), den Φ x ≠ 0 → den Φ' y ≠ 0 →
      (aeval (Sum.elim x y) p = 0 ↔ aeval (Sum.elim (arithmeticActionImpl Φ x) (arithmeticActionImpl Φ' y)) q = 0) := by
  have d := fun i j => renameLeMul (aevalLeP Φ i) ((aevalLeP Φ' j).trans h.le) Sum.inl Sum.inr
  obtain ⟨p, a, -, c⟩ := valuationEqAeval (Sum.elim (fun l => rename Sum.inl (detIsHomogeneous Φ l.succ) * rename Sum.inr (detIsHomogeneous Φ' 0))
    fun l => rename Sum.inl (detIsHomogeneous Φ 0) * rename Sum.inr (detIsHomogeneous Φ' l.succ)) _ q le_rfl (by rintro (l | l) <;> exact d _ _) (d 0 0)
  refine ⟨p, a, fun Ω _ _ x y hx hy => ?_⟩
  have e : ∀ i j, aeval (Sum.elim x y) (rename Sum.inl (detIsHomogeneous Φ i) * rename Sum.inr (detIsHomogeneous Φ' j) : BinaryPolynomialImpl N) =
      Φ.eNNRealIdentity (mvPolynomialIsHomogeneous_2 x) i * Φ'.eNNRealIdentity (mvPolynomialIsHomogeneous_2 y) j := fun i j => by simp [aeval_rename, evalIdentity_41]
  have h0 := (e 0 0).trans_ne (mul_ne_zero hx hy)
  rw [c Ω _ h0, mul_eq_zero, or_iff_right (pow_ne_zero _ h0)]
  refine Eq.congr_left (congrArg (aeval · q) (funext ?_))
  rintro (l | l)
  · rw [Sum.elim_inl, e, e]; exact mul_div_mul_right _ _ hy
  · rw [Sum.elim_inr, e, e]; exact mul_div_mul_left _ _ hx
theorem denIdentity_21 {Φ : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N} (g : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) {a : Fin N → Ω} (h : den Φ a ≠ 0) :
    den (Φ.pullDPos g) a = den Φ a ^ g.d * den g (arithmeticActionImpl Φ a) ∧ arithmeticActionImpl (Φ.pullDPos g) a = arithmeticActionImpl g (arithmeticActionImpl Φ a) := by
  have e : Φ.eNNRealIdentity (mvPolynomialIsHomogeneous_2 a) = den Φ a • mvPolynomialIsHomogeneous_2 (arithmeticActionImpl Φ a) := funext fun i => by
    cases i using Fin.cases
    · exact (mul_one _).symm
    · exact (mul_div_cancel₀ _ h).symm
  have k : ∀ i, (Φ.pullDPos g).eNNRealIdentity (mvPolynomialIsHomogeneous_2 a) i = den Φ a ^ g.d * g.eNNRealIdentity (mvPolynomialIsHomogeneous_2 (arithmeticActionImpl Φ a)) i := fun i =>
    (Φ.aevalIdentity_22 _ _).trans (by rw [e]; exact congrFun (g.powIdentity_11 _ _) i)
  exact ⟨k 0, funext fun l => by rw [arithmeticActionImpl, den, k, k]; exact mul_div_mul_left _ _ (pow_ne_zero _ h)⟩
variable {f : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N} {j n : ℕ}
def valuationBound_10 (f : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (j n : ℕ) : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N := Nat.rec (.ackMembership _ _) (fun n Φ => Φ.pullDPos (f (j + n))) n
theorem addIdentity_466 (a : Fin N → Ω) (i n : ℕ) : fixedFieldMemIcc f j a (i + n) = fixedFieldMemIcc f (j + i) (fixedFieldMemIcc f j a i) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ arithmeticActionImpl (congrArg f (add_assoc j i n).symm) ih
theorem SubringLamCondition.le {a : Fin N → Ω} (h : SubringLamCondition f j n a) {i : ℕ} (k : i ≤ n) : SubringLamCondition f j i a := fun t ht => h t (ht.trans_le k)
theorem SubringLamCondition.shift {a : Fin N → Ω} (h : SubringLamCondition f j n a) {i t : ℕ} (k : i + t ≤ n) : SubringLamCondition f (j + i) t (fixedFieldMemIcc f j a i) := fun s hs => by
  rw [← addIdentity_466, add_assoc]; exact h _ (by omega)
theorem SubringLamCondition.valuationBound_10 {a : Fin N → Ω} (h : SubringLamCondition f j n a) : den (valuationBound_10 f j n) a ≠ 0 ∧ arithmeticActionImpl (valuationBound_10 f j n) a = fixedFieldMemIcc f j a n := by
  induction n with
  | zero => simp [K.valuationBound_10, den, arithmeticActionImpl, fixedFieldMemIcc, FunctionFieldHeights.EncPrimrecCondition.ackMembership, FunctionFieldHeights.EncPrimrecCondition.eNNRealIdentity, mvPolynomialIsHomogeneous_2, funext_iff]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (h.le n.le_succ)
    obtain ⟨k1Impl, k2Impl⟩ := denIdentity_21 (f (j + n)) h1
    rw [h2] at k1Impl k2Impl
    exact ⟨k1Impl.trans_ne (mul_ne_zero (pow_ne_zero _ h1) (h n n.lt_succ_self)), k2Impl⟩
def derivationMvPolynomial (f : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (j n : ℕ) : colIdentityMemValuationSubring N := ∏ i ∈ Finset.range n, detIsHomogeneous (valuationBound_10 f j (i + 1)) 0
theorem aevalIff_35 {a : Fin N → Ω} : SubringLamCondition f j n a ↔ aeval a (derivationMvPolynomial f j n) ≠ 0 := by
  simp only [derivationMvPolynomial, map_prod, Finset.prod_ne_zero_iff, Finset.mem_range, evalIdentity_41]
  refine ⟨fun h i hi => (h.le hi).valuationBound_10.1, fun h i => ?_⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := SubringLamCondition.valuationBound_10 (n := i) fun t ht => ih t ht (ht.trans hi)
    have := (denIdentity_21 (f (j + i)) h1).1.symm.trans_ne (h i hi)
    rw [h2] at this
    exact right_ne_zero_of_mul this
theorem valuationBound_79 (h : ∀ i < n, ∀ l, subringMvPolynomial_3 E ((f (j + i)).F l)) : ∀ l, subringMvPolynomial_3 E ((valuationBound_10 f j n).F l) := by
  induction n with
  | zero => exact coeffMonomialExactsMem
  | succ n ih => exact fun l => bindInProof_2 (h n n.lt_succ_self l) (ih fun i hi => h i (by omega))
theorem prodMemBindExacts (h : ∀ i < n, ∀ l, subringMvPolynomial_3 E ((f (j + i)).F l)) : subringMvPolynomial_3 E (derivationMvPolynomial f j n) := prod_mem (S := subringMvPolynomial_6 E _) fun i hi =>
  bindExacts (valuationBound_79 fun t ht => h t (by have := Finset.mem_range.1 hi; omega)) 0
theorem valuationBoundIdentity_34 {f' : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N} (h : ∀ i < n, (f' (j + i)).d = (f (j + i)).d) : (valuationBound_10 f' j n).d = (valuationBound_10 f j n).d := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ (· * ·) (ih fun i hi => h i (by omega)) (h n n.lt_succ_self)
structure mvPowerSeries_3 (f : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (L W : ℕ) (U : ℝ) : Prop where
  two : 2 ≤ W
  one : 1 ≤ U
  nn : ∀ a : Fin N → AlgebraicClosureCarrier, 0 ≤ computableGt_8 a
  deg : ∀ j < L, W ≤ (f j).d ∧ (f j).d ≤ W ^ 2
  cr : ∀ j < L, ∀ a, den (f j) a ≠ 0 → W * computableGt_8 a ≤ computableGt_8 (arithmeticActionImpl (f j) a) + U
namespace mvPowerSeries_3
variable {L W : ℕ} {U : ℝ} (s : mvPowerSeries_3 f L W U) {a : Fin N → AlgebraicClosureCarrier}
include s
theorem powLeValuationBound (h : j + n ≤ L) : W ^ n ≤ (valuationBound_10 f j n).d ∧ (valuationBound_10 f j n).d ≤ W ^ (2 * n) := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨c, d⟩ := s.deg (j + n) (by omega)
    exact ⟨Nat.mul_le_mul a c, (Nat.mul_le_mul b d).trans_eq (by ring)⟩
theorem totalDegreeLePow_2 (h : j + n ≤ L) : (derivationMvPolynomial f j n).totalDegree ≤ W ^ (3 * n) := by
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ (W ^ (2 * n)) fun i hi => ?_).trans ?_)
  · have := Finset.mem_range.1 hi
    exact (aevalLeP _ _).trans ((s.powLeValuationBound (by omega)).2.trans (Nat.pow_le_pow_right (by have := s.two; omega) (by omega)))
  · rw [Finset.card_range, smul_eq_mul, show 3 * n = n + 2 * n by ring, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self s.two).le
theorem totalDegreeIffEval (t : ℕ) {V : ℝ} (h : j + (n + t) ≤ L) (k : SubringLamCondition f j (n + t) a) (e : computableGt_8 (fixedFieldMemIcc f j a (n + t)) ≤ W ^ t * V + U) :
    computableGt_8 (fixedFieldMemIcc f j a n) ≤ V + U := by
  induction t with
  | zero => simpa using e
  | succ t ih =>
    have w : (2 : ℝ) ≤ W := by exact_mod_cast s.two
    refine ih (by omega) (k.le (by omega)) (le_of_mul_le_mul_left ((s.cr _ (by omega) _ (k (n + t) (by omega))).trans
      ((add_le_add e le_rfl).trans ?_)) (by linarith))
    rw [pow_succ]; nlinarith [s.one]
theorem inlLeExp {V : ℝ} (v : 0 ≤ V) (h : j + n ≤ L) (k : SubringLamCondition f j n a) (e : computableGt_8 (fixedFieldMemIcc f j a n) ≤ V + U) {i : ℕ} (hi : i ≤ n) :
    computableGt_8 (fixedFieldMemIcc f j a i) ≤ V + U := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact s.totalDegreeIffEval t h k (e.trans (add_le_add (le_mul_of_one_le_left v
    (one_le_pow₀ (by exact_mod_cast one_le_two.trans s.two))) le_rfl))
theorem smImpl (h : j + n ≤ L) (k : SubringLamCondition f j n a) (e : computableGt_8 (fixedFieldMemIcc f j a n) ≤ U + U) : subringInProof_5 (valuationBound_10 f j n) (U + U) a :=
  ⟨k.valuationBound_10.1, s.inlLeExp (zero_le_one.trans s.one) h k e n.zero_le, k.valuationBound_10.2 ▸ e⟩
theorem matrixGtEval (h : j + n ≤ L) (k : SubringLamCondition f j n a) : matrixInProof_24 (valuationBound_10 f j n) U a :=
  ⟨k.valuationBound_10.1, k.valuationBound_10.2 ▸ s.inlLeExp (s.nn _) h k (by linarith [s.one]) n.zero_le⟩
end mvPowerSeries_3

end ProjectiveDynamics.K
