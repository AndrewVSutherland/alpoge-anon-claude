import P.TranscendenceValuations.ProjectiveEndomorphisms.HomogeneousSubmoduleSetHasMinimal
import P.TranscendenceValuations.ProjectiveEndomorphisms.DenTotalDegree
import P.TranscendenceValuations.ProjectiveLineMaps.UnfoldMatrix
import P.TranscendenceValuations.CurveOrbitPoints.POver
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.X
open MvPolynomial Module Finset
open NumberField Height ProjectiveDynamics.K
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan)
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ}

theorem aevalIdentityEqLogHeight {L : Type} [Field L] [NumberField L] (j : L →+* AlgebraicClosureCarrier) (x : ι → L) : aevalIdentity_28 (j ∘ x) = logHeight x / finrank ℚ L := by
  have le : IntermediateField.adjoin ℚ (Set.range (j ∘ x)) ≤ j.toRatAlgHom.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨x i, rfl⟩)
  have := ProjectiveLineDynamics.M.unfoldMatrix _ L ι ((AlgEquiv.ofInjectiveField j.toRatAlgHom).symm.toAlgHom.toRingHom.comp
    (IntermediateField.inclusion le).toRingHom) fun i => ⟨(j ∘ x) i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  rw [aevalIdentity_28, div_eq_div_iff (by exact_mod_cast finrank_pos.ne') (by exact_mod_cast finrank_pos.ne'), mul_comm, ← this, mul_comm]
  congr 2
  exact funext fun i => (AlgEquiv.ofInjectiveField j.toRatAlgHom).symm_apply_apply (x i)
theorem existsNumberField_6 (x : ι → AlgebraicClosureCarrier) (y : κ → AlgebraicClosureCarrier) : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* AlgebraicClosureCarrier)
    (x' : ι → L) (y' : κ → L), x = j ∘ x' ∧ y = j ∘ y' :=
  ⟨IntermediateField.adjoin ℚ (Set.range (Sum.elim x y)), _, existsNumberFieldFinrank _, algebraMap _ _,
    fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inl i, rfl⟩⟩, fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩⟩,
    rfl, rfl⟩
theorem aevalIdentityNonneg_3 (x : ι → AlgebraicClosureCarrier) : 0 ≤ aevalIdentity_28 x := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
theorem aevalIdentityBound_7 (x y : ι → AlgebraicClosureCarrier) : aevalIdentity_28 (x * y) ≤ aevalIdentity_28 x + aevalIdentity_28 y := by
  obtain ⟨L, _, _, j, x, y, rfl, rfl⟩ := existsNumberField_6 x y
  rw [show j ∘ x * j ∘ y = j ∘ (x * y) from funext fun i => (map_mul j _ _).symm, aevalIdentityEqLogHeight, aevalIdentityEqLogHeight, aevalIdentityEqLogHeight, ← add_div]
  exact div_le_div_of_nonneg_right (logHeight_mul_le x y) (Nat.cast_nonneg _)
theorem aevalIdentityBound_9 (f : κ → ι) (x : ι → AlgebraicClosureCarrier) : aevalIdentity_28 (x ∘ f) ≤ aevalIdentity_28 x := by
  obtain ⟨L, _, _, j, x, -, rfl, -⟩ := existsNumberField_6 x x
  rw [Function.comp_assoc, aevalIdentityEqLogHeight, aevalIdentityEqLogHeight]
  exact div_le_div_of_nonneg_right (logHeight_comp_le f x) (Nat.cast_nonneg _)
theorem aevalIdentityIdentity_74 (x : ι → AlgebraicClosureCarrier) {c : AlgebraicClosureCarrier} (h : c ≠ 0) : aevalIdentity_28 (c • x) = aevalIdentity_28 x := by
  obtain ⟨L, _, _, j, x, y, rfl, e⟩ := existsNumberField_6 x fun _ : Unit => c
  obtain rfl : c = j (y ()) := congrFun e ()
  rw [show j (y ()) • j ∘ x = j ∘ (y () • x) from funext fun i => (map_mul j _ _).symm, aevalIdentityEqLogHeight, aevalIdentityEqLogHeight,
    logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 h)]
theorem aevalIdentityBound_10 (y : κ → AlgebraicClosureCarrier) (a : ℕ) (α : ι → κ →₀ ℕ) (h : ∀ i, (α i).degree = a) :
    aevalIdentity_28 (fun i => eval y (monomial (α i) 1)) ≤ a * aevalIdentity_28 y := by
  obtain ⟨L, _, _, j, y, -, rfl, -⟩ := existsNumberField_6 y y
  rw [show (fun i => eval (j ∘ y) (monomial (α i) 1)) = j ∘ fun i => eval y (monomial (α i) 1) from
    funext fun i => by simp [eval_monomial, map_finsuppProd], aevalIdentityEqLogHeight, aevalIdentityEqLogHeight, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (logHeightBound_2 y a α h) (Nat.cast_nonneg _)
theorem heightIdentity_8 {L : Type} [Field L] [NumberField L] (j : L →+* AlgebraicClosureCarrier) (u : L) : affineHeightEqLogHeight (j u) = logHeight₁ u / finrank ℚ L := by
  rw [logHeight₁_eq_logHeight, ← aevalIdentityEqLogHeight j, affineHeightEqLogHeight]
  congr 1
  funext i
  fin_cases i <;> simp
theorem powEqMul_94 (u : AlgebraicClosureCarrier) (m : ℕ) : affineHeightEqLogHeight (u ^ m) = m * affineHeightEqLogHeight u := by
  obtain ⟨L, _, _, j, -, y, -, e⟩ := existsNumberField_6 (fun _ : Unit => u) fun _ : Unit => u
  obtain rfl : u = j (y ()) := congrFun e ()
  rw [← map_pow, heightIdentity_8, heightIdentity_8, logHeight₁_pow, mul_div_assoc]
theorem computableGtBound_6 (a : Fin N → AlgebraicClosureCarrier) (l) : affineHeightEqLogHeight (a l) ≤ computableGt_8 a :=
  le_of_eq_of_le (congrArg aevalIdentity_28 (funext fun i => by fin_cases i <;> rfl)) (aevalIdentityBound_9 ![l.succ, 0] (mvPolynomialIsHomogeneous_2 a))
theorem mulBoundInProof_34 (a : Fin N → AlgebraicClosureCarrier) {H : ℝ} (h : ∀ l, affineHeightEqLogHeight (a l) ≤ H) : computableGt_8 a ≤ N * H := by
  classical
  have key : ∀ s : Finset (Fin N), aevalIdentity_28 (∏ l ∈ s, ![a l, 1] ∘ fun i : Fin (N + 1) => if i = l.succ then 0 else 1) ≤ s.card * H := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa [Pi.one_def] using aevalIdentityBound_10 (ι := Fin (N + 1)) a 0 0 fun _ => rfl
    | insert l s hl ih =>
      rw [prod_insert hl, card_insert_of_notMem hl, Nat.cast_succ, add_one_mul, add_comm _ H]
      exact (aevalIdentityBound_7 _ _).trans (add_le_add ((aevalIdentityBound_9 _ _).trans (h l)) ih)
  refine le_of_eq_of_le (congrArg aevalIdentity_28 (funext fun i => ?_)) ((key univ).trans_eq (by simp))
  simp only [Finset.prod_apply, Function.comp, apply_ite ![_, (1 : AlgebraicClosureCarrier)]]
  refine Fin.cases ?_ (fun l => ?_) i <;> simp [mvPolynomialIsHomogeneous_2, (Fin.succ_ne_zero _).symm]
theorem mulBoundInProof_317 : NumberFieldCondition_11 := by
  refine ⟨fun L ι _ _ _ => aevalIdentityEqLogHeight, fun N a => ⟨aevalIdentityNonneg_3 _, computableGtBound_6 a, fun _ => mulBoundInProof_34 a⟩, fun ι s u t H hu ht => ?_⟩
  have add : ∀ a b c : AlgebraicClosureCarrier, affineHeightEqLogHeight (a - b + c) ≤ affineHeightEqLogHeight a + affineHeightEqLogHeight b + affineHeightEqLogHeight c + 2 := fun a b c => by
    obtain ⟨L, _, _, j, y, -, e, -⟩ := existsNumberField_6 ![a, b, c] ![a]
    obtain rfl : a = j (y 0) := congrFun e 0
    obtain rfl : b = j (y 1) := congrFun e 1
    obtain rfl : c = j (y 2) := congrFun e 2
    have d : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
    rw [← map_sub, ← map_add, heightIdentity_8, heightIdentity_8, heightIdentity_8, heightIdentity_8, ← add_div, ← add_div, div_add' _ _ _ d.ne']
    have e1 := logHeight₁_add_le (y 0 - y 1) (y 2)
    have e2 := logHeight₁_sub_le (y 0) (y 1)
    rw [totalWeight_eq_finrank] at e1 e2
    exact div_le_div_of_nonneg_right (by nlinarith [Real.log_two_lt_d9]) d.le
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (heightIdentity_8 (Rat.castHom AlgebraicClosureCarrier) 0).le
  | insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_succ]
    linarith [add u (t i) (∑ i ∈ s, (u - t i)), ih fun i h => ht i (mem_insert_of_mem h), ht i (mem_insert_self _ _)]

abbrev PrImpl (N : ℕ) := (Fin N → AlgebraicClosureCarrier) × (Fin N → AlgebraicClosureCarrier)
def optionEquivLeftEqAeval_2 : BinaryPolynomialImpl N →ₐ[AlgebraicClosureCarrier] PrImpl N → AlgebraicClosureCarrier := Pi.algHom _ _ fun z => aeval (Sum.elim z.1 z.2)
def submoduleBinaryPolynomial (N p q : ℕ) : Submodule AlgebraicClosureCarrier (BinaryPolynomialImpl N) := Submodule.span AlgebraicClosureCarrier
  {G | ∃ A B : colIdentityMemValuationSubring N, A.totalDegree ≤ p ∧ B.totalDegree ≤ q ∧ G = rename .inl A * rename .inr B}
abbrev submoduleInProof_72 (N p q : ℕ) : Submodule AlgebraicClosureCarrier (PrImpl N → AlgebraicClosureCarrier) := (submoduleBinaryPolynomial N p q).map optionEquivLeftEqAeval_2.toLinearMap
variable {p q p' q' : ℕ}
theorem monotoneInProof (h : p ≤ p') (h' : q ≤ q') : submoduleBinaryPolynomial N p q ≤ submoduleBinaryPolynomial N p' q' :=
  Submodule.span_mono fun _ ⟨A, B, a, b, e⟩ => ⟨A, B, a.trans h, b.trans h', e⟩
theorem totalDegreeLeAdd_16 {G} (h : G ∈ submoduleBinaryPolynomial N p q) : G.totalDegree ≤ p + q :=
  (mem_restrictTotalDegree _ _ _).1 ((Submodule.span_le.2 (by
    rintro _ ⟨A, B, a, b, rfl⟩
    exact (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans a)
      ((totalDegree_rename_le _ _).trans b)))) : _ ≤ restrictTotalDegree _ _ (p + q)) h)
instance : FiniteDimensional AlgebraicClosureCarrier (submoduleBinaryPolynomial N p q) :=
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree _ _ (p + q)) fun _ h => (mem_restrictTotalDegree _ _ _).2 (totalDegreeLeAdd_16 h)
theorem mulMemSubmodule_32 {φ ψ} (h : φ ∈ submoduleInProof_72 N p q) (h' : ψ ∈ submoduleInProof_72 N p' q') : φ * ψ ∈ submoduleInProof_72 N (p + p') (q + q') := by
  obtain ⟨G, h, rfl⟩ := h
  obtain ⟨G', h', rfl⟩ := h'
  refine ⟨_, (?_ : _ ≤ submoduleBinaryPolynomial N _ _) (Submodule.mul_mem_mul h h'), map_mul optionEquivLeftEqAeval_2 _ _⟩
  rw [submoduleBinaryPolynomial, submoduleBinaryPolynomial, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨A, B, a, b, rfl⟩, _, ⟨A', B', a', b', rfl⟩, rfl⟩
  exact ⟨A * A', B * B', (totalDegree_mul _ _).trans (add_le_add a a'), (totalDegree_mul _ _).trans (add_le_add b b'), by
    simp only [map_mul]; ring⟩
theorem evalMemSubmodule_5 {A B : colIdentityMemValuationSubring N} (a : A.totalDegree ≤ p) (b : B.totalDegree ≤ q) :
    (fun z => eval z.1 A * eval z.2 B) ∈ submoduleInProof_72 N p q :=
  ⟨_, Submodule.subset_span ⟨A, B, a, b, rfl⟩, funext fun z => by simp [optionEquivLeftEqAeval_2, eval_rename, Function.comp_def]⟩
theorem powMemSubmodule_19 {φ} (h : φ ∈ submoduleInProof_72 N p q) (e : ℕ) : φ ^ e ∈ submoduleInProof_72 N (e * p) (e * q) := by
  induction e with
  | zero => simpa [Pi.one_def] using evalMemSubmodule_5 (N := N) (A := 1) (B := 1) (p := 0) (q := 0) (by simp) (by simp)
  | succ e ih => rw [pow_succ, add_one_mul, add_one_mul]; exact mulMemSubmodule_32 ih h

theorem aevalLeP {G : ModelEmbZetaZetaData AlgebraicClosureCarrier N} (h : G.IsHomogeneous p) : (aeval (mvPolynomialIsHomogeneous_2 X) G : colIdentityMemValuationSubring N).totalDegree ≤ p := by
  rw [gEqSubring h, map_sum]
  refine totalDegree_finsetSum_le fun α _ => le_of_le_of_eq ?_ (subringInProof_17.asIdealEqP.1 α.2)
  rw [aeval_monomial, Finsupp.prod_pow, Finsupp.degree_eq_sum]
  refine (totalDegree_mul _ _).trans ((add_le_add (totalDegree_C _).le ((totalDegree_finsetProd _ _).trans
    (sum_le_sum fun l _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)))).trans_eq (zero_add _))
  refine Fin.cases ?_ (fun l => ?_) l <;> simp [mvPolynomialIsHomogeneous_2]
theorem evalIdentity_41 (x : Fin N → AlgebraicClosureCarrier) (G : ModelEmbZetaZetaData AlgebraicClosureCarrier N) : eval x (aeval (mvPolynomialIsHomogeneous_2 X) G : colIdentityMemValuationSubring N) = eval (mvPolynomialIsHomogeneous_2 x) G :=
  (comp_aeval_apply _ (aeval x) G).trans (congrArg (aeval · G) (funext (Fin.cases (map_one _) fun l => aeval_X _ _)))
theorem aevalIdentityLeComputableGt (Φ : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (a b : ℕ) (h : a = 0 ∨ submoduleInProof_8 N Φ.d ≤ b) :
    ∃ g : subringInProof_17 (Fin (N + 1)) a × subringInProof_17 (Fin (N + 1)) b → colIdentityMemValuationSubring N, (∀ i, (g i).totalDegree ≤ Φ.d * a + b) ∧
      (∀ A : colIdentityMemValuationSubring N, A.totalDegree ≤ Φ.d * a + b → A ∈ Submodule.span AlgebraicClosureCarrier (Set.range g)) ∧
      ∀ x, den Φ x ≠ 0 → aevalIdentity_28 (fun i => eval x (g i)) ≤ a * computableGt_8 (arithmeticActionImpl Φ x) + b * computableGt_8 x := by
  let Ψ : EncPrimrecCondition AlgebraicClosureCarrier N Φ.d := ⟨Φ.F, Φ.hom, fun x h => by_contra fun c => Φ.valueNeZero_29 c (funext h)⟩
  have sp := submoduleEqHomogeneousSubmodule Ψ Φ.d_pos a h
  refine ⟨fun i => aeval (mvPolynomialIsHomogeneous_2 X) (gen Ψ a b i), fun i => ?_, fun A hA => ?_, fun x hx => ?_⟩
  · exact aevalLeP (sp.le (Submodule.subset_span ⟨i, rfl⟩))
  · obtain ⟨G, g1, g2⟩ := FunctionFieldHeights.aevalIdentity_151 (rename Fin.succ A) 0 ((totalDegree_rename_le _ _).trans hA)
    have := Submodule.mem_map_of_mem (f := (aeval (mvPolynomialIsHomogeneous_2 X) : _ →ₐ[AlgebraicClosureCarrier] colIdentityMemValuationSubring N).toLinearMap) (sp.ge g1)
    rwa [Submodule.map_span, ← Set.range_comp, AlgHom.toLinearMap_apply, g2 _ _ rfl, aeval_rename,
      show mvPolynomialIsHomogeneous_2 X ∘ Fin.succ = (X : _ → colIdentityMemValuationSubring N) from rfl, aeval_X_left_apply] at this
  · skip
    have e1 : Ψ.arithmeticActionImpl (mvPolynomialIsHomogeneous_2 x) = den Φ x • mvPolynomialIsHomogeneous_2 (arithmeticActionImpl Φ x) :=
      funext (Fin.cases (mul_one _).symm fun l => (mul_div_cancel₀ _ hx).symm)
    simp only [evalIdentity_41, evalIdentity_296]
    refine (aevalIdentityBound_7 _ _).trans (add_le_add ((aevalIdentityBound_10 _ _ _ fun i : _ × _ => subringInProof_17.asIdealEqP.1 i.1.2).trans_eq ?_)
      (aevalIdentityBound_10 _ _ _ fun i : _ × _ => subringInProof_17.asIdealEqP.1 i.2.2))
    rw [e1, aevalIdentityIdentity_74 _ hx, computableGt_8]

theorem mvPolynomialIffEval (Φ Φ' : FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N) (a b a' b' : ℕ) (h : a = 0 ∨ submoduleInProof_8 N Φ.d ≤ b) (h' : a' = 0 ∨ submoduleInProof_8 N Φ'.d ≤ b') :
    ∃ g : (subringInProof_17 (Fin (N + 1)) a × subringInProof_17 (Fin (N + 1)) b) × subringInProof_17 (Fin (N + 1)) a' × subringInProof_17 (Fin (N + 1)) b' → PrImpl N → AlgebraicClosureCarrier,
      Submodule.span AlgebraicClosureCarrier (Set.range g) = submoduleInProof_72 N (Φ.d * a + b) (Φ'.d * a' + b') ∧ ∀ z : PrImpl N, den Φ z.1 ≠ 0 → den Φ' z.2 ≠ 0 →
        aevalIdentity_28 (fun i => g i z) ≤ a * computableGt_8 (arithmeticActionImpl Φ z.1) + b * computableGt_8 z.1 + (a' * computableGt_8 (arithmeticActionImpl Φ' z.2) + b' * computableGt_8 z.2) := by
  obtain ⟨g, g1, g2, continuousLinearMapInProof⟩ := aevalIdentityLeComputableGt Φ a b h
  obtain ⟨f, f1, f2, f3Impl⟩ := aevalIdentityLeComputableGt Φ' a' b' h'
  refine ⟨fun i z => eval z.1 (g i.1) * eval z.2 (f i.2), le_antisymm (Submodule.span_le.2 ?_) ?_, fun z x y =>
    (aevalIdentityBound_7 _ _).trans (add_le_add ((aevalIdentityBound_9 Prod.fst _).trans (continuousLinearMapInProof _ x)) ((aevalIdentityBound_9 Prod.snd _).trans (f3Impl _ y)))⟩
  · rintro _ ⟨i, rfl⟩
    exact evalMemSubmodule_5 (g1 _) (f1 _)
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, B, hA, hB, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (g2 A hA)
  obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (f2 B hB)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => c i.1 * c' i.2, funext fun z => ?_⟩
  rw [Fintype.sum_prod_type]
  clear * -
  simp [optionEquivLeftEqAeval_2, eval_rename, Function.comp_def, sum_mul_sum, mul_assoc, mul_left_comm, -univ_eq_attach]

variable {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] {ξ η : Fin N → Ω}
def MatrixPosCardBitsData (ξ η : Fin N → Ω) (p q : ℕ) (Z : Finset (PrImpl N)) : Prop :=
  ∀ G ∈ submoduleBinaryPolynomial N p q, (∀ z ∈ Z, optionEquivLeftEqAeval_2 G z = 0) ↔ aeval (Sum.elim ξ η) G = 0
theorem MatrixPosCardBitsData.le {Z} (h : MatrixPosCardBitsData ξ η p' q' Z) (a : p ≤ p') (b : q ≤ q') : MatrixPosCardBitsData ξ η p q Z := fun G g => h G (monotoneInProof a b g)
theorem MatrixPosCardBitsData.statement_eq_proof_type {Z Z'} (h : MatrixPosCardBitsData ξ η p q Z) (h' : MatrixPosCardBitsData ξ η p q Z') : ∀ φ ∈ submoduleInProof_72 N p q, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0 := by
  rintro _ ⟨G, g, rfl⟩
  exact (h G g).trans (h' G g).symm
theorem valueNeZero_636 {k : ℕ} {P} (h : BinaryPolynomialTotalDegreeCondition_2 ξ η k P) {Q : BinaryPolynomialImpl N} (hQ : aeval (Sum.elim ξ η) Q ≠ 0) (hk : p + q + Q.totalDegree ≤ k) :
    ∃ Z, MatrixPosCardBitsData ξ η p q Z ∧ ∀ z ∈ Z, P z.1 z.2 ∧ optionEquivLeftEqAeval_2 Q z ≠ 0 := by
  obtain ⟨Z, a, b⟩ := mvPolynomialEqZero_14 (submoduleBinaryPolynomial N p q) optionEquivLeftEqAeval_2.toLinearMap
    {z | (P z.1 z.2 ∧ optionEquivLeftEqAeval_2 Q z ≠ 0) ∧ colLeSpan AlgebraicClosureCarrier (Sum.elim ξ η) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim z.1 z.2)}
  refine ⟨Z, fun G g => ⟨fun c => by_contra fun n => ?_, fun c z hz => (a hz).2 c⟩, fun z hz => (a hz).1⟩
  obtain ⟨x, y, e1, e2, e3Impl⟩ := h (G * Q) ((totalDegree_mul _ _).trans ((add_le_add (totalDegreeLeAdd_16 g) le_rfl).trans hk))
    (map_mul (aeval (Sum.elim ξ η)) G Q ▸ mul_ne_zero n hQ)
  rw [map_mul, mul_ne_zero_iff] at e3Impl
  exact e3Impl.1 (b G g c (x, y) ⟨⟨e1, e3Impl.2⟩, e2⟩)
theorem MatrixPosCardBitsData.finrankLeMinpoly {Z} (h : MatrixPosCardBitsData ξ η p q Z) : ProjectiveLineDynamics.finrankLeMinpoly (submoduleInProof_72 N p q) Z = finrank AlgebraicClosureCarrier (submoduleInProof_39 AlgebraicClosureCarrier ξ η p q) := by
  have e : submoduleInProof_39 AlgebraicClosureCarrier ξ η p q = (submoduleBinaryPolynomial N p q).map (aeval (Sum.elim ξ η)).toLinearMap := by
    rw [submoduleBinaryPolynomial, Submodule.map_span, submoduleInProof_39]
    congr 1
    ext u
    exact ⟨fun ⟨A, B, a, b, e⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, by simp [e, aeval_rename]⟩,
      fun ⟨_, ⟨A, B, a, b, e⟩, f⟩ => ⟨A, B, a, b, by simp [← f, e, aeval_rename]⟩⟩
  rw [e, ProjectiveLineDynamics.finrankLeMinpoly, ← Submodule.map_comp, ← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  exact (LinearMap.quotKerEquivRange _).finrank_eq.symm.trans ((Submodule.quotEquivOfEq _ _
    (Submodule.ext fun G : submoduleBinaryPolynomial N p q => by exact (funext_iff.trans Subtype.forall).trans (h G G.2))).finrank_eq.trans
      (LinearMap.quotKerEquivRange _).finrank_eq)

end
end ProjectiveDynamics.X
