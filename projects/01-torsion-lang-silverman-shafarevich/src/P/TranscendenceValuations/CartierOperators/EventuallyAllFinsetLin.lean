import P.TranscendenceValuations.CartierOperators.PerfectFieldValuation
import P.TranscendenceValuations.CartierOperators.ToRatLinearMapUpdate
set_option autoImplicit false
noncomputable section
namespace UniformBoundedness.ReductionModP.ValuationMapSumLtTheory
open Filter Submodule

variable {F K L σ : Type} [Field F] [Field K] [Field L] [Fintype σ] [DecidableEq σ] {W : ValuationSubring K} {a b : K} {p : ℕ} {i : σ}
def rangeInclusion (W : ValuationSubring K) : W →+* ValuationSubringOverCondition W := IsLocalRing.residue W
theorem submoduleEqIsLocalRing (a : W) : submoduleInProof_2 W a = rangeInclusion W a := dif_pos a.2
theorem submoduleIdentity_6 (h : a ∈ W) (k : b ∈ W) : submoduleInProof_2 W (a * b) = submoduleInProof_2 W a * submoduleInProof_2 W b :=
  (submoduleEqIsLocalRing (⟨a, h⟩ * ⟨b, k⟩)).trans ((map_mul ..).trans (congrArg₂ _ (submoduleEqIsLocalRing _).symm (submoduleEqIsLocalRing _).symm))
theorem submoduleIdentity_15 (h : a ∈ W) (k : b ∈ W) : submoduleInProof_2 W (a + b) = submoduleInProof_2 W a + submoduleInProof_2 W b :=
  (submoduleEqIsLocalRing (⟨a, h⟩ + ⟨b, k⟩)).trans ((map_add ..).trans (congrArg₂ _ (submoduleEqIsLocalRing _).symm (submoduleEqIsLocalRing _).symm))
theorem submoduleIdentity_13 (h : a ∈ W) (n : ℕ) : submoduleInProof_2 W (a ^ n) = submoduleInProof_2 W a ^ n :=
  (submoduleEqIsLocalRing (⟨a, h⟩ ^ n)).trans ((map_pow ..).trans (congrArg (· ^ n) (submoduleEqIsLocalRing _).symm))
theorem submoduleEqZero : submoduleInProof_2 W 0 = 0 := (submoduleEqIsLocalRing 0).trans (map_zero _)
theorem submoduleNeZero_3 (n : a ≠ 0) (h : a ∈ W) (k : a⁻¹ ∈ W) : submoduleInProof_2 W a ≠ 0 := left_ne_zero_of_mul_eq_one
  ((submoduleIdentity_6 h k).symm.trans ((congrArg _ (mul_inv_cancel₀ n)).trans ((submoduleEqIsLocalRing 1).trans (map_one _))))
theorem submoduleEqMatrix {A : Matrix σ σ K} (h : ∀ i j, A i j ∈ W) : submoduleInProof_2 W A.det = (Matrix.of fun i j => submoduleInProof_2 W (A i j)).det := by
  have e : A.det = ((Matrix.of fun i j => (⟨_, h i j⟩ : W)).det : W) := (W.subtype.map_det (Matrix.of fun i j => ⟨_, h i j⟩)).symm
  rw [e, submoduleEqIsLocalRing, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i j => (submoduleEqIsLocalRing ⟨_, h i j⟩).symm)
theorem submoduleMemSubring [CharZero K] [CharZero L] [Algebra K L] (V : ValuationSubring ℚ) (W : ValuationSubring K) (W' : ValuationSubring L) [o : subringMvPolynomial_3 V W]
    [o' : subringMvPolynomial_3 V W'] [finiteIndexInProof_20 : subringMvPolynomial_3 W W'] (c : ValuationSubringOverCondition V) : ∃ q : ℚ, (q : K) ∈ W ∧ (q : L) ∈ W' ∧ (∀ x : ValuationSubringOverCondition W', c • x = submoduleInProof_2 W' q * x ∧ c • x = submoduleInProof_2 W q • x) ∧
      ∀ u : σ → ValuationSubringOverCondition W, (submoduleInProof_2 W q, submoduleInProof_2 W q) ∈ subringInProof_10 u i := by
  obtain ⟨q, rfl⟩ : ∃ q, rangeInclusion V q = c := IsLocalRing.residue_surjective c
  have e : o'.β (rangeInclusion V q) = submoduleInProof_2 W' q.1 := submoduleEqIsLocalRing q ▸ o'.boundedDegreeRename_2.2 q
  refine ⟨q, o.boundedDegreeRename_2.1.ge q.2, o'.boundedDegreeRename_2.1.ge q.2, fun x => ⟨congrArg (· * x) e, congrArg (· * x) (e.trans ?_)⟩, fun u => ?_⟩
  · rw [finiteIndexInProof_20.boundedDegreeRename_2.2, map_ratCast]
  · rw [show submoduleInProof_2 W q.1 = o.β (rangeInclusion V q) from submoduleEqIsLocalRing q ▸ (o.boundedDegreeRename_2.2 q).symm]
    exact subringMembership_35 (W := V.toSubring) (o.β.comp (rangeInclusion V)) q
theorem genMapSumEq {z : σ → L} {C C' : L →+ L} (h : GenLinMonPerfectFieldData p z C) (h' : GenLinMonPerfectFieldData p z C') (g : L) : C g = C' g := by
  obtain ⟨a, rfl⟩ := h.gen g
  simp only [map_sum, h.lin, h'.lin, h.mon, h'.mon]
theorem frameSubring (charPOfInjectiveAlgebraMapAlgebra : DetConditionCharPCondition) (differentiableAtEqToP : DetCondition_2) (isMaximalIffAlgebraMap : MapsToBallCondition) [Algebra F K] [Algebra F L] [CharP F p] [CharP K p] [PerfectField F] (hp : p.Prime)
    (β : K →+* L) {v : σ → K} {D D'} (f : frameInProof (k := F) (β ∘ v) D) (f' : frameInProof (k := F) v D') {z C} (c : GenLinMonPerfectFieldData p z C) (n : arithmeticEqMvPolynomial D z ≠ 0) {h x : L} {y}
    (e : (letIToAlgebra β (h ^ p * arithmeticEqMvPolynomial D z * x), y) ∈ subringInProof_10 v i) : ∃ y, (letIToAlgebra β (h * arithmeticEqMvPolynomial D z * C x), y) ∈ subringInProof_10 v i := by
  obtain ⟨C₁, c₁⟩ := charPOfInjectiveAlgebraMapAlgebra p F L σ _ D hp f
  obtain ⟨C₂, c₂⟩ := charPOfInjectiveAlgebraMapAlgebra p F K σ _ D' hp f'
  obtain ⟨C₃, c₃, k⟩ := differentiableAtEqToP p F L σ _ D hp f C₁ z c₁ n
  rw [genMapSumEq c c₃, mul_assoc, mul_comm (arithmeticEqMvPolynomial D z), ← k, ← c₁.lin, (isMaximalIffAlgebraMap p K L σ β v C₂ C₁ hp c₂ c₁).2, mul_comm x, ← mul_assoc]
  exact detNeSingle hp.pos c₂.lin c₂.mon e
variable {W : Wf} (R : KillingFormToSubmoduleCondition W) [subringPadicAlgCl K] [subringPadicAlgCl L] {v : σ → K}
include R
theorem aMemSubmodule_12 (h : (a, b) ∈ subringInProof_10 v i) : ∀ᶠ p in filterInProof, a ∈ W K p ∧ b ∈ W K p ∧ (submoduleInProof_2 (W K p) a, submoduleInProof_2 (W K p) b) ∈ subringInProof_10 (submoduleInProof_2 (W K p) ∘ v) i := by
  obtain ⟨d, k⟩ := subringMembership_20 h
  filter_upwards [R.mem K a, R.mem K b, R.mem K d, eventually_all.2 fun j => R.mem K (v j)] with p x y z w
  refine ⟨x, y, ?_⟩
  rw [show submoduleInProof_2 _ a = _ from submoduleEqIsLocalRing ⟨a, x⟩, show submoduleInProof_2 _ b = _ from submoduleEqIsLocalRing ⟨b, y⟩, show submoduleInProof_2 (W K p) ∘ v = rangeInclusion _ ∘ fun j => ⟨v j, w j⟩ from
    funext fun j => submoduleEqIsLocalRing ⟨_, w j⟩]
  exact k _ _ (W K p).subtype _ _ _ _ ⟨d, z⟩ Subtype.val_injective rfl rfl rfl rfl
theorem submoduleMemSpan [Algebra K L] {A : ValuationSubring K} (e : ∀ a ∈ A, ∃ b, (a, b) ∈ subringInProof_10 v i) {m : Set L} {x : L} (h : x ∈ span A m) :
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W L p)], submoduleInProof_2 (W L p) x ∈ span ((subringInProof_10 (submoduleInProof_2 (W K p) ∘ v) i).map (RingHom.fst _ _)) (submoduleInProof_2 (W L p) '' m) := by
  induction h using span_induction with
  | mem x h => exact .of_forall fun p _ => subset_span ⟨x, h, rfl⟩
  | zero => exact .of_forall fun p _ => submoduleEqZero (W := W L p) ▸ zero_mem _
  | add x y _ _ a b =>
    filter_upwards [a, b, R.mem L x, R.mem L y] with p a b c d _
    rw [submoduleIdentity_15 c d]; exact add_mem a b
  | smul c x _ a =>
    obtain ⟨y, e⟩ := e c c.2
    filter_upwards [a, aMemSubmodule_12 R e, R.mem L x] with p a b d o
    rw [show c • x = algebraMap K L c * x from Algebra.smul_def c.1 x, submoduleIdentity_6 (W := W L p) (a := algebraMap K L c) (o.boundedDegreeRename_2.1.ge b.1) d, ← o.boundedDegreeRename_2.2]
    exact smul_mem _ (⟨_, _, b.2.2, rfl⟩ : (subringInProof_10 (submoduleInProof_2 (W K p) ∘ v) i).map (RingHom.fst _ _)) a
theorem grpOverEqSpan_2 (evalEqPow : ProConditionCharPCondition) [subringPadicAlgCl ℚ] {G H : Submodule ℚ L} (g : G.FG) (h : H.FG) (n : ℕ) : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W ℚ p) (W L p)],
    grpOver (W ℚ p) (W L p) (G ^ n * H) = grpOver _ _ G ^ n * grpOver _ _ H := by
  induction n with
  | zero => exact .of_forall fun p _ => by simp
  | succ n ih =>
    filter_upwards [ih, ((evalEqPow W R ℚ L).2.2.2 _ _ g ((g.pow n).mul h)).1] with p a b _
    rw [pow_succ', mul_assoc, b.1, a, pow_succ', mul_assoc]
omit R [subringPadicAlgCl K] in
theorem intermediateFieldGt {u : σ → L} {D} (f : frameInProof (k := ℚ) u D) : ∃ (K : Type) (_ : Field K) (_ : subringPadicAlgCl K) (_ : Algebra K L) (v : σ → K) (D' : _),
    FiniteDimensional K L ∧ algebraMap K L ∘ v = u ∧ Subfield.closure (Set.range v) = ⊤ ∧ frameInProof (k := ℚ) v D' := by
  obtain ⟨K, _, _, _, v, fin, rfl, top⟩ := algebraMapIdentity u f.fin
  choose D' h using fun a => aevalEqPolynomial top (D a) (f.dual a)
  refine ⟨K, _, ⟨(intermediateFieldFiniteDimensional top).1, fun a h => ?_⟩, _, v, D', fin, rfl, top, h, .of_comp (algebraMap K L).toRatAlgHom f.ind, (intermediateFieldFiniteDimensional top).2.1,
    (intermediateFieldFiniteDimensional top).2.2⟩
  obtain ⟨q, e⟩ := IntermediateField.mem_bot.1 (subringPadicAlgCl.reg _ (h.algHom (algebraMap K L).toRatAlgHom))
  exact IntermediateField.mem_bot.2 ⟨q, (algebraMap K L).injective ((map_ratCast _ q).trans e)⟩

omit R in
theorem val (evalEqPow : ProConditionCharPCondition) (indFinBasis : ProConditionFiniteDimensional) (charPOfInjectiveAlgebraMapAlgebra : DetConditionCharPCondition) (differentiableAtEqToP : DetCondition_2) (isMaximalIffAlgebraMap : MapsToBallCondition) : FiniteDimensionalFinrankCondition_2 := by
  intro W R L σ _ _ _ _ z _ s G I H _ s0 fg baseSuppIdentity M O u i D w isHomogeneousIdentity valuationLtOne f natDegreeBound finsuppStrictBound hy g idealIdentity
  refine or_iff_not_imp_left.2 fun supportLeLog => ?_
  have : subringPadicAlgCl ℚ := ⟨⟨∅, eq_top_iff.2 fun x _ => IntermediateField.algebraMap_mem _ x⟩, fun a _ => IntermediateField.algebraMap_mem _ a⟩
  obtain ⟨K, _, _, _, v, D', fin, rfl, top, f'⟩ := intermediateFieldGt f
  obtain ⟨A, h, n, m, κ, T, evalEqZero_5, J0Impl, hCardEquiv, hT, lt, n1, n2Impl⟩ := pre f'.ind top O natDegreeBound.1 natDegreeBound.2.1 natDegreeBound.2.2 I fg baseSuppIdentity isHomogeneousIdentity s0 finsuppStrictBound hy idealIdentity (not_lt.1 supportLeLog)
  refine ⟨_, lt, ?_⟩
  obtain ⟨lamGt_4, rfl⟩ := id isHomogeneousIdentity
  obtain ⟨analyticAtId, rfl⟩ := id fg
  choose t ht using fun r => (fg.pow n).mul (baseSuppIdentity r)
  choose y hy using fun x : m => evalEqZero_5 _ (n1 x x.2).1
  have k := evalEqPow W R ℚ L
  filter_upwards [valuationLtOne, (evalEqPow W R K L).1, (evalEqPow W R ℚ K).1, k.2.2.1 _ lamGt_4.finite_toSet, k.2.2.1 _ analyticAtId.finite_toSet,
    (eventually_all_finset I).2 fun r u => (k.2.2.1 _ (t r).finite_toSet).and ((grpOverEqSpan_2 R evalEqPow fg (baseSuppIdentity r) n).and ((eventually_all_finset (t r)).2
      fun x a => (R.mem L x).and (submoduleMemSpan R evalEqZero_5 (n2Impl r u x (ht r ▸ subset_span a))))),
    (k.2.2.2 _ _ isHomogeneousIdentity isHomogeneousIdentity).2 ((algebraMap K L).toRatAlgHom.toLinearMap ∘ₗ T), (indFinBasis W R K L).1 fin, (indFinBasis W R L L).2 σ _ D f,
    (indFinBasis W R K K).2 σ v D' f', R.mem L h, R.mem L (arithmeticEqMvPolynomial D z), R.mem L (arithmeticEqMvPolynomial D z)⁻¹, eventually_all.2 fun j => R.mem L (z j), aMemSubmodule_12 R hCardEquiv,
    (eventually_all_finset lamGt_4).2 fun x a => (R.mem L x).and (aMemSubmodule_12 R (hT x (subset_span a))),
    eventually_all.2 fun x : m => (R.mem L x).and ((aMemSubmodule_12 R (hy x)).and ((eventually_all_finset analyticAtId).2 fun γ a => (R.mem L γ).and
      (submoduleMemSpan R evalEqZero_5 ((n1 x x.2).2 γ (subset_span a))))), mem_inf_of_left (eventually_ge_atTop (s * n + I.sup id)),
    mem_inf_of_right (mem_principal_self _)] with p valuationLtOne ⟨⟨o⟩, _, _⟩ ⟨⟨_⟩, _, _⟩ bM bG idealValuationSubring_2 natDegreeEqQ tr fL submoduleZMod_8 heightLeExp prodApply hLeSupRightIdentity_2 idealMvPolynomial hCardEquiv mulBoundInProof_3 em lp hp
  intro _ C c j r hInrIdentity_17 valuationLtOne_3 γ hγ
  obtain ⟨D₁, f₁, d₁⟩ := fL
  obtain ⟨D₂, f₂, -⟩ := submoduleZMod_8
  have finiteIndexInProof_19 : arithmeticEqMvPolynomial D₁ (submoduleInProof_2 (W L p) ∘ z) = submoduleInProof_2 _ (arithmeticEqMvPolynomial D z) := by
    refine .trans ?_ (submoduleEqMatrix fun a b => (d₁ a _ (idealMvPolynomial b)).1).symm
    exact congrArg Matrix.det (Matrix.ext fun a b => (d₁ a _ (idealMvPolynomial b)).2)
  rw [show submoduleInProof_2 (W L p) ∘ algebraMap K L ∘ v = o.β ∘ submoduleInProof_2 (W K p) ∘ v from funext fun j => (o.boundedDegreeRename_2.2 _).symm] at f₁
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + n := by
    refine Nat.exists_eq_add_of_le' (Nat.le_of_mul_le_mul_left ?_ s0)
    have : r ≤ I.sup id := Finset.le_sup (f := id) hInrIdentity_17
    have : s * n + I.sup id ≤ p := lp
    omega
  have sc := submoduleMemSubring (i := i) (W ℚ p) (W K p) (W L p)
  obtain ⟨y₁, b⟩ : ∃ y, (letIToAlgebra o.β (submoduleInProof_2 _ h ^ p * arithmeticEqMvPolynomial D₁ (submoduleInProof_2 (W L p) ∘ z) * γ), y) ∈ subringInProof_10 (submoduleInProof_2 (W K p) ∘ v) i := by
    rw [finiteIndexInProof_19, show submoduleInProof_2 (W L p) h ^ p = (submoduleInProof_2 _ h ^ s) ^ j * submoduleInProof_2 _ h ^ (s * n + r) by
      rw [← pow_mul, ← pow_add, ← add_assoc, ← mul_add, ← valuationLtOne_3], mul_assoc (_ ^ j)]
    refine adjoinLeSubmodule (k := ValuationSubringOverCondition (W ℚ p)) _ (fun c => (sc c).elim fun q e => ⟨_, e.2.2.2 _, fun x => (e.2.2.1 x).2⟩) (t := submoduleInProof_2 _ '' analyticAtId)
      (t' := submoduleInProof_2 _ '' t r) (m := submoduleInProof_2 _ '' m) ?_ ?_ j ?_
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, e3Impl, e2⟩ := em ⟨x, a⟩
      refine ⟨⟨_, (tr.2 x e1).2.symm ▸ e3Impl.2.2⟩, ?_⟩
      rintro _ ⟨γ, b, rfl⟩
      rw [← submoduleIdentity_13 heightLeExp, ← submoduleIdentity_6 (pow_mem heightLeExp s) (e2 γ b).1, ← submoduleIdentity_6 (mul_mem (pow_mem heightLeExp s) (e2 γ b).1) e1]
      exact (e2 γ b).2
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, e2⟩ := (idealValuationSubring_2 r hInrIdentity_17).2.2 x a
      rw [mul_right_comm, ← submoduleIdentity_13 heightLeExp, ← submoduleIdentity_6 (pow_mem heightLeExp _) e1, ← submoduleIdentity_6 (mul_mem (pow_mem heightLeExp _) e1) prodApply]
      exact e2
    · obtain ⟨b1Impl, b2Impl, -⟩ := idealValuationSubring_2 r hInrIdentity_17
      rwa [← bG.1, ← b1Impl.1, ht, b2Impl, ← mul_assoc, ← pow_add]
  obtain ⟨y₂, b⟩ := frameSubring charPOfInjectiveAlgebraMapAlgebra differentiableAtEqToP isMaximalIffAlgebraMap hp o.β f₁ f₂ c (finiteIndexInProof_19 ▸ submoduleNeZero_3 J0Impl prodApply hLeSupRightIdentity_2) b
  obtain ⟨x, inlInProof, formallySmoothInProof_10, -, e, d⟩ : ∃ x ∈ span ℚ (lamGt_4 : Set L), x ∈ W L p ∧ T x ∈ W K p ∧ submoduleInProof_2 _ x = C γ ∧
      (submoduleInProof_2 _ κ * Algebra.trace _ _ (submoduleInProof_2 _ h * submoduleInProof_2 _ (arithmeticEqMvPolynomial D z) * C γ), submoduleInProof_2 _ (T x)) ∈ subringInProof_10 (submoduleInProof_2 (W K p) ∘ v) i := by
    refine span_induction (p := fun y _ => ∃ x ∈ span ℚ (lamGt_4 : Set L), x ∈ W L p ∧ T x ∈ W K p ∧ submoduleInProof_2 _ x = y ∧
      (submoduleInProof_2 _ κ * Algebra.trace _ _ (submoduleInProof_2 _ h * submoduleInProof_2 _ (arithmeticEqMvPolynomial D z) * y), submoduleInProof_2 _ (T x)) ∈ subringInProof_10 (submoduleInProof_2 (W K p) ∘ v) i) ?_
      ⟨0, zero_mem _, zero_mem _, by simp, submoduleEqZero, by
        rw [mul_zero, map_zero, mul_zero, map_zero, submoduleEqZero]; exact zero_mem _⟩ ?_ ?_ (bM.1.le (subset_span (valuationLtOne C c _ r hInrIdentity_17 valuationLtOne_3 γ hγ)))
    · rintro _ ⟨x, a, rfl⟩
      obtain ⟨e1, -, e2, e3Impl⟩ := mulBoundInProof_3 x a
      have := tr.2 _ (mul_mem (mul_mem heightLeExp prodApply) e1)
      refine ⟨x, subset_span a, e1, e2, rfl, ?_⟩
      rwa [← submoduleIdentity_6 heightLeExp prodApply, ← submoduleIdentity_6 (mul_mem heightLeExp prodApply) e1, this.2, ← submoduleIdentity_6 hCardEquiv.1 this.1]
    · rintro _ _ - - ⟨x, a1, a2, a3, rfl, a4Impl⟩ ⟨x', b1Impl, b2Impl, b3Impl, rfl, b4Impl⟩
      refine ⟨x + x', add_mem a1 b1Impl, add_mem a2 b2Impl, map_add T x x' ▸ add_mem a3 b3Impl, submoduleIdentity_15 a2 b2Impl, ?_⟩
      rw [map_add, submoduleIdentity_15 a3 b3Impl, mul_add, map_add, mul_add]
      exact add_mem a4Impl b4Impl
    · rintro c _ - ⟨x, a1, a2, a3, rfl, a4Impl⟩
      obtain ⟨q, q1Impl, q2Impl, e, b⟩ := sc c
      refine ⟨q • x, smul_mem _ q a1, ?_⟩
      rw [map_smul, Rat.smul_def, Rat.smul_def, submoduleIdentity_6 q2Impl a2, submoduleIdentity_6 q1Impl a3, mul_smul_comm, (e (_ * _)).2, map_smul, smul_eq_mul, mul_left_comm]
      exact ⟨mul_mem q2Impl a2, mul_mem q1Impl a3, (e _).1.symm, mul_mem (b _) a4Impl⟩
  rw [finiteIndexInProof_19] at b
  obtain ⟨x', a1, a2, a3⟩ := (natDegreeEqQ x inlInProof formallySmoothInProof_10).2 ((o.boundedDegreeRename_2.2 _).symm.trans (by
    rw [toPIdentity f₂.ind d (mul_mem hCardEquiv.2.2 b), submoduleEqZero, zero_mul, map_zero]))
  exact ⟨x', ⟨a1, (map_eq_zero (algebraMap K L)).1 a2⟩, a3.trans e⟩

end UniformBoundedness.ReductionModP.ValuationMapSumLtTheory
theorem UniformBoundedness.ReductionModP.val (evalEqPow : ProConditionCharPCondition) (indFinBasis : ProConditionFiniteDimensional) (charPOfInjectiveAlgebraMapAlgebra : DetConditionCharPCondition) (differentiableAtEqToP : DetCondition_2) (isMaximalIffAlgebraMap : MapsToBallCondition) : FiniteDimensionalFinrankCondition_2 := ValuationMapSumLtTheory.val evalEqPow indFinBasis charPOfInjectiveAlgebraMapAlgebra differentiableAtEqToP isMaximalIffAlgebraMap
