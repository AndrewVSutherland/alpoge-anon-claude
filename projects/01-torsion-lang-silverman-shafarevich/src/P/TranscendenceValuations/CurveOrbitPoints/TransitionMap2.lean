import P.TranscendenceValuations.CurveOrbitPoints.SequenceOfBlowups
import P.TranscendenceValuations.CurveOrbitPoints.AIdentity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ValuationHeightToolkit (affineHeightImpl modularFormCard valueGroupInProof Over)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition)
noncomputable section
variable {ι ι' τ τ' : Type}

section
variable [Fintype ι] [Fintype ι'] {D : ℕ → ℕ} {w : ℕ → ℝ}
def AffineHeightInlIdentityCondition (D : ℕ → ℕ) (w : ℕ → ℝ) (x : ι → Q) : Prop := ∃ c : ℕ, ∀ᶠ n in filterInProof_6, affineHeightImpl (inlIdentity n x) ≤ c * (D n : ℝ) ^ c * w n
def ElimInrCondition_2 (D : ℕ → ℕ) (w : ℕ → ℝ) : Prop := ∀ᶠ n in filterInProof_6, 1 ≤ D n ∧ 1 ≤ w n
theorem powBoundInProof_75 {D w : ℝ} (h : 1 ≤ D) (h' : 0 ≤ w) (a b : ℕ) :
    a * D ^ a * w + b * D ^ b * w ≤ (a + b : ℕ) * D ^ (a + b) * w := by
  rw [Nat.cast_add, add_mul, add_mul]
  gcongr <;> omega
theorem iffExistsCongrEventuallyCongr {a : Q} : AffineHeightSubfieldCondition D w a ↔ AffineHeightInlIdentityCondition D w ![1, a] := exists_congr fun _ => eventually_congr
  ((germEqOne (K := AlgebraicClosureCarrier)).mono fun n h => by rw [show inlIdentity n ![1, a] = ![1, residueEqZero a n] by ext i; fin_cases i; exacts [h, rfl]])
theorem AffineHeightInlIdentityCondition.algebraMapEqX_2 (p : ElimInrCondition_2 D w) {x : ι → Q} {z : ι' → Q} (h : AffineHeightInlIdentityCondition D w x) {g : Q} (g0Impl : g ≠ 0)
    (v : ∀ O : ValuationSubring Q, Over AlgebraicClosureCarrier O → ∀ i, O.valuation (g * z i) ≤ valueGroupInProof O x) : AffineHeightInlIdentityCondition D w z := by
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, .of_forall fun n => (ValuationHeightToolkit.affineHeightEqZero (residueEqZero 0 n)).trans_le (by simp)⟩
  obtain ⟨c, h⟩ := h
  obtain ⟨C, e⟩ := aevalEqPolynomial_2.affineHeightBound_5 z x z0 1 1 g0Impl fun O o => by
    rw [pow_one, pow_one, ← ValuationHeightToolkit.UltrafilterTendstoAtTopRepData.valuationIdentity_49]
    exact Finset.sup_le fun i _ => v O o i
  obtain ⟨b, hb⟩ := exists_nat_ge C
  refine ⟨c + b, ?_⟩
  filter_upwards [h, e, p] with n h e p
  have d1 : (1 : ℝ) ≤ D n := Nat.one_le_cast.2 p.1
  have := powBoundInProof_75 d1 (zero_le_one.trans p.2) c b
  have : (b : ℝ) * 1 * 1 ≤ b * D n ^ b * w n := by gcongr; exacts [one_le_pow₀ d1, p.2]
  rw [Nat.cast_one, one_mul, one_mul] at e
  exact le_trans e (by change affineHeightImpl (inlIdentity n x) + C ≤ _; linarith)
theorem AffineHeightInlIdentityCondition.mul (p : ElimInrCondition_2 D w) {x : ι → Q} {y : ι' → Q} (h : AffineHeightInlIdentityCondition D w x) (h' : AffineHeightInlIdentityCondition D w y) (x0 : x ≠ 0) (y0Impl : y ≠ 0) :
    AffineHeightInlIdentityCondition D w fun i : ι × ι' => x i.1 * y i.2 := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, h'⟩ := h'
  refine ⟨a + b, ?_⟩
  filter_upwards [h, h', p, valueNeZero_10 x0, valueNeZero_10 y0Impl, eventually_all.2 fun i : ι × ι' => mulIdentity_94 (x i.1) (y i.2)] with n h h' p u v e
  exact ((congrArg affineHeightImpl (_root_.funext e)).trans (ValuationHeightToolkit.affineHeightIdentity_3 u v)).trans_le
    ((add_le_add h h').trans (powBoundInProof_75 (Nat.one_le_cast.2 p.1) (zero_le_one.trans p.2) a b))
theorem valuationBound_34 (O : ValuationSubring Q) {x : ι → Q} {a : Q} (h : ∃ i, x i = a) : O.valuation a ≤ valueGroupInProof O x :=
  h.elim fun i e => e ▸ Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem AffineHeightInlIdentityCondition.evalLePow (p : ElimInrCondition_2 D w) {x : ι → Q} (h : AffineHeightInlIdentityCondition D w x) (i j : ι) : AffineHeightSubfieldCondition D w (x i / x j) := by
  rcases eq_or_ne (x j) 0 with e | e
  · exact iffExistsCongrEventuallyCongr.2 (AffineHeightInlIdentityCondition.algebraMapEqX_2 p (x := fun _ : Unit => 1) ⟨0, .of_forall fun n => (ValuationHeightToolkit.affineHeightEqZero (residueEqZero 1 n)).trans_le (by simp)⟩
      one_ne_zero fun O _ l => by fin_cases l <;> simp [e, valueGroupInProof])
  · exact iffExistsCongrEventuallyCongr.2 (h.algebraMapEqX_2 p e fun O _ l => by
      fin_cases l
      exacts [valuationBound_34 O ⟨j, (mul_one _).symm⟩, valuationBound_34 O ⟨i, (mul_div_cancel₀ _ e).symm⟩])
theorem pointsNeMvPolynomial (p : ElimInrCondition_2 D w) (s : Finset Q) (h : ∀ a ∈ s, AffineHeightSubfieldCondition D w a) : ∃ (ι : Type) (_ : Fintype ι) (x : ι → Q),
    AffineHeightInlIdentityCondition D w x ∧ (∃ i, x i = 1) ∧ ∀ a ∈ s, ∃ i, x i = a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, ⟨0, .of_forall fun n => (ValuationHeightToolkit.affineHeightEqZero (residueEqZero 1 n)).trans_le (by simp)⟩,
      ⟨(), rfl⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ι, _, x, a1, ⟨i, a2⟩, a3⟩ := ih fun b e => h b (Finset.mem_insert_of_mem e)
    exact ⟨_, inferInstance, _, a1.mul p (iffExistsCongrEventuallyCongr.1 (h a (Finset.mem_insert_self _ _)))
      (Function.ne_iff.2 ⟨i, a2.trans_ne one_ne_zero⟩) (Function.ne_iff.2 ⟨0, one_ne_zero⟩), ⟨(i, 0), by simp [a2]⟩,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨(i, 1), by simp [a2]⟩, fun b e => (a3 b e).elim fun l q => ⟨(l, 0), by simp [q]⟩⟩⟩
theorem iffSubfieldSubsetClosure (p : ElimInrCondition_2 D w) {a : Q} : a ∈ relIndexIdentity D w ↔ AffineHeightSubfieldCondition D w a := by
  refine ⟨fun h => ?_, fun h => Subfield.subset_closure h⟩
  have n0 : ∀ a : Q, ![1, a] ≠ 0 := fun a => Function.ne_iff.2 ⟨0, one_ne_zero⟩
  induction h using Subfield.closure_induction with
  | mem _ h => exact h
  | one => simpa using (AffineHeightInlIdentityCondition.evalLePow p (x := fun _ : Unit => 1) ⟨0, .of_forall fun n =>
      (ValuationHeightToolkit.affineHeightEqZero (residueEqZero 1 n)).trans_le (by simp)⟩ () ())
  | add a b _ _ h h' => exact iffExistsCongrEventuallyCongr.2 (((iffExistsCongrEventuallyCongr.1 h).mul p (iffExistsCongrEventuallyCongr.1 h') (n0 _) (n0 _)).algebraMapEqX_2 p one_ne_zero fun O _ l => by
      fin_cases l
      exacts [valuationBound_34 O ⟨(0, 0), rfl⟩, (congrArg _ (one_mul _)).trans_le
        (O.valuation.map_add_le (valuationBound_34 O ⟨(1, 0), mul_one _⟩) (valuationBound_34 O ⟨(0, 1), one_mul _⟩))])
  | neg a _ h => exact iffExistsCongrEventuallyCongr.2 ((iffExistsCongrEventuallyCongr.1 h).algebraMapEqX_2 p one_ne_zero fun O _ l => by
      fin_cases l
      exacts [valuationBound_34 O ⟨0, (one_mul _).symm⟩, ((congrArg _ (one_mul _)).trans (O.valuation.map_neg a)).trans_le
        (valuationBound_34 O ⟨1, rfl⟩)])
  | inv a _ h => simpa using (iffExistsCongrEventuallyCongr.1 h).evalLePow p 0 1
  | mul a b _ _ h h' => simpa using ((iffExistsCongrEventuallyCongr.1 h).mul p (iffExistsCongrEventuallyCongr.1 h') (n0 _) (n0 _)).evalLePow p (1, 1) (0, 0)
theorem univImage_14 (p : ElimInrCondition_2 D w) {z : ι → Q} (h : ∀ i, z i ∈ relIndexIdentity D w) : AffineHeightInlIdentityCondition D w z := by
  classical
  obtain ⟨_, _, x, a1, -, a3⟩ := pointsNeMvPolynomial p (Finset.univ.image z) (Finset.forall_mem_image.2 fun i _ => (iffSubfieldSubsetClosure p).1 (h i))
  exact a1.algebraMapEqX_2 p one_ne_zero fun O _ i => by rw [one_mul]; exact valuationBound_34 O (a3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
theorem isIntegralRange (p : ElimInrCondition_2 D w) : IsAlgebraicSubfieldCondition (relIndexIdentity D w) := fun a h => by
  classical
  obtain ⟨χ, m, e⟩ := h.isIntegral
  obtain ⟨_, _, x, a1, a2, a3⟩ := pointsNeMvPolynomial p ((Finset.range χ.natDegree).image fun i => (χ.coeff i : Q))
    (Finset.forall_mem_image.2 fun i _ => (iffSubfieldSubsetClosure p).1 (χ.coeff i).2)
  refine (iffSubfieldSubsetClosure p).2 (iffExistsCongrEventuallyCongr.2 (a1.algebraMapEqX_2 p one_ne_zero fun O _ l => ?_))
  rw [one_mul]
  fin_cases l
  · exact valuationBound_34 O a2
  refine not_lt.1 fun q : _ < O.valuation a => ?_
  have q1Impl : 1 < O.valuation a := ((map_one _).ge.trans (valuationBound_34 O a2)).trans_lt q
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul] at e
  refine (O.valuation.map_sum_lt (g := O.valuation a ^ χ.natDegree) (pow_ne_zero _ (zero_lt_one.trans q1Impl).ne')
    fun i hi => ?_).ne (by rw [eq_neg_of_add_eq_zero_left e, Valuation.map_neg, map_pow])
  rw [map_mul, map_pow]
  exact (mul_lt_mul_of_pos_right ((valuationBound_34 O (a3 _ (Finset.mem_image_of_mem _ hi))).trans_lt q)
    (pow_pos (zero_lt_one.trans q1Impl) i)).trans_le ((pow_succ' _ _).ge.trans (pow_le_pow_right₀ q1Impl.le (Finset.mem_range.1 hi)))
end

theorem IdealIndRenameBindData.degreeOfEqMinpoly {K : Type} [Field K] {σ : K →+* AlgebraicClosureCarrier} {m : ℕ} (C : IdealIndRenameBindData σ m) : PrImpl m (fun i => map σ (C.ι i)) (map σ C.q) :=
  ⟨⟨fun i => (C.hom.1 i).map σ, C.hom.2.map σ⟩, fun t h => C.wEqZero t fun i => (eval_map σ t _).symm.trans (h i), C.prime,
    by rw [← map_bind₁, C.on, map_zero]⟩
theorem CardSubMembershipCondition.logBound_2 {δ n : ℕ} (d : CardSubMembershipCondition δ n) : 1 ≤ d.D := (IdealIndRenameBindData.degreeOfEqMinpoly (d.C.C 0)).aIdentity.trans_le (d.C.le 0 (Nat.zero_le _))

namespace SequenceOfBlowups_2
variable {δ : ℕ} (S : SequenceOfBlowups_2 δ)
theorem degreeOfEqMinpoly (n : ℕ) (j : ℤ) : PrImpl (S.m n j) (S.ι n j) (map (S.d n).σ ((S.d n).C.C (S.subMembership n j)).q) := IdealIndRenameBindData.degreeOfEqMinpoly _
theorem wittVectorIdentity (n : ℕ) (j : ℤ) (t : Fin 2 → AlgebraicClosureCarrier) : mvPolynomialEqAeval (S.ι n j) t = ((S.d n).C.C (S.subMembership n j)).mvPolynomialEqAeval t :=
  _root_.funext fun _ => eval_map _ _ _
theorem subMembershipIdentity_8 (j : ℤ) (i : ℕ) : ∀ᶠ n in filterInProof_6, (S.subMembership n j : ℤ) = S.j₀ n + j ∧ S.subMembership n (j + i) = S.subMembership n j + i ∧
    S.subMembership n j + i ≤ 2 * (S.d n).J := (S.subInProof (j.natAbs + i)).mono fun n h => by simp only [subMembership]; omega
theorem powGt_23 : ElimInrCondition_2 (fun n => (S.d n).D) fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J := .of_forall fun n =>
  ⟨(S.d n).logBound_2, (S.d n).one.1.trans (le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (S.d n).one.2) (by positivity)))⟩
theorem mvPolynomialIffRange {a : Q} : a ∈ S.mvPolynomialInProof ↔ ∀ᶠ n in filterInProof_6, residueEqZero a n ∈ (S.d n).σ.range :=
  ⟨fun h => (Subfield.closure_le (t := subfieldGerm fun n => (S.d n).σ.fieldRange)).2 (fun _ h => h) h,
    fun h => Subfield.subset_closure h⟩
theorem aMemAlgebraicClosure_3 {a : Q} (h : ∀ᶠ n in filterInProof_6, residueEqZero a n ∈ (S.d n).σ.range) : a ∈ algebraicClosure S.mvPolynomialInProof Q :=
  (algebraicClosure S.mvPolynomialInProof Q).algebraMap_mem ⟨a, S.mvPolynomialIffRange.2 h⟩
theorem subfieldInProof_92 : IsAlgebraicSubfieldCondition S.subfieldInProof_5 := fun a h => isIntegralRange S.powGt_23 _ (h.ringHom_of_comp_eq
  ((algebraMap S.AlgebraicClosureMvPolynomialCarrier Q).restrict S.subfieldInProof_5 _ fun _ h => h) (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) (RingHom.injective _) rfl)
def Ext (b : ℕ) (E : ℕ → modularFormCard) : Prop :=
  ∀ᶠ n in filterInProof_6, (∀ x, (S.d n).σ x ∈ (E n).F) ∧ finrank ℚ (E n).F ≤ b * finrank ℚ (S.d n).K
theorem fin (s : Finset S.AlgebraicClosureMvPolynomialCarrier) : ∃ b E, S.Ext b E ∧ ∀ᶠ n in filterInProof_6, ∀ a ∈ s, residueEqZero (a : Q) n ∈ (E n).F := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun n => ⟨(S.d n).σ.toRatAlgHom.fieldRange,
      (AlgEquiv.ofInjectiveField (S.d n).σ.toRatAlgHom).toLinearEquiv.finiteDimensional⟩, .of_forall fun n => ⟨fun x => ⟨x, rfl⟩,
        (AlgEquiv.ofInjectiveField (S.d n).σ.toRatAlgHom).toLinearEquiv.finrank_eq.ge.trans_eq (one_mul _).symm⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨b, E, h1, h2⟩ := ih
    obtain ⟨χ, c0, e⟩ := mem_algebraicClosure_iff.1 a.2
    obtain ⟨P, p1, p2⟩ := aevalEqPolynomial_2.polynomialEqEval_10 (χ.map (algebraMap S.mvPolynomialInProof Q))
    have fd : ∀ n, FiniteDimensional (E n).F (IntermediateField.adjoin (E n).F {residueEqZero (a : Q) n}) := fun n =>
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    refine ⟨b * χ.natDegree, fun n => ⟨(IntermediateField.adjoin (E n).F {residueEqZero (a : Q) n}).restrictScalars ℚ,
      Module.Finite.trans (R := ℚ) (E n).F (IntermediateField.adjoin (E n).F {residueEqZero (a : Q) n})⟩, ?_, h2.mono fun n h =>
        Finset.forall_mem_insert _ _ _ |>.2 ⟨IntermediateField.mem_adjoin_simple_self (E n).F _, fun c q =>
          (IntermediateField.adjoin (E n).F {residueEqZero (a : Q) n}).algebraMap_mem ⟨_, h c q⟩⟩⟩
    have c1 := (Polynomial.map_ne_zero_iff (algebraMap S.mvPolynomialInProof Q).injective).2 c0
    filter_upwards [h1, p1, p2 a, cardInProof_23 (K := AlgebraicClosureCarrier), valueNeZero_130 (Polynomial.leadingCoeff_ne_zero.2 c1), (eventually_all_finset
      (χ.map (algebraMap S.mvPolynomialInProof Q)).support).2 fun i _ => S.mvPolynomialIffRange.1 (χ.coeff i).2] with n h1 p1 p2 z analyticAtInProof hc
    refine ⟨fun x => (IntermediateField.adjoin (E n).F {residueEqZero (a : Q) n}).algebraMap_mem ⟨_, h1.1 x⟩,
      (finrank_mul_finrank ℚ (E n).F (IntermediateField.adjoin (E n).F {residueEqZero (a : Q) n})).symm.trans_le
        ((Nat.mul_le_mul h1.2 ?_).trans_eq (mul_right_comm _ _ _))⟩
    obtain ⟨R, r⟩ : P n ∈ Polynomial.lifts (algebraMap (E n).F AlgebraicClosureCarrier) := (Polynomial.lifts_iff_coeff_lifts _).2 fun i =>
      (p1.2 i).elim (fun q => ⟨0, q.1.symm⟩) fun q => (hc i q.1).elim fun x y =>
        ⟨⟨_, h1.1 x⟩, y.trans (by rw [q.2, Polynomial.coeff_map]; rfl)⟩
    have r : R.map (algebraMap (E n).F AlgebraicClosureCarrier) = P n := r
    have intermediateFieldFrame : R ≠ 0 := fun q => (p1.2 _).elim (fun u => Polynomial.leadingCoeff_ne_zero.2 c1 u.2) fun u =>
      analyticAtInProof (u.2.symm.trans (by rw [← r, q, Polynomial.map_zero, Polynomial.coeff_zero]))
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _), ← Polynomial.natDegree_map (algebraMap S.mvPolynomialInProof Q),
      ← p1.1, ← r, Polynomial.natDegree_map]
    refine Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ intermediateFieldFrame ?_)
    rw [← Polynomial.eval_map_algebraMap, r]
    exact p2.1.symm.trans (by rw [Polynomial.eval_map_algebraMap, e]; exact z)
theorem submoduleMembership_2 {b : ℕ} {E : ℕ → modularFormCard} (h : S.Ext b E) {a : Q} (ha : ∀ᶠ n in filterInProof_6, residueEqZero a n ∈ (E n).F) :
    a ∈ algebraicClosure S.mvPolynomialInProof Q := by
  have : ∀ᶠ n in filterInProof_6, ∃ c : Fin (b + 1) → AlgebraicClosureCarrier, c ≠ 0 ∧ (∀ i, c i ∈ (S.d n).σ.range) ∧ ∑ i, c i * residueEqZero a n ^ (i : ℕ) = 0 := by
    filter_upwards [h, ha] with n h ha
    letI := ((S.d n).σ.codRestrict (E n).F h.1).toAlgebra
    have := Module.Finite.of_restrictScalars_finite ℚ (S.d n).K (E n).F
    have q := (finrank_mul_finrank ℚ (S.d n).K (E n).F).trans_le (h.2.trans_eq (mul_comm _ _))
    obtain ⟨c, c1, i, c0⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent (S.d n).K
      fun i : Fin (b + 1) => (⟨_, ha⟩ : (E n).F) ^ (i : ℕ) => by
        have := l.fintype_card_le_finrank.trans (Nat.le_of_mul_le_mul_left q finrank_pos)
        simp at this
    refine ⟨(S.d n).σ ∘ c, Function.ne_iff.2 ⟨i, (map_ne_zero _).2 c0⟩, fun i => ⟨_, rfl⟩, ?_⟩
    have := congrArg (E n).F.val c1
    rw [map_sum, map_zero] at this
    exact this
  obtain ⟨c, hc⟩ := this.choice
  obtain ⟨y, e⟩ := germIdentity c
  have m : ∀ i, y i ∈ S.mvPolynomialInProof := fun i => S.mvPolynomialIffRange.2 ((e.and hc).mono fun n q => (show residueEqZero (y i) n = c n i from congrFun q.1 i).symm ▸ q.2.2.1 i)
  obtain ⟨i, y0Impl⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.1 fun z : y = 0 => ((e.and hc).and cardInProof_23).exists.elim fun n q =>
    q.1.2.1 (q.1.1.symm.trans (z ▸ _root_.funext fun _ => q.2))
  refine mem_algebraicClosure_iff.2 ⟨∑ i : Fin (b + 1), Polynomial.monomial i ⟨y i, m i⟩, fun z => y0Impl ?_, ?_⟩
  · simpa [Polynomial.coeff_monomial, Fin.val_inj, Subtype.ext_iff] using congrArg (Polynomial.coeff · i) z
  · have : ∑ i, y i * a ^ (i : ℕ) = idealIdentity AlgebraicClosureCarrier (∑ i, residueEqZero (y i) * residueEqZero a ^ (i : ℕ)) := by
      simp only [map_sum, map_mul, map_pow, show ∀ a : Q, idealIdentity AlgebraicClosureCarrier (residueEqZero a) = a from germEqA]
    simp only [map_sum, Polynomial.aeval_monomial]
    exact this.trans (Germ.coe_eq.2 ((e.and hc).mono fun n q => by simpa [← q.1, inlIdentity] using q.2.2.2))

variable {A B : MvPolynomial τ S.AlgebraicClosureMvPolynomialCarrier}
theorem isHomogeneousInProof_8 {e : ℕ} (h : A.IsHomogeneous e) (n : ℕ) : (S.comapIffValuation_2 n A).IsHomogeneous e := aevalIdentityIsHomogeneous_2 (h.map _) n
theorem iffMapInjectiveAlgebraMap : A = B ↔ ∀ᶠ n in filterInProof_6, S.comapIffValuation_2 n A = S.comapIffValuation_2 n B :=
  (map_injective _ (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q).injective).eq_iff.symm.trans filterIff_14
theorem valueNeZero_223 (h : A ≠ 0) : ∀ᶠ n in filterInProof_6, S.comapIffValuation_2 n A ≠ 0 :=
  aevalIdentityNeZero_4 ((map_ne_zero_iff _ (map_injective _ (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q).injective)).2 h)
theorem addIdentity_614 (A B : MvPolynomial τ S.AlgebraicClosureMvPolynomialCarrier) : ∀ᶠ n in filterInProof_6, S.comapIffValuation_2 n (A + B) = S.comapIffValuation_2 n A + S.comapIffValuation_2 n B := by
  simpa only [comapIffValuation_2, map_add] using isAdicCompleteInProof_3 _ _
theorem mulEqVecMulVec (A B : MvPolynomial τ S.AlgebraicClosureMvPolynomialCarrier) : ∀ᶠ n in filterInProof_6, S.comapIffValuation_2 n (A * B) = S.comapIffValuation_2 n A * S.comapIffValuation_2 n B := by
  simpa only [comapIffValuation_2, map_mul] using aevalIdentityIdentity_36 _ _
theorem mvPolynomialIdentity_165 (c : S.AlgebraicClosureMvPolynomialCarrier) : ∀ᶠ n in filterInProof_6, S.comapIffValuation_2 n (C c : MvPolynomial τ _) = C (residueEqZero (c : Q) n) := by
  simp only [comapIffValuation_2, map_C]
  exact aevalIdentityIdentity_42 _
theorem mapXMvPolynomialEq (i : τ) : ∀ᶠ n in filterInProof_6, S.comapIffValuation_2 n (X i) = X i := by simpa only [comapIffValuation_2, map_X] using aevalIdentityIdentity_56 i
theorem pderivIdentity_44 (i : τ) (A : MvPolynomial τ S.AlgebraicClosureMvPolynomialCarrier) : ∀ᶠ n in filterInProof_6, S.comapIffValuation_2 n (pderiv i A) = pderiv i (S.comapIffValuation_2 n A) := by
  simpa only [comapIffValuation_2, ← pderiv_map] using aevalIdentityEqPderiv i _
theorem bindIdentity [Finite τ] (F : τ → MvPolynomial τ' S.AlgebraicClosureMvPolynomialCarrier) (A : MvPolynomial τ S.AlgebraicClosureMvPolynomialCarrier) :
    ∀ᶠ n in filterInProof_6, S.comapIffValuation_2 n (bind₁ F A) = bind₁ (fun i => S.comapIffValuation_2 n (F i)) (S.comapIffValuation_2 n A) := by
  simpa only [comapIffValuation_2, map_bind₁] using aevalIdentityEqBind _ _
theorem aevalEqEval_9 (y : τ → Q) (A : MvPolynomial τ S.AlgebraicClosureMvPolynomialCarrier) : ∀ᶠ n in filterInProof_6, residueEqZero (aeval y A) n = eval (inlIdentity n y) (S.comapIffValuation_2 n A) := by
  rw [aeval_def, ← eval_map]; exact evalIdentity_245 y _
theorem aevalIffEval {y : τ → Q} : aeval y A = 0 ↔ ∀ᶠ n in filterInProof_6, eval (inlIdentity n y) (S.comapIffValuation_2 n A) = 0 := by
  rw [aeval_def, ← eval_map]; exact evalEqZero_9
theorem evalEqPolynomial (y : τ → S.AlgebraicClosureMvPolynomialCarrier) (A : MvPolynomial τ S.AlgebraicClosureMvPolynomialCarrier) : ((eval y A : S.AlgebraicClosureMvPolynomialCarrier) : Q) = aeval (fun i => (y i : Q)) A :=
  eval₂_comp (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) y A
theorem transitionMapImpl [Finite τ] {Z : Finset (MvPolynomial τ S.AlgebraicClosureMvPolynomialCarrier)} (h : ∀ y, (∀ G ∈ Z, eval y G = 0) → eval y A = 0) :
    ∀ᶠ n in filterInProof_6, ∀ y, (∀ G ∈ Z, eval y (S.comapIffValuation_2 n G) = 0) → eval y (S.comapIffValuation_2 n A) = 0 := filterInProof_18 fun y => by
  by_cases e : ∀ G ∈ Z, aeval y G = 0
  · exact (S.aevalIffEval.1 (transfer (Z := Z) h y e)).mono fun _ a _ => a
  · push Not at e
    obtain ⟨G, a, b⟩ := e
    exact (filterInProof_14 (mt S.aevalIffEval.2 b)).mono fun _ c q => (c (q G a)).elim
theorem existsMonoMemRangeMapIffCoeffsSubset [Finite τ] (P : ℕ → MvPolynomial τ AlgebraicClosureCarrier) {b c : ℕ} {E : ℕ → modularFormCard} (h : S.Ext c E)
    (hP : ∀ᶠ n in filterInProof_6, (P n).totalDegree ≤ b ∧ ∀ α, (P n).coeff α ∈ (E n).F) : ∃ A, ∀ᶠ n in filterInProof_6, S.comapIffValuation_2 n A = P n := by
  obtain ⟨A, e⟩ := filterIdentity_34 P (hP.mono fun _ a => a.1)
  obtain ⟨A, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) (x := A)).2 fun a q => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 q
    exact ⟨⟨_, S.submoduleMembership_2 h (by filter_upwards [e, hP, mvPolynomialEqCoeff_9 (τ := τ) (K := AlgebraicClosureCarrier)] with n x y z using
        (by have w : (aevalIdentity_5 n A).coeff α ∈ (E n).F := x ▸ y.2 α; rw [z] at w; exact w))⟩, rfl⟩
  exact ⟨A, e⟩
theorem existsFinAnd [Finite τ] (P : ∀ n, MvPolynomial τ (S.d n).K) {b : ℕ} (hP : ∀ᶠ n in filterInProof_6, (P n).totalDegree ≤ b) :
    ∃ A, ∀ᶠ n in filterInProof_6, S.comapIffValuation_2 n A = map (S.d n).σ (P n) := by
  obtain ⟨c, E, h, -⟩ := S.fin ∅
  exact S.existsMonoMemRangeMapIffCoeffsSubset _ h ((h.and hP).mono fun n a => ⟨(Finset.sup_mono (support_map_subset _ _)).trans a.2,
    fun α => by rw [coeff_map]; exact a.1.1 _⟩)
theorem isHomogeneousInProof_56 {e : ℕ} (h : ∀ᶠ n in filterInProof_6, (S.comapIffValuation_2 n A).IsHomogeneous e) : A.IsHomogeneous e :=
  (isHomogeneousInProof_53 h).of_map (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q).injective
theorem existsMonoTotalDegreeLe {N e : ℕ} {e' : ℕ → ℕ} (e0 : 0 < e) (he : ∀ᶠ n in filterInProof_6, e' n = e) (F : ∀ n, EncPrimrecCondition (S.d n).K N (e' n)) :
    ∃ f : FunctionFieldHeights.EncPrimrecCondition S.AlgebraicClosureMvPolynomialCarrier N, f.d = e ∧ ∀ᶠ n in filterInProof_6, ∀ i, S.comapIffValuation_2 n (f.F i) = map (S.d n).σ ((F n).F i) := by
  choose G h using fun i => S.existsFinAnd (fun n => (F n).F i) (he.mono fun n a => ((F n).hom i).totalDegree_le.trans_eq a)
  refine ⟨⟨G, e, e0, fun i => S.isHomogeneousInProof_56 (((h i).and he).mono fun n a => by rw [a.1, ← a.2]; exact ((F n).hom i).map _),
    fun y z => by_contra fun y0Impl => ?_⟩, rfl, eventually_all.2 h⟩
  obtain ⟨n, a, b, c⟩ := ((valueNeZero_10 (y := fun i => (y i : Q)) fun q => y0Impl (_root_.funext fun i => Subtype.ext (congrFun q i))).and
    ((eventually_all.2 h).and (eventually_all.2 fun i => S.aevalIffEval.1
      ((S.evalEqPolynomial y (G i)).symm.trans (congrArg _ (z i)))))).exists
  exact ((F n).map (S.d n).σ).arithmeticActionNeZero a (_root_.funext fun i => (congrArg _ (b i)).symm.trans (c i))
theorem SubMembershipInlIdentityCondition.pow {S : SequenceOfBlowups_2 δ} {f : FunctionFieldHeights.EncPrimrecCondition S.AlgebraicClosureMvPolynomialCarrier 2} (h : S.SubMembershipInlIdentityCondition f) (l : ℕ) : ∀ᶠ n in filterInProof_6, ∀ y,
    (fun i => eval y (S.comapIffValuation_2 n ((f.pow l).F i))) = ((S.d n).f.up (S.d n).σ)^[l] y := by
  induction l with
  | zero => exact (eventually_all.2 fun i : Fin 3 => S.mapXMvPolynomialEq i).mono fun n a y =>
      _root_.funext fun i => (congrArg _ (a i)).trans (eval_X i)
  | succ l ih =>
    filter_upwards [ih, h.2, eventually_all.2 fun i => S.bindIdentity (f.pow l).F (f.F i)] with n a b c y
    rw [Function.iterate_succ_apply', ← a]
    exact _root_.funext fun i => (congrArg _ (c i)).trans ((evalIdentity_8 _ _ _).trans (by rw [b, eval_map]; rfl))
theorem SubMembershipInlIdentityCondition.pull {S : SequenceOfBlowups_2 δ} {f : FunctionFieldHeights.EncPrimrecCondition S.AlgebraicClosureMvPolynomialCarrier 2} (h : S.SubMembershipInlIdentityCondition f) (l : ℕ) (A : addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 2) : ∀ᶠ n in filterInProof_6, ∀ y,
    eval y (S.comapIffValuation_2 n ((f.pow l).pull A)) = eval (((S.d n).f.up (S.d n).σ)^[l] y) (S.comapIffValuation_2 n A) := by
  filter_upwards [h.pow l, S.bindIdentity (f.pow l).F A] with n a b y
  rw [← a]
  exact (congrArg _ b).trans (evalIdentity_8 _ _ _)
end SequenceOfBlowups_2

end
end ProjectiveDynamics.CurveOrbitUltraproduct
