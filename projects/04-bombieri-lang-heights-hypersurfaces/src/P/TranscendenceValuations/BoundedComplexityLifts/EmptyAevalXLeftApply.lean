import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal
import P.TranscendenceValuations.BoundedComplexityLifts.SumAlgEquivEncardCoeEqCoeFinsetCard
import P.TranscendenceValuations.BoundedComplexityLifts.SubIsSymm
import P.TranscendenceValuations.BoundedComplexityLifts.DNotMemAdjoin
import P.TranscendenceValuations.BoundedComplexityLifts.OptionEquivLeftMemToFinset
import P.TranscendenceValuations.BoundedComplexityLifts.BoundedDegreeRename
import P.TranscendenceValuations.BoundedComplexityLifts.HcAnd
import P.TranscendenceValuations.MordellLangCurves.DifferentialEqAevalAeval
set_option autoImplicit false
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights GrpLeadingCoeffNeZeroTheory EffectiveEliminationInputs.EffectiveForm
open EffectiveElimination (cMFieldProperties cardLeMinpoly xBound_2 addBound_16 unfoldContainsSpecialLinearLe)
open EffectiveElimination.B.Z (boundedDegree_10 mvPolynomialBound_3 boundedDegreeMvPolynomial_6 b1Impl boundedDegree_17 boundedDegree_11 boundedDegreeRename_3 boundedDegreeOptionEquivLeft_2 polynomialIdentity_3 optionEquivLeftEqAeval_5)
open Fintype (card)
open scoped Classical
noncomputable section
namespace BoundedComplexity.K
namespace addSubmonoidInProof

variable {ι σ κ : Type} {g g' : ℕ}
theorem boundedDegreeAeval_2 {P : MvPolynomial σ ℤ} (b : Bounded g P) {f : σ → MvPolynomial κ ℤ} (h : ∀ i, Bounded g' (f i)) :
    Bounded (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, k, -⟩ := EffectiveElimination.fromBlocksIdentity σ κ g g' P P
  exact k b f h
theorem boundedDegreeCard_21 [Fintype κ] {f : κ → MvPolynomial σ ℤ} (h : ∀ i, Bounded g (f i)) :
    Bounded (g + card κ) (∑ i, f i) ∧ Bounded (card κ * g) (∏ i, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ := EffectiveElimination.fromBlocksIdentity σ κ g g 0 0
  exact k _ f fun i _ => h i
theorem boundedDegreeSumAlgEquiv_4 {R : MvPolynomial (σ ⊕ κ) ℤ} (b : Bounded g R) (m : σ →₀ ℕ) : Bounded g ((sumAlgEquiv ℤ σ κ R).coeff m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ := EffectiveElimination.fromBlocksIdentity σ κ g g 0 0
  exact k R b m
theorem logHeightBound {P : MvPolynomial σ ℤ} (b : Bounded g P) : Bounded g (-P) ∧ ∀ i, Bounded (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, k, -, -, -, k', -⟩ := EffectiveElimination.fromBlocksIdentity σ σ g g P P
  exact ⟨k b, k' b⟩
theorem tendstoAtTop (g : ℕ) : g + 65536 ≤ EffectiveElimination.T 0 g := le_rfl
theorem linearIndependentIff (k g : ℕ) : 1 ≤ EffectiveElimination.T k g := le_trans (by decide : 1 ≤ 65536) (EffectiveElimination.containsSpecialLinear k g)
theorem submoduleInProof_36 {k a : ℕ} (h : a ≤ EffectiveElimination.T k g) (e : k ≤ 99 := by omega) : a ≤ U 1 g := h.trans (leRflLeRfl (c := 0) (xBound_3 0 g) e)
theorem sumIffAeval (j k n : ℕ) (h : j + k + 1 ≤ n := by omega) : EffectiveElimination.T j (EffectiveElimination.T k g) ≤ EffectiveElimination.T n g := EffectiveElimination.boxInProof (addBound_16 le_rfl) h le_rfl
theorem valuePos_17 {a : AlgebraicClosureCarrier} (h : matrixInProof_2 g a) : 1 ≤ g :=
  let ⟨_, o, d, _, e⟩ := UniqueAlgEquivFinprodInductionTheory.matrixIffNatDegree.1 h
  (Polynomial.natDegree_pos_of_aeval_root o e fun x z => by simpa using z).trans_le d
theorem matrixEqExp_3 {P : MvPolynomial σ AlgebraicClosureCarrier} (h : matrixInProof_9 g P) : 1 ≤ g := valuePos_17 (h.2 0)

def GaussianRealDistCondition (g : ℕ) : Finset AlgebraicClosureCarrier := (UniqueAlgEquivFinprodInductionTheory.logLeFinrank g).choose
theorem matrixIff_43 {a : AlgebraicClosureCarrier} : a ∈ GaussianRealDistCondition g ↔ matrixInProof_2 g a := (Set.ext_iff.1 (UniqueAlgEquivFinprodInductionTheory.logLeFinrank g).choose_spec.1 a).symm
theorem cardBound_254 : card (GaussianRealDistCondition g) ≤ EffectiveElimination.T 10 g := (Fintype.card_coe _).trans_le (UniqueAlgEquivFinprodInductionTheory.logLeFinrank g).choose_spec.2
theorem integralBound [Fintype σ] (c : card σ ≤ g) : card (σ ⊕ GaussianRealDistCondition g) ≤ EffectiveElimination.T 11 g :=
  Fintype.card_sum.trans_le (cMFieldProperties 1 10 (.add (.subInProof_2 (cardLeMinpoly 10 c)) (.subInProof_2 cardBound_254)))
theorem elimEqAeval [Fintype σ] (c : card σ ≤ g) {Q : MvPolynomial σ AlgebraicClosureCarrier} (h : matrixInProof_9 g Q) : ∃ P : MvPolynomial (σ ⊕ GaussianRealDistCondition g) ℤ,
    Bounded (EffectiveElimination.T 4 g) P ∧ ∀ (B : Type) [CommRing B] [Algebra AlgebraicClosureCarrier B] (ξ : σ → B),
      ez (Sum.elim ξ fun n : GaussianRealDistCondition g => algebraMap AlgebraicClosureCarrier B n) P = aeval ξ Q := by
  have x : ∀ {j}, EffectiveElimination.Le j (EffectiveElimination.T 0 g) g := .subInProof_2 (xBound_2 0 g)
  refine ⟨∑ m ∈ Q.support, rename Sum.inl (monomial m 1) * X (.inr ⟨_, matrixIff_43.2 (h.2 m)⟩),
    boundedDegree_10 (submoduleInProof_4.boundedDegreeMembership fun m k => submoduleInProof_4.boundedDegreeRename_2 m ((le_totalDegree k).trans h.1) _ _) ((Nat.add_le_add_left (submoduleInProof_4.valueEqZero_7 h.1) _).trans
      (cMFieldProperties 4 0 (.add (.add x .ackBound) (.pow (.add x .ackBound) (x.lamInProof_2 c))))), fun B _ _ ξ => ?_⟩
  rw [map_sum]
  conv_rhs => rw [Q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_rename, aeval_monomial, aeval_monomial, aeval_X, map_one, one_mul]
  exact mul_comm _ _
theorem matrixInProof_812 [Fintype ι] {c : ι → AlgebraicClosureCarrier} {H : MvPolynomial ι ℤ} (l : card ι ≤ g) (h : ∀ i, matrixInProof_2 g (c i)) (b : Bounded g H) :
    matrixInProof_2 (EffectiveElimination.T 20 g) (ez c H) :=
  ZeroOfEvalZeroRootsMapTheory.dNotMemAdjoin.2 ((GrpLeadingCoeffNeZeroTheory.vanishingIdealIff AlgebraicClosureCarrier Empty ι g Empty.elim c algebraicIndependent_empty_type (Nat.zero_le _) l fun i => ZeroOfEvalZeroRootsMapTheory.dNotMemAdjoin.1 (h i)).2.1 _
    ⟨H, 1, b, b1Impl, by rw [map_one]; exact one_ne_zero, by rw [map_one]; exact one_mul _⟩)
theorem trueGt [Fintype κ] {H : MvPolynomial ι ℤ} {f : ι → MvPolynomial κ AlgebraicClosureCarrier} (c : card κ ≤ g) (b : Bounded g H)
    (h : ∀ i, matrixInProof_9 g (f i)) : matrixInProof_9 (EffectiveElimination.T 31 g) (ez f H) := by
  refine ⟨(totalDegreeBound_33 f H fun i => (h i).1).trans (cMFieldProperties 1 0 (.mul (.subInProof_2 (cardLeMinpoly 0 b.1)) (.subInProof_2 (xBound_2 0 g)))), fun m => ?_⟩
  choose F hF e using fun i => elimEqAeval c (h i)
  have r : ez f H = ez (Sum.elim X fun n : GaussianRealDistCondition g => algebraMap AlgebraicClosureCarrier (MvPolynomial κ AlgebraicClosureCarrier) n) (aeval F H) :=
    (congrArg (fun c => ez c H) (_root_.funext fun i => ((e i _ X).trans (aeval_X_left_apply _)).symm)).trans (aevalIdentity_387 _ F H).symm
  rw [r, elimEqSumAlgEquiv (fun n : GaussianRealDistCondition g => (n : AlgebraicClosureCarrier))]
  exact (matrixInProof_812 cardBound_254 (fun n => (matrixIff_43.1 n.2).mono (xBound_2 10 g)) (boundedDegreeSumAlgEquiv_4 (boundedDegree_10 (boundedDegreeAeval_2 b hF)
    (cMFieldProperties 2 4 (.add (.subInProof_2 (xBound_2 4 g)) (.mul (.subInProof_2 (xBound_2 4 g)) (.subInProof_2 le_rfl))))) m)).mono (sumIffAeval 20 10 31)
theorem matrixBind_3 [Fintype σ] [Fintype κ] {P : MvPolynomial σ AlgebraicClosureCarrier} {f : σ → MvPolynomial κ AlgebraicClosureCarrier} (c : card σ ≤ g) (c' : card κ ≤ g)
    (h : matrixInProof_9 g P) (hf : ∀ i, matrixInProof_9 g (f i)) : matrixInProof_9 (EffectiveElimination.T 36 g) (bind₁ f P) := by
  obtain ⟨R, b, e⟩ := elimEqAeval c h
  have : matrixInProof_9 (EffectiveElimination.T 31 (EffectiveElimination.T 4 g)) (aeval f P) := by
    rw [← e _ f]
    refine trueGt (cardLeMinpoly 4 c') b ?_
    rintro (i | n)
    exacts [(hf i).mono (xBound_2 4 g), (matrixMvPolynomial_4 (matrixEqExp_3 h) (matrixIff_43.1 n.2)).mono (xBound_2 4 g)]
  exact this.mono (sumIffAeval 31 4 36)
theorem matrixBind_4 [Fintype σ] {P : MvPolynomial σ AlgebraicClosureCarrier} {f : σ → MvPolynomial σ AlgebraicClosureCarrier} (c : card σ ≤ g) (h : matrixInProof_9 g P)
    (hf : ∀ i, matrixInProof_9 g (f i)) (b : ℕ) : matrixInProof_9 ((GrpLeadingCoeffNeZeroTheory.A 0)^[b] g) ((bind₁ f)^[b] P) := by
  induction b with
  | zero => exact h
  | succ b ih =>
    have l := GrpLeadingCoeffNeZeroTheory.xLePow_2 0 b g
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (matrixBind_3 (c.trans l) (c.trans l) ih fun i => (hf i).mono l).mono (GrpLeadingCoeffNeZeroTheory.transEqPowIff 0 (by omega) le_rfl)
theorem existsDerivation_12 {P : MvPolynomial σ AlgebraicClosureCarrier} (h : matrixInProof_9 g P) (i : σ) : matrixInProof_9 (EffectiveElimination.T 21 g) (pderiv i P) := by
  refine ⟨(pderivEqTotalDegree P i).1.trans (cardLeMinpoly 21 h.1), fun m => ?_⟩
  have := tendstoAtTop g
  obtain e | ⟨m', n, l, e⟩ := (pderivEqTotalDegree P i).2 m
  · rw [e]; exact matrixInProof_239 (linearIndependentIff _ _)
  · rw [e]
    exact (matrixInProof_812 (g := EffectiveElimination.T 0 g) (Fintype.card_unit.trans_le (linearIndependentIff _ _)) (fun _ => (h.2 m').mono (xBound_2 0 g)) (boundedDegree_10 (boundedDegree_11 (mvPolynomialBound_3 ())
      (boundedDegreeMvPolynomial_6 (g := g) ((Int.natAbs_natCast n).trans_le ((l.trans h.1).trans Nat.lt_two_pow_self.le)))) (by omega))).mono (sumIffAeval 20 0 21)
theorem matrixAlgebraMap_3 {H : MvPolynomial σ ℤ} (b : Bounded g H) : matrixInProof_9 (g + 2) (map (algebraMap ℤ AlgebraicClosureCarrier) H) :=
  ⟨(totalDegreeBound_21 _ H).trans (b.1.trans le_self_add), fun m => ⟨X () - C (H.coeff m), pointSubmodule _, boundedDegree_17 (g := g + 1) (boundedDegree_10 (mvPolynomialBound_3 ()) (by omega))
    (boundedDegree_10 (boundedDegreeMvPolynomial_6 ((coeffLeSupport_2 H m).trans b.2)) (by omega)), by simp [coeff_map]⟩⟩
theorem mvPolynomialBound_29 [Fintype σ] (c : card σ ≤ g) : {P : MvPolynomial σ AlgebraicClosureCarrier | matrixInProof_9 g P}.encard ≤ (EffectiveElimination.T 21 g : ℕ) := by
  have : {P : MvPolynomial σ AlgebraicClosureCarrier | matrixInProof_9 g P} ⊆ (fun H => ez (Sum.elim X fun n : GaussianRealDistCondition g => algebraMap AlgebraicClosureCarrier (MvPolynomial σ AlgebraicClosureCarrier) n) H) ''
      {H | Bounded (EffectiveElimination.T 4 g) H} := fun P h =>
    let ⟨R, b, e⟩ := elimEqAeval c h; ⟨R, b, (e _ X).trans (aeval_X_left_apply _)⟩
  exact (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ((EffectiveElimination.B.LtRootMultiplicityIffIsRootIterateTheory.isTranscendenceBasisEqTrdeg _ _).trans (Nat.cast_le.2
    (addBound_16 (k := 12) (cMFieldProperties 1 11 (.add (.subInProof_2 (unfoldContainsSpecialLinearLe (by omega) le_rfl)) (.subInProof_2 (integralBound c))))))))
theorem pull {A L K : Type} [CommRing A] [IsDomain A] [CommRing L] [CommRing K] (φ : A →+* L) (hφ : Function.Injective φ)
    (ψ : A →+* K) {β : A} {t : σ → A} (n : β ≠ 0) (z : ψ β = 0) (h : AlgOfSize g (φ ∘ t) (φ β)) : Exceptional g (ψ ∘ t) := by
  obtain ⟨H, o, b, e⟩ := h
  have e' : aeval (fun o : Option σ => o.elim β t) H = 0 := hφ (by
    rw [polynomialIdentity_3, map_zero]
    exact (congrArg (fun c => aeval c H) (_root_.funext fun o => by cases o <;> rfl)).trans e)
  obtain ⟨j, a, d, hd⟩ := coeffDistinct_2 _ β n _ ((map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2 o) ((optionEquivLeftEqAeval_5 β t H).trans e')
  exact ⟨_, a, boundedDegreeOptionEquivLeft_2 b j, (polynomialIdentity_3 ψ t _).symm.trans ((congrArg ψ hd).trans (by rw [map_mul, z, zero_mul]))⟩

variable {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [Fintype κ] {y : κ → K} (i : AlgebraicIndependent AlgebraicClosureCarrier y) (c : card κ ≤ g)
section
include i
omit [Fintype κ] in
theorem normEqExp_6 : ¬ Exceptional g y := fun ⟨P, o, _, e⟩ =>
  o (algebraicIndependent_iff.1 (i.restrictScalars (algebraMap ℤ AlgebraicClosureCarrier).injective_int) P e)
include c
theorem matrixAlgebraMap_14 : (1 ≤ g → ∀ t, TotalDegreeCondition y g (y t)) ∧ ∀ a, matrixInProof_2 g a → TotalDegreeCondition y g (algebraMap AlgebraicClosureCarrier K a) :=
  (GrpLeadingCoeffNeZeroTheory.vanishingIdealIff K κ Empty g y Empty.elim i c (Nat.zero_le _) (·.elim)).2.2.2.2
theorem matrixElim_5 [Fintype σ] (c' : card σ ≤ g) {w : σ → K} (hw : ∀ l, TotalDegreeCondition y g (w l)) {a : K} (h : subringInProof_41 g w a) : TotalDegreeCondition y (EffectiveElimination.T 32 g) a := by
  obtain ⟨p, q, hp, hq, n, e⟩ := h
  obtain ⟨P, matrixInProof_86, ePImpl⟩ := elimEqAeval c' hp
  obtain ⟨Q, bQ, eQImpl⟩ := elimEqAeval c' hq
  rw [← eQImpl K w] at n e
  rw [← ePImpl K w] at e
  refine ((GrpLeadingCoeffNeZeroTheory.vanishingIdealIff K κ (σ ⊕ GaussianRealDistCondition g) (EffectiveElimination.T 11 g) y (Sum.elim w fun n : GaussianRealDistCondition g => algebraMap AlgebraicClosureCarrier K n) i (cardLeMinpoly 11 c) (integralBound c') ?_).2.1 a
    ⟨P, Q, boundedDegree_10 matrixInProof_86 (unfoldContainsSpecialLinearLe (by omega) le_rfl), boundedDegree_10 bQ (unfoldContainsSpecialLinearLe (by omega) le_rfl), n, e⟩).mono (sumIffAeval 20 11 32)
  rintro (l | n)
  exacts [(hw l).mono (xBound_2 11 g), ((matrixAlgebraMap_14 i c).2 _ (matrixIff_43.1 n.2)).mono (xBound_2 11 g)]
theorem encardBound_2 : {a | TotalDegreeCondition y g a}.encard ≤ (EffectiveElimination.T 12 g : ℕ) := by
  obtain ⟨s, l, h⟩ := EncardEqCoeToFinsetCardGrpTheory.logLeFinrank (c := g) (normEqExp_6 i)
  have x : ∀ {j}, EffectiveElimination.Le j (EffectiveElimination.T 0 g) g := .subInProof_2 (xBound_2 0 g)
  have a : g + card (Option κ) ≤ EffectiveElimination.T 2 g := by
    rw [Fintype.card_option]; exact cMFieldProperties 2 0 (.add x (.add (x.lamInProof_2 c) .ackBound))
  refine (Set.encard_le_encard (t := s) fun a k => h a k.2).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  exact l.trans (cMFieldProperties 1 11 (.mul (.subInProof_2 (addBound_16 (j := 8) (k := 2) a)) (.subInProof_2 (xBound_2 11 g))))
theorem mulLeMulRightMulLeMul {a : K} (h : TotalDegreeCondition y g a) (δ : Derivation AlgebraicClosureCarrier K K) (hδ : ∀ t, TotalDegreeCondition y g (δ (y t))) : TotalDegreeCondition y (EffectiveElimination.T 27 g) (δ a) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier K).injective
  obtain ⟨ρ, b, e, n⟩ := EffectiveElimination.B.LtRootMultiplicityIffIsRootIterateTheory.hcAnd K κ y a g (normEqExp_6 i) h.2
  have x : ∀ {j}, EffectiveElimination.Le j (EffectiveElimination.T 0 g) g := .subInProof_2 (xBound_2 0 g)
  have powBoundInProof_8 : EffectiveElimination.Le 4 (EffectiveElimination.T 0 g) (2 * (2 ^ g * g)) := .mul .ackBound (.mul (.pow .ackBound x) x)
  have k := ProjectiveDynamics.ArithmeticUnivCondition.differentialEqAevalAeval δ (fun o : Option κ => o.elim a y) ρ
  rw [e, map_zero, Fintype.sum_option] at k
  refine ((GrpLeadingCoeffNeZeroTheory.vanishingIdealIff K κ (Option κ ⊕ κ) (EffectiveElimination.T 6 g) y (Sum.elim (fun o => o.elim a y) fun t => δ (y t)) i (cardLeMinpoly 6 c) ?_ ?_).2.1 (δ a)
    ⟨-∑ t, X (.inr t) * rename .inl (pderiv (some t) ρ), rename .inl (pderiv none ρ),
      boundedDegree_10 (logHeightBound (boundedDegreeCard_21 fun t => boundedDegree_11 (mvPolynomialBound_3 _) (boundedDegreeRename_3 ((logHeightBound b).2 _) _)).1).1 (cMFieldProperties 6 0 (.add (.add .ackBound powBoundInProof_8) (x.lamInProof_2 c))),
      boundedDegree_10 (boundedDegreeRename_3 ((logHeightBound b).2 _) _) (cMFieldProperties 4 0 powBoundInProof_8), by rw [aeval_rename]; exact n, ?_⟩).mono (sumIffAeval 20 6 27)
  · rw [Fintype.card_sum, Fintype.card_option]
    exact cMFieldProperties 2 0 (.add (.add (x.lamInProof_2 c) .ackBound) (x.lamInProof_2 c))
  · rintro ((_ | t) | t)
    exacts [h.mono (xBound_2 6 g), (matrixAlgebraMap_14 i (cardLeMinpoly 6 c)).1 (linearIndependentIff _ _) t, (hδ t).mono (xBound_2 6 g)]
  · simp only [map_neg, map_sum, map_mul, aeval_rename, aeval_X]
    exact (mul_comm _ _).trans (eq_neg_of_add_eq_zero_left k.symm)
end
omit [Fintype κ] in
theorem exceptionalInProof_22 [Fintype σ] (c : card σ ≤ g) {z : σ → K} {P : MvPolynomial σ AlgebraicClosureCarrier} (o : P ≠ 0) (h : matrixInProof_9 g P) (e : aeval z P = 0) :
    Exceptional (EffectiveElimination.T 33 g) z := by
  obtain ⟨L, _, _, φ, hφ, i, v⟩ := mvPolynomialEqEval AlgebraicClosureCarrier σ
  have := tendstoAtTop g
  have s := (matrixElim_5 i (cardLeMinpoly 0 c) (cardLeMinpoly 0 c) ((matrixAlgebraMap_14 i (cardLeMinpoly 0 c)).1 (linearIndependentIff _ _)) (subringAeval (h.mono (xBound_2 0 g)) (by omega))).2
  rw [v] at s
  have r := pull φ.toRingHom hφ (aeval z : MvPolynomial σ AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] K).toRingHom (t := X) o e s
  rw [show ⇑(aeval z : MvPolynomial σ AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] K).toRingHom ∘ X = z from _root_.funext (aeval_X z)] at r
  exact monotoneInProof_8 (sumIffAeval 32 0 33) r
end addSubmonoidInProof
open addSubmonoidInProof
theorem mvPolynomialEqSum_5 : MvPolynomialTotalDegreeCondition_3 := fun K σ κ _ _ _ _ g c => by
  have hCardEqBy_13 : card σ ≤ g := by omega
  have hCardLeR_2 : card κ ≤ g := by omega
  have := tendstoAtTop g
  refine ⟨fun P h => ⟨fun e => ⟨(homogeneousComponentEqBind P e).trans h.1, fun m => ?_⟩, fun i => (existsDerivation_12 h i).mono (submoduleInProof_36 le_rfl),
    fun f hf => (matrixBind_3 hCardEqBy_13 hCardLeR_2 h hf).mono (submoduleInProof_36 le_rfl), fun f hf b l => (matrixBind_4 hCardEqBy_13 h hf b).mono
      ((GrpLeadingCoeffNeZeroTheory.ackBound_7 0 (by omega) le_rfl).trans (leRfl_22 (c := 0) (xBound_3 0 g))), fun f => ?_, fun a ha => ?_⟩, fun f hf => ⟨?_, ?_⟩,
    fun H b => matrixAlgebraMap_3 b, (mvPolynomialBound_29 hCardEqBy_13).trans (Nat.cast_le.2 (submoduleInProof_36 le_rfl)),
    (finrankEqSubmodule (mvPolynomialBound_29 hCardEqBy_13) Ideal.span fun I h => ⟨_, fun P p => p.2, h⟩).trans
      (Nat.cast_le.2 (submoduleInProof_36 (k := 23) (cMFieldProperties 2 21 (.pow .ackBound (.subInProof_2 le_rfl))))),
    fun z ⟨P, o, h, e⟩ => monotoneInProof_8 (submoduleInProof_36 le_rfl) (exceptionalInProof_22 hCardEqBy_13 o h e), fun y i => ⟨(encardBound_2 i hCardLeR_2).trans (Nat.cast_le.2 (submoduleInProof_36 le_rfl)),
      fun w hw => ⟨fun a h => (matrixElim_5 i hCardLeR_2 hCardEqBy_13 hw h).mono (submoduleInProof_36 le_rfl), fun δ hδ l => (mulLeMulRightMulLeMul i hCardLeR_2 (hw l) δ hδ).mono (submoduleInProof_36 le_rfl)⟩⟩⟩
  · rw [coeff_homogeneousComponent]
    split_ifs
    exacts [h.2 m, matrixInProof_239 (matrixEqExp_3 h)]
  · rw [renameEqBind]
    exact (matrixBind_3 (cardLeMinpoly 0 hCardEqBy_13) (cardLeMinpoly 0 hCardLeR_2) (h.mono (xBound_2 0 g)) fun i => matrixMvPolynomial_2 (by omega) _).mono (submoduleInProof_36 (sumIffAeval 36 0 37))
  · rw [← bindEqAeval_2 (κ := σ)]
    exact ((matrixBind_3 hCardEqBy_13 hCardEqBy_13 h fun i => matrixMvPolynomial_4 (matrixEqExp_3 h) (ha i)).2 0).mono (submoduleInProof_36 le_rfl)
  · rw [← (sumIdentity_408 f).1]
    exact (trueGt (cardLeMinpoly 0 hCardEqBy_13) (boundedDegree_10 (boundedDegreeCard_21 mvPolynomialBound_3).1 (by omega)) fun l => (hf l).mono (xBound_2 0 g)).mono (submoduleInProof_36 (sumIffAeval 31 0 32))
  · rw [← (sumIdentity_408 f).2]
    exact (trueGt hCardEqBy_13 (boundedDegree_10 (boundedDegreeCard_21 mvPolynomialBound_3).2 (by omega)) hf).mono (submoduleInProof_36 le_rfl)
end BoundedComplexity.K
