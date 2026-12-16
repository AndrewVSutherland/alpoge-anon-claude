import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal
import P.TranscendenceValuations.BoundedComplexityLifts.SubIsSymm
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UniformPoints.IdsLeSelfAddTheory.Y
open MvPolynomial IntermediateField Set GT BoundedComplexity GrpLeadingCoeffNeZeroTheory EffectiveEliminationInputs.EffectiveForm Function
open ValuationHeightToolkit (colLeSpan)
open FunctionFieldHeights (AlgebraicClosureCarrier)
open Fintype (card)
variable {K σ : Type} [Field K] [Fintype σ] {w : σ → K} {g n : ℕ}

theorem intermediateFieldGt {ι : Type} (y : ι → K) [CharZero K] :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (j : E →+* K) (x : ι → E), j ∘ x = y ∧ adjoin ℚ (range x) = ⊤ := by
  let E := Subfield.closure (range y)
  let x : ι → E := fun i => ⟨y i, Subfield.subset_closure ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, E.subtype, x, rfl, top_le_iff.1 fun a _ => ?_⟩
  obtain ⟨b, m, e⟩ := (Subfield.closure_le (t := (adjoin ℚ (range x)).toSubfield.map E.subtype)).2
    (range_subset_iff.2 fun i => ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ m
theorem valuationEqOne_4 {k ι : Type} [Field k] [Algebra k K] [Finite ι] {y : ι → K} (top : adjoin k (range y) = ⊤) :
    ∃ (r : ℕ) (φ : Fin r → ι), IsTranscendenceBasis k (y ∘ φ) := by
  have := isAlgebraic_adjoin_iff_top.1 ⟨fun x => isAlgebraic_algebraMap (⟨x, top.ge trivial⟩ : adjoin k (range y))⟩
  obtain ⟨T, hT, b⟩ := exists_isTranscendenceBasis_subset (R := k) (range y)
  have := ((finite_range y).subset hT).to_subtype
  choose φ hφ using fun i => hT ((Finite.equivFin T).symm i).2
  exact ⟨_, φ, (funext hφ : y ∘ φ = (↑) ∘ (Finite.equivFin T).symm) ▸ (isTranscendenceBasis_equiv _).2 b⟩
theorem mvPolynomialEqAlgebraMap_13 {A B ι : Type} [Field A] [CharZero A] [Field B] [CharZero B] (j : A →+* B) (x : ι → A) (P : MvPolynomial ι ℚ) :
    aeval (j ∘ x) P = 0 ↔ aeval x P = 0 := by
  rw [show aeval (j ∘ x) P = j (aeval x P) from (comp_aeval_apply x j.toRatAlgHom P).symm, map_eq_zero]

variable [Algebra AlgebraicClosureCarrier K]
theorem cardEqAdjoin (ids : AlgebraicIndependentMatrixCondition) (totalDegreeIffEval : UniformBounds.SubringContainsSpecialLinear_2) (s : MatrixSymCondition g w) (top : adjoin AlgebraicClosureCarrier (range w) = ⊤) (gt : GeneralType AlgebraicClosureCarrier K) (e : Fin (card σ) ≃ σ) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (n : ℕ) (x : Fin (card σ) → E) (T : Fin n → Fin (card σ)) (j : E →+* K), j ∘ x = w ∘ e ∧
      adjoin ℚ (range x) = ⊤ ∧ IsTranscendenceBasis ℚ (x ∘ T) ∧ (∀ b, AlgOfSize (U 40 (g + g)) (x ∘ T) (x b)) ∧ GeneralType ℚ E ∧
      IsTranscendenceBasis AlgebraicClosureCarrier (w ∘ e ∘ T) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier K).injective
  obtain ⟨E, _, _, j, x, hx, matrixAddBoundGt⟩ := intermediateFieldGt (w ∘ e)
  obtain ⟨n, T, b⟩ := valuationEqOne_4 (y := w ∘ e) (by rwa [e.surjective.range_comp])
  have le := Fintype.card_le_of_injective T (Injective.of_comp b.1.injective)
  rw [Fintype.card_fin (card σ)] at le
  have sz : ∀ b, AlgOfSize (U 40 (g + g)) (x ∘ T) (x b) := fun l => by
    obtain ⟨H, h0, h1, h2⟩ := ((ids K σ (Fin n) (g + g) (add_le_add s.1 (le.trans s.1)) w _ b.1).2.2 (s.mono le_self_add)
      (range_comp_subset_range (e ∘ T) w) (e l) (mem_algebraicClosure_iff.2 (b.isAlgebraic_field.isAlgebraic _))).2
    refine ⟨H, h0, h1, (map_eq_zero j).1 ((comp_aeval_apply _ j.toIntAlgHom H).trans (Eq.trans ?_ h2))⟩
    congr 2
    ext o
    cases o
    exacts [congrFun hx _, congrFun hx _]
  have i : AlgebraicIndependent ℚ (x ∘ T) := .of_comp j.toRatAlgHom (by
    rw [show j.toRatAlgHom ∘ x ∘ T = (w ∘ e) ∘ T from congrArg (· ∘ T) hx]
    exact b.1.restrictScalars (algebraMap ℚ AlgebraicClosureCarrier).injective)
  have tb : IsTranscendenceBasis ℚ (x ∘ T) := i.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 ⟨fun a =>
    mem_algebraicClosure_iff.1 ((adjoin_le_iff (T := (algebraicClosure (adjoin ℚ (range (x ∘ T))) E).restrictScalars ℚ)).2
      (range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (of_not_not fun c => ?_))) (matrixAddBoundGt.ge trivial))⟩)
  · refine ⟨E, _, inferInstance, n, x, T, j, hx, matrixAddBoundGt, tb, sz, totalDegreeIffEval ℚ AlgebraicClosureCarrier K E j.toRatAlgHom (show FG ⊤ from matrixAddBoundGt ▸ fg_adjoin_of_finite (finite_range x))
      ⟨top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun l => ⟨x (e.symm l), by simpa using congrFun hx (e.symm l)⟩))),
        b.cardinalMk_eq_trdeg.symm.trans tb.cardinalMk_eq_trdeg⟩ gt, b⟩
  · obtain ⟨H, h0, -, h2⟩ := sz l
    exact h0 ((((i.option_iff_transcendental _).2 c).restrictScalars (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero H h2)

theorem cardIdentity (ids : AlgebraicIndependentMatrixCondition) (totalDegreeIffEval : UniformBounds.SubringContainsSpecialLinear_2) (s : MatrixSymCondition g w) (gt : GeneralType AlgebraicClosureCarrier (adjoin AlgebraicClosureCarrier (range w))) (nb : adjoin AlgebraicClosureCarrier (range w) ≠ ⊥)
    (e : Fin (card σ) ≃ σ) : ∃ (E : Type) (_ : Field E) (_ : CharZero E) (n : ℕ) (x : Fin (card σ) → E) (T : Fin (n + 1) → Fin (card σ)),
      adjoin ℚ (range x) = ⊤ ∧ IsTranscendenceBasis ℚ (x ∘ T) ∧ (∀ b, AlgOfSize (U 40 (g + g)) (x ∘ T) (x b)) ∧ GeneralType ℚ E ∧
      AlgebraicIndependent AlgebraicClosureCarrier (w ∘ e ∘ T) ∧ ∀ y : σ → AlgebraicClosureCarrier, colLeSpan AlgebraicClosureCarrier w ≤ colLeSpan AlgebraicClosureCarrier y → ∀ (F : Type) [Field F] [CharZero F] (φ : F →+* AlgebraicClosureCarrier)
        (y' : Fin (card σ) → F), φ ∘ y' = y ∘ e → colLeSpan ℚ x ≤ colLeSpan ℚ y' := by
  let A := adjoin AlgebraicClosureCarrier (range w)
  let u : σ → A := fun i => ⟨w i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have top : adjoin AlgebraicClosureCarrier (range u) = ⊤ := lift_injective A (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)
  have id : colLeSpan AlgebraicClosureCarrier u = colLeSpan AlgebraicClosureCarrier w := Ideal.ext fun P => (map_eq_zero_iff A.val Subtype.val_injective).symm.trans
    (Eq.congr_left (comp_aeval_apply u A.val P))
  obtain ⟨E, _, _, n, x, T, j, hx, a1, a2, a3, a4Impl, b⟩ := cardEqAdjoin ids totalDegreeIffEval (w := u) ⟨s.1, id ▸ s.2⟩ top gt e
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier A).injective
  cases n with
  | zero =>
    have := b.isEmpty_iff_isAlgebraic.1 inferInstance
    refine (nb (eq_bot_iff.2 fun a m => ?_)).elim
    obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := AlgebraicClosureCarrier) (K := A)).2 ⟨a, m⟩
    exact IntermediateField.mem_bot.2 ⟨c, congrArg Subtype.val e⟩
  | succ n =>
    refine ⟨E, _, inferInstance, n, x, T, a1, a2, a3, a4Impl, b.1.map' (f := A.val) Subtype.val_injective, fun y h F _ _ φ y' e' P p => ?_⟩
    have := (id.trans_le h) (x := rename e (map (algebraMap ℚ AlgebraicClosureCarrier) P)) (by
      change aeval u _ = 0
      rw [aeval_rename, aeval_map_algebraMap, ← hx]
      exact (mvPolynomialEqAlgebraMap_13 j x P).2 p)
    change aeval y _ = 0 at this
    rw [aeval_rename, aeval_map_algebraMap, ← e'] at this
    exact (mvPolynomialEqAlgebraMap_13 φ y' P).1 this

theorem ackMembership (mNePolynomial : MvPolynomialTotalDegreeCondition_3) (idsInProof : SubringIdealCondition) {f : Fin (n + 1) → σ} (i : AlgebraicIndependent AlgebraicClosureCarrier (w ∘ f)) (c : card σ ≤ g) :
    ∃ P ∉ colLeSpan AlgebraicClosureCarrier w, matrixInProof_9 (U 4 g) P ∧ ∀ y : σ → AlgebraicClosureCarrier, (Exceptional g (y ∘ f) ∨ matrixInProof_2 (U 1 g) (y (f 0))) → eval y P = 0 := by
  have b1Impl : g + 65536 ≤ U 1 g := addBound_56 0 g
  have b2Impl : g + 65536 ≤ U 2 g := addBound_56 1 g
  have singleMembership := Injective.of_comp i.injective
  obtain ⟨P, p1, p2, p3Impl⟩ := ((idsInProof K σ Empty (U 2 g) (by simp; omega)).2.2.1 (colLeSpan AlgebraicClosureCarrier w) (RingHom.ker_isPrime _)).1
  refine ⟨P, p1, p2.mono (matrixInProof_45 le_rfl), fun y h => ?_⟩
  suffices ∃ Q ≠ 0, matrixInProof_9 (U 2 g) Q ∧ aeval (y ∘ f) Q = 0 by
    obtain ⟨Q, q0, q1Impl, q2Impl⟩ := this
    obtain ⟨R, rfl⟩ := p3Impl (rename f Q) (fun c => q0 (i.eq_zero_of_aeval_eq_zero Q ((aeval_rename _ _ _).symm.trans c))) (q1Impl.supportEqAlgebraMap (by omega) singleMembership)
    rw [map_mul, eval_rename, ← coe_aeval_eq_eval]
    exact mul_eq_zero_of_left q2Impl _
  have le := (Fintype.card_le_of_injective f singleMembership).trans c
  rcases h with ⟨H, h0, h1, h2⟩ | h
  · exact ⟨_, (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℤ AlgebraicClosureCarrier).injective_int)).2 h0,
      ((mNePolynomial K _ Empty g (by simpa using le)).2.2.1 H h1).mono (by omega), by rwa [aeval_map_algebraMap]⟩
  · have := ((mNePolynomial K (Fin (n + 1)) (Fin 2) (U 1 g) (by rw [Fintype.card_fin 2]; omega)).2.1 ![C (y (f 0)), monomial (Finsupp.single 0 1) ((-1 : ℤ) : AlgebraicClosureCarrier)]
      (Fin.forall_fin_two.2 ⟨matrixMvPolynomial_4 (by omega) h, submoduleMonomial (by omega) (matrixInProof_176 (by simp; omega)) (by simp; omega)⟩)).1
    refine ⟨_, fun c => ?_, this.mono (matrixInProof_45 le_rfl), by simp [eval_monomial]⟩
    simpa [eval_monomial] using congrArg (MvPolynomial.eval fun _ => y (f 0) + 1) c

theorem existsNumberFieldFinrank (g : ℕ) : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (φ : F →+* AlgebraicClosureCarrier), Module.finrank ℚ F ≤ U 1 g ∧
    (NumberField.discr F).natAbs ≤ U 1 g ∧ (∀ a ∈ intermediateFieldAlgebraicNumbers_2 g, ∃ b, φ b = a) ∧ ∀ b (c : ℕ), g ≤ c → Height.logHeight₁ b ≤ c → matrixInProof_2 (U 1 c) (φ b) := by
  obtain ⟨i, a, b⟩ := (ackBound g).2.2.2.2.2.2
  refine ⟨intermediateFieldAlgebraicNumbers_2 g, _, i, (intermediateFieldAlgebraicNumbers_2 g).subtype, a.trans (leRflLeRfl (xBound_3 0 _)), b.trans (leRflLeRfl (xBound_3 0 _)), fun a m => ⟨⟨a, m⟩, rfl⟩,
    fun x c l h => ((ackBound c).2.2.1 _ (adjoinMonoLe l x.2) ?_).mono (leRflLeRfl (xBound_3 0 _))⟩
  have e : GrpAlgebraicClosureTheory.affineHeightEqLogHeight x.1 = Height.logHeight₁ x / Module.finrank ℚ (intermediateFieldAlgebraicNumbers_2 g) := GrpAlgebraicClosureTheory.xMemCard.heightIdentity_8 ⟨intermediateFieldAlgebraicNumbers_2 g, i.to_finiteDimensional⟩ x
  exact e.trans_le ((div_le_self (Height.zero_le_logHeight₁ x) (Nat.one_le_cast.2 Module.finrank_pos)).trans h)
end UniformPoints.IdsLeSelfAddTheory.Y
