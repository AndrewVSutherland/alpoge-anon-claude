import P.MixedShimuraVarieties.MixedLieSubalgebras.LieSub
import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.MixedShimuraVarieties.MixedCaseAssembly.IdealEqLog

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open MixedShimura PureShimura PureShimura.L MixedShimura.L MixedShimura.SubmoduleFinAttributeCandData SiegelModularVarieties.F MixedShimura.FinModelModelPData MvPolynomial Module Matrix
open SiegelModularVarieties (IdealIndRenameBindData)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem monoDepGt (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (sumMemMap : SubMembershipIsFormCondition) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (aevalEqZero : SubgroupZModSubmoduleCondition) (sg : StarRingEndNcardCondition) (addBoundLieClosure : AlgebraicNumbersCondition_3) {k : ℕ} (finsuppAntidiagIffDegree : ModSpecTheory.ModelSubmoduleSubmoduleCondition k)
    (rel : ModSpecTheory.InfinitePlaceSubfieldCondition k) (finsuppStrictBound : ModSpecTheory.InfinitePlaceSubmoduleCondition k) (al : ModSpecTheory.MatrixOptCondition k) {S : EvenAevalIdentityValuationData} {g M : ℕ} (lv : MixedSiegelBounds.subringInProof k g M) (h3 : 3 ∣ M) {b : toLexInProof g M} {E' E₂ : Dt} {e'}
    {h : AdelicGaloisAction.SubgroupZModCondition_2 (E := E') e'} {e₂} (h₂ : AdelicGaloisAction.SubgroupZModCondition_2 (E := E₂) e₂) {l : b.B.L b.r} {𝔮 lieInProof_139 subInProof_23} {ptrInProof : OptimalSubvarieties.distLeAdd g b.r M subInProof_23} {t c} (fb : AddSubgroupDiffDifferentiableData S b)
    (modelInProof_50 : AddSubgroupDiffDifferentiableData S ⟨b.r, subInProof_23, ptrInProof, b.B.up h⟩) {x₁} (n₁ : SubSubmoduleCondition l x₁) (q₁ : OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 x₁.1) (u : OptimalSubvarieties.detNeAlgebraMap g b.𝔲 ≤ l.1) (sc : Sc h e₂ l 𝔮 lieInProof_139 subInProof_23 t c) :
    (∀ x, SubSubmoduleCondition l x → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 x.1 → minpolyIdentity l x = minpolyIdentity l x₁ ∧ ∃ x', submoduleInProof_25 l lieInProof_139 t x x') ∧ ∃ R : fb.aevalIdentity_2.ValuationSubmonoidCondition modelInProof_50.aevalIdentity_2, R.lam + finrank ℚ b.𝔲 = minpolyIdentity l x₁ ∧
      ∀ p p', R.R p p' ↔ p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧ ∃ x ∈ fixedFieldMemIcc M {p}, ∃ x' ∈ fixedFieldMemIcc (B := b.B.up h) M {p'},
        OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 x.1 ∧ submoduleInProof_25 l lieInProof_139 t x x' := by
  replace al := al g M lv
  replace finsuppStrictBound := finsuppStrictBound g M lv
  replace finsuppAntidiagIffDegree := finsuppAntidiagIffDegree g M lv
  replace rel := rel g M lv
  have M0 := lv.1
  have s := sc.sl
  have bs := fun D => ((S.C D).base M M0 h3).1
  have L := (l1 g b.r b.B).2
  have u₁ := le_inf_iff.1 s.le.2.2.2
  have ex : ∀ x, SubSubmoduleCondition l x → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 x.1 → ∃ x', submoduleInProof_25 l lieInProof_139 t x x' := fun x n q =>
    let ⟨T', a1, a2, _⟩ := s.ex _ q
    let ⟨y', b1Impl, b2Impl⟩ := sc.fullEqSingle _ n.2
    ⟨(T', y'), n, a1, a2, b1Impl, b2Impl⟩
  have matrixInProof_8 : ∀ x, SubSubmoduleCondition l x → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 x.1 → minpolyIdentity l x = minpolyIdentity l x₁ := fun x n q => by
    obtain ⟨x', w⟩ := ex x n q
    obtain ⟨x'', w'⟩ := ex x₁ n₁ q₁
    have e2 := (a.l.conjInProof_7 g b.r _ _ _ b.𝔲 _ _ _ s u q w.2.1 w.2.2.1).2.1
    have e4 := (a.l.conjInProof_7 g b.r _ _ _ b.𝔲 _ _ _ s u q₁ w'.2.1 w'.2.2.1).2.1
    have e5 := q.minpolyIdentityIdentity a.l q₁
    have e6 := w.2.2.1.minpolyIdentityIdentity a.l w'.2.2.1
    obtain ⟨c1, c2, -⟩ := minpolyIdentityIdentity_2 (B := b.B) a sumMemMap n.1
    obtain ⟨d1, d2, -⟩ := minpolyIdentityIdentity_2 (B := b.B) a sumMemMap n₁.1
    have c3Impl := minpolyIdentityBound_2 c1 d1.1
    have ofNatCond := minpolyIdentityBound_2 d1 c1.1
    have ofNatCond_2 := minpolyIdentityBound_2 (filterEqY a sumMemMap n).1 n₁.2.1
    have dvdRflAlg := minpolyIdentityBound_2 (filterEqY a sumMemMap n₁).1 n.2.1
    rw [MixedShimura.L.minpolyIdentityIdentity a n.1.2.1, MixedShimura.L.minpolyIdentityIdentity a n.1.2.1]; omega
  let b' : toLexInProof g M := ⟨b.r, subInProof_23, ptrInProof, b.B.up h⟩
  let R := fun (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ fixedFieldMemIcc M {p}, ∃ x' ∈ fixedFieldMemIcc (B := b.B.up h) M {p'}, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 x.1 ∧ submoduleInProof_25 l lieInProof_139 t x x'
  have cl : ClosedImpl (b.B.X b.r ×ˢ (b.B.up h).X b.r) (mvPolynomialIsHomogeneous_3 (fun x (i : _ × _) => b.θ S x.1 i.1 * b'.θ S x.2 i.2) AlgebraicNumbersImpl) {p | R p.1 p.2} := by
    obtain ⟨𝔥, G, -, -, hLowIff, mapDomainEqDegree⟩ := sc.two
    have := rel h3 b.r _ _ b.𝒟 ptrInProof b.B (b.B.up h) E₂ e₂ 𝔥 G _ _ _ _ _ _ AlgebraicNumbersImpl h₂ (bs _) (bs _) le_rfl (fun y => addBoundLieClosure _ _ M y M0 h3)
      (fun y => addBoundLieClosure _ _ M y M0 h3) fun Y hY => by
        obtain ⟨T, T', e, a1, a2, a3⟩ := (hLowIff Y).1 hY
        refine ⟨T, T', e, fun Z z Z' z' => (hLowIff _).2 ⟨Z, Z', rfl, a1.submoduleSubmoduleIff.1 (OptimalSubvarieties.submoduleSubmoduleInclusion (u.trans s.le.1) _ z),
          a2.submoduleSubmoduleIff.1 (OptimalSubvarieties.submoduleSubmoduleInclusion u₁.1 _ z'), z'.1, ?_⟩⟩
        simpa using sub_mem (add_mem (OptimalSubvarieties.integralBoundBound_2 u₁.2 z'.2) a3.2) (OptimalSubvarieties.integralBoundBound_2 u z.2)
    simp only [mapDomainEqDegree] at this
    convert this using 1
    exact Set.ext fun p => and_assoc.symm
  have hContinuousEqContinuousOfFinite := ((sg _ _ _ _ _ _ _ _ _ _ fb.model modelInProof_50.model).2 AlgebraicNumbersImpl _ fun p q => ⟨q.1, q.2.1⟩).1 cl
  have ad := fun (b : toLexInProof g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have hAevalIdentityEqMinpolyIdentity : ∀ (b : toLexInProof g M) (φ : AddSubgroupDiffDifferentiableData S b), ∀ p ∈ b.B.X b.r, ∀ x ∈ fixedFieldMemIcc M {p}, x ∈ b.B.X b.r ∧ φ.aevalIdentity_2.sd p + finrank ℚ b.𝔲 = minpolyIdentity (lieInProof_2 b.𝔲 x) x := by
    rintro b φ p hp _ ⟨γ, c, δ, d, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    obtain ⟨t1, -, t2⟩ := submoduleSubmoduleIdentity_2 traceMemSpan l1 b.𝒟.symm (OptimalSubvarieties.baseVarInProof_2 a.l c) (subMembershipLePow x₀.lv _ h3 d) hp
    exact ⟨t1, (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _) _ p (((l1 g b.r b.B).2 _ p).1 (ad b p hp)).1 le_sup_right).2.trans t2.symm⟩
  have auxTerm : ∀ p ∈ b.B.X b.r, ∀ p' ∈ (b.B.up h).X b.r, ∀ x ∈ fixedFieldMemIcc M {p}, ∀ x' ∈ fixedFieldMemIcc (B := b.B.up h) M {p'}, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 x.1 → submoduleInProof_25 l lieInProof_139 t x x' →
      modelInProof_50.aevalIdentity_2.sd p' + minpolyIdentity (l ⊓ lieInProof_2 b.𝔲 x) x = fb.aevalIdentity_2.sd p + finrank ℚ b.𝔲 := fun p hp p' hp' x c x' d q w => by
    have y1Impl := (aevalEqZero g b.r b.B _ _ h l _ _ b.𝔲 _ _ x x' s u q w).1
    have y2 := (hAevalIdentityEqMinpolyIdentity b fb p hp x c).2
    have hRLeY : modelInProof_50.aevalIdentity_2.sd p' + finrank ℚ subInProof_23 = minpolyIdentity (lieInProof_2 subInProof_23 x') x' := (hAevalIdentityEqMinpolyIdentity b' modelInProof_50 p' hp' x' d).2
    omega
  have lieSubalgebraLieSpan : finrank ℚ b.𝔲 ≤ minpolyIdentity l x₁ := by
    obtain ⟨-, c1, c2, -⟩ := (l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x₁ (((L l x₁).2 n₁).2.1 ((L l x₁).2 n₁).1)
    have := (((L l x₁).2 n₁).2.2.2 _ c1).2.2.1
    rwa [inf_eq_right.2 (show (OptimalSubvarieties.detNeAlgebraMap g b.𝔲, ⊥) ≤ l from ⟨u, bot_le⟩), c2] at this
  have mvPolynomialInProof_5 : ∀ x z, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 x.1 → z ∈ submoduleSubmodule l x → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 z.1 := fun x z q m => q.submoduleSubmoduleIff.1 (OptimalSubvarieties.submoduleSubmoduleInclusion s.le.1 _ m.1)
  refine ⟨fun x n q => ⟨matrixInProof_8 x n q, ex x n q⟩,
    ⟨R, minpolyIdentity l x₁ - finrank ℚ b.𝔲, fun p p' r => ⟨r.1, r.2.1, ?_, ?_, ?_⟩, hContinuousEqContinuousOfFinite⟩, Nat.sub_add_cancel lieSubalgebraLieSpan, fun _ _ => Iff.rfl⟩
  · intro c₀ c
    obtain ⟨t₁, -, t2, t3Impl⟩ := existsAlgebraicNumbers (S := fb.aevalIdentity_2) (S' := modelInProof_50.aevalIdentity_2) (R := R) hContinuousEqContinuousOfFinite
    have sep := (finsuppAntidiagIffDegree b.r subInProof_23 ptrInProof h3 (b.B.up h) _ _ _ (bs _)).2
    choose! φ hφ using ex
    refine (a.G.f.coeffX_4 _ (countableDetIdentity_2 _)).2.1 _ ((Set.countable_range fun q : SiegelModularVarieties.submoduleAddSubmonoid (g + b.r) × memPts b.B.D.n =>
      b'.θ S (φ (valuationStrictBound q.1 q.2 p)) c / b'.θ S (φ (valuationStrictBound q.1 q.2 p)) c₀).mono ?_)
    rintro _ ⟨σ, hσ, rfl⟩
    have hq : ∀ z ∈ AlgebraicNumbersImpl, σ z = z := fun z q => hσ z (le_sup_left (a := AlgebraicNumbersImpl) q)
    obtain ⟨p₁, c1, -⟩ := modelInProof_50.spec.overSpec σ (hq _ (OptimalSubvarieties.algebraicNumbersIffIsAlgebraic.2 modelInProof_50.alg)) p' r.2.1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (fb.model.ne p r.1)
    have mvPolynomialInProof : σ (b.θ S p k) ≠ 0 := (map_ne_zero σ).2 hk
    obtain ⟨-, -, _, ⟨γ, -, δ, -, p₀, e, rfl⟩, x', d, q, w⟩ := t3Impl σ (fun z q => hq z (t2 q)) p p' p p₁ r ⟨r.1, r.1, b.θ S p k / σ (b.θ S p k),
      div_ne_zero hk mvPolynomialInProof, funext fun i => by
        have : σ (b.θ S p i / b.θ S p k) = b.θ S p i / b.θ S p k := hσ _ (le_sup_right (a := AlgebraicNumbersImpl) (Subfield.subset_closure ⟨k, i, rfl⟩))
        rw [map_div₀, div_eq_div_iff mvPolynomialInProof hk] at this
        show b.θ S p i = b.θ S p k / σ (b.θ S p k) * σ (b.θ S p i)
        rw [div_mul_eq_mul_div, eq_div_iff mvPolynomialInProof, ← this, mul_comm]⟩ c1
    rw [show p₀ = p from e] at w q
    have w' := hφ _ w.1 q
    have minInProof : x' ∈ (b.B.up h).X b.r := ⟨w.2.1.1, w.2.2.2.1.1⟩
    obtain ⟨p₂, e₂', o, -⟩ := xMembership_5 a (Set.singleton_subset_iff.2 c1.2.1) d
    rw [show p₂ = p₁ from e₂'] at o
    have nu := ((l1 g b.r (b.B.up h)).1 subInProof_23 ptrInProof.symm x' minInProof).2.1
    have z1Impl := (sep x' minInProof p₁ c1.2.1).2 (lieSubset (Set.singleton_subset_iff.2 (((l1 g b.r _).2 _ _).2 nu).1) o)
    have hTMembership_2 := (a.l.conjInProof_7 g b.r _ _ _ b.𝔲 _ _ _ s u q w.2.1 w.2.2.1).2.2.le ⟨w'.2.1, w.2.2.1.submoduleSubmoduleIff.2 w'.2.2.1⟩
    have e2 := (aevalEqZero g b.r b.B _ _ h l _ _ b.𝔲 _ _ _ x' s u q w).2.2 _ w'
    have e1 := (minpolyIdentityIdentity_2 (B := b.B.up h) a sumMemMap nu.1).2.2 _ hTMembership_2
    have z2Impl := (sep x' minInProof _ ⟨w'.2.1.1, w'.2.2.2.1.1⟩).2 (xMembership ⟨hTMembership_2, by
      have b0Impl : inrGtEqMatrix (b.B.up h) (OptimalSubvarieties.detNeAlgebraMap g subInProof_23) ≤ ⊥ := fun c hc => b.B.singleIdentity_6.1 (((LieSubalgebra.mem_bot _).1
        (factorialBoundBound a (lieSubalgebraLieSpanMonoLe ((nonnegativeBound_5 a nu.1.2.1).1.trans nonnegativeIdentity_2.le) hc))).trans (map_zero _).symm)
      have e3Impl := sub_eq_zero.1 (xEqZero_3.le (submoduleIff_2.2 b0Impl e1.2))
      rw [show (b.B.up h).filterInProof_4 (φ _) = (b.B.up h).filterInProof_4 x' from congrArg₂ (AdelicGaloisAction.degreeOfEqMinpoly e') e3Impl e2]
      exact ⟨nu.2.1, by simp⟩⟩)
    refine ⟨(γ, δ), (mulNeZeroSmulSmul z2Impl z1Impl c c₀).trans ?_⟩
    rw [map_div₀]
    exact mulNeZeroSmulSmul c1.2.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩ c c₀
  · obtain ⟨hp, hp', x, c, x', d, q, w⟩ := r
    have y1Impl := auxTerm p hp p' hp' x c x' d q w
    have y2 := (((L l x).2 w.1).2.2.2 _ ((L _ x).1 (ad b x (hAevalIdentityEqMinpolyIdentity b fb p hp x c).1)).1).2.2.1
    have hRLeY := matrixInProof_8 x w.1 q
    exact (by omega : ∀ s s' k u m m', s' + k = s + u → k ≤ m → m = m' → u ≤ m' → s ≤ s' + (m' - u)) _ _ _ _ _ _ y1Impl y2 hRLeY lieSubalgebraLieSpan
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 (modelInProof_50.model.ne p' r.2.1)
    have := countableDetIdentity_2 (b'.θ S p')
    obtain ⟨K, K1, K2, subgroupInProof_7⟩ : ∃ K : Subfield ℂ, IsAlgClosed K ∧ OptimalSubvarieties.detIdentity_2 AlgebraicNumbersImpl (b'.θ S p') ≤ K ∧ ∀ t ∈ K, IsAlgebraic (OptimalSubvarieties.detIdentity_2 AlgebraicNumbersImpl (b'.θ S p')) t :=
      ⟨(algebraicClosure (OptimalSubvarieties.detIdentity_2 AlgebraicNumbersImpl (b'.θ S p')) ℂ).toSubfield, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
        fun z q => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨z, q⟩ : OptimalSubvarieties.detIdentity_2 AlgebraicNumbersImpl (b'.θ S p'))), fun _ q => mem_algebraicClosure_iff.1 q⟩
    have n0 := fb.model.ne p r.1
    have s0 := closedConditionProdIdentity (S := fb.aevalIdentity_2) (K := K) a.G r.1
    have hOfRealRatCastIdentity : AlgebraicNumbersImpl ≤ K := le_sup_left.trans K2
    have hAlgOfSize : ∀ w ∈ fb.aevalIdentity_2.prodIdentity_3 K p, R w p' := fun w hw => by
      obtain ⟨𝓕, f1, f2⟩ := cl
      refine (Set.ext_iff.1 f2 (w, p')).2 ⟨⟨hw.1, r.2.1⟩, fun F hF => ?_⟩
      have z := ((Set.ext_iff.1 f2 (p, p')).1 r).2 F hF
      obtain ⟨j, P, q1Impl, q2Impl, rfl⟩ := f1 hF
      have ev : ∀ w, eval (b.θ S w) (bind₁ (fun i => MvPolynomial.X i.1 * C (totalDegreeEqAeval (b'.θ S) k p' i.2)) P) =
          (b'.θ S p' k)⁻¹ ^ j * eval (fun i => b.θ S w i.1 * b'.θ S p' i.2) P := fun w => by
        rw [OptimalSubvarieties.evalIdentity_8, ← OptimalSubvarieties.mvPolynomialIdentity_2 q1Impl]
        congr 2; funext i; simp only [map_mul, eval_X, eval_C, totalDegreeEqAeval, Pi.smul_apply, smul_eq_mul]; ring
      have := hw.2 _ ⟨1 * j, _, q1Impl.aeval _ fun i => (isHomogeneous_X ℂ i.1).mul (isHomogeneous_C _ _),
        OptimalSubvarieties.overBind (fun m => hOfRealRatCastIdentity (q2Impl m)) _ fun i => (OptimalSubvarieties.overMvPolynomial K _).mul (OptimalSubvarieties.overMvPolynomial_2 (K2 (le_sup_right (a := AlgebraicNumbersImpl)
          (Subfield.subset_closure ⟨k, i.2, rfl⟩)))), rfl⟩ ((ev p).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev w).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hk))
    have hCountableRange := al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
    have evalEqFderiv := (finsuppStrictBound b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)).2
    have statement_eq_proof_type : ∀ x z x', submoduleInProof_25 l lieInProof_139 t x x' → submoduleInProof_25 l lieInProof_139 t z x' → z ∈ submoduleSubmodule l x := fun x z x' c d =>
      ⟨⟨d.1.1.1, by simpa using sub_mem c.2.1.2 d.2.1.2⟩, d.1.2.1, by simpa using sub_mem c.2.2.2.1.2 d.2.2.2.1.2⟩
    obtain ⟨_, ⟨x', d, x, ⟨q, w⟩, rfl⟩, hZImpl⟩ := evalEqFderiv _ {Z | ∃ x' ∈ fixedFieldMemIcc (B := b.B.up h) M {p'}, ∃ x, (OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 x.1 ∧ submoduleInProof_25 l lieInProof_139 t x x') ∧ Z = fixedFieldMemIcc M (submoduleSubmodule l x)} s0
      ((Set.countable_range fun q : SiegelModularVarieties.submoduleAddSubmonoid (g + b.r) × memPts b.B.E.n =>
        fixedFieldMemIcc M {x | submoduleInProof_25 l lieInProof_139 t x (valuationStrictBound (B := b.B.up h) q.1 q.2 p')}).mono (by
          rintro _ ⟨_, ⟨γ, -, δ, -, p₀, e, rfl⟩, x, ⟨-, w⟩, rfl⟩
          rw [show p₀ = p' from e] at w
          exact ⟨(γ, δ), congrArg _ (Set.ext fun z => ⟨statement_eq_proof_type x z _ w, w.move l1⟩)⟩))
      (by rintro _ ⟨_, -, x, w, rfl⟩; exact (hCountableRange l x w.2.1 u).1.1) fun w hw => by
        obtain ⟨c1, -, x, c, x', d, q⟩ := hAlgOfSize w hw
        obtain ⟨w₀, e, o, -⟩ := xMembership_5 a (Set.singleton_subset_iff.2 c1) c
        rw [show w₀ = w from e] at o
        exact ⟨_, ⟨x', d, x, q, rfl⟩, lieSubset (Set.singleton_subset_iff.2 ((L l x).2 q.2.1).1) o⟩
    obtain ⟨z, z1Impl, z2Impl, -, powMemAddSubmonoid, finCasesExacts⟩ := matrixEqCard a x₀.lv traceMemSpan l1 b.𝒟.symm h3 (fun l x u v => (hCountableRange l x u v).1.1) (noeth a.G fb.aevalIdentity_2).empty evalEqFderiv
      w.1 u r.1 s0 (OptimalSubvarieties.aMemDetLog _ _ r.1) hZImpl (OptimalSubvarieties.detLogIdentity (OptimalSubvarieties.closedInProof hOfRealRatCastIdentity (closedAlgebraicNumbers_2 (S := fb.aevalIdentity_2) a.G r.1)) (fb.spec.least p r.1).1.2)
    have y1Impl := auxTerm p r.1 p' r.2.1 z z2Impl x' d (mvPolynomialInProof_5 _ _ q z1Impl) (w.move l1 z1Impl)
    have y2 := (hCountableRange _ z powMemAddSubmonoid (le_inf u le_sup_right)).2
    have hRLeY := mono (S := fb.aevalIdentity_2) a.G finCasesExacts
    have maxInProof := (prodIdentityIdentity (S := fb.aevalIdentity_2) (K := K) a.G a.k r.1).trans (((a.k.hRK _ _ _ _ _ n0 n0).2.2.2 K K2).2 subgroupInProof_7)
    exact (by omega : ∀ s s' k u d o e, s' + k = s + u → d + u = k → o ≤ d → o = e → s' + e ≤ s) _ _ _ _ _ _ _ y1Impl y2 hRLeY maxInProof
end MixedShimuraBounds
