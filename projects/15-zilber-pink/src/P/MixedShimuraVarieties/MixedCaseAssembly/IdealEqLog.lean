import P.MixedShimuraVarieties.MixedCaseAssembly.MonoDepGt2
import P.MixedShimuraVarieties.MixedCaseAssembly.TwoFamGenSymData
import P.MixedShimuraVarieties.LieAlgebraLifts.Nonnegative

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura PureShimura.L MixedShimura.L SubmoduleFinAttributeCandData SiegelModularVarieties.F FinModelModelPData MvPolynomial Module Matrix
open SiegelModularVarieties (IdealIndRenameBindData)
open OptimalSubvarieties (PrimesPminLogPminData.mono PrimesPminLogPminData.depGt)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def idealEqLog (D : Dt) (U W : CoeffConstantZeroCondition D.n) : CoeffConstantZeroCondition D.n where
  carrier := {a | ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ W}
  add_mem' := fun a b x u => by rw [addIdentity_2, add_mulVec]; exact add_mem (a x u) (b x u)
  zero_mem' := fun x _ => by rw [valueEqZero, zero_mulVec]; exact zero_mem _
  smul_mem' := fun c _ a x u => by rw [matrixMapSmulEq, smul_mulVec]; exact W.smul_mem c (a x u)
theorem submoduleIff_29 {D : Dt} {U W : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ} : y ∈ submoduleInProof_2 (idealEqLog D U W) ↔ ∀ x ∈ U, ad D.L ℝ y *ᵥ isAdicCompleteIdeal x ∈ submoduleInProof_2 W := by
  simp only [toRMemSubmodule, matrixIdentityMapNegEq]
  exact ⟨fun h x u φ => h φ x u, fun h φ x u => h x u φ⟩
theorem subInProof_122 {D : Dt} {U W : CoeffConstantZeroCondition D.n} (h : W ≤ U) : D.Sub (idealEqLog D U W) := fun a u b v x w => by
  rw [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (u _ (h (v x w))) (v _ (h (u x w)))
theorem existsSubSubmodule {E E₂ : Dt} {f f' : Fin E.n → Fin E₂.n} (i : L.toLexInProof E₂ E f) (i' : L.toLexInProof E₂ E f') {U : CoeffConstantZeroCondition E.n} (s : E.Sub U) (t : MatrixMvPolynomialCondition E.n ℤ) :
    ∃ G, E₂.Sub G ∧ ∀ z, z ∈ submoduleInProof_2 G ↔ (∀ x ∈ U, ad E.L ℝ (z ∘ f) *ᵥ isAdicCompleteIdeal x ∈ submoduleInProof_2 U) ∧ z ∘ f' - z ∘ f ∈ submoduleInProof_2 U ∧
      ∀ a ∈ U, ad E.L ℚ a *ᵥ zeroLocusGt t = 0 → AdelicGaloisAction.HdImpl E (z ∘ f') a := by
  let C := U ⊓ idealEqLog E (Submodule.span ℚ {zeroLocusGt t}) ⊥
  have hC : ∀ a, a ∈ C ↔ a ∈ U ∧ ad E.L ℚ a *ᵥ zeroLocusGt t = 0 := fun a => and_congr_right fun _ =>
    ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h x u => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 u
      rw [mulVec_smul, h, smul_zero]; exact zero_mem _⟩
  refine ⟨bkImpl f (idealEqLog E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ f' - LinearMap.funLeft ℚ ℚ f) ⊓ bkImpl f' (idealEqLog E C ⊥),
    fun a u b v => ⟨⟨i.intermediateFieldGt (subInProof_122 le_rfl) a u.1.1 b v.1.1, ?_⟩, i'.intermediateFieldGt (subInProof_122 bot_le) a u.2 b v.2⟩, fun z => ?_⟩
  · have u1 : a ∘ f' - a ∘ f ∈ U := u.1.2
    have v1 : b ∘ f' - b ∘ f ∈ U := v.1.2
    show (ad E₂.L ℚ a *ᵥ b) ∘ f' - (ad E₂.L ℚ a *ᵥ b) ∘ f ∈ U
    rw [i, i']
    convert add_mem (s _ u1 _ v1) (sub_mem (u.1.1 _ v1) (v.1.1 _ u1)) using 1
    show _ = _ + (ad E.L ℚ (a ∘ f) *ᵥ _ - ad E.L ℚ (b ∘ f) *ᵥ _)
    rw [mulVecDotProductEq (b ∘ f)]
    simp only [subIdentity, sub_mulVec, mulVec_sub]; abel
  · rw [submoduleIdentity_4, submoduleIdentity_4, Submodule.mem_inf, Submodule.mem_inf, submoduleIff_17, submoduleIff_17, submoduleIff_29, submoduleIff_29, xEqZero_3, and_assoc]
    refine and_congr_right fun _ => and_congr ?_ ⟨fun h a u v => h a ((hC a).2 ⟨u, v⟩), fun h a u => h a ((hC a).1 u).1 ((hC a).1 u).2⟩
    simp only [toRMemSubmodule]
    refine forall_congr' fun φ => Iff.of_eq (congrArg (· ∈ U) (funext fun k => ?_))
    simp [LinearMap.funLeft_apply]
theorem sIdentity_15 {g r : ℕ} {a b c d : SiegelModularVarieties.Pt (g + r)} (h : OptimalSubvarieties.boundedDegreeMembership a b = OptimalSubvarieties.boundedDegreeMembership c d) : a = c ∧ b = d := by
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  exact ⟨this.1, this.2.2.2⟩
theorem mulNeZeroSmulSmul {κ : Type} {x y z : κ → ℂ} (h : IdealIndRenameBindData x y) (h' : IdealIndRenameBindData x z) (i j : κ) : y i / y j = z i / z j := by
  obtain ⟨s, a, rfl⟩ := h
  obtain ⟨s', a', rfl⟩ := h'
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ a, mul_div_mul_left _ _ a']
theorem countableDetIdentity_2 {κ : Type} [Fintype κ] (x : κ → ℂ) : Countable (OptimalSubvarieties.detIdentity_2 AlgebraicNumbersImpl x) := by
  rw [OptimalSubvarieties.detIdentity_2, ← Subfield.closure_eq AlgebraicNumbersImpl, ← Subfield.closure_union, ← Cardinal.mk_le_aleph0_iff]
  refine (Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.Countable.le_aleph0 (OptimalSubvarieties.algebraicNumbersCountable_2.union ?_)) le_rfl)
  exact (Set.countable_range fun p : κ × κ => x p.2 / x p.1).mono (by rintro _ ⟨a, b, e⟩; exact ⟨(a, b), e.symm⟩)

theorem monoDepGt (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (y₀ : SubgroupZModSpanIdentityDerivation) (sumMemMap : SubMembershipIsFormCondition) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (aevalEqZero : SubgroupZModSubmoduleCondition) (sg : StarRingEndNcardCondition) (finsuppAntidiagIffDegree : ModelSubmoduleSubmoduleCondition) (addBoundLieClosure : AlgebraicNumbersCondition_3) (rel : InfinitePlaceSubfieldCondition)
    (finsuppStrictBound : InfinitePlaceSubmoduleCondition) (al : MatrixOptCondition) : InfinitePlaceSubgroupZModCondition_2 := by
  intro S g
  refine PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (al g) (finsuppStrictBound g)) (PrimesPminLogPminData.depGt (finsuppAntidiagIffDegree g) (PrimesPminLogPminData.depGt (rel g) (a.b.conjInProof_8 g)))) ?_
  rintro M M0 ⟨⟨al, finsuppStrictBound⟩, finsuppAntidiagIffDegree, rel, mu⟩ h3 f b l x₁ n₁ u
  have bs := fun D => ((S.C D).base M M0 h3).1
  have L := (l1 g b.r b.B).2
  obtain ⟨𝔭, p1, p2⟩ := (a.l.extInProof_3 g b.r).2.1
  have aMembership : ∀ T, OptimalSubvarieties.SubSubmoduleCondition l.1 T ↔ OptimalSubvarieties.IntegralIdentityLogCondition (𝔭 ⊓ l.1.normalizer) T := fun T => ⟨fun h => (p2 T h.1).1.normalizerInProof a.l h, fun h =>
    (((a.l.extInProof_3 g b.r).2.2 T h.1).2.2.2.1 _ n₁.1.2.1).2 ((h.subDepLeU a.l).trans inf_le_right)⟩
  obtain ⟨lieInProof_139, subInProof_23, -, s, -⟩ := a.l.hSLImpl g b.r _ l.1 b.𝔲 _ ((aMembership _).1 n₁.1) (le_inf (fun A h => (p1 A).2 (n₁.1.2.1 A h)) l.1.le_normalizer) inf_le_right u
  have u₁ := le_inf_iff.1 s.le.2.2.2
  obtain ⟨ptrInProof⟩ := mu b.r subInProof_23 (OptimalSubvarieties.isSymmInProof_9 a.l u₁.2 n₁.1.2.1)
  obtain ⟨t₀, ht⟩ := y₀.isUnitEqResidue b.B.E
  obtain ⟨N, hN⟩ := (x₀.addBound_3 _ _ _ n₁.2).1
  obtain ⟨v, hvImpl⟩ := ((x₀.addBound_3 _ _ _ n₁.2).2.1 N).1 hN
  obtain ⟨E', e', h⟩ := y₀.pd b.B.DsImpl b.B.E
  obtain ⟨E₂, e₂, h₂⟩ := y₀.pd b.B.E E'
  have ex : ∀ x, SubSubmoduleCondition l x → ∃ x', submoduleInProof_25 l lieInProof_139 (v *ᵥ t₀) x x' := fun x n =>
    let ⟨T', a1, a2, _⟩ := s.ex _ ((aMembership _).1 n.1)
    let ⟨y', b1Impl, b2Impl⟩ := y₀.t1 _ t₀ _ _ N v ht n.2 hvImpl
    ⟨(T', y'), n, a1, a2, b1Impl, b2Impl⟩
  have matrixInProof_8 : ∀ x, SubSubmoduleCondition l x → minpolyIdentity l x = minpolyIdentity l x₁ := fun x n => by
    obtain ⟨x', w⟩ := ex x n
    obtain ⟨x'', w'⟩ := ex x₁ n₁
    have e2 := (a.l.conjInProof_7 g b.r _ _ _ b.𝔲 _ _ _ s u ((aMembership _).1 n.1) w.2.1 w.2.2.1).2.1
    have e4 := (a.l.conjInProof_7 g b.r _ _ _ b.𝔲 _ _ _ s u ((aMembership _).1 n₁.1) w'.2.1 w'.2.2.1).2.1
    have e5 := ((aMembership _).1 n.1).minpolyIdentityIdentity a.l ((aMembership _).1 n₁.1)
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
    ∃ x ∈ fixedFieldMemIcc M {p}, ∃ x' ∈ fixedFieldMemIcc (B := b.B.up h) M {p'}, submoduleInProof_25 l lieInProof_139 (v *ᵥ t₀) x x'
  have cl : ClosedImpl (b.B.X b.r ×ˢ (b.B.up h).X b.r) (mvPolynomialIsHomogeneous_3 (fun x (i : _ × _) => b.θ S x.1 i.1 * b'.θ S x.2 i.2) AlgebraicNumbersImpl) {p | R p.1 p.2} := by
    obtain ⟨𝔥, hLowIff⟩ := (a.l.lieCondition g b.r g b.r).2.2.2 (𝔭 ⊓ l.1.normalizer) l.1 lieInProof_139 (fun A h => (p1 A).1 h.1) s.le.1 s.le.2.1 s.le.2.2.1
    obtain ⟨G, g1, g2⟩ := existsSubSubmodule (f' := (e₂ ∘ .inr) ∘ (e' ∘ .inr)) (inlInProof_17 h₂)
      (fun K _ c d => by rw [← Function.comp_assoc, inrInProof_5 h₂, inrInProof_5 h]; rfl) n₁.2.2.1 (v *ᵥ t₀)
    have := rel h3 b.r _ _ b.𝒟 ptrInProof b.B (b.B.up h) E₂ e₂ 𝔥 G _ _ _ _ _ _ AlgebraicNumbersImpl h₂ (bs _) (bs _) le_rfl (fun y => addBoundLieClosure _ _ M y M0 h3)
      (fun y => addBoundLieClosure _ _ M y M0 h3) fun Y hY => by
        obtain ⟨T, T', e, a1, a2, a3⟩ := (hLowIff Y).1 hY
        refine ⟨T, T', e, fun Z z Z' z' => (hLowIff _).2 ⟨Z, Z', rfl, a1.submoduleSubmoduleIff.1 (OptimalSubvarieties.submoduleSubmoduleInclusion (u.trans s.le.1) _ z),
          a2.submoduleSubmoduleIff.1 (OptimalSubvarieties.submoduleSubmoduleInclusion u₁.1 _ z'), z'.1, ?_⟩⟩
        simpa using sub_mem (add_mem (OptimalSubvarieties.integralBoundBound_2 u₁.2 z'.2) a3.2) (OptimalSubvarieties.integralBoundBound_2 u z.2)
    have mapDomainEqDegree : ∀ z z', KeepKeepData b.B (b.B.up h) e₂ 𝔥 G z z' ↔ submoduleInProof_25 l lieInProof_139 (v *ᵥ t₀) z z' := fun z z' => by
      have q1Impl : AdelicGaloisAction.degreeOfEqMinpoly e₂ (b.B.filterInProof_4 z) ((b.B.up h).filterInProof_4 z') ∘ (e₂ ∘ .inl) = b.B.filterInProof_4 z := funext fun i => inlIdentity_8 i
      have q2Impl : AdelicGaloisAction.degreeOfEqMinpoly e₂ (b.B.filterInProof_4 z) ((b.B.up h).filterInProof_4 z') ∘ ((e₂ ∘ .inr) ∘ (e' ∘ .inr)) = z'.2 := funext fun i => (inrIdentity_3 _).trans (inrIdentity_3 i)
      have q3Impl := g2 (AdelicGaloisAction.degreeOfEqMinpoly e₂ (b.B.filterInProof_4 z) ((b.B.up h).filterInProof_4 z'))
      rw [q1Impl, q2Impl] at q3Impl
      refine ⟨fun ⟨c1, c2, _, c3Impl⟩ => ?_, fun w => ⟨(hLowIff _).2 ⟨_, _, rfl, (aMembership _).1 w.1.1, w.2.2.1, w.2.1⟩,
        (h₂.2.1 _ _).2 ⟨w.1.2.1, filterMembership (B := b.B.up h) ⟨w.2.1.1, w.2.2.2.1.1⟩⟩, g1, q3Impl.2 ⟨w.1.2.2.2, w.2.2.2.1.2, w.2.2.2.2.2⟩⟩⟩
      obtain ⟨T, T', e, a1, a2, a3⟩ := (hLowIff _).1 c1
      obtain ⟨rfl, rfl⟩ := sIdentity_15 e
      obtain ⟨m1, prodEqMul⟩ := (h₂.2.1 _ _).1 c2
      obtain ⟨d1, d2, d3⟩ := q3Impl.1 c3Impl
      exact ⟨⟨(aMembership _).2 a1, m1, n₁.2.2.1, d1⟩, a3, a2, ⟨((h.2.1 _ _).1 prodEqMul).2, d2⟩, (hvImpl.2 t₀).1, d3⟩
    simp only [mapDomainEqDegree] at this
    convert this using 1
    exact Set.ext fun p => and_assoc.symm
  have hContinuousEqContinuousOfFinite := ((sg _ _ _ _ _ _ _ _ _ _ (f b).model (f b').model).2 AlgebraicNumbersImpl _ fun p q => ⟨q.1, q.2.1⟩).1 cl
  have ad := fun (b : toLexInProof g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have hAevalIdentityEqMinpolyIdentity : ∀ (b : toLexInProof g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ fixedFieldMemIcc M {p}, x ∈ b.B.X b.r ∧ (f b).aevalIdentity_2.sd p + finrank ℚ b.𝔲 = minpolyIdentity (lieInProof_2 b.𝔲 x) x := by
    rintro b p hp _ ⟨γ, c, δ, d, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    obtain ⟨t1, -, t2⟩ := submoduleSubmoduleIdentity_2 traceMemSpan l1 b.𝒟.symm (OptimalSubvarieties.baseVarInProof_2 a.l c) (subMembershipLePow x₀.lv _ h3 d) hp
    exact ⟨t1, (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _) _ p (((l1 g b.r b.B).2 _ p).1 (ad b p hp)).1 le_sup_right).2.trans t2.symm⟩
  have auxTerm : ∀ p ∈ b.B.X b.r, ∀ p' ∈ (b.B.up h).X b.r, ∀ x ∈ fixedFieldMemIcc M {p}, ∀ x' ∈ fixedFieldMemIcc (B := b.B.up h) M {p'}, submoduleInProof_25 l lieInProof_139 (v *ᵥ t₀) x x' →
      (f b').aevalIdentity_2.sd p' + minpolyIdentity (l ⊓ lieInProof_2 b.𝔲 x) x = (f b).aevalIdentity_2.sd p + finrank ℚ b.𝔲 := fun p hp p' hp' x c x' d w => by
    have y1Impl := (aevalEqZero g b.r b.B _ _ h l _ _ b.𝔲 _ _ x x' s u ((aMembership _).1 w.1.1) w).1
    have y2 := (hAevalIdentityEqMinpolyIdentity b p hp x c).2
    have hRLeY : (f b').aevalIdentity_2.sd p' + finrank ℚ subInProof_23 = minpolyIdentity (lieInProof_2 subInProof_23 x') x' := (hAevalIdentityEqMinpolyIdentity b' p' hp' x' d).2
    omega
  have lieSubalgebraLieSpan : finrank ℚ b.𝔲 ≤ minpolyIdentity l x₁ := by
    obtain ⟨-, c1, c2, -⟩ := (l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x₁ (((L l x₁).2 n₁).2.1 ((L l x₁).2 n₁).1)
    have := (((L l x₁).2 n₁).2.2.2 _ c1).2.2.1
    rwa [inf_eq_right.2 (show (OptimalSubvarieties.detNeAlgebraMap g b.𝔲, ⊥) ≤ l from ⟨u, bot_le⟩), c2] at this
  refine ⟨_, lieInProof_139, subInProof_23, ptrInProof, _, E', e', h, s, fun x n => ⟨(aMembership _).1 n.1, matrixInProof_8 x n, ex x n⟩,
    ⟨R, minpolyIdentity l x₁ - finrank ℚ b.𝔲, fun p p' r => ⟨r.1, r.2.1, ?_, ?_, ?_⟩, hContinuousEqContinuousOfFinite⟩, Nat.sub_add_cancel lieSubalgebraLieSpan,
    fun p hp p' hp' => ⟨fun r => r.2.2, fun r => ⟨hp, hp', r⟩⟩⟩
  · intro c₀ c
    obtain ⟨t₁, -, t2, t3Impl⟩ := existsAlgebraicNumbers (S := (f b).aevalIdentity_2) (S' := (f b').aevalIdentity_2) (R := R) hContinuousEqContinuousOfFinite
    have sep := (finsuppAntidiagIffDegree b.r subInProof_23 ptrInProof h3 (b.B.up h) _ _ _ (bs _)).2
    choose! φ hφ using ex
    refine (a.G.f.coeffX_4 _ (countableDetIdentity_2 _)).2.1 _ ((Set.countable_range fun q : SiegelModularVarieties.submoduleAddSubmonoid (g + b.r) × memPts b.B.D.n =>
      b'.θ S (φ (valuationStrictBound q.1 q.2 p)) c / b'.θ S (φ (valuationStrictBound q.1 q.2 p)) c₀).mono ?_)
    rintro _ ⟨σ, hσ, rfl⟩
    have hq : ∀ z ∈ AlgebraicNumbersImpl, σ z = z := fun z q => hσ z (le_sup_left (a := AlgebraicNumbersImpl) q)
    obtain ⟨p₁, c1, -⟩ := (f b').spec.overSpec σ (hq _ (OptimalSubvarieties.algebraicNumbersIffIsAlgebraic.2 (f b').alg)) p' r.2.1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ((f b).model.ne p r.1)
    have mvPolynomialInProof : σ (b.θ S p k) ≠ 0 := (map_ne_zero σ).2 hk
    obtain ⟨-, -, _, ⟨γ, -, δ, -, p₀, e, rfl⟩, x', d, w⟩ := t3Impl σ (fun z q => hq z (t2 q)) p p' p p₁ r ⟨r.1, r.1, b.θ S p k / σ (b.θ S p k),
      div_ne_zero hk mvPolynomialInProof, funext fun i => by
        have : σ (b.θ S p i / b.θ S p k) = b.θ S p i / b.θ S p k := hσ _ (le_sup_right (a := AlgebraicNumbersImpl) (Subfield.subset_closure ⟨k, i, rfl⟩))
        rw [map_div₀, div_eq_div_iff mvPolynomialInProof hk] at this
        show b.θ S p i = b.θ S p k / σ (b.θ S p k) * σ (b.θ S p i)
        rw [div_mul_eq_mul_div, eq_div_iff mvPolynomialInProof, ← this, mul_comm]⟩ c1
    rw [show p₀ = p from e] at w
    have w' := hφ _ w.1
    have minInProof : x' ∈ (b.B.up h).X b.r := ⟨w.2.1.1, w.2.2.2.1.1⟩
    obtain ⟨p₂, e₂', o, -⟩ := xMembership_5 a (Set.singleton_subset_iff.2 c1.2.1) d
    rw [show p₂ = p₁ from e₂'] at o
    have nu := ((l1 g b.r (b.B.up h)).1 subInProof_23 ptrInProof.symm x' minInProof).2.1
    have z1Impl := (sep x' minInProof p₁ c1.2.1).2 (lieSubset (Set.singleton_subset_iff.2 (((l1 g b.r _).2 _ _).2 nu).1) o)
    have hTMembership_2 := (a.l.conjInProof_7 g b.r _ _ _ b.𝔲 _ _ _ s u ((aMembership _).1 w.1.1) w.2.1 w.2.2.1).2.2.le ⟨w'.2.1, w.2.2.1.submoduleSubmoduleIff.2 w'.2.2.1⟩
    have e2 := (aevalEqZero g b.r b.B _ _ h l _ _ b.𝔲 _ _ _ x' s u ((aMembership _).1 w.1.1) w).2.2 _ w'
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
  · obtain ⟨hp, hp', x, c, x', d, w⟩ := r
    have y1Impl := auxTerm p hp p' hp' x c x' d w
    have y2 := (((L l x).2 w.1).2.2.2 _ ((L _ x).1 (ad b x (hAevalIdentityEqMinpolyIdentity b p hp x c).1)).1).2.2.1
    have hRLeY := matrixInProof_8 x w.1
    exact (by omega : ∀ s s' k u m m', s' + k = s + u → k ≤ m → m = m' → u ≤ m' → s ≤ s' + (m' - u)) _ _ _ _ _ _ y1Impl y2 hRLeY lieSubalgebraLieSpan
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 ((f b').model.ne p' r.2.1)
    have := countableDetIdentity_2 (b'.θ S p')
    obtain ⟨K, K1, K2, subgroupInProof_7⟩ : ∃ K : Subfield ℂ, IsAlgClosed K ∧ OptimalSubvarieties.detIdentity_2 AlgebraicNumbersImpl (b'.θ S p') ≤ K ∧ ∀ t ∈ K, IsAlgebraic (OptimalSubvarieties.detIdentity_2 AlgebraicNumbersImpl (b'.θ S p')) t :=
      ⟨(algebraicClosure (OptimalSubvarieties.detIdentity_2 AlgebraicNumbersImpl (b'.θ S p')) ℂ).toSubfield, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
        fun z q => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨z, q⟩ : OptimalSubvarieties.detIdentity_2 AlgebraicNumbersImpl (b'.θ S p'))), fun _ q => mem_algebraicClosure_iff.1 q⟩
    have n0 := (f b).model.ne p r.1
    have s0 := closedConditionProdIdentity (S := (f b).aevalIdentity_2) (K := K) a.G r.1
    have hOfRealRatCastIdentity : AlgebraicNumbersImpl ≤ K := le_sup_left.trans K2
    have hAlgOfSize : ∀ w ∈ (f b).aevalIdentity_2.prodIdentity_3 K p, R w p' := fun w hw => by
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
    have statement_eq_proof_type : ∀ x z x', submoduleInProof_25 l lieInProof_139 (v *ᵥ t₀) x x' → submoduleInProof_25 l lieInProof_139 (v *ᵥ t₀) z x' → z ∈ submoduleSubmodule l x := fun x z x' c d =>
      ⟨⟨d.1.1.1, by simpa using sub_mem c.2.1.2 d.2.1.2⟩, d.1.2.1, by simpa using sub_mem c.2.2.2.1.2 d.2.2.2.1.2⟩
    obtain ⟨_, ⟨x', d, x, w, rfl⟩, hZImpl⟩ := evalEqFderiv _ {Z | ∃ x' ∈ fixedFieldMemIcc (B := b.B.up h) M {p'}, ∃ x, submoduleInProof_25 l lieInProof_139 (v *ᵥ t₀) x x' ∧ Z = fixedFieldMemIcc M (submoduleSubmodule l x)} s0
      ((Set.countable_range fun q : SiegelModularVarieties.submoduleAddSubmonoid (g + b.r) × memPts b.B.E.n =>
        fixedFieldMemIcc M {x | submoduleInProof_25 l lieInProof_139 (v *ᵥ t₀) x (valuationStrictBound (B := b.B.up h) q.1 q.2 p')}).mono (by
          rintro _ ⟨_, ⟨γ, -, δ, -, p₀, e, rfl⟩, x, w, rfl⟩
          rw [show p₀ = p' from e] at w
          exact ⟨(γ, δ), congrArg _ (Set.ext fun z => ⟨statement_eq_proof_type x z _ w, w.move l1⟩)⟩))
      (by rintro _ ⟨_, -, x, w, rfl⟩; exact (hCountableRange l x w.1 u).1.1) fun w hw => by
        obtain ⟨c1, -, x, c, x', d, q⟩ := hAlgOfSize w hw
        obtain ⟨w₀, e, o, -⟩ := xMembership_5 a (Set.singleton_subset_iff.2 c1) c
        rw [show w₀ = w from e] at o
        exact ⟨_, ⟨x', d, x, q, rfl⟩, lieSubset (Set.singleton_subset_iff.2 ((L l x).2 q.1).1) o⟩
    obtain ⟨z, z1Impl, z2Impl, -, powMemAddSubmonoid, finCasesExacts⟩ := matrixEqCard a x₀.lv traceMemSpan l1 b.𝒟.symm h3 (fun l x u v => (hCountableRange l x u v).1.1) (noeth a.G (f b).aevalIdentity_2).empty evalEqFderiv
      w.1 u r.1 s0 (OptimalSubvarieties.aMemDetLog _ _ r.1) hZImpl (OptimalSubvarieties.detLogIdentity (OptimalSubvarieties.closedInProof hOfRealRatCastIdentity (closedAlgebraicNumbers_2 (S := (f b).aevalIdentity_2) a.G r.1)) ((f b).spec.least p r.1).1.2)
    have y1Impl := auxTerm p r.1 p' r.2.1 z z2Impl x' d (w.move l1 z1Impl)
    have y2 := (hCountableRange _ z powMemAddSubmonoid (le_inf u le_sup_right)).2
    have hRLeY := mono (S := (f b).aevalIdentity_2) a.G finCasesExacts
    have maxInProof := (prodIdentityIdentity (S := (f b).aevalIdentity_2) (K := K) a.G a.k r.1).trans (((a.k.hRK _ _ _ _ _ n0 n0).2.2.2 K K2).2 subgroupInProof_7)
    exact (by omega : ∀ s s' k u d o e, s' + k = s + u → d + u = k → o ≤ d → o = e → s' + e ≤ s) _ _ _ _ _ _ _ y1Impl y2 hRLeY maxInProof
end MixedShimura
