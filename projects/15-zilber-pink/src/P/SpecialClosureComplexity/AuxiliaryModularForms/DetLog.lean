import P.SpecialClosureComplexity.AuxiliaryModularForms.MulVecMulVecCommuteOfMemAdjoinOfForallMemCommute

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module NumberField
open PureShimura.AdelicGaloisAction (PrimrecConstCondition ExpSymSubgroupCondition)
open PureShimura.LT.A.K (subgroupInProof_4 vMemSubgroup_2 vMemW vMemSubgroup_3 rangeIdentityIffSubgroup nMemAdjoin)
open W (PrimeMatrixCondition aevalIff_2 IsStarProjectionCondition)
open Algebra (adjoin)
section
variable {F : Type} [Field F] [NumberField F] {D₀ D : Dt} {l : ℕ} [Fact l.Prime] {ι : submoduleInProof_31 D₀ D} {ω : F →+* FlipCondition D.n ℚ} {e : FlipCondition D₀.n F}
  {P : PrimrecConstCondition D₀.n D.n F} {i : F →+* intermediateFieldInProof_12 l} {ε T : FlipCondition D.n ℚ_[l]} {T₀ : FlipCondition D₀.n (intermediateFieldInProof_12 l)} {𝔩 : adjoinFiniteDimensional D₀.n ℚ_[l]} (h : PrImpl ι ω e P) (t : IdempotentMatchingKernel P i ε)
include h t
theorem PrImpl.evalEqFderiv (u : IsUnit T) (u' : T ∈ isHomogeneousMemAlgebraMap D.L ℚ_[l]) (q : ∀ b, mulIdentity_5 P i (T *ᵥ b) = T₀ *ᵥ mulIdentity_5 P i b)
    (k : ∀ v ∈ algebraMapMemV (e.map i) 𝔩, T₀ *ᵥ v ∈ algebraMapMemV (e.map i) 𝔩) (n : ¬ ∀ v, (T₀ - 1) *ᵥ e.map i *ᵥ v ∈ inlEqMvPolynomial D₀.L (algebraMapMemV (e.map i) 𝔩)) {𝔥}
    (d : 𝔥 = Submodule.span ℚ_[l] {b | ∃ ω ∈ W.TrdegOverCondition_2 D, ∃ a ∈ 𝔩, b = ε *ᵥ canonicalHeights_3 ω *ᵥ idealSpan_2 ι *ᵥ a}) :
    𝔥.map T.mulVecLin = 𝔥 ∧ ∃ a, T *ᵥ a - a ∉ inlEqMvPolynomial D.L 𝔥 := by
  have ind : ∀ V : adjoinFiniteDimensional D.n ℚ_[l], (∀ f, ∀ a ∈ 𝔩, ε *ᵥ mvPolynomialInProof_5 _ (ω f) *ᵥ mvPolynomialInProof_5 _ ι *ᵥ a ∈ V) → 𝔥 ≤ V := fun V p => d.trans_le
    (Submodule.span_le.2 fun _ ⟨X, c, a, m, r⟩ => (h.cenImpl.ge c).elim fun f s => by rw [r, ← s]; exact p f a m)
  have mem : ∀ f, ∀ a ∈ 𝔩, ε *ᵥ mvPolynomialInProof_5 _ (ω f) *ᵥ mvPolynomialInProof_5 _ ι *ᵥ a ∈ 𝔥 := fun f a m =>
    d.ge (Submodule.subset_span ⟨_, mvPolynomialIff_2.1 (h.optionEquivLeftEqPolynomial f), a, m, rfl⟩)
  have sp : Submodule.span (intermediateFieldInProof_12 l) (mulIdentity_5 P i '' (𝔥 : Set _)) = algebraMapMemV (e.map i) 𝔩 := le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2
    (ind (((algebraMapMemV (e.map i) 𝔩).restrictScalars ℚ_[l]).comap (mulIdentity_5 P i)) fun f a m => by
      rw [Submodule.mem_comap, t.aevalEqU, h.evalIdentity_4, h.productSubmodules]
      exact (algebraMapMemV (e.map i) 𝔩).smul_mem _ (ackBoundMembership m)))) (nBound_2 fun a m => Submodule.subset_span ⟨_, mem 1 a m, by
        rw [t.aevalEqU, h.evalIdentity_4, h.productSubmodules, map_one, one_smul]⟩)
  refine ⟨Submodule.eq_of_le_of_finrank_eq ?_ (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 u) 𝔥).finrank_eq.symm,
    not_forall.1 fun z => n (h.top (N := (inlEqMvPolynomial D₀.L (algebraMapMemV (e.map i) 𝔩)).comap (T₀ - 1).mulVecLin) fun b => ?_)⟩
  · rintro _ ⟨b, m, rfl⟩
    have := h.centerInvariant (V := 𝔥) (b := T *ᵥ b) t (fun f => ind (𝔥.comap (mvPolynomialInProof_5 _ (ω f)).mulVecLin) fun f' a m => by
      rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, mulIdentity_40 D.mem (mvPolynomialMemProdGt (h.optionEquivLeftEqPolynomial f)) t.c, ← mulVec_mulVec,
        mulVec_mulVec _ (mvPolynomialInProof_5 _ (ω f)), ← mvPolynomialIdentity_15, ← map_mul]
      exact mem _ a m) (by rw [q, sp]; exact k _ (sp.le (Submodule.subset_span ⟨b, m, rfl⟩)))
    rwa [mulVec_mulVec, ← coefficientNormIffAddSubgroup.1 u' ε t.c, ← mulVec_mulVec, (linearMapIff_2 t.id).1 (ind _ (fun _ _ _ => LinearMap.mem_range_self ε.mulVecLin _) m)] at this
  · have := h.finrankEqProd (i := i) (z b)
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, one_mulVec]
    rwa [sp, map_sub, q] at this
theorem PrImpl.mulEqSubring {a b : MatrixMvPolynomialCondition D.n ℚ_[l]} {lieInProof_140 mulIdentity_1580} (u : ε *ᵥ b = b) (m : mulIdentity_5 P i b ∈ lieInProof_140 ⊔ ⨆ j > 0, wt D₀.L (mulIdentity_5 P i a) j)
    (p : lieInProof_140 ≤ wt D₀.L (mulIdentity_5 P i a) 0) (q : lieInProof_140 ≤ inlEqMvPolynomial D₀.L mulIdentity_1580) : b ∈ wt D.L a 0 ⊓ inlEqMvPolynomial D.L (LinearMap.range ε.mulVecLin ⊓
      (mulIdentity_1580.restrictScalars ℚ_[l]).comap (mulIdentity_5 P i)) ⊔ ⨆ j > 0, wt D.L a j := by
  obtain ⟨c, c1, n, n1, r⟩ := Submodule.mem_sup.1 m
  obtain ⟨c', c2, n', n2Impl, r'⟩ := Submodule.mem_sup.1 (vMemW (wt D.L a 0 ⊔ subgroupInProof_4 D.L a (· > 0)) (fun j j0Impl v z => j0Impl.eq_or_lt.elim
    (fun s => Submodule.mem_sup_left (End.mem_eigenspace_iff.2 (s ▸ z))) fun s => Submodule.mem_sup_right (vMemSubgroup_2 s z))
    (h.bMemSubgroup (p := (0 ≤ ·)) t u (r ▸ add_mem (LT.A.K.vMemSubgroup le_rfl (countableInProof.1 (p c1))) (vMemSubgroup_3 (p := (· > 0)) (fun _ => le_of_lt) n1))))
  have z : mulIdentity_5 P i c' - c = 0 := vEqZero_17 (sub_mem (countableInProof.2 (by rw [← h.colIdentity, countableInProof.1 c2, map_zero])) (p c1)) (by
    rw [show mulIdentity_5 P i c' - c = n - mulIdentity_5 P i n' by rw [sub_eq_sub_iff_add_eq_add, ← map_add, r', ← r, add_comm]]
    exact sub_mem n1 (h.mulIdentityMemSubgroup n2Impl))
  refine Submodule.mem_sup.2 ⟨c', ⟨c2, subDepIff.2 fun v w => ⟨(linearMapIff_2 t.id).2 (by rw [polynomialIdentity_9 t.c, (linearMapIff_2 t.id).1 w.1]), ?_⟩⟩, n', n2Impl, r'⟩
  show mulIdentity_5 P i _ ∈ mulIdentity_1580
  rw [h.colIdentity, sub_eq_zero.1 z]
  exact subDepIff.1 (q c1) _ w.2
end

set_option maxHeartbeats 1000000 in
theorem detLog (ul : PrimeCoprimeCondition) (idealBound : NumberFieldPrimeCondition_18) (jInProof_2 : RangeIdentityColIdentityCondition) (jInProof : MinpolySeparableCondition_3) (pullIdentity : CharZeroIsAlgClosedCondition_3) (re : SubfieldOverCondition) (detIdentity_2 : ContainsSpecialLinearNcardCondition) (tendstoGtAtTop_2 : ExpSymSubgroupCondition) (S : EvenAevalIdentityValuationData) : IsCompactSpanBoundCondition S := by
  intro D₀ U₀ y k l _ p v E x w 𝔱 W st ε₀ minimalInProof_3 a h₀ lieInProof_140 pr lieSub_15 I ⟨a0, a1⟩ nz ne analyticAtInProof n0 hl ⟨x₀, ⟨hPowEqIdeal_2, xa⟩, casesZero, mulIdentity_1580, s1, s2, Z₀, z1Impl, z2Impl, powMemAddSubmonoid⟩
  classical
  have c := mvPolynomialIff_2.2 pr.2.1
  have kw := adjugateMatrix_4 st
  have lw := evalIff_10.1 (fderivExpSym tendstoGtAtTop_2 st)
  have subringInProof_25 := lieInProof_21 (ackBound_6 l) kw.1
  obtain ⟨i1Impl, i2Impl, primesInProof_26⟩ := mulEqLie subringInProof_25
  obtain ⟨isIntegralZMod, -, axImpl, addBound_2⟩ := st.pt
  obtain ⟨T, T1, T2Impl, SpanBoundArithmeticActionCondition, ArithmeticActionSpanBoundCondition, T5⟩ := jInProof _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2 _ x₀ hPowEqIdeal_2 hl.tor.1 xa casesZero
  obtain ⟨h₁, g1, g2, s, continuousLinearMapInProof, subgroupInProof_2⟩ := jInProof_2 _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2
  have a2 := spanLeAdjoinSubmoduleMem (ackBoundMemSubmodule c addBound_2 kw.1 a1)
  have prodEqZero := commuteMatrixMem (ackBound_6 l) lw
  generalize hW : W.map (ackBound_6 l) = valuationSubringInProof_5 at subringInProof_25 i1Impl i2Impl primesInProof_26 a2 prodEqZero
  generalize valuationSubringInProof_5⁻¹ = matrixSubmodule_2 at i1Impl i2Impl primesInProof_26 a2
  have cjImpl : ∀ M ∈ adjoin (intermediateFieldInProof_12 l) {ad D₀.L _ a}, matrixSubmodule_2 * M * valuationSubringInProof_5 ∈ tA (intermediateFieldInProof_12 l) 𝔱 := fun M m =>
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (MvPolynomialIsHomogeneousCondition.singleIdentity_3 primesInProof_26.2 i2Impl a ▸ a2)) (mulMemAdjoin_3 i2Impl m)
  have pairIdentity : ∀ v, ad D₀.L _ x₀ *ᵥ v = 0 → T *ᵥ v = v := fun v z => ArithmeticActionSpanBoundCondition v (rangeIdentityIffSubgroup.2 (LT.A.K.vMemSubgroup trivial z))
  obtain ⟨N, inlInr_2, algebraMapSubsetAdjoin⟩ := isOfFinOrder_iff_pow_eq_one.1 SpanBoundArithmeticActionCondition
  have matrixGt_3 : (matrixSubmodule_2 * T * valuationSubringInProof_5) ^ N = 1 := by rw [IsRegularIsAdicCompleteCondition.powIdentity_30 i2Impl i1Impl, algebraMapSubsetAdjoin, mul_one, i2Impl]
  have ta : Lie.IsUnitCondition D₀.L (matrixSubmodule_2 * T * valuationSubringInProof_5) := (submonoidInProof_14 D₀.L).mul_mem ((submonoidInProof_14 D₀.L).mul_mem primesInProof_26 T2Impl) subringInProof_25
  have tendstoGtCoeff : matrixSubmodule_2 * T * valuationSubringInProof_5 ∈ isHomogeneousMemAlgebraMap D₀.L (intermediateFieldInProof_12 l) :=
    mul_mem (mul_mem (addSubgroupMembership_8 prodEqZero i1Impl) (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mulOneMulAssocMem x₀)) T1)) prodEqZero
  have aevalMemSubmodule_2 : ∀ b ∈ 𝔱, (matrixSubmodule_2 * T * valuationSubringInProof_5) *ᵥ subIffIdeal _ b = subIffIdeal _ b := fun b m => by
    have z : ad D₀.L _ (matrixSubmodule_2 *ᵥ x₀) *ᵥ subIffIdeal _ b = 0 := xEqZero_2 D₀.mem (by
      rw [mulIdentity_3, MvPolynomialIsHomogeneousCondition.singleIdentity_3 primesInProof_26.2 i2Impl, (commuteInProof_38 addBound_2 (cjImpl _ xa) (spanLeAdjoinSubmoduleMem (Submodule.subset_span ⟨b, m, rfl⟩))).eq, sub_self])
    rw [← mulVec_mulVec, ← mulVec_mulVec, pairIdentity, mulVec_mulVec, i2Impl, one_mulVec]
    rw [← one_mulVec x₀, ← i1Impl, ← mulVec_mulVec, ← MvPolynomialIsHomogeneousCondition.colIdentity subringInProof_25.2, z, mulVec_zero]
  obtain ⟨L, _, _, _, j, hj⟩ := pullIdentity l (Finset.image₂ (fun M (q : _ × _) => M q.1 q.2) ({matrixSubmodule_2 * T * valuationSubringInProof_5, ε₀} : Finset (FlipCondition _ _)) Finset.univ)
    fun τ _ m => by
      obtain ⟨M, u, q, -, rfl⟩ := Finset.mem_image₂.1 m
      rcases Finset.mem_insert.1 u with rfl | m
      · exact starIdentity_25 re axImpl addBound_2 (cjImpl _ (nMemAdjoin xa T1)) ta (isOfFinOrder_iff_pow_eq_one.2 ⟨N, inlInr_2, matrixGt_3⟩) τ _ _
      · exact Finset.mem_singleton.1 m ▸ starIdentity_33 re c pr.1 τ _ _
  obtain ⟨F, _, natDegreeEqQ, j', j'', tr, jjImpl, sp, totalDegreeIffEval, sub⟩ := detIdentity_2 l L j
    (Finset.image₂ (fun w k => w k) (insert h₀ (insert Z₀ (insert h₁ s))) Finset.univ)
  have mulIdentity_9 : ∀ M ∈ ({matrixSubmodule_2 * T * valuationSubringInProof_5, ε₀} : Finset (FlipCondition _ _)), ∃ M' : FlipCondition D₀.n F, M'.map j' = M ∧ M'.map j'' = M := fun M m => by
    choose f q using fun a b => hj (Finset.mem_image₂_of_mem m (Finset.mem_univ (a, b)))
    exact ⟨Matrix.of fun a b => IntermediateField.inclusion natDegreeEqQ (f a b), Matrix.ext fun a b => (jjImpl _).1.trans (q a b),
      Matrix.ext fun a b => (jjImpl _).2.trans (q a b)⟩
  obtain ⟨tFImpl, t1, t2⟩ := mulIdentity_9 _ (Finset.mem_insert_self _ _)
  obtain ⟨e, rfl, e2⟩ := mulIdentity_9 ε₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have inj : ∀ {A B : FlipCondition D₀.n F}, A.map j' = B.map j' → A = B := fun q => Matrix.map_injective j'.injective q
  have e0 : e ≠ 0 := fun z => pr.2.2.1.1 (by simp [z])
  obtain ⟨D, ι, ω, P, h⟩ : ∃ D ι ω P, PrImpl (D := D) ι ω e P := presImpl (cutNBound st.existsMvPolynomialIdeal.2.1) (mvPolynomialIff_2.2 fun z => inj (by
      rw [Matrix.map_mul, Matrix.map_mul, algebraMapIdentity_2, pr.2.1])) (inj (Matrix.map_mul.trans pr.1)) e0 fun X q => by
    obtain ⟨z, r⟩ := mulIdentity_344 D₀.mem c pr.1 pr.2.2 (coeffIdentity_19 j' q)
    rw [mulIdentity_40 D₀.mem c (coeffIdentity_19 j' q), ← Matrix.map_mul] at r
    obtain ⟨a, u⟩ := Function.ne_iff.1 e0
    obtain ⟨b, u : e a b ≠ 0⟩ := Function.ne_iff.1 u
    refine ⟨(X * e) a b / e a b, inj (r.trans (Matrix.ext fun a' b' => Eq.trans ?_ (map_mul j' _ _).symm))⟩
    rw [map_div₀, show j' ((X * e) a b) = z * j' (e a b) from congrFun₂ r a b, mul_div_cancel_right₀ _ ((map_ne_zero j').2 u)]
    rfl
  obtain ⟨ε, gamSubring⟩ := h.existsRelativeInequalityAt_3 j'
  obtain ⟨ε', hJInProof_4⟩ := h.existsRelativeInequalityAt_3 j''
  have pl := h.natDegreeNeEval_2 idealBound gamSubring pr.2.2
  obtain ⟨X, toAffinePoint⟩ := h.toAffinePoint
  obtain ⟨matrixInProof_30⟩ := submoduleMemSpanSet toAffinePoint h.aevalEqSpan
  obtain ⟨t, q, q1Impl, q2Impl, q3Impl, q4Impl⟩ : ∃ t, P * mvPolynomialInProof_5 F t = tFImpl * P ∧ D.Hom D t ∧ IsOfFinOrder t ∧ t ∈ isHomogeneousMemAlgebraMap D.L ℚ ∧ ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b :=
    h.mulEqIsOfFinOrder (inj (by rw [Matrix.map_mul, Matrix.map_mul, t1, coefficientNormIffAddSubgroup.1 tendstoGtCoeff _ c])) (AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory.mapMatrixInProof j' (t1 ▸ ta.2))
      (isOfFinOrder_iff_pow_eq_one.2 ⟨N, inlInr_2, inj (((map_pow j'.mapMatrix tFImpl N).trans ((congrArg (· ^ N) t1).trans matrixGt_3)).trans
        (map_one j'.mapMatrix).symm)⟩) axImpl fun b m => j'.injective.comp_left (show j' ∘ _ = j' ∘ _ by rw [mapMatrixIdentity, t1, mapRatCastCoeffIdentityEq, aevalMemSubmodule_2 b m])
  have hAppLEIdentity := matrixInProof_30.adjugateMatrix_5 lw kw
  obtain ⟨i3Impl, -, hJInProof_5⟩ := mulEqLie hAppLEIdentity.1
  have locInProof_64 : matrixInProof_30.ex _ W * canonicalHeights_3 t * (matrixInProof_30.ex _ W)⁻¹ ∈ isHomogeneousMemAlgebraMap D.L ℚ_[l] := mul_mem (mul_mem (matrixInProof_30.injMatrixMem lw) (mvPolynomialMembership_21 q3Impl)) (addSubgroupMembership_8 (matrixInProof_30.injMatrixMem lw) i3Impl)
  have idealMvPolynomial_4 : ∀ i : F →+* intermediateFieldInProof_12 l, tFImpl.map i = matrixSubmodule_2 * T * valuationSubringInProof_5 → ∀ b, mulIdentity_5 P i ((matrixInProof_30.ex _ W * canonicalHeights_3 t * (matrixInProof_30.ex _ W)⁻¹) *ᵥ b) = T *ᵥ mulIdentity_5 P i b :=
    fun i r b => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h.computablePredGt_4 matrixInProof_30 lw, show canonicalHeights_3 t = mvPolynomialInProof_5 _ t from rfl, h.pm, q, Matrix.map_mul, ← mulVec_mulVec, ← mulIdentityEqAckBound, r,
        ← mulVec_mulVec, ← hW, ← h.computablePredGt_4 matrixInProof_30 lw, hW, mulVec_mulVec b, i3Impl, one_mulVec, mulVec_mulVec, ← mul_assoc, i1Impl, one_mul]
  have natDegreeEqQ : ∀ w ∈ insert h₀ (insert Z₀ (insert h₁ s)), w ∈ I → ∃ b, ε *ᵥ b = b ∧ mulIdentity_5 P j' b = w := fun w m u =>
    h.lift gamSubring (fun k => sp _ (Finset.mem_image₂_of_mem m (Finset.mem_univ k))) ((linearMapIff_2 pr.1).1 u)
  obtain ⟨h', h1, rfl⟩ := natDegreeEqQ h₀ (by simp) hl.grImpl.1
  obtain ⟨Z, SubmoduleMatrixCondition_2, rfl⟩ := natDegreeEqQ Z₀ (by simp) (s1 z1Impl).1
  refine ⟨D, ι, ε, t, matrixInProof_30.ex _ W, _, LinearMap.range ε.mulVecLin ⊓ (mulIdentity_1580.restrictScalars ℚ_[l]).comap (mulIdentity_5 P j'), h', Z,
    ⟨⟨h.smImpl, h.toAffinePoint, pl, h.aevalEqSpan⟩, ⟨q1Impl, q2Impl, evalIff_10.2 (mvPolynomialMembership_21 q3Impl), q4Impl, hAppLEIdentity, evalIff_10.2 (matrixInProof_30.injMatrixMem lw), matrixInProof_30.mvPolynomialIdentity_84 lw⟩, ⟨⟨ε', h.natDegreeNeEval_2 idealBound hJInProof_4
      (e2 ▸ pr.2.2), ?_, rfl⟩, ?_⟩, h.toRingEquivIdentity gamSubring h1 hl.grImpl.2.1, ?_, ⟨⟨Z, SubmoduleMatrixCondition_2⟩, z1Impl⟩, fun z => z2Impl (by rw [z, map_zero]), h.aevalEqZero_2 gamSubring SubmoduleMatrixCondition_2 powMemAddSubmonoid,
      fun b m => ?_⟩, ?_, fun M m m' α u => ?_⟩
  · rw [mulIdentity_40 D.mem gamSubring.c hJInProof_4.c]
    exact ext_iff_mulVec.2 fun b => (mulVec_mulVec _ _ _).symm.trans (((hJInProof_4.ker _).1 (h.supportIdentity gamSubring totalDegreeIffEval b)).trans (zero_mulVec b).symm)
  · refine h.evalEqFderiv hJInProof_4 ((hAppLEIdentity.1.1.mul (q2Impl.isUnit.map (IsRegularIsAdicCompleteCondition.idealEqFinrank ℚ_[l]))).mul hJInProof_5.1) locInProof_64 (idealMvPolynomial_4 _ t2) ?_ ?_ rfl <;> rw [e2]
    · exact LT.A.K.adjoinLeSubmodule (nMemAdjoin xa T1) (subDepIff.1 (n0 a0))
    · refine fun z => ne (vEqLinearMap c pr.1 pr.2.2 nz (nBound_2 fun _ _ => ⟨_, rfl⟩) fun v => T5 _ lieSub_8 (fun v => ?_) ⟨v, rfl⟩)
      have := pairIdentity (v - e.map j' *ᵥ v) (by rw [mulVec_sub, ← mulVecMulVecPolynomialIdentityEq c, (linearMapIff_2 pr.1).1 hPowEqIdeal_2, sub_self])
      rw [mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at this
      simpa only [this, sub_mulVec, one_mulVec] using z v
  · have f : ∀ b, ε *ᵥ b = b → T *ᵥ mulIdentity_5 P j' b = mulIdentity_5 P j' b → (matrixInProof_30.ex _ W * canonicalHeights_3 t * (matrixInProof_30.ex _ W)⁻¹) *ᵥ b = b := fun b u r =>
      gamSubring.inj (by rw [mulVec_mulVec, ← coefficientNormIffAddSubgroup.1 locInProof_64 _ gamSubring.c, ← mulVec_mulVec, u]) u ((idealMvPolynomial_4 _ t1 b).trans r)
    rintro b (rfl | m)
    · exact ⟨h1, f _ h1 (pairIdentity _ (LT.A.K.valueEqZero_82 (countableInProof.1 (hl.grImpl.2.2.1 ((hl.tor.2.1 x₀).1 ⟨hPowEqIdeal_2, xa⟩).1).2)))⟩
    · exact ⟨(linearMapIff_2 gamSubring.id).1 m.1, f _ ((linearMapIff_2 gamSubring.id).1 m.1) (ArithmeticActionSpanBoundCondition _ (s1 m.2).2)⟩
  · refine h.mulEqSubring gamSubring (by rw [mulVec_mulVec, gamSubring.id]) ?_ (hl.grImpl.2.2.1.trans inf_le_right) s2
    rw [gamSubring.aevalEqU, show idealSpan_2 ι = mvPolynomialInProof_5 _ ι from rfl, h.productSubmodules]
    exact hl.le.1 (analyticAtInProof (ackBoundMembership m))
  · exact h.oneLtLog gamSubring g2 (fun w m => natDegreeEqQ w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert.2 m)))
      (m.elim (· ▸ g1) fun m => (continuousLinearMapInProof w m).1)) (fun a m => (continuousLinearMapInProof a m).2) subgroupInProof_2
  · obtain ⟨g, rfl⟩ := ExistsSubsetImageFiniteAndNonsingTheory.mk ⟨m', pl, ul D l M Fact.out m m'⟩ u
    rw [aevalIffIdentity]
    exact ExistsSubsetImageFiniteAndNonsingTheory.generalPosition_6 g (h.gen ul gamSubring pl sub isIntegralZMod.1 (st.existsMvPolynomialIdeal.2.2.1 ▸ st.existsMvPolynomialIdeal.1.1) m m')
end PureShimura.E7
