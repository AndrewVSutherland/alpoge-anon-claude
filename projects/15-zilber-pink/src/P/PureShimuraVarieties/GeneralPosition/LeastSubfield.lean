import P.PureShimuraVarieties.GeneralPosition.PrimrecConstCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.IdealMvPolynomialCondition_12
open MvPolynomial Set SiegelModularVarieties.AlgebraicIndependentEquivCardinalTheory
open SiegelModularVarieties.F hiding ClosedImpl Subvariety dim defect Optimal chains
open SiegelModularVarieties (IdealIndRenameBindData)
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial)

def ModelSpecCondition_7 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ, ModelInProof X θ 𝒯 → Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ →
  ClosedDimCondition X θ sp EncArrTopEncData → ∀ V, SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) V → (∃ c k : ℕ, ∀ S, PrimrecConstCondition subMembershipSubalgebra V S → ∀ d, ∀ x ∈ S, IntermediateFieldFiniteDimensional ⊥ d (θ x) → ∃ N ≤ c * d ^ k, EncArrTopEncData S N) →
    {S | PrimrecConstCondition subMembershipSubalgebra V S}.Finite
theorem rNeEval : Countable AlgebraicNumbersImpl ∧ IsAlgClosed AlgebraicNumbersImpl := ⟨((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype,
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)⟩

section
variable {A κ : Type} [Fintype κ] {X V W S : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {subMembershipSubalgebra : Set A → Prop} {sp : A → Set A}
  {EncArrTopEncData : Set A → ℕ → Prop} {ζ : ℂ} {σ : ℂ ≃+* ℂ} {p q : A} (p2 : BinaryPolynomialImpl) (p3Impl : subIff) (m : ModelInProof X θ 𝒯) (s : Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ)
include p2 p3Impl m s
theorem gen {K : Subfield ℂ} (k : Countable K ∧ IsAlgClosed K) (h : subMembershipSubalgebra S) : ∃ p ∈ S, detLog X θ K p = S ∧ sp p = S := by
  obtain ⟨p, u, l⟩ := (p2 _ _ X θ 𝒯 m).1 S K (s.sub S h).1 (countable_coe_iff.1 k.1)
  have x := (closedIffMvPolynomial.1 (s.sub S h).1.1).1 u
  have b := ((p3Impl _ _ X θ 𝒯 _ _ _ _ m s).2.1 K k.2 p x).1
  have d : sp p ⊆ S := (s.least p x).2 ⟨h, u⟩
  exact ⟨p, u, (b.trans d).antisymm l, d.antisymm (l.trans b)⟩
theorem evalEqZero_14 (s2 : MvPolynomialSubfieldCondition) (k2Impl : ModelClosedConditionCondition_2) (t : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ p ∈ X, IntermediateFieldFiniteDimensional (Subfield.closure (t : Set ℂ)) d (θ p) →
    ∃ x ∈ sp p, IntermediateFieldFiniteDimensional ⊥ (e * d) (θ x) := by
  refine (s2 t).imp fun e he d p x g => ?_
  obtain ⟨c₀, c : θ p c₀ ≠ 0⟩ := Function.ne_iff.1 (m.ne p x)
  obtain ⟨T, t1, t2⟩ := m.aevalIdentity_3 p x
  obtain ⟨y, y1Impl, y2, hRLeY⟩ := he κ _ c₀ d (map AlgebraicNumbersImpl.subtype (∏ i ∈ T, MvPolynomial.X i)) (div_self c) (impMulDivMulLeft g (invNeZeroDivEqInvMul_2 c))
    (fun μ => by rw [coeff_map]; exact Subtype.prop _) (by
      simpa [totalDegreeEqAeval, Finset.prod_eq_zero_iff, c] using t2)
  obtain ⟨z, z1Impl, z2Impl, rfl⟩ := (((k2Impl _ _ X θ 𝒯 m).2 c₀).2 _ (le_trans (vanishingIdeal_anti_mono (image_mono fun τ h => ⟨h.1.1, h.2⟩))
    (((p2 _ _ X θ 𝒯 m).2 (s.sub X s.top).2 AlgebraicNumbersImpl rNeEval.2 p x).2 c₀ c).1.le)).1 y y1Impl ⟨T, t1, by simpa using y2⟩
  refine ⟨z, ((p3Impl _ _ X θ 𝒯 _ _ _ _ m s).2.1 AlgebraicNumbersImpl rNeEval.2 p x).1 ⟨z1Impl.1, ?_⟩, impMulDivMulLeft hRLeY (invNeZeroSmulSmul (invNeZeroDivEqInvMul_2 z2Impl))⟩
  rintro _ ⟨k, P, a, b, rfl⟩ w
  exact z1Impl.2 P (Ideal.subset_span ⟨b, (evalIff_28 (invNeZeroDivEqInvMul_2 c) a).2 w⟩) k a
variable (n1 : submoduleMatrix) (tr : FlipClosedCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition)
include n1 tr kroneckerMapEqTrace
theorem evalDistinctEqDim (z : σ ζ = ζ) (h : subMembershipSubalgebra S) : subMembershipSubalgebra (evalDistinct (ClosedConditionDimCondition_2 X θ σ) S) ∧ SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) (evalDistinct (ClosedConditionDimCondition_2 X θ σ) S) = SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) S := by
  obtain ⟨p, u, e1, e2⟩ := gen p2 p3Impl m s rNeEval h
  obtain ⟨q, c, d⟩ := s.overSpec σ z p ((closedIffMvPolynomial.1 (s.sub S h).1.1).1 u)
  obtain ⟨-, -, -, t1, t2⟩ := (tr _ _ _ _ ((p3Impl _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ z).1).2 S (s.sub S h).1.1
  have t3Impl : SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) (evalDistinct (ClosedConditionDimCondition_2 X θ σ) S) = SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) S := congrArg sSup t2
  have w := (s.least q c.2.1).1.1
  refine ⟨(finitePlaceMaximalIdealInjEq n1 (kroneckerMapEqTrace _ _ X θ 𝒯 m).1 (t1 (s.sub S h).1) (s.sub _ w).1 ?_ (by rw [d, e2, t3Impl])).symm ▸ w, t3Impl⟩
  rintro y ⟨x, a, b⟩
  exact ((p3Impl _ _ X θ 𝒯 _ _ _ _ m s).2.1 AlgebraicNumbersImpl rNeEval.2 q c.2.1).1 (yMemDetLog c b (e1.ge a))
theorem evalDistinctSymmApplyEq {K : Set ℂ} (v : SiegelModularVarieties.F.ClosedImpl X (mvPolynomialIsHomogeneous_3 θ K) V) (z : ζ ∈ K) (k : ∀ y ∈ K, σ y = y) (c : ClosedConditionDimCondition_2 X θ σ p q)
    (h : PrimrecConstCondition subMembershipSubalgebra V (sp p)) : PrimrecConstCondition subMembershipSubalgebra V (sp q) := by
  have constantCoeffEqAdd : ∀ {σ : ℂ ≃+* ℂ}, (∀ y ∈ K, σ y = y) → ∀ T ⊆ V, evalDistinct (ClosedConditionDimCondition_2 X θ σ) T ⊆ V := fun {σ} k T l y ⟨x, a, b⟩ =>
    (((((p3Impl _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ (k ζ z)).2 x y b).2 K k).2 V v).1.1 (l a)
  have k' : ∀ y ∈ K, σ.symm y = y := fun y a => σ.symm_apply_eq.2 (k y a).symm
  obtain ⟨i1Impl, i2Impl⟩ := evalDistinctEqDim p2 p3Impl m s n1 tr kroneckerMapEqTrace (k ζ z) h.1.1
  rw [finitePlaceMaximalIdealInjEq n1 (kroneckerMapEqTrace _ _ X θ 𝒯 m).1 (s.sub _ (s.least q c.2.1).1.1).1 (s.sub _ i1Impl).1
    ((s.least q c.2.1).2 ⟨i1Impl, p, (s.least p c.1).1.2, c⟩)
    (i2Impl.trans (((p3Impl _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ (k ζ z)).2 p q c).1.symm).le]
  refine ⟨⟨i1Impl, constantCoeffEqAdd k _ h.1.2⟩, fun T t l y a => ?_⟩
  obtain ⟨x, b, -⟩ := s.overSpec _ (k' ζ z) y ((closedIffMvPolynomial.1 v).1 (t.2 a))
  refine ⟨x, h.2 ⟨(evalDistinctEqDim p2 p3Impl m s n1 tr kroneckerMapEqTrace (k' ζ z) t.1).1, constantCoeffEqAdd k' _ t.2⟩ (fun x' u => ?_) ⟨y, a, b⟩, conjEqQ b⟩
  obtain ⟨y', b', -⟩ := s.overSpec σ (k ζ z) x' ((closedIffMvPolynomial.1 v).1 (h.1.2 u))
  exact ⟨y', l ⟨x', u, b'⟩, conjEqQ b'⟩
theorem primrecGt (a2 : SubfieldCountableCondition_2) (o : ClosedDimCondition X θ sp EncArrTopEncData) {E : Subfield ℂ} (ce : Countable E) (z : ζ ∈ E) (v : SiegelModularVarieties.F.ClosedImpl X (mvPolynomialIsHomogeneous_3 θ E) V)
    (w : SiegelModularVarieties.F.ClosedImpl X (mvPolynomialIsHomogeneous_3 θ E) W) {c k : ℕ} (h : ∀ d, ∀ p ∈ X, PrimrecConstCondition subMembershipSubalgebra V (sp p) → IntermediateFieldFiniteDimensional E d (θ p) → ∃ N ≤ c * d ^ k, EncArrTopEncData (sp p) N) :
    {S | ∃ p ∈ W, (∀ c₀ c, IsAlgebraic E (totalDegreeEqAeval θ c₀ p c)) ∧ ¬ ClosedConditionDimCondition X θ sp W p ∧ PrimrecConstCondition subMembershipSubalgebra V (sp p) ∧ S = sp p}.Finite := by
  classical
  obtain ⟨C, hC⟩ := o W (closedInProof_17 (submoduleMatrixClosedConditionSubset θ (subset_univ _)) w) ((k + 1 + 1 : ℕ) : ℝ)⁻¹ (by positivity)
  obtain ⟨D, hD⟩ := logHeightBound C c k
  refine ((finite_le_nat (c * D ^ k)).biUnion fun N _ => s.fin N).subset ?_
  rintro _ ⟨p, u, al, matrixCons, valuationBound, rfl⟩
  have x := (closedIffMvPolynomial.1 w).1 u
  obtain ⟨d, σ, e, d1, d2, d3⟩ := (a2 E ce).2.2 κ (θ p) (m.ne p x) al
  choose q hq dq using fun i => s.overSpec (σ i) (e i ζ z) p x
  have t := fun i => ((((p3Impl _ _ X θ 𝒯 _ _ _ _ m s).2.2 _ (e i ζ z)).2 p _ (hq i)).2 E (e i)).2 W w
  have inj : ∀ i j, IdealIndRenameBindData (θ (q i)) (θ (q j)) → i = j := fun i j a =>
    d3 i j (mulNeZeroSmulSmul (mulNeZeroSmulSmul (hq i).2.2 a) (invNeZeroSmulSmul (hq j).2.2))
  have : d ≤ D := hD d (not_lt.1 fun l => by
    obtain ⟨_, a, b⟩ := hC _ (c * d ^ k + 1) (Finset.univ.image q) (Nat.le_add_left 1 _) (Finset.forall_mem_image.2 fun i _ =>
      ⟨(t i).1.1 u, dq i, (h d _ (hq i).2.1 (evalDistinctSymmApplyEq p2 p3Impl m s n1 tr kroneckerMapEqTrace v z (e i) (hq i) valuationBound) (impMulDivMulLeft (d1 i) (hq i).2.2)).imp
        fun N a => ⟨a.1.trans (Nat.le_succ _), a.2⟩⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun j _ a => congrArg q (inj i j a)) (by
        rwa [Finset.card_image_of_injective _ fun i j a => inj i j ⟨1, one_ne_zero, by rw [a, one_smul]⟩, Finset.card_univ,
          Fintype.card_fin])
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 a
    exact matrixCons ((t i).2 b))
  obtain ⟨N, a, b⟩ := h D p x valuationBound (d2.imp fun L a => ⟨a.1, a.2.1.trans this, a.2.2⟩)
  exact mem_biUnion a ⟨valuationBound.1.1, b⟩
end

theorem subIffSubfield (auImpl : SubfieldCountableCondition) (a2 : SubfieldCountableCondition_2) (s2 : MvPolynomialSubfieldCondition) (n1 : submoduleMatrix) (tr : FlipClosedCondition) (k2Impl : ModelClosedConditionCondition_2) (kroneckerMapEqTrace : ModelClosedConditionCondition) (k3 : subgroupInProof_7) (p2 : BinaryPolynomialImpl) (p3Impl : subIff) (mulVecAddMulVecSmul : AlgebraicNumbersSubgroupCondition) :
    ModelSpecCondition_7 := by
  intro A κ _ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ m s o V v ⟨c, k, h⟩
  classical
  have n := (kroneckerMapEqTrace A κ X θ 𝒯 m).1
  have subIff := p3Impl _ _ X θ 𝒯 _ _ _ _ m s
  obtain ⟨r, hr⟩ := ((k3 A κ X θ).1 V v).1
  let E₀ : Subfield ℂ := Subfield.closure ((insert ζ r : Finset ℂ) : Set ℂ)
  have : Countable E₀ := countableSubfield _
  let K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield
  have kkImpl : Countable K ∧ IsAlgClosed K := ⟨countableAlgebraicClosure E₀, isAlgClosedAlgebraicClosure E₀⟩
  have algebraMapIdentity_6 : (E₀ : Set ℂ) ⊆ K := fun x a => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, a⟩ : E₀))
  have v0 : SiegelModularVarieties.F.ClosedImpl X (mvPolynomialIsHomogeneous_3 θ E₀) V := closedInProof_17 (submoduleMatrixClosedConditionSubset θ (Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))) hr
  have z0 : ζ ∈ E₀ := Subfield.subset_closure (by simp)
  have BinaryPolynomialImpl := (p2 A κ X θ 𝒯 m).2 (s.sub X s.top).2 K kkImpl.2
  choose t ht using (auImpl K kkImpl.1).2
  let E : ℕ → Subfield ℂ := fun w => Subfield.closure ((insert ζ r ∪ Finset.univ.image (t w) : Finset ℂ) : Set ℂ)
  have e0 : ∀ w, E₀ ≤ E w := fun w => Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have mapMulMulNeZeroEq : ∀ w i, t w i ∈ E w := fun w i => Subfield.subset_closure (by simp)
  choose e he using evalEqZero_14 p2 p3Impl m s s2 k2Impl
  refine ((finite_Iic (SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) X)).biUnion fun w _ => finite_iUnion fun c₀ : κ => finite_iUnion fun j : Fin w → κ =>
    primrecGt p2 p3Impl m s n1 tr kroneckerMapEqTrace a2 o (E := E w) (countableSubfield _) (e0 w z0) (closedInProof_17 (submoduleMatrixClosedConditionSubset θ (e0 w)) v0)
      (detLogIff (closedInProof_17 (submoduleMatrixClosedConditionSubset θ (e0 w)) v0) c₀ j (mapMulMulNeZeroEq w)) (c := c * e _ ^ k) (k := k) fun d p x a g =>
        let ⟨y, y1Impl, y2⟩ := he _ d p x g
        (h _ a _ y y1Impl y2).imp fun N b => ⟨b.1.trans_eq (by rw [mul_pow, mul_assoc]), b.2⟩).subset fun S a => ?_
  obtain ⟨p, u, e1, e2⟩ := gen p2 p3Impl m s kkImpl a.1.1
  have x := (closedIffMvPolynomial.1 v).1 (a.1.2 u)
  obtain ⟨c₀, hc : θ p c₀ ≠ 0⟩ := Function.ne_iff.1 (m.ne p x)
  obtain ⟨j, hj⟩ := (((BinaryPolynomialImpl p x).2 c₀ hc).2 (SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) S)).1 (by rw [e1])
  obtain ⟨σ, σ1, σ2⟩ := (a2 K kkImpl.1).1 _ (totalDegreeEqAeval θ c₀ p ∘ j) (t _) hj (ht _)
  obtain ⟨q, cjImpl, -⟩ := s.overSpec σ (σ1 ζ (algebraMapIdentity_6 z0)) p x
  have lq : detLog X θ K q = S := (((subIff.2.2 σ (σ1 ζ (algebraMapIdentity_6 z0))).2 p q cjImpl).2 K σ1).1.trans e1
  obtain ⟨-, x', b, b0Impl, e3Impl⟩ := cjImpl
  have hc' : θ q c₀ ≠ 0 := by rw [e3Impl]; exact mul_ne_zero b0Impl ((map_ne_zero σ).2 hc)
  have tiImpl : totalDegreeEqAeval θ c₀ q ∘ j = t _ := funext fun i => by
    rw [← σ2]
    simp only [totalDegreeEqAeval, e3Impl, map_div₀, Function.comp_apply]
    exact mul_div_mul_left _ _ b0Impl
  have qs : q ∈ S := lq.le ⟨x', fun _ _ h => h⟩
  have sq : sp q = S := ((s.least q x').2 ⟨a.1.1, qs⟩).antisymm (lq.ge.trans (subIff.2.1 K kkImpl.2 q x').1)
  have al : ∀ c, totalDegreeEqAeval θ c₀ q c ∈ algebraicClosure (E (SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) S)) ℂ := fun c =>
    aMemAlgebraicClosure_2 (t _)
      (fun k b => isAlgebraicAdjoin_7 (e0 _) (mem_algebraicClosure_iff.1 b)) (mapMulMulNeZeroEq _) (ht _) _ fun i => by
      have := (((BinaryPolynomialImpl q x').2 c₀ hc').2 (SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) S + 1)).2 ⟨Fin.cons c j, by rw [Fin.comp_cons, tiImpl]; exact i⟩
      rw [lq] at this
      omega
  refine mem_biUnion (x := SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) S) ((n1 _ _ _ n).2.2.2.1 _ _ (a.1.2.trans (closedIffMvPolynomial.1 v).1)) (mem_iUnion.2 ⟨c₀,
    mem_iUnion.2 ⟨j, q, ⟨a.1.2 qs, fun i => by rw [← tiImpl]; exact (div_mul_cancel₀ _ hc').symm⟩, fun c₁ c => ?_, ?_,
      sq.symm ▸ a, sq.symm⟩⟩)
  · rw [show totalDegreeEqAeval θ c₁ q c = totalDegreeEqAeval θ c₀ q c / totalDegreeEqAeval θ c₀ q c₁ from (div_div_div_cancel_right₀ hc' _ _).symm]
    exact mem_algebraicClosure_iff.1 (div_mem (al c) (al c₁))
  · rw [← tiImpl]
    subst lq
    exact mulVecAddMulVecSmul A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ m s K kkImpl.1 kkImpl.2 V (closedInProof_17 (submoduleMatrixClosedConditionSubset θ algebraMapIdentity_6) v0) q x' (sInfDim n1 n subIff.1 a) c₀ j hc' (tiImpl ▸ ht _)
end PureShimura.IdealMvPolynomialCondition_12
