import P.PureShimuraBounds.CongruenceSpans.Tower
import P.SpecialClosureComplexity.Eigenspaces.BaseSupportEquivBaseSupp
import P.PureShimuraVarieties.GeneralPosition.UnivPiFinset

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MBImpl
open PureShimura.AdelicGaloisAction hiding k
open Matrix PureShimura.L PureShimura.AdelicGaloisAction.ShimuraDatumOperations PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.distLeAdd.T
open PureShimura.matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero ActValidCondition valuationSubringInProof MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition submoduleAddSubmonoid)

open LieAlgebra LieModule in
theorem evalIdentity_9 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤)
    (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅y, x⁆ ∈ H) → y ∈ H) (S : Set (Module.End ℂ 𝔤))
    (h : ∀ A ∈ S, ∀ x ∈ H, A x = 0 ∧ ∀ y, A ⁅x, y⁆ = ⁅x, A y⁆) : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A := by
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => a' y ((H.mem_normalizer_iff y).1 m)) H.le_normalizer⟩
  have k : ∀ χ : Weight ℂ H 𝔤, ∀ A ∈ S, ∀ y ∈ genWeightSpace 𝔤 χ, ∃ c : ℂ, c • y = A y := fun χ A m y q => by
    by_cases y0Impl : y = 0
    · exact ⟨0, by simp [y0Impl]⟩
    by_cases z : χ.IsZero
    · exact ⟨0, (zero_smul ℂ y).trans (h A m y ((rootSpace_zero_eq ℂ 𝔤 H).le (z.eq ▸ q))).1.symm⟩
    have e : ∀ x : H, ⁅x.1, y⁆ = χ x • y := IsKilling.lie_eq_smul_of_mem_rootSpace q
    exact ((finrank_eq_one_iff_of_nonzero' (⟨y, q⟩ : rootSpace H χ) fun w => y0Impl (congrArg Subtype.val w)).1
      (IsKilling.finrank_rootSpace_eq_one χ z) ⟨A y, (mem_genWeightSpace _ _ _).2 fun x => ⟨1, by
        simpa [sub_eq_zero, e] using ((h A m x x.2).2 y).symm⟩⟩).imp fun c => congrArg Subtype.val
  refine fun A m B m' => LinearMap.ext fun y => ?_
  refine LieSubmodule.iSup_induction _ (motive := fun y => (A * B) y = (B * A) y) ((iSup_genWeightSpace_eq_top' ℂ H 𝔤).ge trivial)
    (fun χ y q => ?_) (by simp) fun y z i j => by simp only [map_add, i, j]
  obtain ⟨c, e⟩ := k χ A m y q
  obtain ⟨c', e'⟩ := k χ B m' y q
  simp only [Module.End.mul_apply, ← e, ← e', map_smul, smul_comm c]
theorem pNeNatDegree (sp : MvPolynomialSubgroupCondition) : PolynomialDifferentiableCondition := by
  intro D y cm A B h
  have hd := fun a => CountGeneralPositionCondition.cenIff_2 (a := a) cm.1
  have matrixIdentity_5 : D.subDep y ≤ D.cenImpl (D.subDep y) := fun a m => cenIff.2 fun x k => cm.2.le (Submodule.subset_span ⟨x, k, a, m, rfl⟩)
  obtain ⟨U, ⟨u1, primrecGtUnpair⟩, valuationBound⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian ℚ (MatrixMvPolynomialCondition D.n ℚ))
    {U | D.subDep y ≤ U ∧ U ≤ D.cenImpl U} ⟨_, le_rfl, matrixIdentity_5⟩
  have hU : ∀ a ∈ D.cenImpl U, HdImpl D y a := fun a m => (hd a).1 (cenIff.2 fun x k => cenIff.1 m x (u1 k))
  have n : ∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U) → a ∈ U := fun a k => by
    have c : ∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0 := fun x m => funext fun i => Rat.cast_eq_zero.1 (congrFun (((sp D).2 y cm.1).2.1 _
      (hU _ (primrecGtUnpair (k x m))) (by
        rw [lamNeZero_2, TorCondition.mulVecDotProductEq_3, congrArg₂ dotProduct (mulVecDotProductEq a x) rfl, neg_dotProduct, vecMulTransposeDotProductMulVecEq, cenIff.1 (primrecGtUnpair (k x m)) x m]; simp)) i)
    by_contra q
    refine valuationBound (U ⊔ .span ℚ {a}) ⟨le_sup_of_le_left u1, fun z i => cenIff.2 fun w j => ?_⟩ (Submodule.lt_sup_iff_notMem.2 q)
    obtain ⟨z, i', _, ⟨s, rfl⟩, rfl⟩ := by simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using i
    obtain ⟨w, j', _, ⟨t, rfl⟩, rfl⟩ := by simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using j
    simp [addIdentity_2, matrixMapSmulEq, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, cenIff.1 (primrecGtUnpair i') w j', valueEqZero_5, mulVecDotProductEq w a, c w j', c z i']
  letI := LT.mulMemToSubmodule D.L ℂ; letI := LT.la D.L ℂ
  haveI := LT.letIInProof_2 D.L ℂ D.mem
  let κ := Rat.castHom ℂ
  have e1 : ∀ (M : FlipCondition D.n ℚ) x, M.map κ *ᵥ comapIdentity (isAdicCompleteIdeal x) = comapIdentity (isAdicCompleteIdeal (M *ᵥ x)) := fun M x => funext fun i => by
    simp [κ, comapIdentity, isAdicCompleteIdeal, mulVec, dotProduct]
  have e2 : ∀ x, ad D.L ℂ (comapIdentity (isAdicCompleteIdeal x)) = (ad D.L ℚ x).map κ := fun x => (congrArg _ (funext fun i => by simp [κ, comapIdentity, isAdicCompleteIdeal])).trans
    (mapMatrixIdentity_8 D.L κ x).symm
  have ext : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (f : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] E), (∀ x ∈ U, f (comapIdentity (isAdicCompleteIdeal x)) = 0) → ∀ x ∈ integralBound U, f x = 0 :=
    fun f k => (Submodule.span_le (p := LinearMap.ker f)).2 (Set.image_subset_iff.2 k)
  have differentiableOnIdentity : ∀ x ∈ integralBound U, ∀ z ∈ integralBound U, ad D.L ℂ x *ᵥ z = 0 := fun x i => ext (mulVecLin _) fun z j => (mulVecDotProductEq _ _).trans (neg_eq_zero.2
    (ext (mulVecLin _) (fun w k => by rw [mulVecLin_apply, e2, e1, cenIff.1 (primrecGtUnpair k) z j]; ext; simp [comapIdentity, isAdicCompleteIdeal]) x i))
  have k : ∀ M : FlipCondition D.n ℚ, (∀ a, HdImpl D y a → M *ᵥ a = 0 ∧ Commute M (ad D.L ℚ a)) → ∀ x ∈ integralBound U, M.map κ *ᵥ x = 0 ∧
      ∀ z, M.map κ *ᵥ ad D.L ℂ x *ᵥ z = ad D.L ℂ x *ᵥ M.map κ *ᵥ z := fun M q x i =>
    ⟨ext (mulVecLin _) (fun w j => by rw [mulVecLin_apply, e1, (q w (hU w (primrecGtUnpair j))).1]; ext; simp [comapIdentity, isAdicCompleteIdeal]) x i, fun z => by
      rw [mulVec_mulVec, mulVec_mulVec]
      exact congrArg (· *ᵥ z) (sub_eq_zero.1 (ext ((LinearMap.mulLeft ℂ (M.map κ) - LinearMap.mulRight ℂ (M.map κ)) ∘ₗ matrixInProof_14 D.L ℂ)
        (fun w j => sub_eq_zero.2 (show M.map κ * ad D.L ℂ (comapIdentity (isAdicCompleteIdeal w)) = ad D.L ℂ (comapIdentity (isAdicCompleteIdeal w)) * M.map κ by
          rw [e2, ← Matrix.map_mul, ← Matrix.map_mul, (q w (hU w (primrecGtUnpair j))).2]) ) x i))⟩
  have := evalIdentity_9 ⟨integralBound U, fun i j => (differentiableOnIdentity _ i _ j).symm.subst (motive := (· ∈ integralBound U)) (zero_mem _)⟩ differentiableOnIdentity (fun z q => toCMemIntegralBound.2 fun φ => n _ fun x i => by
      have := toCMemIntegralBound.1 (q _ (Submodule.subset_span ⟨x, i, rfl⟩)) φ
      rw [mulVecDotProductEq, neg_mem_iff]
      convert neg_mem this using 1
      change _ = -(φ ∘ (ad D.L ℂ z *ᵥ comapIdentity (isAdicCompleteIdeal x)))
      rw [mulVecDotProductEq z, e2]
      ext j; simp [κ, mulVec, dotProduct, ← Rat.smul_def]) {toLin' (A.map κ), toLin' (B.map κ)} (by
      rintro _ (rfl | rfl)
      exacts [k A fun a i => ⟨(h a i).1, (h a i).2.2.1⟩, k B fun a i => ⟨(h a i).2.1, (h a i).2.2.2⟩]) _ (.inl rfl) _ (.inr rfl)
  exact Matrix.map_injective κ.injective (toLin'.injective (by simp only [Matrix.map_mul, toLin'_mul]; exact this))

theorem algebraMapEqMul_2 {n : ℕ} (φ : AdImpl →ₗ[ℚ] ℚ) (A : FlipCondition n ℚ) (g : FlipCondition n AdImpl) : (idealSpan_2 A * g).map φ = A * g.map φ ∧ (g * idealSpan_2 A).map φ = g.map φ * A := by
  constructor <;> ext i j <;> simp [mul_apply, idealSpan_2, mul_comm (g _ _), ← Algebra.smul_def, mul_comm (φ _)]
theorem commuteInProof_23 {n : ℕ} {g g' : FlipCondition n AdImpl} (h : ∀ φ ψ : AdImpl →ₗ[ℚ] ℚ, Commute (g.map φ) (g'.map ψ)) : Commute g g' := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ AdImpl
  have e : ∀ g : FlipCondition n AdImpl, ∃ s : Finset _, g = ∑ i ∈ s, b i • idealSpan_2 (g.map (b.coord i)) := fun g =>
    ⟨Finset.univ.biUnion fun a : Fin n × Fin n => (b.repr (g a.1 a.2)).support, Matrix.ext fun i j => by
      rw [← b.linearCombination_repr (g i j), Finsupp.linearCombination_apply, Matrix.sum_apply]
      exact (Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun a : Fin n × Fin n => (b.repr (g a.1 a.2)).support)
        (Finset.mem_univ (i, j))) (fun k c => c • b k) fun _ _ => zero_smul _ _).trans (Finset.sum_congr rfl fun k _ => by
          rw [Matrix.smul_apply, smul_eq_mul, mul_comm, Algebra.smul_def]; rfl)⟩
  obtain ⟨s, e1⟩ := e g
  obtain ⟨t, e2⟩ := e g'
  rw [e1, e2]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => (Commute.smul_left (show _ * _ = _ * _ by
    rw [← idealSpanIdentity, ← idealSpanIdentity, h]) _).smul_right _
theorem commuteGtMul (mapMulMulNeZeroEq : CoreConditionSpanInsertCondition) (toPArithmeticAction : PolynomialDifferentiableCondition) {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {σ τ y u v} (cm : D.FiniteDimensionalStarCondition y) (m : C.SrcTgtCoreConditionToRData σ y y u) (m' : C.SrcTgtCoreConditionToRData τ y y v) :
    ∀ N, 0 < N → expSym N (u N * v N) (v N * u N) := by
  have k : ∀ σ u, C.SrcTgtCoreConditionToRData σ y y u → ∀ (φ : AdImpl →ₗ[ℚ] ℚ) a, HdImpl D y a → (mvPolynomialIsHomogeneous_2 u - 1).map φ *ᵥ a = 0 ∧ Commute ((mvPolynomialIsHomogeneous_2 u - 1).map φ) (ad D.L ℚ a) :=
    fun σ u m φ a h => by
    obtain ⟨u', w, -⟩ := (matrixEqZero_4 D (linExpSym C) σ _ _ u m).1
    obtain ⟨d, A, -, p, e, -⟩ := existsElimInl a a
    have f := (matrixIff_6 w.c).1 ⟨d, A, A, p, e, e, fun N q i => mapMulMulNeZeroEq D C σ y u m A (by
      rw [e, show isAdicCompleteIdeal ((d : ℚ) • a) = (d : ℝ) • isAdicCompleteIdeal a from funext fun i => by simp [isAdicCompleteIdeal], mulVec_smul, show _ *ᵥ isAdicCompleteIdeal a = 0 from h,
        smul_zero]) N i q⟩
    refine ⟨funext fun i => ?_, show _ * _ = _ * _ by
      rw [← (algebraMapEqMul_2 φ _ _).1, ← (algebraMapEqMul_2 φ _ _).2, ← matrixEqIdealSpan, sub_mul, mul_sub, w.h, f, one_mul, mul_one]⟩
    have : (mvPolynomialIsHomogeneous_2 u - 1) *ᵥ matrixInProof_10 a = 0 := by rw [sub_mulVec, f, one_mulVec, sub_self]
    generalize mvPolynomialIsHomogeneous_2 u - 1 = g at this
    simpa [mulVec, dotProduct, matrixInProof_10, mul_comm (g _ _), ← Algebra.smul_def, mul_comm (φ _)] using congrArg φ (congrFun this i)
  have := commuteInProof_23 fun φ ψ => toPArithmeticAction D y cm _ _ fun a h => ⟨(k σ u m φ a h).1, (k τ v m' ψ a h).1, (k σ u m φ a h).2, (k τ v m' ψ a h).2⟩
  rw [subalgebraIffIdeal ((zModIdentity m).mul (zModIdentity m')) ((zModIdentity m').mul (zModIdentity m)), mulEqSurjective, mulEqSurjective]
  simpa only [sub_add_cancel] using ((this.add_left (Commute.one_left _)).add_right (Commute.one_right _)).eq
theorem detIdentity_2 (s : Finset ℂ) : ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k), ∀ σ : ℂ ≃+* ℂ,
    (∀ a ∈ k, σ a = a) ↔ ∀ a ∈ s, IsAlgebraic ℚ a → σ a = a :=
  haveI := (s.finite_toSet.sep (IsAlgebraic ℚ)).to_subtype
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := {a ∈ (s : Set ℂ) | IsAlgebraic ℚ a}) fun _ m => m.2.isIntegral
  ⟨.adjoin ℚ {a ∈ (s : Set ℂ) | IsAlgebraic ℚ a}, {}, fun σ => ⟨fun h a i j => h a (IntermediateField.subset_adjoin _ _ ⟨i, j⟩), fun h =>
    (Subfield.closure_le (t := σ.toRingHom.eqLocusField (.id ℂ))).2 (by
      rintro a (⟨q, rfl⟩ | ⟨i, j⟩); exacts [map_ratCast σ q, h a i j])⟩⟩
theorem algInProof_10 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {y} (cm : D.FiniteDimensionalStarCondition y) : AlgImpl C y :=
  ⟨cm.1, fun i j => mem_algebraicClosure_iff.1 (existsSubfieldClosure auImpl lieClosure mkHu C three_pos dvd_rfl cm i j)⟩

theorem lieClosureMkHu : FullConditionCondition_2 := by
  classical
  intro auImpl lieClosure mkHu fr mapMulMulNeZeroEq toPArithmeticAction D C y p v cm hp
  have al := algInProof_10 auImpl lieClosure mkHu C cm
  obtain ⟨k, _, hk⟩ := detIdentity_2 (topEqLam C 3 y)
  obtain ⟨t, ta, differentiableOnIdentity⟩ := nMembership_11 hp v.V v.lt k
  refine ⟨insert t (topEqLam C 3 y), fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  have f' := fun a m => f a (Finset.mem_insert_of_mem m)
  obtain ⟨u, m, -⟩ := existsExpSym_3 auImpl three_pos dvd_rfl al f'
  refine ⟨u, m, fun j => ?_⟩
  have q' := powMembership_2 q j
  generalize Q ^ j = M at q'
  have o : C.SrcTgtCoreConditionToRData (1 : ℂ ≃ₐ[k] ℂ).toRingEquiv y y fun _ => 1 := (C.one y cm.1 _ _).2 ⟨1, one_mem _, (TorCondition.arithmeticActionEqEval y).symm, fun _ _ => expSym_3⟩
  have mu : ∀ {g g' : ℂ ≃ₐ[k] ℂ} {u u'}, C.SrcTgtCoreConditionToRData g.toRingEquiv y y u → C.SrcTgtCoreConditionToRData g'.toRingEquiv y y u' →
      C.SrcTgtCoreConditionToRData (g * g').toRingEquiv y y fun N => u N * u' N := fun a b => C.mul _ _ _ _ _ _ _ b a
  have mk : ∀ g : ℂ ≃ₐ[k] ℂ, ∃ u u', C.SrcTgtCoreConditionToRData g.toRingEquiv y y u ∧ C.SrcTgtCoreConditionToRData g⁻¹.toRingEquiv y y u' ∧ expSym M (u M * u' M) 1 := fun g =>
    let ⟨u, a, _⟩ := existsExpSym_3 auImpl three_pos dvd_rfl al ((hk g.toRingEquiv).1 fun a m => g.commutes ⟨a, m⟩)
    let ⟨u', b, c⟩ := C.inv _ _ _ _ a
    ⟨u, u', a, b, expSym_9 (c M q'.1)⟩
  obtain ⟨u', m', c⟩ := differentiableOnIdentity ⟨⟨⟨{g | ∃ u, C.SrcTgtCoreConditionToRData g.toRingEquiv y y u ∧ expSym M (u M) 1}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
    ⟨_, mu a c, by simpa using expSym_5 b d⟩⟩, _, o, expSym_3⟩, fun ⟨_, a, b⟩ => let ⟨u', c, d⟩ := C.inv _ _ _ _ a
      ⟨u', c, expSym_15 b (expSym_9 (d M q'.1))⟩⟩ (topEqLam C (3 * M) y) (fun g => by
      obtain ⟨u, u', a, a', b⟩ := mk g
      have p3Impl := Nat.mul_pos three_pos q'.1
      refine ⟨fun h => (existsExpSym_3 auImpl p3Impl (Dvd.intro _ rfl) al h).imp fun w e => ⟨e.1, (expSymIff_2 (zModIdentity e.1) p3Impl (Dvd.intro_left _ rfl)).2
        (expSym_4 (Dvd.intro_left _ rfl) e.2)⟩, (valuationIdentity hp q' b).imp fun n e => ⟨e.1, fun N => u N ^ n, ?_, e.2⟩, fun τ => ?_⟩
      · clear e
        induction n with
        | zero => simpa only [pow_zero] using o
        | succ n i => simpa only [pow_succ] using mu i a
      · obtain ⟨w, w', c, c', d⟩ := mk τ
        refine ⟨_, mu (mu (mu a c) a') c', expSym_2 (expSym_5 (expSym_2 (expSym_5 (commuteGtMul mapMulMulNeZeroEq toPArithmeticAction cm a c M q'.1) expSym_3) ?_) expSym_3) d⟩
        simpa only [mul_assoc, mul_one] using expSym_5 (expSym_3 (A := w M)) b)
    (.ofRingEquiv (f := σ) fun a => (hk σ).2 f' a a.2) (f t (Finset.mem_insert_self _ _) ta) i
  exact expSym_2 (finsuppEqS fr m' m q'.1) c

theorem vMembership_4 {T : subgroupInProof} {D : Dt} {o : SubgroupMatRangeMatData T D} {g : T.G} {γ : memPts D.n} (h : 1 * o.mat g = isAlgebraicIff γ.1 * 1) (x : T.X) :
    mvPolynomialEqAeval (D' := D) o 1 (g • x) = arithmeticAction γ (mvPolynomialEqAeval (D' := D) o 1 x) := (eqvMulIdentityEq h x).trans (arithmeticActionMulIdentity _ _)
theorem matSubMembership {T : subgroupInProof} {D : Dt} {o : SubgroupMatRangeMatData T D} {g : T.G} {γ : memPts D.n} {N : ℕ} {A} (l : MatrixZModCondition (D' := D) o 1 N A) (h : 1 * o.mat g = isAlgebraicIff γ.1 * 1)
    (a : g ∈ A) : γ ∈ D.subMembership N :=
  let ⟨_, b, c⟩ := (l g).1 a; (Units.ext (injectiveInProof_5 (by simpa only [Matrix.mul_one] using h.symm.trans c)) : γ = _) ▸ b
theorem mkHuLieClosure : FullConditionCondition := by
  classical
  intro auImpl mkHu lieClosure detMatrix sg fr ta st sp colIdentity primeInProof injectiveIdentity D C
  obtain ⟨T, o, m, is⟩ := towerImpl detMatrix C
  obtain ⟨b1Impl, b2Impl, -, -, pointSubmoduleLePow⟩ := colIdentity T D D o 1 C m (hk1Impl D) is
  obtain ⟨ζ, matrixInProof_62, primeInProof⟩ := primeInProof T D D o 1 C m (hk1Impl D) is
  obtain ⟨c, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (lieClosure D).2.2 ⊤ _ ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, yMemSubmodule⟩⟩
  obtain ⟨x₀, rfl, r₀⟩ := b1Impl c cm.1
  replace r₀ := r₀ (algInProof_10 auImpl lieClosure mkHu C cm)
  refine impOnePos (maxGt_3 (sg T m o.can.1) (maxGt_3 ((sp T m m).2 x₀ r₀) (primeFactorsCardMem D.n three_pos))) ?_
  rintro p V hp - ⟨valuationLtOne, p₀, a3⟩ h y al it
  obtain ⟨s, us⟩ := injectiveIdentity D C _ p ⟨V, h⟩ cm hp
  obtain ⟨x, rfl, r, pxImpl⟩ : ∃ x, mvPolynomialEqAeval o 1 x = y ∧ m.RationalPointInProof AlgebraicNumbersImpl x ∧ m.Pt V x := by
    obtain ⟨x, rfl, r⟩ := b1Impl y al.1
    obtain ⟨t, a, b⟩ := existsRationalPointAlgebraicNumbers (r al) (((b2Impl x).2.2.2 p _).2 it).choose_spec
    exact ⟨_, depIdentityEq t x, b, a⟩
  refine ⟨insert ζ (s ∪ topEqLam C 3 (mvPolynomialEqAeval o 1 x) ∪ (Finset.univ.image (fun i => T.ev x (m.z i)) ∪ Finset.univ.image fun i => T.ev x₀ (m.z i))),
    fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  obtain ⟨u, k, -⟩ := existsExpSym_3 auImpl three_pos dvd_rfl al fun a t => f a (by simp [t])
  refine ⟨u, k, fun j => ?_⟩
  have q3Impl := subringCard_2 a3 (powMembership_2 q j)
  have hSubmonoidIdentity := subringCard_2 a3 q3Impl
  obtain ⟨A, lv, l, ixImpl⟩ := pointSubmoduleLePow _ q3Impl.1 (Dvd.intro _ rfl)
  have etaleLam := ta T m V p valuationLtOne A l (ixImpl p hp q3Impl)
  obtain ⟨u₀, k₀, c₀⟩ := (us _ hSubmonoidIdentity).2 σ i fun a t => f a (by simp [t])
  replace c₀ := c₀ 1
  rw [pow_one] at c₀
  obtain ⟨Φ, starIdentity_2, subringInProof_8, co, mv⟩ := primeInProof σ _ _ u₀ _ A (f ζ (by simp) matrixInProof_62) k₀ q3Impl.1 lv l c₀
  obtain ⟨_, w, k', c'⟩ := (linExpSym C).tot _ σ _ _ u₀ hSubmonoidIdentity.1 (Dvd.intro _ rfl) k₀ _ al.1
  obtain ⟨β, b, rfl, e⟩ := existsSubMembershipY k k'
  obtain ⟨g, hg⟩ := (colIdentity T D D o 1 C m (hk1Impl D) is).2.2.1 _ _ (existsRatLogSubsemiringDep b).choose_spec
  have a := (is.subMembership g).2 ⟨β, b, hg⟩
  have m1 := mv x (g • x) w (vMembership_4 hg x ▸ k') (expSym_2 c' c₀) fun i => (mulIdentity_171 a i).trans (f _ (by simp) (isAlgebraicInProof_3 r _)).symm
  have := zModEqOne (matSubMembership lv hg ((fr T m V p valuationLtOne A).1 l.op l.le etaleLam g a x ⟨pxImpl.smul a, pxImpl, fun b t => by
    have := Valuation.map_sub_lt _ (i _ (isAlgebraicInProof_3 r b) (vMembership_2 pxImpl.1 t)) ((st T m V p valuationLtOne A σ Φ x₀ l etaleLam starIdentity_2 i subringInProof_8 co p₀ r₀
      (mv x₀ x₀ u₀ k₀ c₀ fun i => (f _ (by simp) (isAlgebraicInProof_3 r₀ _)).symm) b t).2.2 _ (pxImpl.smul a))
    rwa [map_sub (T.ev _), m1 b (m.valuationBound_12.1 t).1, sub_sub_sub_cancel_left] at this⟩))
  have hPowEqDvd : Q ^ j ∣ 3 * (3 * Q ^ j) := (Dvd.intro_left _ rfl).mul_left 3
  exact (expSymIff_2 (zModIdentity k) hSubmonoidIdentity.1 hPowEqDvd).2 (expSym_15 (expSym_4 (Dvd.intro_left _ rfl) this) (expSym_4 hPowEqDvd (expSym_2 (isSymmInProof (e _ hSubmonoidIdentity.1)) (expSym_2 c' c₀))))

theorem mulPosThreePos : MatCondition_2 := by
  classical
  intro auImpl finsuppAntidiagIffDegree sp D C
  obtain ⟨q, q0, sp⟩ := sp D C
  have q3Impl := Nat.mul_pos three_pos q0
  refine ⟨3 * q, q3Impl, impOnePos sp fun p V hp _ sp h s y un => by_contra fun subringInProof_24 => ?_⟩
  obtain ⟨k, _, hk⟩ := detIdentity_2 (insert (C.ζ 3) s)
  obtain ⟨π, mulIdentity_5, p0, p1, hπ⟩ := valuationIdentity_2 hp V h k
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  have al : ∀ y a, AlgImpl C y → polynomialInProof_4 (p := p) ⟨V, h⟩ C y a → IsAlgebraic ℚ a := fun y a u ⟨i, _, _, A, _, e⟩ =>
    mem_algebraicClosure_iff.1 (e ▸ prod_mem fun j _ => mem_algebraicClosure_iff.2 (u.2 j i))
  have key : ∀ n y a, subfieldInProof_2 V C (3 * q) (insert (C.ζ 3) s) y → ¬ MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ C y → polynomialInProof_4 (p := p) ⟨V, h⟩ C y a →
      V.valuation a ≤ V.valuation π ^ 2 ^ n := fun n => by
    induction n with
    | zero =>
      intro y a u subringInProof_24 dp
      have a1 := al y a u.1 dp
      obtain ⟨i, n, w, A, hA, rfl⟩ := dp
      have lt := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (prod_mem fun j (_ : j ∈ A) => w j)) fun e => subringInProof_24 ⟨i, u.1.1, n, w, A, hA,
        (Finset.prod_eq_one_iff_of_le_one fun j _ => (V.valuation_le_one_iff _).2 (w j)).1 ((map_prod _ _ _).symm.trans e)⟩
      by_contra! c
      obtain ⟨σ, f, j, ne⟩ := SiegelModularVarieties.hPowIdentity_8.existsMvPolynomialTotalDegree k (SiegelModularVarieties.hPowIdentity_8.invMemNonunitsIff SiegelModularVarieties.F.cardinalInProof) V hp.ne_zero h a1 fun b m e => by
        obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
        rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
        rw [← e, e', ← zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ z p1] at c
        simp at c; omega
      obtain ⟨w, m, -⟩ := u.2 σ j ((hk σ).1 f)
      exact ne ((map_prod σ _ _).trans (Finset.prod_congr rfl fun l _ => mapDivExpSymEq three_pos dvd_rfl ((hk σ).1 f _
        (Finset.mem_insert_self _ _) (C.base 3 three_pos dvd_rfl).2) m (C.wf _ _ _ _ m).2.2.1 l i))
    | succ n ih =>
      intro y a u subringInProof_24 dp
      obtain ⟨α, b, k, dbImpl, le, bkImpl⟩ := sp h y u.1.1 a dp
      have d : 3 * q ^ 2 ∣ (3 * q) ^ 2 := ⟨3, by ring⟩
      rw [pow_succ, pow_mul]
      exact le.trans (pow_le_pow_left₀ zero_le (ih _ b (subfieldInProof_23 auImpl finsuppAntidiagIffDegree k q3Impl (Finset.mem_insert_self _ _) u fun σ w _ m c =>
        (expSymIff_2 (zModIdentity m) (pow_pos q3Impl 2) d).2 (expSym_4 d (c 2))) (mt bkImpl subringInProof_24) dbImpl) 2)
  obtain ⟨j, n, w⟩ := existsNeIffValuationBound V.valuation.toMonoidWithZeroHom ((C.base 3 three_pos dvd_rfl).1.model.ne y un.1.1)
  obtain ⟨A, hA, ne⟩ := (C.base 3 three_pos dvd_rfl).1.model.aevalIdentity_3 y un.1.1
  have dp : polynomialInProof_4 (p := p) ⟨V, h⟩ C y _ := ⟨j, n, fun l => (V.valuation_le_one_iff _).1 (w l), A, hA, rfl⟩
  obtain ⟨e, l⟩ := valuationBound_14 hp V h (al _ _ un.1 dp) (SiegelModularVarieties.hPowIdentity_8.isAlgebraicInProof k mulIdentity_5) (Finset.prod_ne_zero_iff.2 fun i t =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 ne i t) n) p1
  exact l.not_ge ((key e y _ (matrixBound_15 (Finset.subset_insert _ _) un) subringInProof_24 dp).trans
    (pow_le_pow_of_le_one zero_le p1.le Nat.lt_two_pow_self.le))

end PureShimura.MBImpl
