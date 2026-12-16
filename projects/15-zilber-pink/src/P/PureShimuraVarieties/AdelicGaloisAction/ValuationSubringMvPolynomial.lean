import P.PureShimuraVarieties.AdelicGaloisAction.StarRingEndMemSdiff
import P.PureShimuraVarieties.AdelicGaloisAction.FractionRingAlgebraMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.SubgroupTopCondition_3
open Matrix Finset PureShimura.SpecialPointFrobenius PureShimura.L PureShimura.BinaryPolynomialImpl.A Complex
open AdelicGaloisAction (subalgebraInProof_9 fromBlocksIdentity degreeOfEqMinpoly)
section
variable {n m : ℕ} {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {L : LieLattice n} {L' : LieLattice m}
theorem mEqN {a b : MatrixMvPolynomialCondition n R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ a = φ ∘ b) : a = b :=
  sub_eq_zero.1 (rankIdentity fun φ => _root_.funext fun i => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun (h φ) i)))
theorem matrixPolynomial (φ : R →ₗ[ℚ] ℚ) : φ ∘ (0 : MatrixMvPolynomialCondition n R) = 0 := _root_.funext fun _ => map_zero φ
theorem isRelPrimeAlgebraMap (τ : R →+* R') {α : Matrix (Fin m) (Fin n) ℚ} {t t'} (h : ad L' R t' * idealSpan_2 R α = idealSpan_2 R α * ad L R t) :
    ad L' R' (τ ∘ t') * idealSpan_2 R' α = idealSpan_2 R' α * ad L R' (τ ∘ t) := by
  rw [← subIff_2, ← subIff_2, ← show (idealSpan_2 R α).map τ = idealSpan_2 R' α from Matrix.ext fun _ _ => map_ratCast τ _, ← Matrix.map_mul, h, Matrix.map_mul]
end
def SubsemiringDepSubmoduleCondition : Prop := ∀ (D D' : Dt) (C : D.BaseBaseIsAlgebraicYData) (C' : D'.BaseBaseIsAlgebraicYData) σ U α y y' (l : ℕ) [Fact l.Prime] (g : FlipCondition D.n ℚ_[l]) (g' : FlipCondition D'.n ℚ_[l]),
  subalgebraInProof_9 D D' U α y y' → AbsNatAbsMaxNoIndexClass C y σ g → AbsNatAbsMaxNoIndexClass C' y' σ g' → ∀ a ∈ aevalIdentity_2 l U, g *ᵥ a ∈ aevalIdentity_2 l U ∧ g' *ᵥ idealSpan_2 _ α *ᵥ a = idealSpan_2 _ α *ᵥ g *ᵥ a
theorem factorialBoundCut (f3Impl : AdelicGaloisAction.hscalarImpl) (addBound_3 : F.LieSubmoduleCondition) (m0 : AdelicGaloisAction.modelInProof_2) (k : AdelicGaloisAction.K) (addBound_2 : AdelicGaloisAction.TorsionValuationSubringCondition) (canonicalHeights_4 : AdelicGaloisAction.TypCondition) (pc : AdelicGaloisAction.submoduleInProof_14) : SubsemiringDepSubmoduleCondition := by
  rintro D D' C C' σ U α y y' l _ g g' pderivGt ⟨u, m, t⟩ ⟨u', m', t'⟩ a h
  obtain ⟨E, e, P, valuationLtOne_3, matrixInProof, co⟩ := pc D D' C C'
  obtain ⟨G, grImpl⟩ := (canonicalHeights_4 D D' E e valuationLtOne_3).1 U α
  have c := AdelicGaloisAction.CountGeneralPositionCondition.valuationPrimesExpSym f3Impl addBound_3 m0 k addBound_2 co ((matrixInProof σ _ _ fun N => fromBlocksIdentity e (u N) (u' N)).2 ⟨_, _, _, _, _, _, m, m', rfl, rfl,
    fun _ _ _ _ => by simp⟩) ((((canonicalHeights_4 D D' E e valuationLtOne_3).2.2 _ _ G grImpl).2.2 _ _).2 pderivGt)
  have T : TotalDegreeValuationSubringCondition_2 (fun N => fromBlocksIdentity e (u N) (u' N)) (fromBlocksIdentity e g g') := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
    · simpa [fromBlocksIdentity] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j
    · simp [fromBlocksIdentity]
    · simp [fromBlocksIdentity]
    · simpa [fromBlocksIdentity] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t' i) j
  have pp : ∀ (φ : ℚ_[l] →ₗ[ℚ] ℚ) a a', φ ∘ degreeOfEqMinpoly e a a' = degreeOfEqMinpoly e (φ ∘ a) (φ ∘ a') := fun φ a a' => _root_.funext fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [degreeOfEqMinpoly]
  have bp : ∀ a a', fromBlocksIdentity e g g' *ᵥ degreeOfEqMinpoly e a a' = degreeOfEqMinpoly e (g *ᵥ a) (g' *ᵥ a') := fun a a' => _root_.funext fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [fromBlocksIdentity, degreeOfEqMinpoly, mulVec, dotProduct, ← e.sum_comp]
  have q : ∀ φ : ℚ_[l] →ₗ[ℚ] ℚ, φ ∘ (g *ᵥ a) ∈ U ∧ φ ∘ (g' *ᵥ idealSpan_2 _ α *ᵥ a) = α *ᵥ (φ ∘ (g *ᵥ a)) := fun φ => by
    obtain ⟨x, hx, z⟩ := (grImpl _).1 (submoduleIff_3.1 (T.aevalIff_3 c (degreeOfEqMinpoly e a (idealSpan_2 _ α *ᵥ a)) (submoduleIff_3.2 fun φ =>
      (grImpl _).2 ⟨_, submoduleIff_3.1 h φ, by rw [pp, castHomIdentity_2]⟩)) φ)
    rw [bp, pp] at z
    obtain ⟨rfl, z⟩ := Sum.elim_eq_iff.1 (e.symm.surjective.injective_comp_right z)
    exact ⟨hx, z⟩
  exact ⟨submoduleIff_3.2 fun φ => (q φ).1, mEqN fun φ => (q φ).2.trans (castHomIdentity_2 φ α _).symm⟩
def ValuationSubringMvPolynomial_6 (S : EvenAevalIdentityValuationData) : Prop := CharZeroCondition_3 S fun D x k _ _ P => D.FiniteDimensionalStarCondition x → HsInProof x (canonicalHeights_2 (S.C D) k x P)
theorem subringCoefficientNormMap (logLeNatAbs : EncArrCondition) (t1 : CoreConditionSpanInsertCondition) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (fin : MvPolynomialEvalCondition_4) (valuationLtOne : SpecialPointFrobenius.SubMembershipValuationCondition) (oneLtLog : AdelicGaloisAction.MvPolynomialSubgroupCondition) (en : Top.MatrixSubmoduleCondition_3) (ln : SubsemiringDepSubmoduleCondition) {S : EvenAevalIdentityValuationData}
    (rc : TopCanonicalHeightsCondition S) : ValuationSubringMvPolynomial_6 S := by
  intro D x k l _ P h c
  classical
  obtain ⟨D', α, z, U₀, natDegreeEqQ, ⟨-, E, p, pa, -⟩, -⟩ := en D
  obtain ⟨⟨U, isIntegrallyClosedMvPolynomial, isUnitComap, hU⟩, s1⟩ := oneLtLog D
  have X := c.1
  have X' := natDegreeEqQ.mem x X
  have e0 : ad D'.L ℝ (matrixInProof_4 α *ᵥ x + z) * idealSpan_2 ℝ α = idealSpan_2 ℝ α * ad D.L ℝ x := by
    rw [addIdentity_2, Matrix.add_mul, show ad D'.L ℝ z * idealSpan_2 ℝ α = 0 from natDegreeEqQ.cenImpl.1, add_zero, idealSpanIdentity_21 natDegreeEqQ.lie]; rfl
  have lie : ∀ a b, α *ᵥ ad D.L ℚ a *ᵥ b = ad D'.L ℚ (α *ᵥ a) *ᵥ α *ᵥ b := fun a b => by
    rw [mulVec_mulVec, natDegreeEqQ.lie, ← mulVec_mulVec]
  obtain ⟨𝔱, mt, -⟩ := existsSetHasMaximalIffNoetherianCen X (subDep_2 X).2.2 (rangeIdentity_27 c.2)
  obtain ⟨divisorsInProof_3, mt', -⟩ := existsSetHasMaximalIffNoetherianCen X' (U := D'.subDep z ⊔ (D.subDep x).map α.mulVecLin) (by
    rw [submoduleIdentity_9, submoduleIdentity_3, add_comm]
    exact Submodule.add_mem_sup (submoduleIff_9.2 fun _ h => h.2) ⟨x, (subDep_2 X).2.2, rfl⟩) (cenBound_2 (rangeIdentity_27 natDegreeEqQ.cenImpl.2) (by
      rintro _ ⟨a, p, rfl⟩
      refine cenIff.2 ?_
      rintro _ ⟨b, q, rfl⟩
      exact (lie b a).symm.trans (by rw [cenIff.1 (rangeIdentity_27 c.2 p) b q, mulVec_zero])) (sInf_le ⟨subCen, toRMemSubmodule.2 fun φ => cenIff.2 (by
        rintro _ ⟨a, -, rfl⟩
        rw [mulVecDotProductEq, ← matrixIdentityMapNegEq, mulVecLin_apply, ← matrixIdentity_8, mulVec_mulVec, natDegreeEqQ.cenImpl.1, zero_mulVec, matrixPolynomial, neg_zero])⟩))
  generalize matrixInProof_4 α *ᵥ x + z = x' at X' e0 mt'
  have e1 : ∀ a, ad D'.L ℝ x' *ᵥ isAdicCompleteIdeal (α *ᵥ a) = matrixInProof_4 α *ᵥ ad D.L ℝ x *ᵥ isAdicCompleteIdeal a := fun a => by
    rw [← matrixIdentity_8, mulVec_mulVec, mulVec_mulVec]; exact congrArg (· *ᵥ _) e0
  obtain ⟨k', h', -⟩ := (valuationLtOne D' (S.C D')).2 _ (diagonalIdentity_2 mt')
  obtain ⟨H1, H2⟩ := equivFinSubgroupZMod (diagonalIdentity_2 mt') (rc D' _ k' l P h' ⟨E, p, pa⟩ (diagonalIdentity_2 mt'))
  have cm : D.cenImpl U ≤ D.cenImpl (D.subDep x) := fun a p => ((s1 x X).1 a).2 ((isUnitComap a).1 p x X)
  have supportEqUpdate : ∀ a, ∃ u ∈ U, ∃ c ∈ D.cenImpl U, u + c = a := fun a => Submodule.mem_sup.1 (isIntegrallyClosedMvPolynomial.sup_eq_top.ge trivial)
  have tendstoGtAtTop : ∀ σ : valuationSubringArithmeticAction, ad D'.L ℂ (σ ∘ (I • comapIdentity x')) * idealSpan_2 ℂ α = idealSpan_2 ℂ α * ad D.L ℂ (σ ∘ (I • comapIdentity x)) := fun σ => isRelPrimeAlgebraMap (σ : ℂ →+* ℂ) (by
    rw [matrixMapSmulEq, matrixMapSmulEq, Matrix.smul_mul, Matrix.mul_smul]; exact congrArg _ (isRelPrimeAlgebraMap ofRealHom e0))
  have up : ∀ t' ∈ integralBound (D'.subDep x'), ∃ t ∈ integralBound (D.subDep x), ad D'.L ℂ t' * idealSpan_2 ℂ α = idealSpan_2 ℂ α * ad D.L ℂ t := fun t' q => by
    rw [spanIdentity_17 mt'] at q
    induction q using Submodule.span_induction with
    | mem _ h => obtain ⟨σ, rfl⟩ := h; exact ⟨_, spanIdentity_17 mt ▸ Submodule.subset_span ⟨σ, rfl⟩, tendstoGtAtTop σ⟩
    | zero => exact ⟨0, zero_mem _, by simp [valueEqZero]⟩
    | add _ _ _ _ p q =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, b1Impl, b2Impl⟩ := q
      exact ⟨a + b, add_mem a1 b1Impl, by rw [addIdentity_2, addIdentity_2, Matrix.add_mul, Matrix.mul_add, a2, b2Impl]⟩
    | smul r _ _ p =>
      obtain ⟨a, a1, a2⟩ := p
      exact ⟨r • a, Submodule.smul_mem _ r a1, by rw [matrixMapSmulEq, matrixMapSmulEq, Matrix.smul_mul, Matrix.mul_smul, a2]⟩
  have kroneckerMapEqTrace : ∀ w, idealSpan_2 ℂ α *ᵥ w = 0 → w ∈ integralBound (D.cenImpl U) := fun w q => toCMemIntegralBound.2 fun φ => (isUnitComap _).2 (natDegreeEqQ.ker _ (by rw [← castHomIdentity_2, q, matrixPolynomial]))
  have r1 : ∀ {σ g Y g' Y'}, subgroupInProof_3 (S.C D) x σ g Y → subgroupInProof_3 (S.C D') x' σ g' Y' → ad D'.L ℂ (P.j ∘ Y') * idealSpan_2 ℂ α = idealSpan_2 ℂ α * ad D.L ℂ (P.j ∘ Y) ∧
      P.j ∘ Y ∈ integralBound (D.cenImpl (D.cenImpl U)) := fun {σ g Y g' Y'} r r' => by
    have k1Impl : ∀ a ∈ D.cenImpl U, ad D.L _ Y *ᵥ polynomialMvPolynomial_3 _ a = 0 := fun a p => (ringHomEqSupport logLeNatAbs P r.2).aevalElim (r.1.aevalEqU t1 a (cm p))
    refine ⟨isRelPrimeAlgebraMap P.j (mapSumFinsuppIdentityEq fun a => ?_), integralBoundMembership_8 _ (submoduleIff_3.2 fun φ => cenIff.2 fun a p => by
      rw [mulVecDotProductEq, ← idealSpanSubIffEq, k1Impl a p, matrixPolynomial, neg_zero])⟩
    obtain ⟨u, p, c, q, rfl⟩ := supportEqUpdate a
    rw [← mulVec_mulVec, ← mulVec_mulVec, addIdentity_550, mulVec_add, mulVec_add, mulVec_add, k1Impl c q, add_zero, idealSpanIdentity_12 α c,
      (ringHomEqSupport logLeNatAbs P r'.2).aevalElim (r'.1.aevalEqU t1 _ ((((oneLtLog D').2 x' X').1 _).2 ((e1 c).trans (by rw [(isUnitComap c).1 q x X, mulVec_zero])))), add_zero]
    exact ((ringHomEqSupport logLeNatAbs P r.2).int (ringHomEqSupport logLeNatAbs P r'.2) (ln D D' _ _ σ U α x x' l g g' ⟨(hU x X).1, X', fun a _ => ⟨fun b _ => lie a b, e1 a⟩⟩ r.1 r'.1)
      (Submodule.subset_span ⟨u, p, rfl⟩)).2
  have submonoidInProof : canonicalHeights_2 (S.C D) k x P ≤ integralBound (D.subDep x) := both logLeNatAbs P univPiFinset fin h h' fun σ g Y g' Y' r r' q => by
    obtain ⟨t, a, b⟩ := up _ (H1 q)
    obtain ⟨b', d⟩ := r1 r r'
    refine sub_eq_zero.1 (rankIdentity (v := P.j ∘ Y - t) fun φ => xEqZero_2 (L := D.L) D.mem (Matrix.ext_iff_mulVec.2 fun w => ?_)) ▸ a
    obtain ⟨u, p, c, q, rfl⟩ := supportEqUpdate w
    have n := toCMemIntegralBound.1 (kroneckerMapEqTrace (ad D.L ℂ (P.j ∘ Y - t) *ᵥ polynomialMvPolynomial_3 ℂ u) (by
      rw [mulVec_mulVec, subIdentity, Matrix.mul_sub, ← b, b', sub_self, zero_mulVec])) φ
    rw [idealSpanSubIffEq] at n
    rw [mulVec_add, mulVecDotProductEq _ c, cenIff.1 (toCMemIntegralBound.1 (sub_mem d (integralBoundBound_2 (mulIdentity_123 cm) a)) φ) c q, neg_zero, add_zero, zero_mulVec]
    refine Submodule.disjoint_def.1 isIntegrallyClosedMvPolynomial.disjoint _ ?_ n
    obtain ⟨u', p', c', q', e⟩ := supportEqUpdate (φ ∘ (P.j ∘ Y - t))
    rw [← e, addIdentity_2, add_mulVec, mulVecDotProductEq c', cenIff.1 q' u p, neg_zero, add_zero]
    exact (hU x X).1.1.2.1 _ p' _ p
  refine ⟨submonoidInProof, fun ι _ m w ω a b => ?_⟩
  choose ω' hω using fun i => valuationIffSubring (L := D'.L) (idealSpan_2 ℂ α *ᵥ w i)
  have v1 : ∀ i, m i ≠ 0 → ∀ t ∈ integralBound (D.subDep x), ∀ t', ad D'.L ℂ t' * idealSpan_2 ℂ α = idealSpan_2 ℂ α * ad D.L ℂ t →
      ad D'.L ℂ t' *ᵥ idealSpan_2 ℂ α *ᵥ w i = ω i t • idealSpan_2 ℂ α *ᵥ w i := fun i n t p t' e => by
    rw [mulVec_mulVec, e, ← mulVec_mulVec, (a i n).2 t p, mulVec_smul]
  have key : ∀ t ∈ integralBound (D.subDep x), ∀ t', ad D'.L ℂ t' * idealSpan_2 ℂ α = idealSpan_2 ℂ α * ad D.L ℂ t →
      (∑ i, ((if idealSpan_2 ℂ α *ᵥ w i = 0 then 0 else m i : ℚ) : ℂ) • ω' i) t' = (∑ i, (m i : ℂ) • ω i) t := fun t p t' e => by
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases n : m i = 0
    · simp [n]
    split_ifs with s
    · simp [(smul_eq_zero.1 (((a i n).2 t p).symm.trans (valueEqZero_374 cm p (kroneckerMapEqTrace _ s)))).resolve_right (a i n).1]
    · simp [hω i s t' _ (v1 i n t p t' e)]
  have := H2 ι _ _ ω' (fun i n => by
    have n := ite_ne_left_iff.1 n
    refine ⟨n.1, fun t' q => ?_⟩
    obtain ⟨t, p, e⟩ := up t' q
    rw [hω i n.1 t' _ (v1 i n.2.symm t p t' e), v1 i n.2.symm t p t' e])
    (both logLeNatAbs P univPiFinset fin h' h fun σ g' Y' g Y r' r q => (key _ (submonoidInProof q) _ (r1 r r').1).trans (b q))
  refine (spanIdentity_17 mt).trans_le (Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => ?_))
  exact (key _ (spanIdentity_17 mt ▸ Submodule.subset_span ⟨σ, rfl⟩) _ (tendstoGtAtTop σ)).symm.trans (this (spanIdentity_17 mt' ▸ Submodule.subset_span ⟨σ, rfl⟩))

end PureShimura.BinaryPolynomialImpl.SubgroupTopCondition_3
