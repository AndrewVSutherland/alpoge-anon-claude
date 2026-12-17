import P.MixedShimuraVarieties.MixedCaseAssembly.Matrix
import P.IntegralShimuraModels.AutomorphicGradedModel.SpecIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubringSubtype
import P.PureShimuraVarieties.ShimuraDatumOperations.ResidualByPow
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura.MatrixSpanBoundCondition
open PureShimura PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.ShimuraDatumOperations PureShimura.L PureShimura.Dt Matrix Module
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open SiegelModularVarieties.F (ClosedConditionDimCondition_2)
variable {D D' E : Dt} {σ : ℂ ≃+* ℂ} {T : ExpSymYData D} {T' : ExpSymYData D'} {P : ExpSymYData E}

theorem mulIdentity_8 (y : SubgroupZModSpanIdentityDerivation) {α : PrimrecConstCondition D'.n D.n ℚ} {p p' q u v} (pa : Pair T T') (h : D.Hom D' α)
    (on : ∀ x ∈ D'.X, ∃ z ∈ D.X, matrixInProof_4 α *ᵥ z = x) (injectiveIdentity : Function.Surjective α.mulVecLin) (m : T.SrcTgtCoreConditionToRData σ p p' u)
    (m' : T'.SrcTgtCoreConditionToRData σ (matrixInProof_4 α *ᵥ p) q v) : ∃ β, D.Hom D' β ∧ mvPolynomialIsHomogeneous_2 v * idealSpan_2 α = idealSpan_2 β * mvPolynomialIsHomogeneous_2 u ∧ q = matrixInProof_4 β *ᵥ p' := by
  obtain ⟨U, c, c', t⟩ := (y.oneLtLog D).1
  have hd : ∀ a ∈ D.cenImpl U, ∀ x ∈ D'.X, HdImpl D' x (α *ᵥ a) := fun a p x q => by
    obtain ⟨z, s, rfl⟩ := on x q
    exact matrixInProof_395 h.1 ((c' a).1 p z s)
  obtain ⟨β, varLocalHeight, rk, li, -, z, r⟩ := sMemEval y.m0 y.traceDivisibility_2 hMulEqZero_9.subringSubtype y.graph pa h m m' c c' t fun a p => ⟨_, mulVecSmulSmulZero m' (hd a p)⟩
  obtain ⟨-, a', -, isUnitComap, -⟩ := T.wf _ _ _ _ m
  obtain ⟨-, b', -, comapIffValuation, -⟩ := T'.wf _ _ _ _ m'
  have hSurjectiveEqLinearMap : Function.Surjective β.mulVecLin := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (rk.trans (by
    rw [Matrix.rank, LinearMap.range_eq_top.2 injectiveIdentity, finrank_top])))
  have e : q = matrixInProof_4 β *ᵥ p' := sub_eq_zero.1 (xEqZero_2 D'.mem (mvPolynomialIdentity_4 fun s x => by
    rw [show _ *ᵥ x = 0 from wMembership (W := ⊥) (fun x _ => ?_) x yMemSubmodule, zero_mulVec]
    obtain ⟨x, rfl⟩ := hSurjectiveEqLinearMap x
    obtain ⟨a, p, b, n, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    have g : α *ᵥ b = β *ᵥ b := matrixIdentity_52 (by
      rw [← (matrixIff_6 comapIffValuation).1 (mulVecSmulSmulZero m' (hd b n)), ← idealSpanEqMatrix, mulVec_mulVec, (idealSpanIff isUnitComap comapIffValuation).1 li, ← mulVec_mulVec,
        (matrixIff_6 isUnitComap).1 (mulVecSmulSmulZero m ((c' b).1 n)), idealSpanEqMatrix])
    rw [mulVecLin_apply, mulVec_add, addIdentity_26, mulVec_add, show _ *ᵥ isAdicCompleteIdeal _ = 0 from z a p, subIdentity,
      sub_mulVec, show _ *ᵥ isAdicCompleteIdeal _ = 0 from matrixInProof_395 varLocalHeight ((c' b).1 n p' a'), ← g, show _ *ᵥ isAdicCompleteIdeal _ = 0 from hd b n q b', sub_zero,
      add_zero]
    exact zero_mem _))
  exact ⟨β, (r e).1, (idealSpanIff isUnitComap comapIffValuation).1 li, e⟩

section
variable {R S : Type} [CommRing R] [CommRing S] {m n : ℕ} (f : Fin m → Fin n)
theorem aEqB_94 {A B : PrimrecConstCondition m n R} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B := Matrix.toLin'.injective (LinearMap.ext h)
def selImpl : PrimrecConstCondition m n ℚ := Matrix.of fun i j => if f i = j then 1 else 0
theorem selIdentity_11 (φ : ℚ →+* S) (z : MatrixMvPolynomialCondition n S) : (selImpl f).map φ *ᵥ z = z ∘ f := funext fun i => by
  simp [selImpl, mulVec, dotProduct, apply_ite φ, -eq_ratCast]
end

theorem continuousLinearMapProj (y : SubgroupZModSpanIdentityDerivation) (f : Fin D.n → Fin E.n) {p p' q u v} (pa : Pair P T)
    (hb : ∀ x z, (ad E.L ℚ x *ᵥ z) ∘ f = ad D.L ℚ (x ∘ f) *ᵥ (z ∘ f)) (hX : ∀ z ∈ E.X, z ∘ f ∈ D.X)
    (on : ∀ x ∈ D.X, ∃ z ∈ E.X, z ∘ f = x) (injectiveIdentity : ∀ x : MatrixMvPolynomialCondition D.n ℚ, ∃ z, z ∘ f = x) (m : P.SrcTgtCoreConditionToRData σ p p' u)
    (m' : T.SrcTgtCoreConditionToRData σ (p ∘ f) q v) : ∃ β, E.Hom D β ∧ (∀ z, mvPolynomialIsHomogeneous_2 v *ᵥ (z ∘ f) = idealSpan_2 β *ᵥ mvPolynomialIsHomogeneous_2 u *ᵥ z) ∧ q = matrixInProof_4 β *ᵥ p' := by
  have e1 : ∀ z, selImpl f *ᵥ z = z ∘ f := selIdentity_11 f (RingHom.id ℚ)
  have e2 : ∀ z, matrixInProof_4 (selImpl f) *ᵥ z = z ∘ f := selIdentity_11 f (Rat.castHom ℝ)
  have e3Impl : ∀ z, idealSpan_2 (selImpl f) *ᵥ z = z ∘ f := selIdentity_11 f (algebraMap ℚ AdImpl)
  obtain ⟨β, a, b, c⟩ := mulIdentity_8 y (α := selImpl f) pa ⟨fun x => aEqB_94 fun z => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, e1, e1, e1, hb], fun z h => (e2 z).symm ▸ hX z h⟩
    (fun x h => (on x h).imp fun z k => ⟨k.1, (e2 z).trans k.2⟩) (fun x => (injectiveIdentity x).imp fun z k => (e1 z).trans k) m
    ((e2 p).symm ▸ m')
  exact ⟨β, a, fun z => by rw [← e3Impl, mulVec_mulVec, b, mulVec_mulVec], c⟩

variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem inlEqX {α : Type} (x : MatrixMvPolynomialCondition D.n α) (x' : MatrixMvPolynomialCondition D'.n α) : (degreeOfEqMinpoly e x x' ∘ fun a => e (.inl a)) = x := funext inlIdentity_8
theorem inrIdentity_60 {α : Type} (x : MatrixMvPolynomialCondition D.n α) (x' : MatrixMvPolynomialCondition D'.n α) : (degreeOfEqMinpoly e x x' ∘ fun a => e (.inr a)) = x' := funext inrIdentity_3
theorem matrixInProof_447 (A : PrimrecConstCondition D.n E.n ℚ) (B : PrimrecConstCondition D'.n E.n ℚ) : ∃ C : FlipCondition E.n ℚ, ∀ (S : Type) [CommRing S] (φ : ℚ → S) z,
    C.map φ *ᵥ z = degreeOfEqMinpoly e (A.map φ *ᵥ z) (B.map φ *ᵥ z) :=
  ⟨Matrix.of (degreeOfEqMinpoly e (R := MatrixMvPolynomialCondition E.n ℚ) A B), fun S _ φ z => funext fun i => by
    show (fun j => φ (degreeOfEqMinpoly e (R := MatrixMvPolynomialCondition E.n ℚ) A B i j)) ⬝ᵥ z = _
    obtain ⟨a | a, rfl⟩ := e.surjective i
    · exact (congrArg (fun t : MatrixMvPolynomialCondition E.n ℚ => (fun j => φ (t j)) ⬝ᵥ z) (inlIdentity_8 a)).trans (inlIdentity_8 (e := e) (x := A.map φ *ᵥ z) a).symm
    · exact (congrArg (fun t : MatrixMvPolynomialCondition E.n ℚ => (fun j => φ (t j)) ⬝ᵥ z) (inrIdentity_3 a)).trans (inrIdentity_3 (e := e) (x' := B.map φ *ᵥ z) a).symm⟩

theorem inlMemInr (y : SubgroupZModSpanIdentityDerivation) (h : SubgroupZModCondition_2 e) (pa : Pair P T) (pa' : Pair P T') {a a' v b b' v' z u} (m : T.SrcTgtCoreConditionToRData σ a a' v)
    (m' : T'.SrcTgtCoreConditionToRData σ b b' v') (n : P.SrcTgtCoreConditionToRData σ (degreeOfEqMinpoly e a b) z u) : ∃ w, P.SrcTgtCoreConditionToRData σ (degreeOfEqMinpoly e a b) (degreeOfEqMinpoly e a' b') w := by
  have a0 := (T.wf _ _ _ _ m).1
  have b0Impl := (T'.wf _ _ _ _ m').1
  obtain ⟨β₁, h1, l1, e1⟩ := continuousLinearMapProj y (fun a => e (.inl a)) pa (fun x z => by
      obtain ⟨c, d, rfl⟩ := uIdentity_2 e x
      obtain ⟨c', d', rfl⟩ := uIdentity_2 e z
      rw [h.1, surjectiveMulVecEq, inlEqX, inlEqX, inlEqX]) (fun z k => by
      obtain ⟨c, d, rfl⟩ := uIdentity_2 e z
      rw [inlEqX]; exact ((h.2.1 c d).1 k).1) (fun x k => ⟨_, (h.2.1 x b).2 ⟨k, b0Impl⟩, inlEqX _ _⟩) (fun x => ⟨_, inlEqX x 0⟩) n
    ((inlEqX a b).symm ▸ m)
  obtain ⟨β₂, h2, l2Impl, e2⟩ := continuousLinearMapProj y (fun a => e (.inr a)) pa' (fun x z => by
      obtain ⟨c, d, rfl⟩ := uIdentity_2 e x
      obtain ⟨c', d', rfl⟩ := uIdentity_2 e z
      rw [h.1, surjectiveMulVecEq, inrIdentity_60, inrIdentity_60, inrIdentity_60]) (fun z k => by
      obtain ⟨c, d, rfl⟩ := uIdentity_2 e z
      rw [inrIdentity_60]; exact ((h.2.1 c d).1 k).2) (fun x k => ⟨_, (h.2.1 a x).2 ⟨a0, k⟩, inrIdentity_60 _ _⟩) (fun x => ⟨_, inrIdentity_60 0 x⟩) n
    ((inrIdentity_60 a b).symm ▸ m')
  obtain ⟨β, st⟩ := matrixInProof_447 (e := e) β₁ β₂
  have s1 : ∀ z, β *ᵥ z = degreeOfEqMinpoly e (β₁ *ᵥ z) (β₂ *ᵥ z) := st ℚ id
  have s2 : ∀ z, matrixInProof_4 β *ᵥ z = degreeOfEqMinpoly e (matrixInProof_4 β₁ *ᵥ z) (matrixInProof_4 β₂ *ᵥ z) := st ℝ _
  have s3Impl : ∀ z, idealSpan_2 β *ᵥ z = degreeOfEqMinpoly e (idealSpan_2 β₁ *ᵥ z) (idealSpan_2 β₂ *ᵥ z) := st AdImpl _
  obtain ⟨u', w, n', -⟩ := (y.m0 E P σ _ _ u n).1
  obtain ⟨s, w1Impl, -⟩ := (y.m0 D T σ _ _ v m).1
  obtain ⟨s', w2Impl, -⟩ := (y.m0 D' T' σ _ _ v' m').1
  have cbImpl : ∀ {v : ℕ → FlipCondition D.n ℤ} {v' : ℕ → FlipCondition D'.n ℤ}, ExpSymMatrixCondition v → ExpSymMatrixCondition v' → ExpSymMatrixCondition fun N => fromBlocksIdentity e (v N) (v' N) :=
    fun c c' N N' p d => expSymIff_4.2 ⟨c N N' p d, c' N N' p d⟩
  have k : fromBlocksIdentity e (mvPolynomialIsHomogeneous_2 v) (mvPolynomialIsHomogeneous_2 v') = idealSpan_2 β * mvPolynomialIsHomogeneous_2 u := aEqB_94 fun z => by
    obtain ⟨c, d, rfl⟩ := uIdentity_2 e z
    rw [surjectiveMulVecEq, ← mulVec_mulVec, s3Impl, ← l1, ← l2Impl, inlEqX, inrIdentity_60]
  have k1Impl : mvPolynomialIsHomogeneous_2 (fun N => fromBlocksIdentity e (v N) (v' N) * u' N) = idealSpan_2 β := by rw [mulEqSurjective, surjectiveExactsGt, k, mul_assoc, w.i, mul_one]
  have k2Impl : idealSpan_2 β * mvPolynomialIsHomogeneous_2 (fun N => u N * fromBlocksIdentity e (s N) (s' N)) = 1 := by
    rw [mulEqSurjective, ← mul_assoc, ← k, surjectiveExactsGt, eIdentity_5, w1Impl.i, w2Impl.i, matrixEqOne_26]
  have un : IsUnit β := mulVec_injective_iff_isUnit.1 fun c d f => matrixIdentity_52 (by
    rw [← one_mulVec (matrixInProof_10 c), ← one_mulVec (matrixInProof_10 d), ← mul_eq_one_comm.1 k2Impl, ← mulVec_mulVec, ← mulVec_mulVec, idealSpanEqMatrix, idealSpanEqMatrix, f])
  have c1 := (cbImpl w1Impl.c w2Impl.c).mul w.symm.c
  obtain ⟨B, rfl⟩ := existsNumMatrix c1 k1Impl
  obtain ⟨β', i⟩ := un.exists_left_inv
  obtain ⟨C, rfl⟩ := existsNumMatrix (w.c.mul (cbImpl w1Impl.symm.c w2Impl.symm.c)) (β := β') (by
    rw [← one_mul (mvPolynomialIsHomogeneous_2 _), ← idealSpanEqOne, ← i, idealSpanIdentity, mul_assoc, k2Impl, mul_one])
  have i' : C * B = 1 := injectiveInProof_5 (by rw [mulIdentity_7, i]; exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  let γ : memPts E.n := ⟨B, C, mul_eq_one_comm.1 i', i'⟩
  have varLocalHeight : E.Hom E (isAlgebraicIff B) := ⟨fun x => aEqB_94 fun z => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, s1, s1, s1, h.1, surjectiveMulVecEq, mulVecMulVecMatrixEq h1.1, mulVecMulVecMatrixEq h2.1],
    fun x k => (s2 x).symm ▸ (h.2.1 _ _).2 ⟨h1.2 x k, h2.2 x k⟩⟩
  have singleIdentity : arithmeticAction γ = (matrixInProof_4 (isAlgebraicIff B)).mulVec := (TorCondition.matrixEqArithmeticAction γ).symm
  have g : γ ∈ E.subMembership 3 := Subgroup.subset_closure ⟨⟨fun x => injectiveInProof_5 (by
      rw [mulIdentity_7, mulIdentity_7, castRingHomEq_3, castRingHomEq_3, castInProof]; exact varLocalHeight.1 _), by
      rw [singleIdentity]; exact (specIdentity_2 E E _ ⟨(rank_of_isUnit _ un).trans (Fintype.card_fin _), rfl, varLocalHeight⟩).1⟩,
    expSym_2 (isSymmInProof ((subalgebraIffIdeal c1 (ExpSymMatrixCondition.const B)).2 (k1Impl.trans (ofRealHomInProof B).symm) 3 three_pos)) (by
      rw [← one_mul (1 : FlipCondition E.n ℤ)]
      exact expSym_5 (expSym_26 (T.wf _ _ _ _ m).2.2.1 (T'.wf _ _ _ _ m').2.2.1) (P.wf _ _ _ _ n').2.2.1)⟩
  have := ((y.m0 E P σ _ _ u n).2.2.1 γ g).1
  rw [singleIdentity, s2, ← e1, ← e2] at this
  exact ⟨_, this⟩

open SiegelModularVarieties.colIdentityMemValuationSubring in
theorem existsIsIntegralCoreCondition (G : OptimalSubvarieties.DomIntegralIdentityFinFaceData) {g M c 𝒯} (hg : OptimalSubvarieties.ValuationCondition g M c 𝒯) (maxLeMaxRightMap : 3 ∣ M) (hσ : σ (SiegelModularVarieties.mvPolynomialInProof_7 M) = SiegelModularVarieties.mvPolynomialInProof_7 M) {τ τ' : Pt g}
    (h : ClosedConditionDimCondition_2 (SiegelModularVarieties.pNeEval g) (SiegelModularVarieties.spanBound M) σ τ τ') : ∃ v, SiegelModularVarieties.SrcTgtCoreConditionToRData σ τ τ' v ∧ SiegelModularVarieties.CoreCondition 3 (v 3) 1 := by
  obtain ⟨t, v, m, k, e, hk⟩ := hg.overSpec σ τ h.1
  have M0 := hg.maxIdentity.1
  have h2 : 0 < 2 * M ^ 2 := by positivity
  have d : ((2 * M ^ 2 : ℕ) : ℤ) ∣ k - 1 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hk.symm.trans hσ)
    have : (M : ℂ) ≠ 0 := by exact_mod_cast M0.ne'
    rw [mul_comm (n : ℂ), ← mul_add, mul_right_inj' Complex.two_pi_I_ne_zero] at hn
    refine ⟨n, Int.cast_injective (α := ℂ) ?_⟩
    push_cast
    field_simp at hn
    linear_combination hn
  have c : SiegelModularVarieties.CoreCondition (2 * M ^ 2) (v (2 * M ^ 2)) 1 := by
    rw [e, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · have := d.mul_right ((1 : Matrix (Fin g) (Fin g) ℤ) i j)
      rwa [sub_mul, one_mul] at this
    all_goals simp [one_apply]
  obtain ⟨κ, mvPolynomialInProof, V⟩ := m.val
  have p : IdealIndRenameBindData (SiegelModularVarieties.spanBound M t) fun i => σ (SiegelModularVarieties.spanBound M τ i) := ⟨κ, mvPolynomialInProof, funext fun i => by
    have := V M _ h2 dvd_rfl fun a => (i a : ℕ)
    rw [addEqAevalIdentity_2 G.f.conjInProof_54 t M0 (w := fun a => (i a : ℕ)) fun a => by
      have := Finset.dvd_sum (s := Finset.univ) fun b _ => (c a b).mul_right (i b : ℕ)
      rwa [show ∑ b, _ = ((v (2 * M ^ 2) - 1) *ᵥ fun b => ((i b : ℕ) : ℤ)) a from rfl, sub_mulVec, one_mulVec] at this] at this
    simp only [Int.cast_natCast] at this
    exact this⟩
  obtain ⟨γ, u, rfl⟩ := hg.base.sep t m.tgt τ' h.2.1 (mulNeZeroSmulSmul p h.2.2)
  obtain ⟨ε, c1, c2⟩ := coreConditionEqArithmeticAction_2 G.f.coeffX γ (hg.base.idealIdentity_2 γ u)
  have d3 : 3 ∣ 2 * M ^ 2 := (maxLeMaxRightMap.pow two_ne_zero).mul_left 2
  refine ⟨_, c2 t m.tgt ▸ arithmeticActionGtMul_3 G.srcTgt m ε (.inl (coreCondition (hg.maxIdentity.2.1.mul_left 2) c1)), ?_⟩
  rw [← one_mul (1 : SiegelModularVarieties.matrixSymplecticGroup g ℤ)]
  exact matrixIffMulAssoc (coreCondition (maxLeMaxRightMap.mul_left 2) c1) (coreCondition_3 (m.zModIdentity 3 _ h2 d3) (coreCondition d3 c))

theorem monoBase (a : SubmoduleFrameSubalgebraEmbGraphData) (y : SubgroupZModSpanIdentityDerivation) (S : EvenAevalIdentityValuationData) : InfinitePlaceIsAlgebraicCondition S := by
  refine fun g => OptimalSubvarieties.PrimesPminLogPminData.mono (a.b.extInProof_13 g) fun M M0 ⟨c, 𝒯, hg⟩ r 𝔲 𝒟 maxLeMaxRightMap B => ?_
  obtain ⟨boundedDegreePolynomial, al⟩ := (S.C B.D).base M M0 maxLeMaxRightMap
  obtain ⟨isOfFinOrderInProof_8, z0, pairIdentity⟩ := monicEqAlgebraMap (OptimalSubvarieties.algebraicNumbersIffIsAlgebraic.1 (OptimalSubvarieties.powMemAlgebraicNumbers M0)) al
  obtain ⟨ζ, z, f⟩ := monicEqAlgebraMap z0 ((S.C B.E).base 3 three_pos dvd_rfl).2
  refine ⟨ζ, z, fun σ s x hx => ?_⟩
  obtain ⟨s1, s2⟩ := pairIdentity σ (f σ s).1
  obtain ⟨T, -, -, c1⟩ := a.b.conjInProof g r M M0 hg.overSpec σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 maxLeMaxRightMap s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := matrixMapMul_2 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := cDistinct_2 (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.evalIffFilter h.2.1.1) (boundedDegreePolynomial.model.ne _ h.2.1.2)
    (mulNeZeroSmulSmul (invNeZeroSmulSmul c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, continuousLinearMapInProof, e'⟩ := (boundedDegreePolynomial.sep p c2.2.1 _ h.2.1.2).1 h2
  have nlImpl : ∀ T ∈ OptimalSubvarieties.detEqUniv g r, SiegelModularVarieties.spanBound M (OptimalSubvarieties.rankLeMinpoly T) = fun k => OptimalSubvarieties.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have mapDomainEqDegree : OptimalSubvarieties.rankLeMinpoly w = OptimalSubvarieties.rankLeMinpoly T := by
    rw [(((a.l.extInProof_3 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [OptimalSubvarieties.rankLeMinpoly, OptimalSubvarieties.distBound_6]
  obtain ⟨v, m1, c3Impl⟩ := existsIsIntegralCoreCondition a.G hg maxLeMaxRightMap s1 (τ := OptimalSubvarieties.rankLeMinpoly x.1) (τ' := OptimalSubvarieties.rankLeMinpoly x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine mulNeZeroSmulSmul (y := SiegelModularVarieties.spanBound M (OptimalSubvarieties.rankLeMinpoly T)) ?_ ?_
    · rw [nlImpl _ hx.1, nlImpl _ c1.2.1]; exact mulDivCancelMatrixGt _ c1.2.2
    · rw [← mapDomainEqDegree, nlImpl _ g2.1, nlImpl _ h.2.1.1, e]; exact mulDivCancelMatrixGt _ ((((a.b.extInProof_2 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨DifferentiableExpSubmoduleDimData, t1, t2⟩ := y.uniformPoints_3 g _ _ _ B.singleIdentity_6
  obtain ⟨u1, prodEqMul, -⟩ := t2 σ _ _ v m1 c3Impl
  obtain ⟨z', primrecGtUnpair, modelInProof, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl (f σ s).2).1 (B.filterInProof_4 x) (filterMembership hx)
  have sizeInProof := ((y.m0 _ (linExpSym (S.C B.D)) σ _ _ u m).2.2.1 δ (subMembershipLePow maxLeMaxRightMap continuousLinearMapInProof)).1
  rw [← e'] at sizeInProof
  exact inlMemInr y B.prodIdentity_2 (P := linExpSym (S.C B.E)) (y.psImpl g _ _ _ B.singleIdentity_6 DifferentiableExpSubmoduleDimData t1 _ _) (y.pc _ _ _ (S.C B.D)) prodEqMul sizeInProof modelInProof
end MixedShimura.MatrixSpanBoundCondition
