import P.PureShimuraVarieties.ProjectiveEmbeddings.ReplicateColNormSumLeOfForallLeOfNonneg
import P.PureShimuraVarieties.ProjectiveEmbeddings.SepAndCongrRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicGaloisImages
open Matrix Set PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition PureShimura.ProjectiveEmbedding
open SiegelModularVarieties (IdealIndRenameBindData)
open PureShimura.AutomorphicForms (adjoinEqA)

variable {D D' : Dt} {ι ι' : Type} {Γ : Subgroup (memPts D.n)} {Γ' : Subgroup (memPts D'.n)} {u : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ} {u' : MatrixMvPolynomialCondition D'.n ℝ → ι' → ℂ} {k : ℕ}
theorem aevalIdentity_18 (c : DerivationIsTranscendenceBasisDual D Γ k u) (r : ℕ) : DerivationIsTranscendenceBasisDual D Γ (k + r * k) fun y (p : ι × ι) => u y p.1 * u y p.2 ^ r := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ minpolyIdentity D from (c.minpolyIdentity p.1).1) (pow_mem (c.minpolyIdentity p.2).1 r), mulLeAdd_19 (c.minpolyIdentity p.1).2 (matrixInProof_263 (c.minpolyIdentity p.2).2 r)⟩,
    fun y m z => (Function.ne_iff.1 (c.ne y m)).elim fun i a => mul_ne_zero a (pow_ne_zero r a) (congrFun z (i, i)),
    fun x m y m' ⟨s, _, e⟩ => c.sep x m y m' (neIffSmulApply (c.ne x m) (c.ne y m') fun i j => ?_)⟩
  obtain ⟨l, a⟩ := Function.ne_iff.1 (c.ne y m')
  have o : ∀ i, u y i * u y l ^ r = s * (u x i * u x l ^ r) := fun i => congrFun e (i, l)
  exact mul_right_cancel₀ (pow_ne_zero r a) (by linear_combination u x i * o j - u x j * o i)
theorem existsSubMembership_6 {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) : ∃ k, DerivationIsTranscendenceBasisDual D (D.subMembership 3) (k + 1) θ := by
  obtain ⟨k, mvPolynomialInProof, f⟩ := B.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 mvPolynomialInProof
  exact ⟨k, fun i => ⟨B.differentiableAtGtTop i, mul_one (k + 1) ▸ ((f 1 fun y => θ y i).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, by simp⟩).2⟩, B.model.ne,
    fun x m y m' p => ((B.sep x m y m').1 p).imp fun _ t => ⟨t.1, x, rfl, t.2⟩⟩
variable (v : padicAlgCl)
include v
theorem mulMemMinpolyIdentity_2 {E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : SubgroupZModCondition_2 e) {Δ} (g : EquivMapOfInjectiveCondition e Γ Γ' Δ) (c : DerivationIsTranscendenceBasisDual D Γ k u) (c' : DerivationIsTranscendenceBasisDual D' Γ' k u') :
    DerivationIsTranscendenceBasisDual E Δ k (intermediateFieldIdentity e u u') := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ minpolyIdentity E from inlMembership h v.ch (c.minpolyIdentity p.1).1) (inrMembership h v.ch (c'.minpolyIdentity p.2).1),
    fun γ m z a => ?_⟩, fun z a o => ?_, fun z a z' a' ⟨s, s0, o⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := uEqElimBound e z <;>
    obtain ⟨a, b⟩ := (elimBoundIff h x y).1 a
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    simp only [arithmeticActionEqElimBound, elimBoundEqMul, adjoinEqA, castInProof_6, castGtIdentity_3 h v.ch a b]
    exact (congrArg₂ _ ((c.minpolyIdentity p.1).2 α i x a) ((c'.minpolyIdentity p.2).2 β j y b)).trans (by rw [mul_pow, mul_mul_mul_comm]; rfl)
  · obtain ⟨i, p⟩ := Function.ne_iff.1 (c.ne x a)
    obtain ⟨j, q⟩ := Function.ne_iff.1 (c'.ne y b)
    exact mul_ne_zero p q ((elimBoundEqMul u u' (i, j)).symm.trans (congrFun o _))
  · obtain ⟨x', y', rfl⟩ := uEqElimBound e z'
    obtain ⟨a', b'⟩ := (elimBoundIff h x' y').1 a'
    have o : ∀ i j, u x' i * u' y' j = s * (u x i * u' y j) := fun i j => by
      simpa only [elimBoundEqMul, Pi.smul_apply, smul_eq_mul] using congrFun o (i, j)
    obtain ⟨i₀, p⟩ := Function.ne_iff.1 (c.ne x' a')
    obtain ⟨j₀, q⟩ := Function.ne_iff.1 (c'.ne y' b')
    obtain ⟨α, i, _, rfl, rfl⟩ := c.sep x a x' a' (neIffSmulApply (c.ne x a) (c.ne x' a') fun i j => mul_right_cancel₀ q (by
      linear_combination u x i * o j j₀ - u x j * o i j₀))
    obtain ⟨β, j, _, rfl, rfl⟩ := c'.sep y b y' b' (neIffSmulApply (c'.ne y b) (c'.ne y' b') fun i j => mul_right_cancel₀ p (by
      linear_combination u' y i * o i₀ j - u' y j * o i₀ i))
    exact ⟨_, (g _).2 ⟨α, i, β, j, rfl⟩, _, rfl, (arithmeticActionEqElimBound _ _ _ _).symm⟩
theorem den (subInProof_11 : AddSubgroupMatrixCondition_2) {E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : SubgroupZModCondition_2 e) (Y : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ D.X, ∀ φ, D.Hom D' φ →
    ∀ γ ∈ E.subMembership 3, SubmoduleSpanCondition (E.subDep (arithmeticAction γ (elimBound_2 e x (matrixInProof_4 φ *ᵥ x)))) Y → ∀ a, zeroLocusGt a ∈ D.subDep x → ∃ b, (N : ℚ) • φ *ᵥ zeroLocusGt a = zeroLocusGt b := by
  obtain ⟨l, subInProof_11⟩ := subInProof_11 D D' E e h
  refine ⟨((Y + 2) ^ l).factorial, Nat.factorial_pos _, fun x i φ p γ o t a w => ?_⟩
  have z := (elimBoundIff h _ _).2 ⟨i, p.2 x i⟩
  rw [subDepIdentity_2 v (subMembershipMembership v.lv (subgroupEquiv_2 v.lv o)) (y := elimBound_2 e x (matrixInProof_4 φ *ᵥ x)) z] at t
  obtain ⟨α, -, β, -, rfl⟩ := (subMembership_8 h v γ).1 o
  have k1Impl : E.subDep (elimBound_2 e x (matrixInProof_4 φ *ᵥ x)) ≤ LinearMap.range ((toFunElimBound ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := subDepLeU ⟨z, by
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    exact ⟨_, (congrArg (elimBound_2 e _) ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (p.1 a)).trans (mulVec_mulVec _ _ _).symm))).trans
      (elimBoundIdentity_2 h _ _ _ _).symm⟩, L.toRMemSubmodule.2 fun ψ => ⟨_, (congrArg (elimBound_2 e _) (L.matrixIdentity_24 ψ φ x).symm).trans (elimBoundIdentity_10 ψ).symm⟩⟩
  have k2Impl : ∀ a b, algebraMapIffMul (evalEqZero e α β) *ᵥ elimBound_2 e a b = elimBound_2 e (algebraMapIffMul α *ᵥ a) (algebraMapIffMul β *ᵥ b) := fun a b => by rw [algebraMapIffMul, castInProof_6, elimBoundIdentity_3]; rfl
  have k3 : ∀ {n} (γ : memPts n) a, algebraMapIffMul γ⁻¹ *ᵥ algebraMapIffMul γ *ᵥ a = a := fun γ a =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) (L.idealIdentityIdentity γ).2).trans (one_mulVec a))
  have k4 : ∀ b, degreeOfEqMinpoly e 0 b ∈ (E.subDep (elimBound_2 e x (matrixInProof_4 φ *ᵥ x))).map (algebraMapIffMul (evalEqZero e α β)).mulVecLin → b = 0 := fun b ⟨w, w1Impl, w2Impl⟩ => by
    obtain ⟨a, rfl⟩ := k1Impl w1Impl
    obtain ⟨y1Impl, y2⟩ := (elimBoundIff_2 _ _ _ _).1 ((k2Impl a (φ *ᵥ a)).symm.trans w2Impl)
    rw [← y2, ← k3 α a, y1Impl, mulVec_zero, mulVec_zero, mulVec_zero]
  obtain ⟨N, n0, n1, n2Impl⟩ := subInProof_11 _ _ t fun b w _ => k4 b w
  obtain ⟨y, y1Impl⟩ := iffElim.1 (subDepLeU (iffElimElimBound h (L.subDep_2 z)) w)
  obtain ⟨a', y2⟩ := k1Impl y1Impl
  obtain ⟨rfl, rfl⟩ : a' = zeroLocusGt a ∧ φ *ᵥ a' = y := (elimBoundIff_2 _ _ _ _).1 y2
  obtain ⟨f, hRLeY⟩ := n2Impl (α.1 *ᵥ a) (algebraMapIffMul β *ᵥ φ *ᵥ zeroLocusGt a) ⟨_, y1Impl, (k2Impl _ _).trans (congrArg (elimBound_2 e · _) (TorCondition.castInProof _ a).symm)⟩
    fun b w => by simp [k4 b w, lamNeZero_2]
  obtain ⟨c, r⟩ := Nat.dvd_factorial n0 n1
  refine ⟨(c : ℤ) • β⁻¹.1 *ᵥ f, ?_⟩
  rw [r, Nat.cast_mul, mul_comm, mul_smul, ← k3 β (φ *ᵥ _), ← mulVec_smul, hRLeY]
  exact (congrArg _ (TorCondition.castInProof _ f).symm).trans (funext fun _ => by simp [zeroLocusGt])
theorem weierstrassPIdentity (hk : YPairCondition) (pc : submoduleInProof_14) (finrankEqProd : PtsTailGtCondition) (ms : ContainsSpecialLinearMinpoly) (subInProof_11 : AddSubgroupMatrixCondition_2) {S : EvenAevalIdentityValuationData} (ofRealIdentity : ToRCondition S) : SubmoduleCondition_11 S := fun D y m s L' J j => by
  classical
  obtain ⟨E, e, h⟩ := pderivEqTotalDegree D ⟨_, L', J, j⟩
  have B' := ((S.C ⟨_, L', J, j⟩).base 3 three_pos dvd_rfl).1
  obtain ⟨k, c⟩ := existsSubMembership_6 ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨k', c'⟩ := existsSubMembership_6 B'
  obtain ⟨T, t1, t2⟩ := submoduleZModEqAlg ((v.ixImpl ⟨_, L', J, j⟩).1 3 three_pos).2
  obtain ⟨r, ga⟩ := overSpec v finrankEqProd (isIntegralDistinct v.lv ((v.ixImpl E).1 3 three_pos)) (mulMemMinpolyIdentity_2 v h (subMembership_8 h v) (aevalIdentity_18 c k')
    ((show k' + 1 + k * (k' + 1) = k + 1 + k' * (k + 1) by ring) ▸ aevalIdentity_18 c' k)) ms ofRealIdentity
      (insert ((S.C D).ζ 3) (insert ((S.C ⟨_, L', J, j⟩).ζ 3) s))
  refine (den v subInProof_11 h ((T.card + 2) ^ r)).imp fun N o => ⟨o.1, fun d A A' α d0 i a a' f => ?_⟩
  have z : matrixInProof_4 α *ᵥ y ∈ Dt.X ⟨_, L', J, j⟩ := i.2.2.2 y m
  obtain ⟨γ, g, t⟩ := ga _ _ ((elimBoundIff h _ _).2 ⟨m, z⟩) ⟨T.image fun t p => (S.C D).θ 3 y p.1.1 * (S.C D).θ 3 y p.1.2 ^ k' *
    ((S.C ⟨_, L', J, j⟩).θ 3 (arithmeticAction t (matrixInProof_4 α *ᵥ y)) p.2.1 * (S.C ⟨_, L', J, j⟩).θ 3 (arithmeticAction t (matrixInProof_4 α *ᵥ y)) p.2.2 ^ k), Finset.card_image_le,
    fun σ fx => by
    obtain ⟨u, u1, primrecGtUnpair⟩ := f σ fun z w => fx z (by simp [w])
    obtain ⟨x1, x2Impl⟩ := (S.C ⟨_, L', J, j⟩).ex 3 σ three_pos dvd_rfl (fx _ (by simp))
    obtain ⟨_, w, w1Impl, w2Impl⟩ := x1 _ z
    obtain ⟨β, b1Impl, b2Impl, rfl, -⟩ := hk D ⟨_, L', J, j⟩ (linExpSym (S.C D)) (linExpSym (S.C ⟨_, L', J, j⟩)) σ α y y _ u w (pc _ _ _ _) i u1 w1Impl
    obtain ⟨w', submoduleExpSym, submoduleInProof_20⟩ := (S.C ⟨_, L', J, j⟩).inv _ _ _ _ w1Impl
    obtain ⟨-, -, wittVector, isUnitComap, -⟩ := (S.C D).wf _ _ _ _ u1
    have padicIntDistinct : ExpSymMatrixCondition w := ((S.C ⟨_, L', J, j⟩).wf _ _ _ _ w1Impl).2.2.2.1
    have toExtInProof_22 : ExpSymMatrixCondition w' := ((S.C ⟨_, L', J, j⟩).wf _ _ _ _ submoduleExpSym).2.2.2.1
    have valuationEqOne_8 : ∀ {α : FlipCondition D.n ℚ}, D.subsemiringDep ⟨_, L', J, j⟩ α → IsUnit α.det := fun i => isUnitIdentity i.1
    rw [idealSpanIff isUnitComap padicIntDistinct] at b2Impl
    have cc := (((ExpSymMatrixCondition.const A).mul isUnitComap).mul (.const A')).mul toExtInProof_22
    have q : mvPolynomialIsHomogeneous_2 (fun N => A * u N * A' * w' N) = idealSpan_2 (((d ^ 2 : ℕ) : ℚ) • (α * β⁻¹)) := by
      have : mvPolynomialIsHomogeneous_2 u = idealSpan_2 β⁻¹ * (mvPolynomialIsHomogeneous_2 w * idealSpan_2 α) := by rw [b2Impl, ← mul_assoc, ← idealSpanIdentity, nonsing_inv_mul _ (valuationEqOne_8 b1Impl), idealSpanEqOne, one_mul]
      rw [mulEqSurjective, mulEqSurjective, mulEqSurjective, ofRealHomInProof, ofRealHomInProof, isAlgebraicIff, isAlgebraicIff, a, a', this]
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      rw [← mul_assoc (idealSpan_2 α) (idealSpan_2 α⁻¹), ← idealSpanIdentity, mul_nonsing_inv _ (valuationEqOne_8 i), idealSpanEqOne, one_mul, ← mulEqSurjective,
        mapMatrixEqMul fun N p => expSym_9 (submoduleInProof_20 N p), submonoidDepCondition, mul_one, idealSpanIdentity, Nat.cast_pow, sq]
    obtain ⟨Z, z1Impl⟩ := existsNumMatrix cc q
    choose G z2Impl using expSym_2 (isSymmInProof ((subalgebraIffIdeal cc (.const Z)).2 (q.trans (z1Impl ▸ (ofRealHomInProof Z).symm)) _ (pow_pos d0 2))) (expSym_5 primrecGtUnpair expSym_3)
    have powMemAddSubmonoid : isAlgebraicIff (of G) = α * β⁻¹ := (overEqLift (pow_pos d0 2)).1 (z1Impl ▸ Matrix.ext fun i l => by
      simpa using congrArg (Int.cast : ℤ → ℚ) (z2Impl i l).symm)
    have finCasesExacts : matrixInProof_4 (isAlgebraicIff (of G)) *ᵥ matrixInProof_4 β *ᵥ y = matrixInProof_4 α *ᵥ y := by
      rw [mulVec_mulVec, ← mulIdentity_4, powMemAddSubmonoid, nonsing_inv_mul_cancel_right _ _ (valuationEqOne_8 b1Impl)]
    obtain ⟨γ, g1, g2⟩ := (subtypeSubring v.lv ⟨_, L', J, j⟩).1 (of G) (show valuationSubringArithmeticAction L' (isAlgebraicIff (of G)) from powMemAddSubmonoid ▸ ⟨((isUnit_iff_isUnit_det _).2 (valuationEqOne_8 i)).mul
      (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 (valuationEqOne_8 b1Impl))), fun x => by
        have := b1Impl.2.2.1 (β⁻¹ *ᵥ x)
        rw [mulVec_mulVec, mul_nonsing_inv _ (valuationEqOne_8 b1Impl), one_mulVec] at this
        rw [← mulVec_mulVec, ← mul_assoc, ← i.2.2.1, mul_assoc, mul_assoc, ← mul_nonsing_inv_cancel_right β (ad L' ℚ x) (valuationEqOne_8 b1Impl), ← this,
          mul_assoc β, nonsing_inv_mul_cancel_left _ _ (valuationEqOne_8 b1Impl)]⟩) _ (b1Impl.2.2.2 y m) (finCasesExacts.symm ▸ z)
    obtain ⟨t, y1Impl, δ, y2, hRLeY⟩ := t2 _ (inv_mem g1)
    obtain ⟨s, s0, s1⟩ := ((((S.C D).ex 3 σ three_pos dvd_rfl (fx _ (by simp))).2 _ _ _ u1 wittVector)).2.2
    obtain ⟨s', s2, s3Impl⟩ := mulNeZeroSmulSmul (x2Impl _ _ _ w1Impl w2Impl).2.2 (invNeZeroSmulSmul ((B'.sep _ (arithmeticActionMembership v.lv (t1 t y1Impl) z) _ (b1Impl.2.2.2 y m)).2 ⟨δ, y2, by
      rw [← arithmeticActionIdentity, ← hRLeY]
      exact (mvPolynomialInProof_2.arithmeticActionIdentity_2 γ _).symm.trans (congrArg _ ((congrFun (TorCondition.matrixEqArithmeticAction γ) _).symm.trans (by rw [algebraMapIffMul, g2]; exact finCasesExacts)))⟩))
    refine ⟨_, Finset.mem_image_of_mem _ y1Impl, s * s ^ k' * (s' * s' ^ k), by simp [s0, s2], funext fun p => ?_⟩
    have s4Impl : ∀ i, (S.C D).θ 3 y i = s * σ ((S.C D).θ 3 y i) := congrFun s1
    have cardGt : ∀ i, (S.C ⟨_, L', J, j⟩).θ 3 (arithmeticAction t (matrixInProof_4 α *ᵥ y)) i = s' * σ ((S.C ⟨_, L', J, j⟩).θ 3 (matrixInProof_4 α *ᵥ y) i) := congrFun s3Impl
    simp only [elimBoundEqMul, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, cardGt]
    conv_lhs => rw [s4Impl p.1.1, s4Impl p.1.2]
    ring⟩
  exact o.2 y m α i.2.2 γ g t

end PureShimura.AdicGaloisImages
