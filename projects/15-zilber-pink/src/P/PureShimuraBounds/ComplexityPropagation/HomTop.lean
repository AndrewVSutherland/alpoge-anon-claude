import P.PureShimuraBounds.ComplexityPropagation.HImageDisjointAckConditionCondition
import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraBounds.ComplexityPropagation.FinrankLeMinpoly
import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.UpMax
import P.PureShimuraBounds.ZariskiClosureBounds.ColLeSpan
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace
import P.PureShimuraBounds.AlgebraicPointConditions.Index
import P.PureShimuraBounds.ComplexityPropagation.PairIdentityContainsSpecialLinear
import P.PureShimuraVarieties.AdelicGaloisAction.ValueEqZero
import P.PureShimuraVarieties.RootsAndWeights.LieMulVecZero
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubringSubtype

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.Q
open PureShimura PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.hMulEqZero_9 PureShimura.Top.MulVecNegTopTheory Matrix MvPolynomial PureShimuraBounds.K ComplexityBounds
variable {D H : Dt} {U : CoeffConstantZeroCondition D.n} {y z : MatrixMvPolynomialCondition D.n ℝ} {α : Matrix (Fin D.n) (Fin H.n) ℚ} {R : ℕ}

theorem hasDerivAtGtAdd_3 {x x'} (a : x ∈ U) (b : x' ∈ U) : ad D.L ℚ x *ᵥ x' ∈ D.aevalEqPolynomial U := Submodule.subset_span ⟨x, a, x', b, rfl⟩
theorem detLeCard (h : D.Sub U) : D.aevalEqPolynomial U ≤ U := Submodule.span_le.2 (by rintro _ ⟨x, a, x', b, rfl⟩; exact h x a x' b)
theorem idealSpanIdentity_15 : ∀ x ∈ submoduleInProof_2 U, ∀ x' ∈ submoduleInProof_2 U, ad D.L ℝ x *ᵥ x' ∈ submoduleInProof_2 (D.aevalEqPolynomial U) := submoduleMembership_3 fun _ a _ b => submoduleMembership (hasDerivAtGtAdd_3 a b)
theorem submoduleMembership_145 (h : D.IntegralIdentityLogCondition U y) : D.SubSubmoduleCondition (D.aevalEqPolynomial U) y :=
  ⟨h.1, fun _ a _ b => hasDerivAtGtAdd_3 (detLeCard h.2.1 a) (detLeCard h.2.1 b), fun _ a => idealSpanIdentity_15 y h.2.2 _ (submoduleMembership (detLeCard h.2.1 a))⟩
theorem mulEqSubring (h : D.IntegralIdentityLogCondition U y) {x} (a : x ∈ U) : ∃ v ∈ D.aevalEqPolynomial U, ∀ u ∈ U, ad D.L ℚ u *ᵥ x = ad D.L ℚ u *ᵥ v := by
  obtain ⟨v, v1, v2⟩ := subEqZero_6 (D.aevalEqPolynomial U) (fun w => TorCondition.wEqZero (submoduleMembership_145 h)) x
  refine ⟨v, v1, fun u b => sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (TorCondition.wEqZero (submoduleSpanInduction h)
    (h.2.1 u b _ (sub_mem a (detLeCard h.2.1 v1))) fun c q => ?_))⟩
  rw [vecMulTransposeDotProductMulVecEq, v2 _ (hasDerivAtGtAdd_3 b q), neg_zero]
theorem ddImpl (h : D.IntegralIdentityLogCondition U y) : D.aevalEqPolynomial (D.aevalEqPolynomial U) = D.aevalEqPolynomial U := (detLeCard (submoduleMembership_145 h).2.1).antisymm (Submodule.span_le.2 (by
  rintro _ ⟨x, a, x', b, rfl⟩
  obtain ⟨v, v1, v2⟩ := mulEqSubring h a
  obtain ⟨w, w1Impl, w2Impl⟩ := mulEqSubring h b
  rw [w2Impl x a, mulVecDotProductEq, v2 w (detLeCard h.2.1 w1Impl)]
  exact neg_mem (hasDerivAtGtAdd_3 w1Impl v1)))
theorem evalDistinct (h : D.IntegralIdentityLogCondition U y) (hq : ∀ x, α * ad H.L ℚ x = ad D.L ℚ (α *ᵥ x) * α) (hr : ∀ x, matrixInProof_4 α * ad H.L ℝ x = ad D.L ℝ (matrixInProof_4 α *ᵥ x) * matrixInProof_4 α)
    (e : D.aevalEqPolynomial U = Submodule.map α.mulVecLin ⊤) (z : ad D.L ℝ (y - matrixInProof_4 α *ᵥ H.y₀) * matrixInProof_4 α = 0) :
    submoduleInProof_31 H D α (y - matrixInProof_4 α *ᵥ H.y₀) ∧ existsSurjectiveMapRingHom D.L D.y₀ U = (matrixInProof_4 α *ᵥ · + (y - matrixInProof_4 α *ᵥ H.y₀)) '' H.X := by
  have x0 : H.y₀ ∈ H.X := mem_connectedComponentIn H.mem
  have powIdentity_6 : ∀ x, x ∈ submoduleInProof_2 (D.aevalEqPolynomial U) ↔ ∃ z, matrixInProof_4 α *ᵥ z = x := fun x => by
    rw [e, submoduleIdentity_3]; exact exists_congr fun z => and_iff_right yMemSubmodule
  have le : ∀ x, matrixInProof_4 α *ᵥ x ∈ submoduleInProof_2 U := fun x => submoduleIff_2.2 (detLeCard h.2.1) ((powIdentity_6 _).2 ⟨x, rfl⟩)
  have k : ∀ Y, matrixInProof_4 α *ᵥ NormedSpace.exp (ad H.L ℝ Y) *ᵥ H.y₀ + (y - matrixInProof_4 α *ᵥ H.y₀) = NormedSpace.exp (ad D.L ℝ (matrixInProof_4 α *ᵥ Y)) *ᵥ y := fun Y => by
    have := expIdentity_6 (V := ⊤) (A := ad H.L ℝ Y) (y := H.y₀) (α := matrixInProof_4 α) (A' := ad D.L ℝ (matrixInProof_4 α *ᵥ Y)) (y' := y) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by
        rw [subIdentity, Matrix.sub_mul, sub_eq_zero, ← hr] at z
        rw [mulVecDotProductEq, mulVecDotProductEq (matrixInProof_4 α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec, z])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    rw [← this]; abel
  have mem : ∀ x ∈ H.X, matrixInProof_4 α *ᵥ x + (y - matrixInProof_4 α *ᵥ H.y₀) ∈ D.X := fun x p => by
    obtain ⟨Y, -, -, rfl⟩ := expIdentity_45 (V := ⊤) x0 (fun _ _ _ _ => trivial) (fun _ _ => trivial) p trivial
    exact k Y ▸ expMembership _ h.1
  refine ⟨⟨hq, ⟨z, Top.U.subDepIff_2.2 fun φ ψ => ?_⟩, mem⟩, Set.Subset.antisymm (fun x p => ?_)
    (Set.image_subset_iff.2 fun x p => ⟨mem x p, add_mem (le x) (sub_mem h.2.2 (le _))⟩)⟩
  · have m := toRMemSubmodule.1 (sub_mem h.2.2 (le H.y₀))
    obtain ⟨v, v1, v2⟩ := mulEqSubring h (m ψ)
    obtain ⟨w, o⟩ := (powIdentity_6 _).1 (submoduleMembership v1)
    rw [v2 _ (m φ), ← matrixIdentityMapNegEq, ← o, mulVec_mulVec, z, zero_mulVec]
    exact funext fun _ => map_zero φ
  · obtain ⟨Y, a, b, rfl⟩ := expIdentity_45 h.1 (lieSub_2 h.2.1) (lieSub_2 h.2.1 y h.2.2) p.1 (sub_mem p.2 h.2.2)
    obtain ⟨Y, rfl⟩ := (powIdentity_6 Y).1 (neg_mem_iff.1 (iffMatrixAddMulVec.1 b ▸ idealSpanIdentity_15 y h.2.2 _ (lieSub_2 h.2.1 y h.2.2 Y a)))
    exact ⟨_, expMembership Y x0, k Y⟩
theorem natDegreeEqQ (addBound_3 : PureShimura.F.LieSubmoduleCondition) (sp : MvPolynomialSubgroupCondition) : SubmoduleCompletionAckCondition := fun F g ssImpl sub D R U sd u s ⟨y, y1Impl⟩ => by
  have sl := (submoduleIff_6.1 sd).1
  obtain ⟨-, -, u1, -, -, m, φ, p1, p2, p3Impl⟩ := (ssImpl D R U U sl).2.2.2 u
  have powIdentity_6 : ∀ x, x ∈ submoduleInProof_2 U ↔ ∃ z, φ.map (Int.cast : ℤ → ℝ) *ᵥ z = x := fun x => by
    rw [uEqSubmodule p3Impl, submoduleIdentity_3, matrixEqCast_2]; exact exists_congr fun z => and_iff_right yMemSubmodule
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.monoMvPolynomial g sd.1
  have : Dd (monoMvPolynomial g sd.1) D 0 := ⟨sd⟩
  have : mulIdentity (monoMvPolynomial g sd.1) D.n 0 := ⟨sd.2.1.1⟩
  have : mulIdentity (monoMvPolynomial g sd.1) m 0 := ⟨p1.ge.trans (φ.rank_le_height.trans sd.2.1.1)⟩
  have : CsImpl ℝ (monoMvPolynomial g sd.1) (φ.map (Int.cast : ℤ → ℝ)) 1 := ⟨fun j => algebraMapIff_2 (Int.castRingHom ℝ) (p2 j.1 j.2.1)⟩
  obtain ⟨y, ⟨y1Impl, y2⟩, hRLeY⟩ := (SiegelSetBounds.ncardBound (S := fun x => x ∈ D.X ∧ ∃ z, φ.map (Int.cast : ℤ → ℝ) *ᵥ z = x) (containsSpecialLinear_2 g sd.1 60)
    (subgroupEquivEval (monoMvPolynomial g sd.1) _ 60) (mvPolynomialValuationSubring (monoMvPolynomial g sd.1) 60) ⟨y1Impl.1, (powIdentity_6 y).1 y1Impl.2⟩).1
  have h : D.IntegralIdentityLogCondition U y := ⟨y1Impl, s, (powIdentity_6 y).2 y2⟩
  replace hRLeY : submoduleInProof_32 (F^[61] R) y := (submoduleIff_15.1 hRLeY).mono ((monotoneSubmoduleCompletion g _).trans (Function.iterate_succ_apply' F 60 R).ge)
  obtain ⟨H, φ, inj, hom, la, z⟩ := valueEqZero_126 addBound_3 sp (submoduleMembership_145 h) (ddImpl h)
  have e : D.aevalEqPolynomial U = LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin := (uEqSubmodule la).trans (Submodule.map_top _)
  have hq := castInProof_8 hom ℚ
  rw [← matrixEqCast_2] at z
  obtain ⟨H', β, β', ψ, b1Impl, -, -, -, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof⟩ := sub D H _ (φ.map Int.cast) y (sl.mono (up g R 0 61)) (TopHidingTheory.finrankLeMinpoly (linearMapEqBot inj)) hq
    (e ▸ u1.mono (up g R 1 61)) hRLeY z
  rw [← e] at aclInProof
  have hom' : ∀ x, ψ.map (Int.cast : ℤ → ℚ) * ad H'.L ℚ x = ad D.L ℚ (ψ.map (Int.cast : ℤ → ℚ) *ᵥ x) * ψ.map (Int.cast : ℤ → ℚ) := fun x => by
    rw [phiInProof_2, Matrix.mul_assoc, b1Impl.2.2.1, ← Matrix.mul_assoc, hq, mulVec_mulVec, Matrix.mul_assoc]
  have l : ∀ k, k ≤ 38 → F^[k] (F^[61] R) ≤ casesZero F R := fun k l => (Function.iterate_add_apply F k 61 R).ge.trans (up g R _ 99)
  obtain ⟨s1, s2⟩ := submoduleIff_6.1 pointSubmoduleLePow
  refine ⟨H', ψ.map Int.cast, _, submoduleMono (l 1 (by omega)) pointSubmoduleLePow, (phiInProof.map (Int.castRingHom ℚ)).mono (l 1 (by omega)), submoduleIff_15.2 fun k =>
    AckLeAckLtAckRightTheory.subringMono (subringCardSubringMono g (factorialBoundIdentity g s1.1) (hRLeY.mono (up g _ 0 2) k) (submoduleInProof_157 g s1.1 ((Fintype.card_fin _).trans_le s1.2.1)
      ((phiInProof.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ)) s2 k)) (l 3 (by omega)), evalDistinct h hom' (fun x => ?_) (uEqSubmodule aclInProof) ?_⟩
  · induction (yMemSubmodule : x ∈ submoduleInProof_2 ⊤) using Submodule.span_induction with
    | mem _ h => obtain ⟨x, -, rfl⟩ := h; rw [matrixIdentity_8, matrixIdentity_12, matrixIdentity_12, ← mulIdentity_4, ← mulIdentity_4, hom']
    | zero => simp [valueEqZero]
    | add x y _ _ a b => rw [addIdentity_2, mulVec_add, addIdentity_2, Matrix.mul_add, Matrix.add_mul, a, b]
    | smul c x _ a => rw [matrixMapSmulEq, mulVec_smul, matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul, a]
  · rw [phiInProof_2, mulIdentity_4, ← mulVec_mulVec, ← Matrix.mul_assoc, show matrixInProof_4 β *ᵥ _ = _ from b4Impl]
    exact (congrArg (· * matrixInProof_4 β) z).trans (Matrix.zero_mul _)

theorem submoduleEqArithmeticAction_2 {t : memPts D.n} (a : ArithmeticActionCondition_2 D.L D.y₀ t) (h : submoduleInProof_31 H D α z) :
    submoduleInProof_31 H D (idealIdentity ℚ t * α) (arithmeticAction t z) ∧ ∀ x, matrixInProof_4 (idealIdentity ℚ t * α) *ᵥ x + arithmeticAction t z = arithmeticAction t (matrixInProof_4 α *ᵥ x + z) := by
  have e : matrixInProof_4 (idealIdentity ℚ t) = idealIdentity ℝ t := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, matrixInProof_4 (idealIdentity ℚ t * α) *ᵥ x + arithmeticAction t z = arithmeticAction t (matrixInProof_4 α *ᵥ x + z) := fun x => by
    rw [mulIdentity_4, e, ← mulVec_mulVec]; exact (mulVec_add _ _ _).symm
  refine ⟨⟨fun x => by rw [Matrix.mul_assoc, h.lie, ← Matrix.mul_assoc, idealIdentityIdentity_3 a, mulVec_mulVec, Matrix.mul_assoc], ⟨?_, Top.U.subDepIff_2.2 fun φ ψ => ?_⟩,
    fun x u => k x ▸ a.2.le ⟨_, h.mem x u, rfl⟩⟩, k⟩
  · rw [mulIdentity_4, e, ← Matrix.mul_assoc, show ad D.L ℝ (arithmeticAction t z) * idealIdentity ℝ t = _ from (idealIdentityIdentity_3 a z).symm, Matrix.mul_assoc, h.cenImpl.1, Matrix.mul_zero]
  · rw [show arithmeticAction t z = matrixInProof_4 (idealIdentity ℚ t) *ᵥ z from e ▸ rfl, matrixIdentity_24, matrixIdentity_24, mulVec_mulVec, ← idealIdentityIdentity_3 a, ← mulVec_mulVec, Top.U.subDepIff_2.1 h.cenImpl.2,
      mulVec_zero]
variable (lv : PureShimura.F.CanonicalHeightsImpl) (isHomogeneousIdentity : mvPolynomialInProof_2.MatrixIsHomogeneousCondition) (evalEqOne : B.GaussianRealDistCondition)
include lv
theorem isIntegralDistinct {M Γ} (M0 : 0 < M) (u : D.subMembership M ≤ Γ) (v : Γ ≤ D.subMembership 1) : DimCondition D.L D.y₀ Γ := let ⟨_, T, _, h⟩ := PureShimuraBounds.F.index (D := D) lv M0
  ⟨fun _ g => mvPolynomialInProof_2.subgroupEquiv_2 lv (v g), T, T.finite_toSet, fun γ g => (h γ g).imp fun _ a => ⟨a.1, u a.2⟩⟩
include isHomogeneousIdentity evalEqOne
theorem aevalIdentity_5 (n1 : SiegelModularVarieties.F.submoduleMatrix) : IntermediateFieldGeneralType := fun D M Γ M0 u v S V W o l => by
  obtain ⟨n, -⟩ := evalEqOne D Γ (isIntegralDistinct lv M0 u v)
  obtain ⟨-, -, -, n2Impl, toNNRealSubmodule⟩ := n1 _ _ _ n
  refine ⟨⟨o.1, Set.subset_inter o.2.1 l.1.2⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans Set.inter_subset_left)
  have e : Subvariety D.L D.y₀ Γ = SiegelModularVarieties.F.Subvariety D.X (mvPolynomialInProof_2.coeffEqSign D Γ) := by
    unfold Subvariety; rw [show Closed D.L D.y₀ Γ = _ from funext fun W => propext (isHomogeneousIdentity D Γ v W)]; rfl
  have e' : dim D.L D.y₀ Γ = SiegelModularVarieties.F.dim D.X (mvPolynomialInProof_2.coeffEqSign D Γ) := by unfold dim chains; rw [e]; rfl
  have p := (toNNRealSubmodule W (e ▸ o.1)).2 Y (e ▸ a) ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, Special D.L D.y₀ Γ S ∧ Y ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨S, l.1.1, b.trans Set.inter_subset_right, rfl⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, Special D.L D.y₀ Γ S ∧ W ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := n2Impl _ _ (l.2 ⟨r1, r2⟩)
  rw [← e'] at p this
  unfold defect at *
  omega
theorem aevalNeEval (subringInProof_18 : CharZeroFamCondition_2) (psImpl : mvPolynomialInProof_2.SubMembershipClosedCondition) : AckConditionCondition := fun F g re natDegreeEqQ D C M R sd notBallCountable l Γ u v S ⟨B, b1Impl, b2Impl, e⟩ => by
  obtain ⟨Y, nm, rfl, -⟩ := notBallCountable.linearIndependentEqInl notBallCountable
  have g' := g.tosubmoduleCompletion
  have injectiveIdentity : SubringCoeffCondition R (Submodule.span ℚ (zeroLocusGt '' B)) := Submodule.span_mono (Set.forall_mem_image.2 fun a h => ⟨Submodule.subset_span ⟨a, h, rfl⟩,
    fun i => AckLeAckLtAckRightTheory.subringInProof_14 (by exact_mod_cast b1Impl a h i) (ComplexityBounds.b2Impl sd.1)⟩)
  change D.Sub (Submodule.span ℚ (zeroLocusGt '' B)) at b2Impl
  change S = fixedFieldMemIcc Γ (existsSurjectiveMapRingHom D.L D.y₀ (Submodule.span ℚ (zeroLocusGt '' B))) at e
  generalize Submodule.span ℚ (zeroLocusGt '' B) = U at *
  subst e
  have b := containsSpecialLinear_2 g' sd.1
  rcases (existsSurjectiveMapRingHom D.L D.y₀ U).eq_empty_or_nonempty with o | o
  · refine ⟨{1}, fun P p => p ▸ ⟨totalDegree_one.le.trans (Nat.zero_le _), fun m => ?_⟩, by simp [o, fixedFieldMemIcc]⟩
    classical
    rw [coeff_one]
    split_ifs
    exacts [filterIff_2 (b 99), AckLeAckLtAckRightTheory.subringCard (ComplexityBounds.b2Impl (b 99))]
  have c := (subringInProof_18 D M _ _ _ l.1 l.2.1 ((Y.C D).base M l.1 l.2.1).1 _).2 (And.imp_right (fun e => mvPolynomialInProof_2.inrBoundIdentity.2 fun γ h => mvPolynomialInProof_2.inrBoundIdentity.1 e γ (u h))
    (((psImpl D Γ v).2.1 _).1 ((isHomogeneousIdentity D Γ v _).1 ((evalEqOne D Γ (isIntegralDistinct lv l.1 u v)).2.2.1 _ ⟨U, b2Impl, o, rfl⟩).1)))
  obtain ⟨H, α, z, h1, h2, h3, h4, h5⟩ := natDegreeEqQ D R U sd injectiveIdentity b2Impl o
  have n := (Fintype.card_fin _).trans_le (sd.2.1.1.trans (le1Impl g' R))
  have l2Impl : subringInProof M (F^[2] R) := ⟨l.1, l.2.1, l.2.2.trans (up g' R 0 2)⟩
  have spanIdentity_80 := submoduleMono (up g' R 0 2) sd
  have mulMemSubmodule_3 := submoduleMono (up g' R 1 2) h1
  have r1 := (nm.nm D M _ spanIdentity_80 l2Impl).r.trans (g.pairIdentity _)
  have d : ElimCardValuationSubringCondition (A 30 (F^[3] R)) (MatrixCardCondition (fixedFieldMemIcc Γ (existsSurjectiveMapRingHom D.L D.y₀ U)) ((Y.C D).θ M) ((Y.C D).θ M)) := by
    rintro _ _ _ q w ⟨_, ⟨γ, a, x, m, rfl⟩, s, s', s0, s1, rfl⟩
    obtain ⟨t, t1, t2, t3Impl⟩ := ((re D R sd).2.2 M l.1 l.2.2).2 γ (v a)
    obtain ⟨x, x1, rfl⟩ := h5.le m
    obtain ⟨p1, p2⟩ := submoduleEqArithmeticAction_2 (mvPolynomialInProof_2.subgroupEquiv_2 lv t2) h4
    have sg : subringInProof_5 (F R) t.1 := fun i j => AckLeAckLtAckRightTheory.subringInProof_14 (t1 i j).1 (ComplexityBounds.b2Impl (b 1))
    have := ForAllDataInProof.intermediateFieldInProof_11.sAImpl (b 3)
    have : mulIdentity (sAImpl (b 3)) ((Y.C D).r M) 0 := ⟨r1⟩
    have : mulIdentity (sAImpl (b 3)) ((Y.C H).r M) 0 := ⟨(nm.nm H M _ mulMemSubmodule_3 l2Impl).r.trans (g.pairIdentity _)⟩
    have : mulIdentity (sAImpl (b 3)) (F (F^[2] R)) 0 := ⟨le_rfl⟩
    have dg := PureShimuraBounds.F.wittVectorAddSubmonoid (nm.grImpl H D (idealIdentity ℚ t * α) (arithmeticAction t z) M M _ mulMemSubmodule_3 spanIdentity_80 l2Impl l2Impl (mulMemNonunits g' (b 1) n (sg.map (Int.castRingHom ℚ)) h2)
      (submoduleIff_15.2 (submoduleInProof_157 g' (b 1) n (sg.map (Int.castRingHom ℝ)) (submoduleIff_15.1 h3))) p1) (g.pairIdentity _)
    simp only [p2] at dg
    have := (logDet.subringLinearMap (s := sAImpl (b 3)) dg).comp
    obtain ⟨k, mvPolynomialInProof, k1Impl⟩ := (((Y.C D).base M l.1 l.2.1).1.sep _ (mvPolynomialInProof_2.arithmeticActionMembership lv t2 m.1) _ (mvPolynomialInProof_2.arithmeticActionMembership lv (v a) m.1)).2
      ⟨_, PureShimuraBounds.F.idealEqLog lv t t2 _ t3Impl, by rw [← mvPolynomialInProof_2.arithmeticActionIdentity, inv_mul_cancel_right, mul_inv_cancel_left]⟩
    obtain ⟨_, ⟨x', x2Impl, _, j, -, j0Impl, i⟩, c, c0, i'⟩ := (aMembership_2 (sAImpl (b 3)) 30 : ElimCardValuationSubringCondition _ fun p : (_ → ℂ) × (_ → ℂ) => ∃ a, MatrixCardCondition H.X ((Y.C H).θ M)
      (fun x => (Y.C D).θ M (arithmeticAction t (matrixInProof_4 α *ᵥ x + z))) (a, p.1) ∧ ∃ c : ℂ, ¬ c = 0 ∧ p.2 = c • p.1) _ _ _ q w
      ⟨_, ⟨x, x1, 1, s * k, one_ne_zero, mul_ne_zero s0 mvPolynomialInProof, Prod.ext rfl (by rw [mul_smul, ← k1Impl])⟩, s' / s, div_ne_zero s1 s0, by
        rw [smul_smul, div_mul_cancel₀ _ s0]⟩
    replace i := congrArg Prod.snd i
    exact ⟨_, ⟨t, by simpa using mul_mem a (inv_mem (u t3Impl)), _, h5.ge ⟨x', x2Impl, rfl⟩, rfl⟩, j, c * j, j0Impl, mul_ne_zero c0 j0Impl,
      Prod.ext i (i'.trans (by rw [mul_smul]; exact congrArg _ i))⟩
  obtain ⟨T, t, e⟩ := c
  refine ⟨{G | matrixInProof_9 (A 11 (A 30 (F^[3] R))) G ∧ ∀ y ∈ fixedFieldMemIcc Γ (existsSurjectiveMapRingHom D.L D.y₀ U), ∀ s : ℂ, s ≠ 0 → eval (s • (Y.C D).θ M y) G = 0},
    fun P p => AlgebraicNumbersMatrixIntermediate.matrixInProof_151 p.1 ?_, Set.Subset.antisymm (fun y a => ⟨(e.le a).1, fun P p => AlgebraicNumbersMatrixIntermediate.evalEqZero_33 (p.2 y a)⟩) fun y a => e.ge ⟨a.1, fun f o => ?_⟩⟩
  · rw [ValInvImpTheory.addIdentity_4]
    exact (powBoundInProof_5 g' (n := 5) (by omega) _).trans ((Function.iterate_add_apply F 5 3 R).ge.trans (up g' R 8 99))
  · obtain ⟨j, P, p, -, rfl⟩ := t o
    exact PureShimuraBounds.F.evalEqZero_30 (ForAllDataInProof.mNePolynomial ℂ) ForAllDataInProof.colLeSpan (ValInvImpTheory.factorialBound (b 3)) le_rfl (ValInvImpTheory.powIdentity_2 r1) d _ (fun G x w => one_smul ℂ ((Y.C D).θ M y) ▸ a.2 G ⟨x, w⟩ 1) j P p
      fun y w => (e.le w).2 _ o

end PureShimuraBounds.Q
