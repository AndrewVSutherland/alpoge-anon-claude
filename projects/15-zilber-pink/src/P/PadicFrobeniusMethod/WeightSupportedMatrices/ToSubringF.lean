import P.PadicFrobeniusMethod.WeightSupportedMatrices.AdjFiniteTypeAlgebraMap
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SNeMass

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.TrdegOverCondition
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.submoduleInProof_18 PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K Filter
open PureShimura.PadicFrobenius.A hiding eNNRealLeMul
section
variable {T x y : ℝ} {a b c : ℕ} (h : 2 ≤ T)
theorem TrdegGeneralTypeCondition.le {z : ℂ} (u : TrdegGeneralTypeCondition x z) (l : x ≤ y) : TrdegGeneralTypeCondition y z := let ⟨d, a, b, c⟩ := u
  ⟨d, a, ⟨b.1, fun σ => (b.2 σ).trans (Real.exp_le_exp.2 l)⟩, c.1, fun σ => (c.2 σ).trans (Real.exp_le_exp.2 l)⟩
theorem powMemS (x0 : 0 ≤ x) (u : x ≤ T ^ a) : x ^ b ≤ T ^ (a * b) := pow_mul T a b ▸ pow_le_pow_left₀ x0 u b
include h
theorem xLePow_6 (u : x ≤ T ^ a) (l : a ≤ b) : x ≤ T ^ b := u.trans (pow_le_pow_right₀ (by linarith) l)
theorem mvPolynomialIdentity_6 (u : x ≤ T ^ a) (v : y ≤ T ^ a) : x + y ≤ T ^ (a + 1) := by
  have : 0 ≤ T ^ a := by positivity
  rw [pow_succ]
  nlinarith
theorem mulLePow_65 (x0 : 0 ≤ x) (u : x ≤ T ^ a) : c * x ≤ T ^ (c + a) := pow_add T c a ▸ mul_le_mul
  ((show (c : ℝ) ≤ 2 ^ c by exact_mod_cast c.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le h c)) u x0 (by positivity)
end
theorem monoPowLePowLeft {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R] {Λ} {A A' : Subring R} (h : A ≤ A') : ChevalleyGroups.G H Λ A ≤ ChevalleyGroups.G H Λ A' :=
  sup_le (ChevalleyGroups.maxBound fun ν _ a b => ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem ν (h a) (h b))) (ChevalleyGroups.monotoneLe fun _ a b _ c => ChevalleyGroups.leSupRightMvPolynomialMem a b (h c))
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p}

theorem valuationCondition_18 (E : ackIterateSuccApply e) (cjImpl : ∀ P P' Q' : Pt e, numberFieldHeight e.v.σ P P' → (numberFieldHeight e.v.σ P Q' → PadicFrobenius.Eq P' Q') ∧
      ∀ g, numberFieldHeight e.v.σ (P.finrankIdentity g) (P'.finrankIdentity (g.map e.σ))) (fr : ∀ (P : Pt e) h b, intermediateFieldMatrix P h b → ∀ g ∈ ChevalleyGroups.G e.H ⊤ ⊤,
      intermediateFieldMatrix (P.finrankIdentity g) (g * h) (g * b * (g.map e.σ)⁻¹)) {g} (m : g ∈ e.𝒢) {x y F} (o : g.subringInProof_3 x y F) (k : H.snocLast)
    (hk : ∀ z ∈ k, e.v.σ z = z ∧ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (z - q) < ε) (hx : ∀ r, x r ∈ e.w.V.toSubring ⊓ k.toSubring) {q}
    (q1Impl : q ∈ ChevalleyGroups.G e.H ⊤ (e.w.V.toSubring ⊓ k.toSubring)) (q2Impl : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ q) : MulFinTwoEtaFinTwoTheory.ValuationCondition C e.v y ∧
      ∀ (P : Pt e) b γ, P.y = y → BsImpl P b γ → ∃ b', BsImpl (⟨y, 1, q * F⟩ : Pt e) b' γ := by
  obtain ⟨X, -, f, -⟩ := g.fr x y F o
  let nodeInProof : g.R →+* e.w.V := x.codRestrict _ fun r => (hx r).1
  constructor
  · have le : ∀ j, e.v.ν (C.θ 3 y j) ≤ e.v.ν (C.θ 3 y g.i) := fun j => by
      rw [← f j, map_mul]; exact mul_le_of_le_one_left (e.v.ν.nonneg _) (valuationEqOne_9 (nodeInProof _))
    obtain ⟨n0, i, n1⟩ := Q.valuePos_17 (C := C) e.v X
    have n2Impl := (n1.trans_le (le i)).antisymm (Q.leCiSupBddAboveRangeLe_2 e.v y g.i)
    obtain ⟨T, t1, t2⟩ := g.aevalIdentity_3
    refine ⟨X, ⟨T, t1, (map_prod _ _ _).trans (Finset.prod_eq_pow_card fun j m => ?_)⟩, fun i j => (hk _ ?_).2⟩
    · rw [← f j, map_mul, n2Impl, show e.v.ν (x (g.f j)) = 1 from (valuationEqOne_9 (nodeInProof _)).antisymm ((map_one e.v.ν).ge.trans
        (rootsIffNatDegree.1 (((t2 j m).map nodeInProof).dvd (a := 1)))), one_mul]
    · rw [← f i, ← f j, mul_div_mul_right _ _ (e.v.ν.pos_iff.1 (n2Impl ▸ n0))]
      exact div_mem (hx _).2 (hx _).2
  rintro ⟨y, a, MulIdentityMvPolynomialCondition⟩ b γ rfl ⟨rfl, ⟨h, -, -, -, mk⟩, inlInrSubmodule_2, gcdInProof_2, c1, -⟩
  obtain ⟨c, G, z, toSubmoduleInProof_3⟩ := E.toSubmoduleInProof_3 mk
  obtain ⟨a, measureInProof_2, j, x', xj, -, den, on⟩ := e.matrixInProof_50.ballContinuousAt g m nodeInProof y F o
  have o' := (on x' y F).2 (xj ▸ o)
  obtain ⟨κ, rfl⟩ : ∃ κ : FlipCondition e.s.N ℂ, MulIdentityMvPolynomialCondition = κ * F := by
    obtain ⟨y₀, a₀, F₀, ⟨d, cd, α, u, rfl, t2, t3Impl⟩, mvPolynomialInProof, finiteIndexInProof_14⟩ := mulMemExistsSingle_2 toSubmoduleInProof_3.2.1
    obtain ⟨δ, g, rfl⟩ := ratLog u cd three_pos (c3Impl E.submoduleSubgroup) (mul_one (matrixInProof_10 p α) ▸ (show a₀ = _ from t2) ▸ mvPolynomialInProof)
    obtain ⟨κ, -, w⟩ := e.matrixInProof_50.withLpEqStar 3 3 a measureInProof_2 c toSubmoduleInProof_3.2.1.1 _ _ _ _ _ _ o' (subringInProof_75 g (arithmeticActionMulIdentity δ y ▸ finiteIndexInProof_14))
    exact ⟨matrixInProof_23 e h * κ, by rw [Matrix.mul_assoc, ← w]; exact t3Impl.symm.trans (Matrix.mul_assoc _ _ _)⟩
  have depInProof_5 : ∀ κ, ∀ b ∈ existsSingle D p 3, RelativeInequalityAt (⟨y, b, κ * F⟩ : Pt e) a x' κ := fun _ _ k => relativeInequalityAt measureInProof_2 coprimeOneLeftAdjoinIff k o'
  have fx : ∀ r, (x' r : ℂ) = e.v.σ (x' r) := fun r => (sub_eq_zero.1 (e.v.ν.nonpos_iff.1 (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (valuationEqOne_3 (e := e.toLoc))) fun n => by
      induction n generalizing r with
      | zero => exact valuationEqOne_9 (e := e.toLoc) (⟨_, (e.valuationLePow_2 _).2 ((e.v.fr _).1.trans_le (valuationEqOne_9 (x' r)))⟩ - x' r)
      | succ n ih =>
        obtain ⟨r₀, w, hw⟩ := den r
        have : (x' r : ℂ) = p * x' w + x r₀ := by
          rw [eq_add_of_sub_eq hw, map_add, map_mul, map_natCast, show x' (j r₀) = _ from DFunLike.congr_fun xj r₀]; rfl
        rw [this, map_add, map_mul, map_natCast, (hk _ (hx _).2).1, add_sub_add_right_eq_sub, ← mul_sub, map_mul, e.v.hp.2, pow_succ']
        exact mul_le_mul_of_nonneg_left (ih w) (by positivity)))).symm
  have k1Impl := mulMemExistsSingle oneMemExistsSingle gcdInProof_2
  have hKeyIdentity_3 : κ = κ.map e.v.σ := by
    obtain ⟨-, -, -, -, -, -, -, y', u, u', F', mk, li, w⟩ := id c1
    obtain ⟨F'', w'⟩ := existsCoprimeOneLeftAdjoinIff (P := (⟨y, 1 * γ, κ.map e.v.σ * F⟩ : Pt e)) (coprimeMatrix w :)
    exact (E.relativeInequalityAtIff (relativeInequalityAtIff (depInProof_5 κ _ k1Impl) ((cjImpl _ _ _ c1).1 ⟨a, x', x', κ, depInProof_5 κ 1 oneMemExistsSingle, depInProof_5 _ _ k1Impl, fx, y', u, u', F'', mk, li, w'⟩))
      (depInProof_5 _ _ k1Impl) rangeIoiDivisorsImage_2.reflImpl).2
  obtain ⟨w, i, G', rfl, -, hHwHu⟩ := E.uEqSubalgebra toSubmoduleInProof_3 oneMembership_2 (by rw [hk1Impl]; exact depInProof_5 κ 1 oneMemExistsSingle)
  rw [hk1Impl] at hHwHu
  generalize h * padicIntDistinct e i = h' at hHwHu
  obtain rfl := (E.relativeInequalityAtIff (depInProof_5 κ 1 oneMemExistsSingle) hHwHu.2.1 rangeIoiDivisorsImage_2.reflImpl).2
  have hσ : starIdentity_4 e h' = h' := injectiveMatrix_2 ((Matrix.ext fun i j => e.hK.1 _).trans hKeyIdentity_3.symm)
  obtain ⟨_, matrixValuationSubring, isUnitMemMaximalIdeal⟩ := E.G
  obtain ⟨t, ht⟩ := (matrixValuationSubring.two (map_natCast e.ι _ ▸ isUnitMemMaximalIdeal.map e.ι)).exists_right_inv
  replace ht : 2 * t.1 = 1 := congrArg Subtype.val ht
  have h2 : IsUnit (2 : ↥(e.w.V.toSubring ⊓ k.toSubring)) := .of_mul_eq_one ⟨t, t.2,
    eq_inv_of_mul_eq_one_right ht ▸ (inv_mem (ofNat_mem k 2) : 2⁻¹ ∈ k)⟩ (Subtype.ext ht)
  obtain ⟨q, q0, rfl⟩ := (ChevalleyGroups.subringIdentity_2 _ h2 ⊤).ge q1Impl
  obtain ⟨q', q3Impl, q4Impl⟩ : ∃ q' ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring e.W), (Subring.subtype _).mapMatrix q = matrixInProof_23 e (padicIntDistinct e q') :=
    ⟨_, ChevalleyGroups.mapMatrixMemTop (((e.w.V.toSubring ⊓ k.toSubring).subtype.codRestrict e.K fun z => (e.hK.2 _).2 fun ε p => ((hk _ z.2.2).2 ε p).elim fun r u =>
      ⟨r, SubfieldClass.ratCast_mem _ r, u⟩).codRestrict e.W fun z => z.2.1) h2 q0, rfl⟩
  have hStarIdentityEqInjectiveMatrix : starIdentity_4 e (padicIntDistinct e q') = padicIntDistinct e q' := injectiveMatrix_2 (Matrix.ext fun i j => (e.hK.1 _).trans (by
    have := (hk _ (q i j).2.2).1
    rwa [show (q i j).1 = _ from congrFun₂ q4Impl i j] at this))
  rw [q4Impl] at q2Impl ⊢
  obtain ⟨a1, a2, a3⟩ := E.subgroupEquiv_2 (.id _) q3Impl
  have d := fun {g} (m : g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring e.K)) => analyticAtGtDet (E.subgroupEquiv_2 e.W.subtype m).1
  have g1 := mul_mem (a3 e.W.subtype) (E.subgroupEquiv_2 e.W.subtype hHwHu.1).2.1
  have subalgebraMembership_2 : starIdentity_4 e (padicIntDistinct e q' * h'⁻¹) = padicIntDistinct e q' * h'⁻¹ := by
    rw [map_mul, hStarIdentityEqInjectiveMatrix, show starIdentity_4 e h'⁻¹ = (starIdentity_4 e h')⁻¹ from evalIff_3 (d hHwHu.1) _, hσ]
  have mk' := fr _ _ _ hHwHu.mk _ g1
  have c2 := (cjImpl _ _ (Pt.mk y 1 F) c1).2 (padicIntDistinct e q' * h'⁻¹)
  rw [show (padicIntDistinct e q' * h'⁻¹).map e.σ = _ from subalgebraMembership_2] at mk' c2
  rw [nonsing_inv_mul_cancel_right _ _ (d hHwHu.1)] at mk'
  have valuationLtOne_3 : matrixInProof_23 e (padicIntDistinct e q') * F = matrixInProof_23 e (padicIntDistinct e q' * h'⁻¹) * (matrixInProof_23 e h' * F) := by
    rw [← Matrix.mul_assoc, ← map_mul, nonsing_inv_mul_cancel_right _ _ (d hHwHu.1)]
  have f1 : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ q' := fun i j l => Subtype.ext (Subtype.ext (q2Impl i j l))
  rw [valuationLtOne_3]
  refine ⟨_, rfl, ⟨_, E.subInProof_6.2 ⟨q', q3Impl, rfl⟩, a1.1.1.map (padicIntDistinct e), kerRange f1 _, mk'⟩, show starIdentity_4 e _ = _ by
    rw [map_mul, map_mul, show starIdentity_4 e _⁻¹ = (starIdentity_4 e _)⁻¹ from evalIff_3 (d g1) _, subalgebraMembership_2, show starIdentity_4 e b = b from inlInrSubmodule_2], gcdInProof_2, c2, ?_⟩
  obtain ⟨_, _, _, m''⟩ := E.toSubmoduleInProof_3 mk'
  obtain ⟨l, l1, l2Impl⟩ := E.subInProof m''
  have hValuationIdentity_91 := (E.K ⊤).valuationLtOne _ _ E.valuationInProof_2.2 (Ideal.mem_span_singleton_self _)
  have s1 := hValuationIdentity_91.mvPolynomialEq (p := p) (insertDistinct f1 (analyticAtGtDet a1))
  have s2 : padicIntDistinct e (mvPolynomialPolynomial_2 p e.H e.μ q'⁻¹) * e.H.finrankEqSubmodule e.μ e.ϖ = e.H.finrankEqSubmodule e.μ e.ϖ * padicIntDistinct e q'⁻¹ := gIdentity_2 isRegularInProof (by
    have := congrArg (padicIntDistinct e) s1
    rw [map_mul, map_mul, show padicIntDistinct e (derivationSubmodule p e.H e.μ e.W) = _ from derivationSubmoduleIdentity _] at this
    obtain ⟨d1, d2⟩ := powIdentity_141 (eNNRealLeMul e.tosubmoduleInProof_7) e.hϖ
    rw [← smul_one_mul, ← d1, mul_assoc, ← mul_assoc (derivationSubmodule _ _ _ _), ← this, mul_assoc, d2, ← mul_assoc, mul_smul_one])
  have finrankEqSubmodule : e.H.finrankEqSubmodule e.μ e.ϖ ∈ ChevalleyGroups.G e.H ⊤ ⊤ := ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem _ trivial trivial)
  have s3Impl := E.algebraMapIdentity_4 (hValuationIdentity_91.detDetMul E.valuationInProof_2.1 (isAlgebraicValuation a1) s1) ((E.subgroupEquiv_2 e.W.subtype (by
    rw [← mul_nonsing_inv_cancel_right _ (padicIntDistinct e _) (d finrankEqSubmodule), s2]
    exact mul_mem (mul_mem finrankEqSubmodule ((E.subgroupEquiv_2 (.id _) a2).2.2 _)) (E.subgroupEquiv_2 e.W.subtype finrankEqSubmodule).2.1)).2.2 _)
  refine ⟨_, E.subInProof_6.2 ⟨_, mul_mem q3Impl (mul_mem l1 s3Impl), rfl⟩, ?_⟩
  rw [map_mul, map_mul, mul_assoc (padicIntDistinct e q') (_ * _), mul_assoc (padicIntDistinct e l), s2, ← mul_assoc (padicIntDistinct e l), ← l2Impl, hStarIdentityEqInjectiveMatrix, mul_assoc _ (padicIntDistinct e q'),
    ← map_mul, mul_nonsing_inv _ (analyticAtGtDet a1), map_one, mul_one, mul_nonsing_inv_cancel_left _ _ (d (a3 _))]

theorem subgroupCondition (ty : PointsUniformCondition) (nat : MatrixConditionMatrixCondition) (idealIdentity : ValuationConditionInlCondition) (auImpl : ChevalleyGroups.SubfieldCountableCondition) : TopSubalgebraCondition := by
  intro S fib _ elimBound _ fb red natIdealIdentity selGrp valuationInProof_5 subringSubmoduleMatrix selInProof_2 hgt valuationIdentity_10 valuationBound_5 D selImpl hcAnd g ζ z
  obtain ⟨c1, -, h1⟩ := algebraMapIdentity_6 ty nat idealIdentity fb auImpl elimBound red D _ g selImpl
  obtain ⟨ofNatCond_2, -, h5⟩ := natIdealIdentity D _ g selImpl
  obtain ⟨dvdRflAlg, -, h6Impl⟩ := selGrp D _ g selImpl
  obtain ⟨c2, h2⟩ := hgt D g selImpl (valuationInProof_5 D selImpl hcAnd)
  obtain ⟨c3Impl, m, h3⟩ := valuationIdentity_10 g.tosubmoduleInProof_7
  have existsCastSubmatrix := g.addGtCard.2.2.2
  have := existsCastSubmatrix.fin.2.1
  choose n c r genIdentity h0 using fun a : matrixInProof_3.DomIsDomainIsUnitSubringData (S.C D) g.s g.K₁ g.N₀ => gen fib a z
  choose ofNatCond h4 using valuationBound_5
  obtain ⟨c₀, hc⟩ := (existsCastSubmatrix.fin.1.image fun a => ((c a + c2 + 2) * (c3Impl + 1) + 1) * ofNatCond (Fintype.card (Option (Fin (n a)) ⊕ Fin m)) +
    ((c1 + ofNatCond_2 + dvdRflAlg).factorial + 0) + 1 + c3Impl * c a).bddAbove
  refine ⟨c₀, fun y k η U t B i ho ge de prodEvalIdentity => ?_⟩
  obtain ⟨a, measureInProof_2, x, F, o⟩ := existsCastSubmatrix.gen y i.1
  replace hc := hc ⟨a, measureInProof_2, rfl⟩
  obtain ⟨k', b1Impl, b2Impl, b3Impl, b4Impl⟩ := h0 a x y F k η o i ho
  obtain ⟨L, l1, l2Impl⟩ := h2 a measureInProof_2 x y F k η U t B o i ho ge de prodEvalIdentity
  obtain ⟨q, q1Impl, q2Impl, Λ, -, q0, q3Impl⟩ := subringSubmoduleMatrix D g.tosubmoduleInProof_7 F y (matrixMvPolynomial_5.2 ⟨i.1, (a.fr _ _ _ o).2.1⟩) U t ge
  obtain ⟨_, -, existsIsUnitFactorial⟩ := g.hH.1.existsIsUnitFactorial
  have γ := (existsIsUnitFactorial _ le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).1
  have hValuePos_3 := ho.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Module.finrank ℚ k + η + B + 2 = T := ⟨_, rfl⟩
  have d0 := fun n : ℕ => n.cast_nonneg (α := ℝ)
  obtain ⟨t1, t2, t3Impl⟩ : 2 ≤ T ∧ (Module.finrank ℚ k : ℝ) ≤ T ^ 1 ∧ η + 1 ≤ T ^ 1 := by
    have := d0 B; have := d0 (Module.finrank ℚ k); rw [pow_one]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [hT] at l1 ⊢
  have univPiFinset := t1.trans_eq (pow_one T).symm
  have e1 : (Module.finrank ℚ k' : ℝ) ≤ T ^ (c a + 1) := (by exact_mod_cast b3Impl : _ ≤ (c a : ℝ) * _).trans (mulLePow_65 t1 (d0 _) t2)
  obtain ⟨k₂, b, hCardEqGcongr, hAddEqBy, hDistEqBy, hValuationEqOne_5, q', q4Impl, q5, q6⟩ := h3 k' (T ^ (c a + c2 + 1)) L Λ q q1Impl b2Impl (xLePow_6 t1 univPiFinset (by omega))
    (fun l i j => TrdegGeneralTypeCondition.le (l1 l i j) (xLePow_6 t1 le_rfl (by omega))) (fun σ u z v => (l2Impl _).1 (selInProof_2 D g selImpl a measureInProof_2 x y F U t σ o ge
      (genIdentity a ((σ.toRingHom.comp x).eqLocus x) fun i => u _ (b4Impl (some i)).1) z ((l2Impl z).2 v))) q2Impl fun z => by
      rw [← l2Impl, ← q3Impl]
      exact exists_congr fun w => and_congr_right fun _ => by
        exact (mulVec_mulVec w q F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.lieInProof_4 q1Impl).1).eq_iff
  have e2 : (Module.finrank ℚ k₂ : ℝ) ≤ T ^ (c3Impl + (c a + 1)) := (by exact_mod_cast hDistEqBy : _ ≤ (c3Impl : ℝ) * _).trans (mulLePow_65 t1 (d0 _) e1)
  let b₀ : Option (Fin (n a)) ⊕ Fin m → ℂ := Sum.elim (fun i => i.elim ζ (x ∘ r a)) b
  have hb : ∀ i, b₀ i ∈ k₂ ∧ TrdegGeneralTypeCondition (T ^ ((c a + c2 + 2) * (c3Impl + 1))) (b₀ i) := Sum.forall.2
    ⟨fun i => ⟨hCardEqGcongr (b4Impl i).1, TrdegGeneralTypeCondition.le (b4Impl i).2 (xLePow_6 t1 (mulLePow_65 t1 (by linarith) t3Impl) (by nlinarith))⟩, fun i => ⟨(hValuationEqOne_5 i).1, TrdegGeneralTypeCondition.le (hValuationEqOne_5 i).2
      (xLePow_6 t1 (powMemS (by positivity) (mvPolynomialIdentity_6 t1 (xLePow_6 t1 e1 (by omega)) le_rfl)) (Nat.mul_le_mul_left _ c3Impl.le_succ))⟩⟩
  obtain ⟨r₀, existsNumberFieldFinrank, tendstoGtAtTop, r1, r2, addBound⟩ := h4 _ k₂ _ (b₀ ∘ (Fintype.equivFin _).symm) hAddEqBy (xLePow_6 t1 univPiFinset (Nat.succ_le_of_lt (by positivity)))
    fun i => hb _
  have mem := fun i => IntermediateField.subset_adjoin ℚ _ (((Fintype.equivFin _).symm.surjective.range_comp b₀).ge ⟨i, rfl⟩)
  have pairIdentity := (c1 + ofNatCond_2 + dvdRflAlg).factorial_pos
  refine ⟨r₀ * _, _, existsNumberFieldFinrank, mul_pos tendstoGtAtTop pairIdentity, mem (.inl none), ?_, ((IntermediateField.finrank_le_of_le_right (sup_le (b1Impl.trans hCardEqGcongr)
    (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => (hb _).1)))).trans hDistEqBy).trans ((Nat.mul_le_mul_left _ b3Impl).trans
      (mul_assoc c3Impl _ _ ▸ Nat.mul_le_mul_right _ (le_add_self.trans hc))), fun l u v => (r2 l u v).mul_right _, ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact xLePow_6 t1 (mvPolynomialIdentity_6 t1 (xLePow_6 t1 (r1.trans (powMemS (by positivity) (mvPolynomialIdentity_6 t1 (xLePow_6 t1 e2 (by nlinarith)) le_rfl))) le_self_add)
      (xLePow_6 t1 ((Real.log_le_self (d0 _)).trans ((mul_one _).ge.trans (mulLePow_65 t1 one_pos.le (pow_zero T).ge))) le_add_self))
      (le_self_add.trans hc)
  rintro p _ e rfl valuationIdentity_7 fx
  have l : c1 + ofNatCond_2 + dvdRflAlg < p := not_le.1 fun u => valuationIdentity_7 ((mvPolynomialIsHomogeneous.dvd_factorial.2 u).mul_left _)
  obtain ⟨v1, v2⟩ := addBound p e.v fun u => valuationIdentity_7 (u.mul_right _)
  have cjImpl := h6Impl p e rfl (by omega) 1
  simp only [pow_one] at cjImpl
  let A := e.w.V.toSubring ⊓ (IntermediateField.adjoin ℚ (Set.range (b₀ ∘ (Fintype.equivFin _).symm))).toSubring
  have submoduleInProof_8 : ∀ i, b₀ i ∈ A := fun i =>
    ⟨(e.valuationLePow_2 _).2 (by simpa using v1 (Fintype.equivFin _ i)), mem i⟩
  refine (valuationCondition_18 (h1 p e rfl (by omega)) (fun P P' Q' u => ⟨fun v => (((cjImpl P).2 P' u).1 P Q' v).1 coprimeOneLeftAdjoinIff, ((cjImpl P).2 P' u).2.2.1⟩)
    (fun P h b u => ((h5 p e rfl (by omega)).2 P h b u).2.2.2.1) measureInProof_2 o _ (fun z u => ⟨fx z u, v2 (fun i => fx _ (mem _)) z u⟩)
    (genIdentity a (A.comap x) fun i => submoduleInProof_8 (.inl (some i))) (monoPowLePowLeft (Subring.closure_le.2 (Set.range_subset_iff.2 fun i => submoduleInProof_8 (.inr i))) q4Impl)
    q5).imp_right fun u P b γ' s bs => (u P b γ' s bs).elim fun b' w => ⟨_, b', Λ, w, Set.ext fun w => ?_⟩
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 (γ.lieInProof_4 (adjoinEqTop_4 q4Impl)).1 w
  refine Iff.trans (exists_congr fun u => and_congr_right fun _ => ?_) ((l2Impl w).trans (q6 w).symm)
  exact (mulVec_mulVec u q' F).symm.congr_left.trans (mulVec_injective_iff_isUnit.2 (γ.lieInProof_4 (adjoinEqTop_4 q4Impl)).1).eq_iff

end PureShimura.PowerSeriesExpansions.TrdegOverCondition
