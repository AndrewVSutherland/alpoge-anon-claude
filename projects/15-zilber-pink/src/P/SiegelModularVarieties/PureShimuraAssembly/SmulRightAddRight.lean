import P.SiegelModularVarieties.AnalyticGerms.EquivFunHasStrictFDerivAt
import P.PureShimuraVarieties.LieLattices.AtTopIsCompact
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.AndSelfIffIsComplOrthogonalIffTheory
open Matrix Complex Filter Topology PureShimura.Dt PureShimura.L
open PureShimura.N.IsNilpotentMulLeftMapNhdsEqOfEquivTheory (matrixInProof_65 matrixEqSum_10 subringExtEqMatrix G valueEqZero_21 analyticAtInProof_4 tendstoInProof_5 lieInProof_4 fderivInProof_9 subringExt_3 sumIdentity_239)
variable {D : Dt} {U : CoeffConstantZeroCondition D.n} {x₀ x y : MatrixMvPolynomialCondition D.n ℝ} {Q : FlipCondition D.n ℝ}

theorem submoduleMembership_49 (h : D.SubSubmoduleCondition U x₀) : ∀ z ∈ submoduleInProof_2 U, ad D.L ℝ x₀ *ᵥ z ∈ submoduleInProof_2 U := fun _ hz =>
  (submoduleIff (W := (submoduleInProof_2 U).comap (ad D.L ℝ x₀).mulVecLin)).2 h.2.2 hz
theorem intermediateFieldEqSubmodule (h : D.SubSubmoduleCondition U x₀) {s : MatrixMvPolynomialCondition D.n ℝ} (hs : s ∈ submoduleInProof_2 U) : ∀ z ∈ submoduleInProof_2 U, ad D.L ℝ s *ᵥ z ∈ submoduleInProof_2 U := fun _ hz =>
  (submoduleIff (W := (submoduleInProof_2 U).comap (ad D.L ℝ s).mulVecLin)).2 (fun u hu => by
    show ad D.L ℝ s *ᵥ isAdicCompleteIdeal u ∈ submoduleInProof_2 U
    rw [mulVecDotProductEq]
    exact neg_mem ((submoduleIff (W := (submoduleInProof_2 U).comap (ad D.L ℝ (isAdicCompleteIdeal u)).mulVecLin)).2 (fun v hvImpl =>
      show ad D.L ℝ (isAdicCompleteIdeal u) *ᵥ isAdicCompleteIdeal v ∈ submoduleInProof_2 U from matrixIdentityMapNegEq_2 (L := D.L) u v ▸ submoduleMembership (h.2.1 u hu v hvImpl)) hs)) hz
theorem comapIdentityMemIntegralBound {z : MatrixMvPolynomialCondition D.n ℝ} (h : z ∈ submoduleInProof_2 U) : comapIdentity z ∈ integralBound U :=
  toCMemIntegralBound.2 fun φ => toRMemSubmodule.1 h (φ ∘ₗ (ofRealAm.toLinearMap.restrictScalars ℚ))

theorem proj (h : D.SubSubmoduleCondition U x₀) : ∃ Q : FlipCondition D.n ℝ, (∀ z, Q *ᵥ z = 0 ↔ z ∈ submoduleInProof_2 U) ∧
    ∀ s, (∀ z ∈ submoduleInProof_2 U, ad D.L ℝ s *ᵥ z ∈ submoduleInProof_2 U) → Q * ad D.L ℝ s = ad D.L ℝ s * Q := by
  obtain ⟨W, hW, hc⟩ : ∃ W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ), (∀ w, w ∈ W ↔ ∀ z ∈ submoduleInProof_2 U, z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ w = 0) ∧
      (Disjoint (submoduleInProof_2 U) W → IsCompl (submoduleInProof_2 U) W) :=
    ⟨(toBilin' (isKillingDistinct D.L ℝ)).orthogonal (submoduleInProof_2 U), fun w => forall₂_congr fun z _ => by
      rw [← toBilin'_apply'], (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun a b e => by
        rwa [toBilin'_apply', traceIdentityTraceMulCommEq, ← toBilin'_apply'] at e).2⟩
  have d : ∀ w ∈ submoduleInProof_2 U, w ∈ W → w = 0 := fun w a b => by_contra fun n => by
    have p := (AddEqOfEqSubTransposePowTheory.ptsIff h.1).2.dotProduct_mulVec_pos n
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, traceIdentityTraceMulCommEq, (hW w).1 b _ (by
      rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
      exact add_mem a (Submodule.smul_mem _ _ (submoduleMembership_49 h _ (submoduleMembership_49 h _ a)))), neg_zero] at p
    exact lt_irrefl _ p
  choose a a1 b b1Impl e using fun i => Submodule.mem_sup.1
    ((hc (Submodule.disjoint_def.2 d)).sup_eq_top.ge (Submodule.mem_top (x := Pi.single i (1 : ℝ))))
  have q : ∀ z, (of b)ᵀ *ᵥ z ∈ W ∧ z - (of b)ᵀ *ᵥ z ∈ submoduleInProof_2 U := fun z => by
    have : (of b)ᵀ *ᵥ z = ∑ i, z i • b i := by rw [mulVec_transpose, vecMul_eq_sum]; rfl
    rw [this]
    refine ⟨sum_mem fun i _ => W.smul_mem _ (b1Impl i), ?_⟩
    nth_rewrite 1 [pi_eq_sum_univ' z]
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => by rw [← smul_sub, ← e, add_sub_cancel_right]; exact Submodule.smul_mem _ _ (a1 i)
  generalize (of b)ᵀ = Q at q
  refine ⟨Q, fun z => ⟨fun e => by simpa only [e, sub_zero] using (q z).2, fun hz =>
    d _ (sub_sub_cancel z (Q *ᵥ z) ▸ sub_mem hz (q z).2) (q z).1⟩, fun s hs => mulVec_injective (funext fun z => ?_)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (d _ ?_ (sub_mem (q _).1 ((hW _).2 fun u hu => ?_)))
  · have := sub_mem (hs _ (q z).2) (q (ad D.L ℝ s *ᵥ z)).2
    rwa [mulVec_sub, sub_sub_sub_cancel_left] at this
  · exact neg_eq_zero.1 ((vecMulTransposeDotProductMulVecEq s u _).symm.trans ((hW _).1 (q z).1 _ (hs u hu)))

theorem comapIffValuation_2 {s : MatrixMvPolynomialCondition D.n ℝ} (h : Q * ad D.L ℝ s = ad D.L ℝ s * Q) : Commute (Q.map ofReal) (D.ofRealIdentity_2 s) := by
  rw [ofRealIdentity_2, comapIdentityEqOfRealHom]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans (h ▸ Matrix.map_mul (f := ofRealHom))

def TwoFamGenSymData (Q : FlipCondition D.n ℝ) (x : MatrixMvPolynomialCondition D.n ℝ) (g : FlipCondition D.n ℂ) : Prop :=
  Commute (Q.map ofReal) g ∧ Q.map ofReal *ᵥ g *ᵥ comapIdentity x = Q.map ofReal *ᵥ comapIdentity x
theorem TwoFamGenSymData.mul {g g' : FlipCondition D.n ℂ} (h : TwoFamGenSymData Q x g) (h' : TwoFamGenSymData Q x g') : TwoFamGenSymData Q x (g * g') := ⟨h.1.mul_right h'.1, by
  rw [← mulVec_mulVec, mulVec_mulVec _ _ g, h.1, ← mulVec_mulVec, h'.2, mulVec_mulVec, ← h.1, ← mulVec_mulVec, h.2]⟩
theorem commuteOfReal (h : D.SubSubmoduleCondition U x₀) (q1Impl : ∀ z, Q *ᵥ z = 0 ↔ z ∈ submoduleInProof_2 U)
    (q2Impl : ∀ s, (∀ z ∈ submoduleInProof_2 U, ad D.L ℝ s *ᵥ z ∈ submoduleInProof_2 U) → Q * ad D.L ℝ s = ad D.L ℝ s * Q)
    (hx : Commute (Q.map ofReal) (D.ofRealIdentity_2 x)) {Z : MatrixMvPolynomialCondition D.n ℂ} (hZImpl : Z ∈ integralBound U) : TwoFamGenSymData Q x (D.e2 Z) := by
  have h1 : Commute (Q.map ofReal) (ad D.L ℂ Z) ∧ Q.map ofReal *ᵥ Z = 0 := by
    induction hZImpl using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, hu, rfl⟩ := hz
      exact ⟨comapIffValuation_2 (q2Impl _ (intermediateFieldEqSubmodule h (submoduleMembership hu))), (comapIdentityEqOfReal _ _).symm.trans (by
        rw [(q1Impl _).2 (submoduleMembership hu)]; exact funext fun _ => ofReal_zero)⟩
    | zero => exact ⟨by rw [valueEqZero]; exact Commute.zero_right _, mulVec_zero _⟩
    | add a b _ _ ha hb => exact ⟨by rw [addIdentity_2]; exact ha.1.add_right hb.1, by rw [mulVec_add, ha.2, hb.2, add_zero]⟩
    | smul t a _ ha => exact ⟨by rw [matrixMapSmulEq]; exact ha.1.smul_right t, by rw [mulVec_smul, ha.2, smul_zero]⟩
  have h2 : Q.map ofReal *ᵥ ad D.L ℂ Z *ᵥ comapIdentity x = 0 := by
    rw [mulVecDotProductEq, mulVec_neg, mulVec_mulVec, show Q.map ofReal * ad D.L ℂ (comapIdentity x) = _ from hx, ← mulVec_mulVec, h1.2,
      mulVec_zero, neg_zero]
  refine ⟨((Commute.one_right _).add_right h1.1).add_right ((h1.1.pow_right 2).smul_right _), ?_⟩
  rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_add, h2, mulVec_smul,
    mulVec_mulVec, h1.1, ← mulVec_mulVec, h2, mulVec_zero, smul_zero, add_zero, add_zero]

theorem mulIdentity_1337 (h : x ∈ D.X) : D.ofRealIdentity_2 x * D.natDegreeNeEval_2 x = I • D.natDegreeNeEval_2 x ∧ D.natDegreeNeEval_2 x * D.ofRealIdentity_2 x = I • D.natDegreeNeEval_2 x := by
  have h3 : D.ofRealIdentity_2 x ^ 3 = -D.ofRealIdentity_2 x := AddEqOfEqSubTransposePowTheory.expIdentity h
  have c : Commute (D.ofRealIdentity_2 x) (D.natDegreeNeEval_2 x) :=
    ((((Commute.refl _).smul_right I).add_right ((Commute.refl _).pow_right 2)).smul_right _).neg_right
  rw [← c, and_self_iff, natDegreeNeEval_2]
  generalize D.ofRealIdentity_2 x = A at h3
  rw [mul_neg, mul_smul_comm, mul_add, mul_smul_comm, ← pow_succ', h3, ← sq, smul_neg, smul_comm I, smul_add I,
    smul_smul I, I_mul_I, neg_one_smul, add_comm]

theorem toExtInProof_4 (auImpl : SubfieldCountableCondition) (hx : x ∈ D.X) (h : Commute (Q.map ofReal) (D.ofRealIdentity_2 x)) {g : FlipCondition D.n ℂ} (h1 : IsUnitCondition D g)
    (h2 : TwoFamGenSymData Q x g) (t : ComapIdentitySubmoduleCondition D g x y) : Q *ᵥ (y - x) = 0 := by
  have k : D.DifferentiableOnIccCondition (Q.map ofReal) x := by
    have a : Commute (Q.map ofReal) (D.pm x) := ((h.smul_right I).sub_right (h.pow_right 2)).smul_right _
    have b : Commute (Q.map ofReal) (D.natDegreeNeEval_2 x) := (((h.smul_right I).add_right (h.pow_right 2)).smul_right _).neg_right
    have a' : D.pm x * D.pm x = D.pm x := AddEqOfEqSubTransposePowTheory.idealSpanIdentity_2 (AddEqOfEqSubTransposePowTheory.expIdentity hx)
    have b' : D.natDegreeNeEval_2 x * D.natDegreeNeEval_2 x = D.natDegreeNeEval_2 x := AddEqOfEqSubTransposePowTheory.mulEqX (mulIdentity_1337 hx).2
    exact ⟨by rw [← a, mul_assoc, mul_sub, mul_one, a', sub_self, mul_zero],
      by rw [mul_assoc, b, ← mul_assoc, sub_mul, one_mul, b', sub_self, zero_mul]⟩
  have c := ((auImpl D).2.2 y t.1).2.2.1 Q (((((auImpl D).2.2 x hx).2.2.2 g y h1 t).2.2 _).2 (by
    rwa [mul_assoc, h2.1, nonsing_inv_mul_cancel_left _ _ h1.1]))
  have e : D.ofRealIdentity_2 y *ᵥ (comapIdentity y - g *ᵥ comapIdentity x) = I • (comapIdentity y - g *ᵥ comapIdentity x) := by
    rw [← t.2, mulVec_mulVec, (mulIdentity_1337 t.1).1, smul_mulVec]
  have e1 : Q.map ofReal *ᵥ (comapIdentity y - g *ᵥ comapIdentity x) = comapIdentity (Q *ᵥ (y - x)) := by
    rw [mulVec_sub, h2.2, ← mulVec_sub, comapIdentityEqOfReal]
    exact congrArg _ (funext fun i => (ofReal_sub _ _).symm)
  replace e := congrArg (Q.map ofReal *ᵥ ·) e
  beta_reduce at e
  rw [mulVec_mulVec, comapIffValuation_2 c, ← mulVec_mulVec, mulVec_smul, e1, ofRealIdentity_2, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal] at e
  generalize Q *ᵥ (y - x) = s at e
  exact funext fun i => by simpa [comapIdentity] using (congrArg im (congrFun e i)).symm

theorem injectiveNotMemRange (a : D.IsCompactIndLinearIndependentYData) (h : x ∈ D.X) (V : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)) (hV : ∀ z, D.pm x *ᵥ matrixInProof_65 a ℂ z ∈ V) :
    ∃ (k : ℕ) (ξ : Fin k → MatrixMvPolynomialCondition D.n ℂ) (l : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] (Fin a.m → ℂ) × (Fin k → ℂ)), a.m + k = Module.finrank ℂ V ∧
      (∀ i, ξ i ∈ V) ∧ (∀ p : (Fin a.m → ℂ) × (Fin k → ℂ), l (D.pm x *ᵥ matrixInProof_65 a ℂ p.1 + ∑ i, p.2 i • ξ i) = p) ∧
      Set.InjOn l V := by
  let f := (D.pm x).mulVecLin ∘ₗ matrixInProof_65 a ℂ
  obtain ⟨W, hW⟩ := f.range.exists_isCompl
  let b := Module.finBasis ℂ ↥(W ⊓ V)
  let T := f.coprod ((W ⊓ V).subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hT : ∀ p, T p = D.pm x *ᵥ matrixInProof_65 a ℂ p.1 + ∑ i, p.2 i • (b i).1 := fun p => by simp [T, f]
  have mvPolynomialInProof : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun p e => by
    have e' : f p.1 + (b.equivFun.symm p.2).1 = 0 := e
    have z : f p.1 = 0 := Submodule.disjoint_def.1 hW.disjoint _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left e']
      exact neg_mem (b.equivFun.symm p.2).2.1)
    rw [z, zero_add] at e'
    exact Prod.ext (IsNilpotentMulLeftMapNhdsEqOfEquivTheory.inj a h z) (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext e'))
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective mvPolynomialInProof
  have injectiveIdentity : LinearMap.range T = V := le_antisymm (by
    rintro _ ⟨p, rfl⟩
    exact add_mem (hV p.1) (b.equivFun.symm p.2).2.2) fun w e => by
    obtain ⟨_, ⟨z, rfl⟩, w', m, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := w)))
    exact ⟨(z, b.equivFun ⟨w', m, (V.add_mem_iff_right (hV z)).1 e⟩),
      congrArg (f z + ·.1) (b.equivFun.symm_apply_apply _)⟩
  have r := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 mvPolynomialInProof)
  rw [injectiveIdentity, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at r
  refine ⟨_, fun i => (b i).1, l, r.symm, fun i => (b i).2.2, fun p => hT p ▸ LinearMap.congr_fun hl p,
    fun w m w' m' e => ?_⟩
  obtain ⟨p, rfl⟩ := injectiveIdentity.ge m
  obtain ⟨p', rfl⟩ := injectiveIdentity.ge m'
  exact congrArg T ((LinearMap.congr_fun hl p).symm.trans (e.trans (LinearMap.congr_fun hl p')))

theorem subringInProof_84 (ch : EqvSymCondition) (auImpl : SubfieldCountableCondition) (fixedFieldMemIcc : NumberFieldSubmoduleCondition) (addBound_3 : F.LieSubmoduleCondition) : AutomorphicForms.MinpolyIdentitySliceCondition := by
  intro D a U x₀ hn hN
  have h := hn.1
  obtain ⟨-, -, -, -, -, s1, s2, -⟩ := addBound_3 D U x₀ hn
  obtain ⟨Q, q1Impl, q2Impl⟩ := proj hn
  have z1Impl : ∀ z, matrixInProof_65 a ℂ z ∈ integralBound U := fun z => matrixEqSum_10 a z ▸ sum_mem fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hN j, funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt]⟩)
  have z2Impl : ∀ Z ∈ integralBound U, D.ofRealIdentity_2 x₀ *ᵥ Z ∈ integralBound U := fun Z hZImpl =>
    (Submodule.span_le (p := (integralBound U).comap (D.ofRealIdentity_2 x₀).mulVecLin)).2 (by
      rintro _ ⟨u, hu, rfl⟩
      show ad D.L ℂ (comapIdentity x₀) *ᵥ comapIdentity (isAdicCompleteIdeal u) ∈ integralBound U
      rw [comapIdentityEqOfRealHom, ← comapIdentityEqOfReal]
      exact comapIdentityMemIntegralBound (hn.2.2 u hu)) hZImpl
  obtain ⟨k, ξ, l, hk, hAevalIffEval, hl, ilImpl⟩ := injectiveNotMemRange a h (D.slice U x₀) fun z => ⟨by
    rw [pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (z2Impl _ (z1Impl z))) (z2Impl _ (z2Impl _ (z1Impl z)))), _, rfl⟩
  have hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i := fun i => by
    obtain ⟨w, e⟩ := (hAevalIffEval i).2
    rw [← e, mulVecLin_apply, mulVec_mulVec, show D.pm x₀ * D.pm x₀ = D.pm x₀ from AddEqOfEqSubTransposePowTheory.idealSpanIdentity_2 (AddEqOfEqSubTransposePowTheory.expIdentity h)]
  have c0 := comapIffValuation_2 (q2Impl _ (submoduleMembership_49 hn))
  refine ⟨k, ξ, hk.trans s2, hAevalIffEval, fun z x y hx t => ⟨t.1, ?_⟩, fun O hO => ?_⟩
  · have c := comapIffValuation_2 (q2Impl x fun u hu => by
      rw [← sub_add_cancel x x₀, addIdentity_2, add_mulVec]
      exact add_mem (intermediateFieldEqSubmodule hn hx.2 u hu) (submoduleMembership_49 hn u hu))
    exact sub_add_sub_cancel y x x₀ ▸ add_mem ((q1Impl _).1 (toExtInProof_4 auImpl hx.1 c (subringExt_3 a auImpl z)
      (commuteOfReal hn q1Impl q2Impl c (subringExtEqMatrix a z ▸ z1Impl z)) t)) hx.2
  obtain ⟨Φ, analyticAtInProof_2, fderivInProof_4, hConeEquivFrame⟩ := fixedFieldMemIcc D x₀ h x₀ h
  obtain ⟨c1, c2⟩ := (ch D).1 x₀ h
  obtain ⟨-, n, -, c⟩ := (auImpl D).2.2 x₀ h
  have ev : ∀ᶠ p in 𝓝 0, ∃ y, ComapIdentitySubmoduleCondition D (G a ξ p) x₀ y ∧ D.co x₀ y = Φ (G a ξ p) :=
    ((tendstoInProof_5 a ξ).eventually (hConeEquivFrame _ univ_mem)).mono fun p e =>
      let ⟨y, _, e'⟩ := e (lieInProof_4 a auImpl h hξ p)
      ⟨y, e'⟩
  rw [← valueEqZero_21 a ξ] at analyticAtInProof_2 fderivInProof_4
  have S : HasStrictFDerivAt (fun p => l (Φ (G a ξ p))) 
      (ContinuousLinearEquiv.refl ℂ ((Fin a.m → ℂ) × (Fin k → ℂ))).toContinuousLinearMap 0 := by
    refine (l.toContinuousLinearMap.hasStrictFDerivAt.comp 0
      (analyticAtInProof_2.hasStrictFDerivAt.comp 0 (analyticAtInProof_4 a ξ 0).hasStrictFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change l (fderiv ℂ Φ (G a ξ 0) (fderiv ℂ (F := submoduleInProof_4 D.n) (G a ξ) 0 p)) = p
    rw [fderivInProof_9, fderivInProof_4 _ rfl, mulVec_add, sumIdentity_239 hξ, hl]
  obtain ⟨y, t, e⟩ := ev.self_of_nhds
  rw [valueEqZero_21] at t
  rw [(c _ _ AddEqOfEqSubTransposePowTheory.mulOneOneMulVec (AddEqOfEqSubTransposePowTheory.grindInProof h)).1 y t] at e
  have m := image_mem_map (m := fun p => l (Φ (G a ξ p))) (inter_mem hO ev)
  rw [S.map_nhds_eq_of_equiv, ← e] at m
  filter_upwards [(l.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt
    ((c1 x₀ h).mono (show D.submoduleSubmodule U x₀ ⊆ D.X from fun _ h => h.1))) m, self_mem_nhdsWithin] with x ⟨p, ⟨o, y, t, e⟩, f⟩ hx
  have w : y ∈ D.submoduleSubmodule U x₀ := ⟨t.1, (q1Impl _).1 (toExtInProof_4 auImpl h c0 (lieInProof_4 a auImpl h hξ p) ((commuteOfReal hn q1Impl q2Impl c0
    (subringExtEqMatrix a p.1 ▸ z1Impl p.1)).mul (commuteOfReal hn q1Impl q2Impl c0 (sum_mem fun i _ => Submodule.smul_mem _ _ (hAevalIffEval i).1))) t)⟩
  have := ilImpl ((s1 y t.1).1 w) ((s1 x hx.1).1 hx) ((congrArg l e).trans f)
  exact ⟨p, o, (c _ _ ((auImpl D).1 _ (n _ (c2 x hx.1).1)) (c2 x hx.1).2.1).1 y (this ▸ (c2 y t.1).2.1) ▸ t⟩

end PureShimura.N.AndSelfIffIsComplOrthogonalIffTheory
