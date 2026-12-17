import P.IntegralShimuraModels.IntegralExpansions.ConstantZero
import P.IntegralShimuraModels.FrobeniusCongruences.AIdentityRationalPointCondition
import P.PureShimuraVarieties.AdelicGaloisAction.TopK

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.FrobeniusCongruences
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.HeckeFrobenius PureShimura.HeckeFrobenius.Q
open PureShimura.AdelicGaloisAction.ShimuraDatumOperations (mulIdentity_7)
open PureShimura.AdelicGaloisAction (isAlgebraicIff expSym_3 isSymmInProof expSym_2 expSym_5 expSym_4 linExpSym)
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl algebraicIndependentEqZero)
open LieSubmoduleSubmoduleCondition_2 (submoduleInProof_44 modularFormInProof)
variable {D : Dt} {p M : ℕ} {γ : memPts D.n} {δ β : FlipCondition D.n ℚ}

theorem invEqRightInvSubMembershipEq (γ : memPts D.n) : isAlgebraicIff γ⁻¹.1 * isAlgebraicIff γ.1 = 1 ∧ isAlgebraicIff γ.1 * isAlgebraicIff γ⁻¹.1 = 1 :=
  ⟨by rw [← mulIdentity_7, Units.inv_mul, matrixEqOne_5], by rw [← mulIdentity_7, Units.mul_inv, matrixEqOne_5]⟩
theorem hk1Impl (h : γ ∈ D.subMembership M) : DenEqvCondition D D 1 (isAlgebraicIff γ.1) := ⟨one_pos, (existsRatLogSubsemiringDep h).choose_spec.2.1, isAlgebraicIff γ⁻¹.1, (existsRatLogSubsemiringDep (inv_mem h)).choose_spec.2.1,
  (invEqRightInvSubMembershipEq γ).1, (invEqRightInvSubMembershipEq γ).2, fun i j => by simp⟩
theorem mulMemSubmodule_6 (b : β ∈ submoduleInProof_44 D p M δ) (h : γ ∈ D.subMembership M) : isAlgebraicIff γ.1 * β ∈ submoduleInProof_44 D p M δ ∧ β * isAlgebraicIff γ.1 ∈ submoduleInProof_44 D p M δ := by
  obtain ⟨a, b, d, η, η', c, k, k', e⟩ := b
  have q : Eqv p M (isAlgebraicIff γ.1) 1 := matrixEqOne_5 (n := D.n) ▸ eqvInProof_9 (zModEqOne h)
  exact ⟨⟨one_mul p ▸ ProdInductionNonemptyIsAlgebraicTheory.mulApplyOfRealAdd (hk1Impl h) a, ProdInductionNonemptyIsAlgebraicTheory.eqvInProof_19 q b, d, η, _, c, k, one_mul d ▸ ProdInductionNonemptyIsAlgebraicTheory.mulApplyOfRealAdd (hk1Impl h) k', by rw [mul_assoc, e, mul_assoc]⟩,
    mul_one p ▸ ProdInductionNonemptyIsAlgebraicTheory.mulApplyOfRealAdd a (hk1Impl h), ProdInductionNonemptyIsAlgebraicTheory.eqvInProof_19 b q, d, _, η', c, one_mul d ▸ ProdInductionNonemptyIsAlgebraicTheory.mulApplyOfRealAdd (hk1Impl (inv_mem h)) k, k', by
      rw [mul_assoc, ← mul_assoc (isAlgebraicIff _), (invEqRightInvSubMembershipEq γ).2, one_mul, e]⟩
theorem hbiImpl : CanonicalHeightsContainsSpecial := by
  classical
  intro _ cn D C M T o m M0 M3Impl is c 𝔱 factorialBound
  refine impValuationSubring (cn D c 𝔱 M factorialBound M0 M3Impl) fun p v _ h δ ty => ?_
  obtain ⟨a, S, n, k⟩ := h _ ty
  refine ⟨a, fun β b g l => ?_, S.preimage o.mat o.inj.1.injOn, (Finset.card_le_card_of_injOn o.mat
    (fun _ h => Finset.mem_preimage.1 h) o.inj.1.injOn).trans_lt (o.can.2 ▸ n), fun β b => ?_⟩
  · obtain ⟨γ, q, e⟩ := (subMembershipIff_3 is).1 l
    simp only [Set.mem_preimage, map_mul, e]; exact mulMemSubmodule_6 b q
  obtain ⟨t, t1, t2, γ, q, e⟩ := k _ b
  obtain ⟨t, rfl⟩ := (o.inj.2 t).2 ⟨p, t2.1⟩
  exact ⟨t, Finset.mem_preimage.2 t1, (subMembershipIff_3 is).2 ⟨γ, q, by rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
theorem valuationLtOne_176 {ι : Type} [Fintype ι] {V : ValuationSubring ℂ} {a b : ι → ℂ} (h : ∀ i, a i ∈ V ∧ b i ∈ V ∧ V.valuation (a i - b i) < 1) :
    V.valuation (∏ i, a i - ∏ i, b i) < 1 := by
  have := Finset.prod_induction (s := Finset.univ) (fun i => (a i, b i)) (fun q => q.1 ∈ V ∧ q.2 ∈ V ∧ V.valuation (q.1 - q.2) < 1)
    (fun x y u v => ⟨mul_mem u.1 v.1, mul_mem u.2.1 v.2.1, by
      convert V.valuation.map_add_lt (qNeAeval u.1 v.2.2) (small u.2.2 v.2.1) using 2
      simp only [Prod.fst_mul, Prod.snd_mul]; ring⟩) ⟨one_mem _, one_mem _, by simp⟩ fun i _ => h i
  simpa only [Prod.fst_prod, Prod.snd_prod] using this.2.2
theorem aevalIdentityAdjoinIff : ValuationSubringPrimeCondition_4 := by
  classical
  rintro D C _ T o m - - is rfl p v x x' hp pt
  obtain ⟨a, e, aevalIdentity_18, -, χ⟩ := is.aevalIdentity_18
  simp only [adjoinIff] at aevalIdentity_18
  have k : ∀ y i, C.θ 3 (o.pr y) i ≠ 0 → ∀ l, T.ev y (m.z l) = T.ev y (m.z (e.symm fun _ => i)) *
      ∏ j, C.θ 3 (o.pr y) (e l j) / C.θ 3 (o.pr y) i := fun y i n l => by
    obtain ⟨s, h⟩ := aevalIdentity_18 y
    simp only [h, Equiv.apply_symm_apply, Finset.prod_div_distrib, mul_assoc]
    rw [mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n)]
  refine ⟨fun ⟨_, u, h⟩ => ?_, fun ⟨i, c, c', h⟩ => ⟨pt, T.ev x (m.z (e.symm fun _ => i)) ^ p / T.ev x' (m.z (e.symm fun _ => i)), fun l => ?_⟩⟩
  · obtain ⟨c, c1, c2⟩ := (AlgebraicNumbersMatrixIntermediate.supportIff.1 pt).2
    obtain ⟨l, l1⟩ := AlgebraicNumbersMatrixIntermediate.valueEqZero_7 c1
    obtain ⟨i, i0, i1Impl⟩ := evalIff v.V (C.θ 3 (o.pr x)) ⟨e l 0, fun z => (valuationIffCoeff.1 (c2 l l1)).1 (by
      obtain ⟨s, h⟩ := aevalIdentity_18 x
      rw [h, Finset.prod_eq_zero (Finset.mem_univ 0) z, mul_zero])⟩
    have q := fun l r => valuationIdentity_14 (pt.1 _) (prod_mem fun j _ => i1Impl (e l j)) (k x i i0 l ▸ c2 l r)
    have u1 := isOpenMemTarget (by rw [map_pow, (q l l1).1, one_pow]) (h (e.symm fun _ => i))
    have i2Impl : C.θ 3 (o.pr x') i ≠ 0 := fun z => (valuationIffCoeff.1 u1).1 (by obtain ⟨s, h⟩ := aevalIdentity_18 x'; simp [h, z])
    have f : ∀ j, v.V.valuation (C.θ 3 (o.pr x') j / C.θ 3 (o.pr x') i - (C.θ 3 (o.pr x) j / C.θ 3 (o.pr x) i) ^ p) < 1 := fun j => by
      have := h (e.symm (Fin.cons j fun _ => i))
      rw [k x i i0, k x' i i2Impl] at this
      simp only [Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, div_self i0, div_self i2Impl, Finset.prod_const_one,
        mul_one] at this
      rw [← valuationIdentity_26 u1]
      convert v.V.valuation.map_sub_lt this (small (h (e.symm fun _ => i)) (pow_mem (i1Impl j) p)) using 2
      ring
    obtain ⟨A, A1, A2⟩ := ((χ c).1 c1).2
    have t : ∀ j ∈ A, v.V.valuation (C.θ 3 (o.pr x) j / C.θ 3 (o.pr x) i) = 1 := fun j r => by
      obtain ⟨l, r', n, rfl⟩ := A2 j r
      have := (q l r').2
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n)] at this
      exact (valuationIdentity_14 (i1Impl _) (prod_mem fun j _ => i1Impl _) this).1
    exact ⟨i, ⟨subMembershipMatMem x, i0, i1Impl, A, A1, t⟩, ⟨subMembershipMatMem x', i2Impl, fun j => by simpa using add_mem (constantCoeffIff (f j)) (pow_mem (i1Impl j) p), A, A1,
      fun j r => isOpenMemTarget (by rw [map_pow, t j r, one_pow]) (f j)⟩, f⟩
  obtain ⟨n, n0⟩ := m.valueNeZero_12 x'
  rw [k x i c.2.1 l, k x' i c'.2.1 l, ← mul_assoc, div_mul_cancel₀ _ (left_ne_zero_of_mul (k x' i c'.2.1 n ▸ n0)), mul_pow, ← mul_sub,
    ← Finset.prod_pow]
  exact qNeAeval (pow_mem (pt.1 _) p) (valuationLtOne_176 fun j => ⟨c'.2.2.1 _, pow_mem (c.2.2.1 _) p, h _⟩)
theorem finrankBound_12 (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (e2 : GaloisActionOnPoints.OfRealCondition) : CanonicalHeightsSubgroupZMod_3 := by
  rintro _ _ tendstoGtAtTop_2 factorialBoundIdentity fkImpl traceEqZero pderivGt logLeNatAbs mk rec valuationEqMinpoly S al D c 𝔱 _ T o m factorialBound M0 M3Impl is rfl
  obtain ⟨x₀, rfl, r⟩ := (factorialBoundIdentity D _ 3 T o m M0 M3Impl is).1 c (pderivGt D c 𝔱 factorialBound).1
  obtain ⟨E, ev⟩ := mulIdentity_304 epImpl e2 tendstoGtAtTop_2 factorialBoundIdentity logLeNatAbs mk is
  refine impValuationSubring (maxGt (maxGt (rec D (S.C D) _ 𝔱 ⟨S⟩ factorialBound).1.2 (valuationEqMinpoly S al D _ 𝔱 3 T o m factorialBound M0 M3Impl is))
    (maxGt (primeImp ev) (aIdentity_5 fkImpl traceEqZero is r (pderivGt D _ 𝔱 factorialBound).1).2)) ?_
  rintro p v hp ⟨⟨rc, etaleLam⟩, ev, fx⟩ δ x y i ty pxImpl z1Impl pt h σ y' u F n N j k
  obtain ⟨A, l, L, -⟩ := ev.logLeNatAbs N j k
  have F' : IsAlgebraicCoeffCondition v.V p σ := fun a h _ => F a h
  have f := (fx σ F').2.2.2 x _ pxImpl z1Impl
  obtain ⟨u₀, n₀⟩ := (fx σ F').2.1
  replace rc := (rc _ j ((coprimeInProof hp ev.p3Impl).mul_left k)).2 _ ty σ u₀ F' n₀
  rw [← pxImpl] at n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  obtain ⟨g, b, h⟩ := h σ Ψ A F' (mulPosThreePos_2 ev.P ev.i hp ev.mk' f n₀ k l L.2.1 a) L (etaleLam N j A k l)
  obtain ⟨γ, d, d'⟩ := (subMembershipIff_3 is).1 b.1
  obtain ⟨γ', f, f'⟩ := (subMembershipIff_3 is (g := δ * g * δ⁻¹)).1 b.2
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (nPos hp k)) (pow_pos hp.pos j)
  have z1Impl := Nat.mul_pos three_pos z0
  obtain ⟨y₂, lamSubmodule, n₂, c⟩ := (linExpSym (S.C D)).tot _ σ _ _ u₀ z1Impl (Dvd.intro _ rfl) n₀ _ (subMembershipMatMem (g • y))
  obtain ⟨β, q, rfl, c'⟩ := existsSubMembershipY n₂ (arithmeticActionIdentity_41 d' y ▸ arithmeticActionGtMul_4 n d)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge ((S.C D).wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (gMemA_2 ev.P ev.i l) _ x₂ lamSubmodule n₂ c
  obtain ⟨t, cg⟩ := h _ mv fun f h => F _ (AlgebraicNumbersMatrixIntermediate.vMembership_2 (pt.smul b.1).1 h)
  obtain ⟨b', r, r'⟩ := matIdentity_2 is q
  have e : isAlgebraicIff β.1 * o.mat δ * isAlgebraicIff γ.1 = isAlgebraicIff (β * γ').1 * o.mat δ := by
    rw [Units.val_mul, mulIdentity_7, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group
  have sp := ((ev.factorialBoundIdentity N j A k l (etaleLam N j A k l)).2 (b' • δ • g • y) (b' • x₂)).2 ⟨t, s', by simpa only [T.mvPolynomialNeAeval] using expSym_17 L r cg⟩
  rw [arithmeticActionIdentity_41 r' x₂, o.eqv, o.eqv, o.eqv, r', d', ← mulIdentity_6, ← mulIdentity_6, e] at sp
  have elimMono := eqvSubmodule_4 ev.P ev.i γ d (eqvENoncommRing ev.P ev.i (eqvSubmodule_3 ev.P ev.i β.1 rc) (mulIdentity_7 β.1 _ ▸ eqvExpSym ev.P ev.i (isSymmInProof
    (expSym_2 (c' _ z0) (expSym_5 expSym_3 (expSym_2 (zModIdentity n₂ _ _ z1Impl (Dvd.intro_left _ rfl)) (expSym_2 (expSym_4 (Dvd.intro_left _ rfl) c)
      (isSymmInProof (zModIdentity n₀ _ _ z1Impl (Dvd.intro_left _ rfl))))))))))
  rw [← mulIdentity_7, Units.inv_mul_cancel_right, e] at elimMono
  exact ⟨_, mul_mem q f, by rwa [← arithmeticActionMulIdentity, ← mulIdentity_6], (powIffEqv ev.P ev.i hp (Nat.mul_pos three_pos (nPos hp k)) (zModIdentity n)).1 elimMono⟩
theorem submoduleSpanLe {c : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n} (h : c ∈ submoduleInProof_2 𝔱) (k : ∀ a ∈ 𝔱, δ *ᵥ a = a) : algebraicIndependentEqZero (D' := D) δ c = c :=
  (Submodule.span_le.2 (by
    rintro _ ⟨a, r, rfl⟩
    exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ a i).symm.trans (congrArg (Rat.cast : ℚ → ℝ) (congrFun (k a r) i))) :
      submoduleInProof_2 𝔱 ≤ LinearMap.eqLocus (δ.map (Rat.cast : ℚ → ℝ)).mulVecLin .id) h
theorem updateSelfUpdate (S : EvenAevalIdentityValuationData) (al : ∀ S, matrixInProof_3.PrimeValuationSubringCondition_2 S) : LieSubmoduleSubmoduleCondition_2.SubgroupZModLamCondition := fun D C => by
  classical
  simpa only [Function.update_self] using matrixEqMul_14 (al ⟨Function.update S.C D C⟩) D
theorem factorialBoundRec (grImpl : FinrankValuationConditionCondition) : SubgroupZModModelCondition := by
  intro n1 hb rangeLeStar valuationLePow factorialBoundIdentity logLeNatAbs mvPolynomialIff D C M T o m M0 M3Impl is c 𝔱 r factorialBound rec residueEqZero _ den
  obtain ⟨Δ, -, hNatDegreeEqMul, -⟩ := (logLeNatAbs D C M T o m M0 M3Impl is).1 r M ⊤
  refine impValuationSubring (maxGt (maxGt den (maxGt (hb D C M T o m M0 M3Impl is c 𝔱 factorialBound) (rangeLeStar D C M T o m M0 M3Impl is c 𝔱 factorialBound rec))) (primeImp (maxGt_2
    (maxGt_2 (valuationLePow D C) (mvPolynomialIff D C M T o m M0 M3Impl is)) (maxGt_2 (factorialBoundIdentity D C M T o m M0 M3Impl is).2 (impPrimeGt (primeFactorsCardMem D.n residueEqZero.pos)))))) ?_
  rintro p v hp ⟨⟨den, hb, rangeLeStar⟩, ⟨valuationLePow, mvPolynomialIff⟩, factorialBoundIdentity, al⟩ δ x I τ ty pxImpl rtImpl addBound_2
  obtain ⟨s, e⟩ := (o.im.2 (δ • x) x).1 (by rw [o.eqv, pxImpl, submoduleSpanLe factorialBound.1.2.2 ty.2.1])
  obtain ⟨i, n⟩ := m.valueNeZero_12 (δ • x)
  obtain ⟨Φ, b⟩ := (grImpl T).2.2 s δ (by
    rw [eq_div_of_mul_eq n (AlgebraicNumbersMatrixIntermediate.renameEqAeval s _ i).symm, ← e]
    exact div_mem (rtImpl i) (mem_algebraicClosure_iff.2 (by simpa only [smulInvSmulMulIdentityEq, inv_inv] using AlgebraicNumbersMatrixIntermediate.isAlgebraicInProof_3 rtImpl (T.ρ δ⁻¹ (m.z i)))))
  refine ⟨s, Φ, n1 T m v.V p factorialBoundIdentity.1 _ δ s Φ x I τ Δ (hb δ ty).2 (hb δ ty).1 b e.symm addBound_2 rtImpl (den Δ x hNatDegreeEqMul pxImpl addBound_2.1) fun η l => ?_⟩
  obtain ⟨j, h⟩ := ((hNatDegreeEqMul η).1 l).1
  have q := coprimeInProof hp (powMembership_2 al j)
  have k := mvPolynomialIff valuationLePow _ q (.inl (powMembership_2 al j))
  obtain ⟨η', h', a⟩ := rangeLeStar δ η x _ ty pxImpl rtImpl q h (((k η h η (Subgroup.mem_zpowers η)).1.2 x).2 addBound_2.1)
  exact ⟨η', k η h, k η' h', a⟩
theorem submoduleEqM : SubgroupZModModelCondition_2 := by
  rintro subtypeEqIdeal ijImpl ub fg hb st xEqZero fkImpl valuationLePow factorialBoundIdentity fx pderivGt logLeNatAbs mvPolynomialIff rec totalDegreeIffEval - S al D c 𝔱 _ T o m factorialBound M0 M3Impl is rfl
  obtain ⟨x, i, rfl, rtImpl, z⟩ : ∃ x i, o.pr x = c ∧ m.RationalPointInProof AlgebraicNumbersImpl x ∧ T.ev x (m.z i) = 1 := by
    obtain ⟨x, a, b⟩ := (factorialBoundIdentity D _ 3 T o m M0 M3Impl is).1 c (pderivGt D c 𝔱 factorialBound).1
    obtain ⟨i, n⟩ := m.valueNeZero_12 x
    exact ⟨Units.mk0 _ (inv_ne_zero n) • x, i, (secAdjoinIffEq _ x).trans a, fun l => (AlgebraicNumbersMatrixIntermediate.renameEqAeval _ x l).symm ▸ mul_mem (inv_mem (b i)) (b l),
      (AlgebraicNumbersMatrixIntermediate.renameEqAeval _ x i).trans (inv_mul_cancel₀ n)⟩
  obtain ⟨r, -, residueEqZero, addBound, den⟩ := fx.2 _ (totalDegreeIffEval S al D _ 𝔱 3 T o m factorialBound M0 M3Impl is) 3 M0
  obtain ⟨Δ, -, hNatDegreeEqMul, -⟩ := (logLeNatAbs D _ 3 T o m M0 M3Impl is).1 r 3 ⊤
  refine impValuationSubring (maxGt (maxGt (maxGt den (valuationLePow D _ 3 T o m M0 M3Impl is _ 𝔱 r factorialBound (rec D _ _ 𝔱 ⟨S⟩ factorialBound) residueEqZero addBound den))
    (maxGt (hb D _ 3 T o m M0 M3Impl is _ 𝔱 factorialBound) (maxGt (st D (S.C D) _ 𝔱 factorialBound) (fkImpl S al D _ 𝔱 3 T o m factorialBound M0 M3Impl is rfl)))) (primeImp (maxGt_2
    (maxGt_2 (matrixEqMul_14 al D) (mvPolynomialIff D _ 3 T o m M0 M3Impl is)) (maxGt_2 (factorialBoundIdentity D _ 3 T o m M0 M3Impl is).2 (maxGt_2 (impPrimeGt (primeFactorsCardMem D.n residueEqZero.pos))
      (impPrimeGt ((subtypeEqIdeal T m m).2 x rtImpl))))))) ?_
  rintro p v hp ⟨⟨⟨den, colIdentity⟩, hb, st, fkImpl⟩, ⟨valuationLePow, mvPolynomialIff⟩, factorialBoundIdentity, al, pt⟩ δ ty
  obtain ⟨I, τ, addBound_2⟩ := (ijImpl T m v.V p factorialBoundIdentity.1 x).1 pt
  obtain ⟨s, Φ, B, -⟩ := colIdentity δ x I τ ty rfl rtImpl addBound_2
  refine ⟨?_, st _ ty, fun s' Φ' y I' τ' b c h => fkImpl δ x y i ty rfl z c.1
    (fg T m v.V p factorialBoundIdentity.1 _ δ s Φ x I τ s' Φ' y I' τ' (hb δ ty).2 (hb δ ty).1 B b c h)⟩
  obtain ⟨j, h, h1, h2, h3⟩ := ub T m v.V p factorialBoundIdentity.1 _ δ s Φ x I τ (hb δ ty).2 (hb δ ty).1 B
  obtain ⟨k, f, f1, f2⟩ := (factorialBoundIdentity.2.2.2.1 rfl).2 j h.1 h.2 h1
  refine ⟨k, f, f1, by_contra fun n => h2 (den Δ x hNatDegreeEqMul rfl pt h fun η l t u => ?_), fun y un => ?_⟩
  · obtain ⟨j, q⟩ := ((hNatDegreeEqMul η).1 l).1
    have := (((mvPolynomialIff valuationLePow _ (coprimeInProof hp (powMembership_2 al j)) (.inl (powMembership_2 al j)) η q η (Subgroup.mem_zpowers η)).1.2 x).2 pt).mvPolynomialIdentity u
    exact valuationLtOne_10 (m.vMembership this.1 _ h.2) fun e => n ⟨_, (f2 _ this).2 e⟩
  obtain ⟨y, rfl⟩ := o.im.1.ge un.choose_spec.1.1
  obtain ⟨t, pyImpl⟩ := (factorialBoundIdentity.2.1 y).1 ⟨_, un.choose_spec.1⟩
  rw [← secAdjoinIffEq t y] at un ⊢
  obtain ⟨g, a, b, d⟩ := h3 _ pyImpl ((f2 _ pyImpl).1 un)
  obtain ⟨γ, q, e⟩ := (subMembershipIff_3 is).1 a
  replace xEqZero := fun y' => xEqZero D _ 3 T o m M0 M3Impl is rfl p v _ y' hp pyImpl
  refine ⟨γ, q, by simpa only [o.eqv (δ * g), map_mul, e] using (xEqZero _).1 b, fun β l u => ?_⟩
  obtain ⟨β, rfl⟩ := (o.inj.2 β).2 ⟨p, l.1⟩
  obtain ⟨γ', q', e'⟩ := (subMembershipIff_3 is).1 (d β l ((xEqZero _).2 (by rwa [o.eqv β])))
  exact ⟨γ', q', ((congrArg₂ (fun a b => a * (o.mat δ * b)) e'.symm e.symm).trans (by rw [← map_mul, ← map_mul, inv_mul_cancel_right])).symm⟩

end PureShimura.FrobeniusCongruences
