import P.IntegralShimuraModels.FrobeniusCongruences.ElimEquivFin
import P.IntegralShimuraModels.FrobeniusCongruences.Subgroup
import P.IntegralShimuraModels.FrobeniusCongruences.FixedFieldMemIcc

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.FrobeniusCongruences
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.HeckeFrobenius PureShimura.HeckeFrobenius.Q
open PureShimura.AdelicGaloisAction.ShimuraDatumOperations (mulIdentity_7)
open PureShimura.AdelicGaloisAction (isAlgebraicIff expSym_3 isSymmInProof expSym_2 expSym_5 expSym_4 linExpSym)
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl algebraicIndependentEqZero)
open LieSubmoduleSubmoduleCondition_2 (submoduleInProof_44 modularFormInProof)
variable {D : Dt} {p M : ℕ} {γ : memPts D.n} {δ β : FlipCondition D.n ℚ}
theorem elimMvPolynomial_5 {ℱ : ℕ → ℕ} (S : EvenAevalIdentityValuationData) (cn : PureShimuraBounds.M.SubringSubmoduleCondition_3 ℱ) : PureShimuraBounds.M.MatSubmoduleCondition ℱ S := by
  classical
  intro D C M T o m R z₀ c 𝔱 elimInProof_5
  have is := z₀.is
  refine PureShimuraBounds.M.impValuationSubring (cn D c 𝔱 M R elimInProof_5 z₀.mvPolynomialInProof_3) fun p v _ h δ ty => ?_
  obtain ⟨a, S, n, k⟩ := h _ ty
  refine ⟨a, fun β b g l => ?_, S.preimage o.mat o.inj.1.injOn, (Finset.card_le_card_of_injOn o.mat
    (fun _ h => Finset.mem_preimage.1 h) o.inj.1.injOn).trans_lt (o.can.2 ▸ n), fun β b => ?_⟩
  · obtain ⟨γ, q, e⟩ := (subMembershipIff_3 is).1 l
    simp only [Set.mem_preimage, map_mul, e]; exact mulMemSubmodule_6 b q
  obtain ⟨t, t1, t2, γ, q, e⟩ := k _ b
  obtain ⟨t, rfl⟩ := (o.inj.2 t).2 ⟨p, t2.1⟩
  exact ⟨t, Finset.mem_preimage.2 t1, (subMembershipIff_3 is).2 ⟨γ, q, by rw [map_mul, e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩⟩
theorem elimEquivFin {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (e2 : GaloisActionOnPoints.OfRealCondition) (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) (pderivGt : matrixInProof_72) (en : PureShimuraBounds.M.IsAlgebraicSubringCondition_2 ℱ) (factorialBoundIdentity : PureShimuraBounds.M.ElimMvPolynomialCondition ℱ S) (fkImpl : PureShimuraBounds.M.ContainsSpecialLinearExistsSingle ℱ) (traceEqZero : PureShimuraBounds.M.SubringExistsSingleCondition ℱ S)
    (logLeNatAbs : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition ℱ S) (mk : PureShimuraBounds.M.ExpSymCoprimeCondition ℱ S) (rec : PureShimuraBounds.M.MeasurableSpaceMeasureCondition_2 ℱ S) (valuationEqMinpoly : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition ℱ S) : PureShimuraBounds.M.MatMatrixCondition (PureShimuraBounds.casesZero ℱ) S := by
  rintro D c 𝔱 _ T o m R elimInProof_5 z₀ rfl
  obtain ⟨M0, M3Impl, is, -⟩ := z₀.toLexIdentity
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  have factorialBound := elimInProof_5.2.1
  obtain ⟨x₀, rfl, xs⟩ := (factorialBoundIdentity D _ 3 T o m R z₀).1 c (pderivGt D c 𝔱 factorialBound).1 elimInProof_5.2.2.1
  have r := xs.totalDegreeEqAeval
  obtain ⟨E, ev⟩ := subringGt_15 equivFinInProof epImpl e2 tendstoGtAtTop_2 en factorialBoundIdentity logLeNatAbs mk z₀
  refine PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt (rec D (S.C D) _ 𝔱 R rfl elimInProof_5).1.2 (valuationEqMinpoly D _ 𝔱 3 T o m R elimInProof_5 z₀))
    (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.primeImp ev) (equivFinRationalPointGt equivFinInProof fkImpl traceEqZero z₀.up xs (pderivGt D _ 𝔱 factorialBound).1 (PureShimuraBounds.M.subringMonoMatrix elimInProof_5.2.2.1)).2)) ?_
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
theorem elimRec {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (grImpl : FinrankValuationConditionCondition) (n1 : submoduleMatrix) (al : PureShimuraBounds.M.PrimeValuationSubringCondition_2 ℱ S) (hb : PureShimuraBounds.M.MatSubmoduleCondition ℱ S) (rangeLeStar : PureShimuraBounds.M.NumberFieldSubmoduleCondition ℱ S) (factorialBoundIdentity : PureShimuraBounds.M.ElimMvPolynomialCondition ℱ S) (logLeNatAbs : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition ℱ S)
    (mvPolynomialIff : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition_2 ℱ S) : PureShimuraBounds.M.ValuationSubringPrimeCondition (PureShimuraBounds.casesZero ℱ) S := by
  intro D C M T o m R z₀ c 𝔱 r elimInProof_5 rec residueEqZero _ den
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  have := elimInProof_5.1.2.1.1
  have factorialBound := elimInProof_5.2.1
  obtain ⟨Δ, -, hNatDegreeEqMul, -⟩ := (logLeNatAbs D C M T o m R z₀).1 r M ⊤
  refine PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt den (PureShimuraBounds.M.maxGt (hb D C M T o m R z₀ c 𝔱 elimInProof_5) (rangeLeStar D C M T o m R z₀ c 𝔱 elimInProof_5 rec))) (PureShimuraBounds.M.primeImp (PureShimuraBounds.M.maxGt_2
    (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.matrixEqMul_14 al z₀.eq elimInProof_5.1) (mvPolynomialIff D C M T o m R z₀)) (PureShimuraBounds.M.maxGt_2 (factorialBoundIdentity D C M T o m R z₀).2 (PureShimuraBounds.M.impPrimeGt (PureShimuraBounds.M.primeFactorsCardMem equivFinInProof R D.n residueEqZero.pos)))))) ?_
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
theorem elimEquivFin_6 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (ijImpl : ValuationSubringAevalCondition) (ub : UniformBoundsImpl) (fg : MatrixIsUnitCondition_2) (xEqZero : ValuationSubringPrimeCondition_4) (pderivGt : matrixInProof_72) (al : PureShimuraBounds.M.PrimeValuationSubringCondition_2 ℱ S) (hb : PureShimuraBounds.M.MatSubmoduleCondition ℱ S) (st : PureShimuraBounds.M.AddSubgroupRowCondition ℱ S)
    (fkImpl : PureShimuraBounds.M.MatMatrixCondition ℱ S) (valuationLePow : PureShimuraBounds.M.ValuationSubringPrimeCondition ℱ S) (factorialBoundIdentity : PureShimuraBounds.M.ElimMvPolynomialCondition ℱ S) (fx : PureShimuraBounds.M.ContainsSpecialLinearExistsSingle ℱ) (logLeNatAbs : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition ℱ S) (mvPolynomialIff : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition_2 ℱ S) (rec : PureShimuraBounds.M.MeasurableSpaceMeasureCondition_2 ℱ S) (totalDegreeIffEval : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition_3 ℱ S) :
    PureShimuraBounds.M.QuotientSetoidCarrier (PureShimuraBounds.casesZero ℱ) S := by
  rintro D c 𝔱 _ T o m R elimInProof_5 z₀ rfl
  obtain ⟨M0, M3Impl, is, -, _⟩ := z₀.toLexIdentity
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  have factorialBound := elimInProof_5.2.1
  obtain ⟨x, i, rfl, xs, z⟩ : ∃ x i, o.pr x = c ∧ PureShimuraBounds.M.elimInProof_4 m (ℱ (ℱ R)) x ∧ T.ev x (m.z i) = 1 := by
    obtain ⟨x, a, b⟩ := (factorialBoundIdentity D _ 3 T o m R z₀).1 c (pderivGt D c 𝔱 factorialBound).1 elimInProof_5.2.2.1
    obtain ⟨i, n⟩ := m.valueNeZero_12 x
    exact ⟨Units.mk0 _ (inv_ne_zero n) • x, i, (secAdjoinIffEq _ x).trans a, .subringLinearMap fun l => (AlgebraicNumbersMatrixIntermediate.renameEqAeval _ x l).symm ▸
      equivFinInProof.addMemIsUnitNonsingInvIff (PureShimuraBounds.AckLeAckLtAckRightTheory.subringFderivIdentity (b.coeffGt i)) (b.coeffGt l), (AlgebraicNumbersMatrixIntermediate.renameEqAeval _ x i).trans (inv_mul_cancel₀ n)⟩
  have rtImpl := xs.totalDegreeEqAeval
  obtain ⟨r, -, residueEqZero, -, pderivGt, den⟩ := fx.ex (totalDegreeIffEval D _ 𝔱 3 T o m R elimInProof_5 z₀) (ℱ R)
  have := equivFinInProof.mono pderivGt
  obtain ⟨Δ, -, hNatDegreeEqMul, -⟩ := (logLeNatAbs D _ 3 T o m R z₀).1 r 3 ⊤
  refine PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt den (valuationLePow D _ 3 T o m (ℱ (ℱ (ℱ R))) z₀.up _ 𝔱 r elimInProof_5.up (rec D _ _ 𝔱 R rfl elimInProof_5).up residueEqZero (by omega) den.up))
    (PureShimuraBounds.M.maxGt (hb D _ 3 T o m R z₀ _ 𝔱 elimInProof_5) (PureShimuraBounds.M.maxGt (st D (S.C D) _ 𝔱 R rfl elimInProof_5) (fkImpl D _ 𝔱 3 T o m R elimInProof_5 z₀ rfl)))) (PureShimuraBounds.M.primeImp (PureShimuraBounds.M.maxGt_2
    (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.matrixEqMul_14 al rfl elimInProof_5.1) (mvPolynomialIff D _ 3 T o m R z₀)) (PureShimuraBounds.M.maxGt_2 (factorialBoundIdentity D _ 3 T o m R z₀).2 (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.impPrimeGt (PureShimuraBounds.M.primeFactorsCardMem equivFinInProof (ℱ (ℱ R)) D.n residueEqZero.pos))
      (PureShimuraBounds.M.impPrimeGt xs.mvPolynomialEqAeval)))))) ?_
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
namespace PureShimura.FrobeniusCongruences
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.IntegralExpansions.P PureShimura.HeckeFrobenius PureShimura.HeckeFrobenius.Q PureShimura.matrixInProof_3.TopAdjoinIUnionTheory
open PureShimura.AdelicGaloisAction hiding k
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl algebraicIndependentEqZero idealEqFinrank)
open LT.A (injectiveComapIdentity comapIdentityIdentity_3 fderivIdentityEvalEq)
variable {D : Dt} {c : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n} {δ : FlipCondition D.n ℚ}
theorem aIdentity_161 {ℱ : ℕ → ℕ} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) {R} (B : PureShimuraBounds.ContainsSpecialLinearImpl R) {a : ℂ} (h₀ : PureShimuraBounds.IsAlgebraicSubringCondition R a) : PureShimuraBounds.M.Bp (ℱ R) fun p v => a ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ,
    (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → v.V.valuation (a ^ p - a) < 1 → σ a = a := by
  have := equivFinInProof.subMemSubmodule B
  have h := PureShimuraBounds.M.rangeIffIsAlgebraic h₀
  refine PureShimuraBounds.M.impMulPos (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem_2 h₀) (PureShimuraBounds.M.ofFiniteProdPosGt fun b : {b : ℂ // PureShimuraBounds.IsAlgebraicSubringCondition R b} => PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem_2 (PureShimuraBounds.AckLeAckLtAckRightTheory.subringFderivIdentity (equivFinInProof.leSuccSubring b.2 h₀))))
    fun p v hp ⟨r, k⟩ => ⟨r, fun σ s l => ?_⟩
  have := Fact.mk hp
  have := isLocalRingIffValuation hp v.lt
  obtain ⟨n, q⟩ := (mem_bot_iff_intCast p (IsLocalRing.ResidueField v.V)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    (show IsLocalRing.residue v.V ⟨a, r⟩ ^ p = _ from sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (valuationEqOne_14 _).2 l)))
  have q : v.V.valuation (a - n) < 1 := (valuationEqOne_14 ((⟨a, r⟩ : v.V) - (n : v.V))).1 (by rw [map_sub, map_intCast, q, sub_self])
  have q' : v.V.valuation (σ (a - n)) < 1 := maximalIdealIff.2 ((maximalIdealIff.1 q).imp (fun z => by rw [z, map_zero]) fun z t =>
    z ((s _ (h.sub (isAlgebraic_int n)).inv).1 (map_inv₀ σ _ ▸ t)))
  have := v.V.valuation.map_sub_lt q' q
  rw [map_sub σ, map_intCast, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 ((maximalIdealIff.1 this).resolve_right fun z => z (k ⟨σ a, (PureShimuraBounds.K.ForAllDataInProof.denIsIntegral R a h₀).2.2.2.1 σ⟩))
theorem aIdentity_146 {ℱ : ℕ → ℕ} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) {R} (B : PureShimuraBounds.ContainsSpecialLinearImpl R) : PureShimuraBounds.M.BsImpl (ℱ R) fun _ v => ∀ σ : ℂ ≃+* ℂ,
    (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → ∀ a ∈ PureShimuraBounds.M.existsSingle_2 R, σ a = a :=
  PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.onePosMatrixGt R) (PureShimuraBounds.M.primeImp (PureShimuraBounds.M.ofFiniteProdPosGt fun a : {a : ℂ // PureShimuraBounds.IsAlgebraicSubringCondition R a} => aIdentity_161 equivFinInProof B a.2))) (fun _ _ _ ⟨s, h⟩ σ k =>
    PureShimuraBounds.M.zIdentity_38 fun a t => (h ⟨a, t⟩).2 σ k (s _ (PureShimuraBounds.M.withReducibleLeRfl t) (h ⟨a, t⟩).1)) (max_le (equivFinInProof.auxTerm R) le_rfl)
theorem elimEquivFin_3 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (fn : YUCondition) (matrixInProof_26 : CoreConditionSpanInsertCondition) (pderivGt : matrixInProof_72) (cn : PureShimuraBounds.M.SubringSubmoduleCondition_3 ℱ) (traceEqZero : PureShimuraBounds.M.SubringExistsSingleCondition ℱ S) : PureShimuraBounds.M.AddSubgroupRowCondition (PureShimuraBounds.casesZero ℱ) S := by
  intro D C c 𝔱 R e₀ elimInProof_5
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  have factorialBound := elimInProof_5.2.1
  have fx := traceEqZero.at e₀ elimInProof_5.1 PureShimuraBounds.M.subringInProof_30 (pderivGt D c 𝔱 factorialBound).1 elimInProof_5.2.2.1
  refine PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (cn D c 𝔱 3 R elimInProof_5 PureShimuraBounds.M.subringInProof_30) (aIdentity_146 equivFinInProof (show 65536 ≤ ℱ R by omega))) ?_
  rintro p v hp ⟨cn, fkImpl⟩ δ ty _ ⟨γ, a, γ', a', rfl⟩
  have h := (cn δ ty).1
  have b := (mulMemSubmodule_6 (mulMemSubmodule_6 h a).2 a').1
  refine ⟨(pow_one p).symm ▸ b.1, b.2.1, fun σ β y y' y'' u u'' s n n'' li => ?_⟩
  obtain ⟨u₀, n₀⟩ := (fx σ (fkImpl σ s)).2.1
  obtain ⟨u₁, w, n₁, -⟩ := (matrixEqZero_4 D (linExpSym C) σ _ _ u₀ n₀).1
  obtain ⟨u', w', -⟩ := (matrixEqZero_4 D (linExpSym C) σ _ _ u n).1
  have m₁ := arithmeticActionGtMul_4 n a
  have m₂ := arithmeticActionGtMul_4 n'' (inv_mem a')
  rw [← arithmeticActionMulIdentity, ← mulIdentity_6, ← mul_assoc, (invEqRightInvSubMembershipEq γ').1, one_mul, mulIdentity_6, arithmeticActionMulIdentity, inv_inv] at m₂
  obtain ⟨y₂, t, n₂, e⟩ := (linExpSym C).tot _ σ _ _ u₀ (Nat.mul_pos three_pos (pow_pos hp.pos 2)) (Dvd.intro _ rfl) n₀ _ (C.wf _ _ _ _ m₁).1
  obtain ⟨r, n₃, l, -⟩ := PureShimura.MBImpl.valuationStrictBound fn h.1 h.1 three_pos dvd_rfl w.c w.symm.c w.i (idealSpanIdentity_23 matrixInProof_26 factorialBound n₀ h.1.2.1 ty.2.1) n₂ m₂ e
    (by simpa using expSym_5 (C.wf _ _ _ _ m₂).2.2.1 (C.wf _ _ _ _ n₁).2.2.1)
  obtain ⟨γ₁, g₁, -, e₁⟩ := existsSubMembershipY m₁ n₂
  obtain ⟨γ₂, g₂, -, e₂⟩ := existsSubMembershipY n₃ m₂
  replace e₁ := mapMatrixEqMul e₁
  replace e₂ := mapMatrixEqMul e₂
  rw [idealSpanIff (zModIdentity n₂) (zModIdentity n₃)] at l
  rw [idealSpanIff (zModIdentity n) (zModIdentity n'')] at li
  simp only [mulEqSurjective, ofRealHomInProof] at e₁ e₂
  refine ⟨γ₁, g₁, γ₂, g₂, injectiveIdealSpan ?_⟩
  rw [← mul_one (idealSpan_2 β), ← w'.i, ← mul_assoc, ← li, idealSpanIdentity, idealSpanIdentity, idealSpanIdentity, idealSpanIdentity, ← mul_assoc (mvPolynomialIsHomogeneous_2 u''), e₂, mul_assoc, mul_assoc,
    mul_assoc, ← mul_assoc (mvPolynomialIsHomogeneous_2 r), l, e₁, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (idealSpan_2 (isAlgebraicIff γ⁻¹.1)), ← idealSpanIdentity, (invEqRightInvSubMembershipEq γ).1, idealSpanEqOne,
    one_mul, w'.i, mul_one]
end PureShimura.FrobeniusCongruences
namespace PureShimura.FrobeniusCongruences.addSubgroupLam
open Matrix PureShimura.GradedRingModels PureShimura.HeckeFrobenius PureShimura.L
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero DimFinrankCondition)
open AdelicGaloisAction (ExpSymMatrixCondition mvPolynomialIsHomogeneous_2 idealSpan_2 mulEqSurjective ofRealHomInProof mapMatrixEqMul submonoidDepCondition existsNumMatrix subalgebraIffIdeal idealSpanIff idealSpanIdentity idealSpanEqOne injectiveIdealSpan)
theorem existsSubmodule_8 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (fn : YUCondition) (ex : LieSubmoduleSubmoduleCondition_2.ValuationSubringPrimeCondition_2) (pderivGt : matrixInProof_72) (cn : PureShimuraBounds.M.SubringSubmoduleCondition_3 ℱ) (fkImpl : PureShimuraBounds.M.ContainsSpecialLinearExistsSingle ℱ) (traceEqZero : PureShimuraBounds.M.SubringExistsSingleCondition ℱ S) (nm : PureShimuraBounds.M.isLeftIsRight ℱ S) :
    PureShimuraBounds.M.NumberFieldSubmoduleCondition (PureShimuraBounds.casesZero ℱ) S := fun D C M T o m R z₀ c 𝔱 elimInProof_5 r => by
  obtain ⟨M0, M3Impl, is, _, -⟩ := z₀.toLexIdentity
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  have b := elimInProof_5.2.1
  have k := traceEqZero.at z₀.eq elimInProof_5.1 z₀.mvPolynomialInProof_3 (pderivGt D c 𝔱 b).1 elimInProof_5.2.2.1
  have fx : PureShimuraBounds.M.BsImpl (ℱ (ℱ R)) fun p v => ∀ σ, IsAlgebraicCoeffCondition v.V p σ → σ (C.ζ M) = C.ζ M ∧ ∀ a ∈ PureShimuraBounds.M.existsSingle_2 (ℱ R), σ a = a :=
    PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.onePosMatrixGt (ℱ R)) (PureShimuraBounds.M.impPrime (fkImpl.rangeIdentity_2 (ℱ R)))) fun _ _ _ h σ s =>
      ⟨h.2 σ (.inr ⟨h.1, s⟩) _ (PureShimuraBounds.M.withReducibleLeRfl (nm D C R z₀.eq elimInProof_5.1 M z₀.mvPolynomialInProof_3).ζ), h.2 σ (.inr ⟨h.1, s⟩)⟩
  refine PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt fx (PureShimuraBounds.M.impPrimeFactorialPosLt M)) (PureShimuraBounds.M.maxGt r.1.2 (cn D c 𝔱 M R elimInProof_5 z₀.mvPolynomialInProof_3)))
    fun p v hp ⟨⟨fx, factorialBound⟩, rc, hh⟩ δ η x d ty e aevalMemSubmodule co h pt => ?_
  obtain ⟨σ, s⟩ := ex p v.V hp v.lt
  obtain ⟨u, mu⟩ := (k σ (fx σ s).2).2.1
  obtain ⟨a, a'⟩ := C.ex M σ M0 M3Impl (fx σ s).1
  obtain ⟨z, w, toSubmoduleInProof_3, g⟩ := a _ (h.2.1.2 c b.1.1)
  obtain ⟨β, h', l, rfl⟩ := factorialBoundCut fn h mu toSubmoduleInProof_3
  obtain ⟨η', rfl⟩ := (o.inj.2 β).2 ⟨d, h'⟩
  have q := ((rc (M * d * d) 0 (((Nat.coprime_of_lt_prime M0.ne' factorialBound hp).symm.mul_left co).mul_left co)).2 _ ty σ u s mu).1
  rw [pow_zero, mul_one] at q
  have q := eqvE (eqvE (eqvInProof_25 q (addIff_2.1 h').2.2.2.2.1.choose_spec (addIff_2.1 h).2.2.2.2.2.choose_spec)
    (eqvInProof_30 h h' (zModIdentity mu) (zModIdentity toSubmoduleInProof_3) l M0)) (eqvInProof_9 g)
  obtain ⟨t, ht⟩ := aevalIdentity_18 (σ := σ) is (x := η • x) (x' := η' • x) (by rw [o.eqv, o.eqv, e]; exact a' _ _ _ toSubmoduleInProof_3 g)
  refine ⟨η', h', ?_, pt, t, fun i => ht i ▸ s _ (pt.1 i) ?_⟩
  · rw [map_mul, map_mul, matIdentity_3]
    exact ⟨powIdentityToSubring hp v co h' (addIff h) (hh _ ty).1.1 q, matrixEqOne_5 ▸ q, d, _, _, co, h, h', by rw [mul_assoc, mulEqOne_2 h, mul_one]⟩
  · have := m.isAlgebraicInProof_3 aevalMemSubmodule (T.ρ η⁻¹ (m.z i))
    rwa [← T.algebraicNumbersIdentity η, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this
end PureShimura.FrobeniusCongruences.addSubgroupLam
