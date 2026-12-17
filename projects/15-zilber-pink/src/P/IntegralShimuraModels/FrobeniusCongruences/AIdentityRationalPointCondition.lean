import P.IntegralShimuraModels.FrobeniusCongruences.Tower

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.Q
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.IntegralExpansions
open PureShimura.HeckeFrobenius.P hiding mvPolynomialInProof_3
open PureShimura.AdelicGaloisAction.ShimuraDatumOperations (mulIdentity_7 injectiveInProof_5)
open PureShimura.AdelicGaloisAction (PrimrecConstCondition isAlgebraicIff mapMatrixIdentity_8 expSym_3 isSymmInProof expSym_2 expSym_5 expSym_4 linExpSym matrixEqZero_4 subMembershipLePow)
open PureShimura.matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ContainsSpecialLinearImpl idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition MvPolynomialIsHomogeneousCondition_4 submoduleAddSubmonoid)
variable {D : Dt} {p d M N j e : ℕ} {v : valuationSubringInProof p} {V : ValuationSubring ℂ} {C : D.BaseBaseIsAlgebraicYData} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {g g' : T.G}
  {γ γ' : memPts D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ} {E : FlipCondition D.n ℂ} {c y y' : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n}
open PureShimura.matrixInProof_3 (HasDerivAtCondition ValuationSubringIdealCondition lamInProof IntermediateFieldIsAlgebraic)

theorem expSym_17 (l : subringInProof m A) (a : g ∈ m.Γ) (h : m.expSym V A x x') : m.expSym V A (g • x) (g • x') := ⟨h.1.smul a, h.2.1.smul a, fun f r => by
  simpa only [smulInvSmulMulIdentityEq, inv_inv] using h.2.2 _ ((P.mvPolynomialInProof_3 l).adjoinLeSubmodule V (inv_mem a) r)⟩
theorem arithmeticActionGtMul_4 (n : C.SrcTgtCoreConditionToRData σ y y' u) (h : γ ∈ D.subMembership 3) : C.SrcTgtCoreConditionToRData σ (arithmeticAction γ y) y' fun N => u N * γ⁻¹.1 := ((matrixEqZero_4 D (linExpSym C) σ y y' u n).2.2.1 γ h).2
theorem impMulDivCancel (h : MvPolynomialIsHomogeneousCondition_4 v C y) : submoduleAddSubmonoid v C N j y y := let ⟨i, c⟩ := h; ⟨i, c, c, fun _ _ _ => by simp⟩
theorem arithmeticActionIdentity (γ γ' : memPts D.n) (y) : arithmeticAction (γ * γ') y = arithmeticAction γ (arithmeticAction γ' y) := by rw [← arithmeticActionMulIdentity, ← arithmeticActionMulIdentity, ← arithmeticActionMulIdentity, ← mulIdentity_6, ← mulIdentity_7]; rfl
def KerIsOfFinAddOrderRangeKerData (C : D.BaseBaseIsAlgebraicYData) (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) (v : valuationSubringInProof p) : Prop := ∀ N j A, N.Coprime p → SubalgebraCondition_5 v o (3 * N) j A → m.Et v.V A →
  lamInProof v C (3 * N) j ∧ ∀ x x', submoduleAddSubmonoid v C (3 * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.expSym v.V A (t • x) (t' • x')
structure subringInProof_10 (C : D.BaseBaseIsAlgebraicYData) (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) (E : FlipCondition D.n ℂ) (v : valuationSubringInProof p) : Prop where
  is : Is o 1 C 3 m
  P : diagonalFMembership D E
  i : elimInProof_6 v E
  G : TwoFamGenSymData m v.V p
  p3Impl : 3 ∈ ActValidCondition D.n p
  mk' : intermediateFieldMatrix C o m v
  factorialBoundIdentity : KerIsOfFinAddOrderRangeKerData C o m v
  pt : ∀ x, MvPolynomialIsHomogeneousCondition_4 v C (o.pr x) ↔ ∃ t : ℂˣ, m.Pt v.V (t • x)
  logLeNatAbs : ∀ N j : ℕ, N.Coprime p → ∃ A, SubalgebraCondition_5 v o (3 * N) j A ∧ subringInProof m A ∧ (j = 0 → N ∈ ActValidCondition D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
    ∀ (d : ℕ) η A', d.Coprime p → DenEqvCondition D D d (o.mat η) → SubalgebraCondition_5 v o (3 * N * d ^ 2) j A' → A' ≤ cjImpl η A
theorem mulIdentity_304 (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (e2 : GaloisActionOnPoints.OfRealCondition) (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) (factorialBoundIdentity : ElimMvPolynomialCondition) (logLeNatAbs : SubmoduleCompletionCoprimeCondition) (mk : ExpSymCoprimeCondition) (is : Is o 1 C 3 m) :
    ∃ E, expAevalIdentity fun _ v => subringInProof_10 C o m E v := let ⟨E, P, h⟩ := continuousLinearMapProj epImpl e2 tendstoGtAtTop_2 D
  ⟨E, impMulPos (maxGt_2 (maxGt_2 (maxGt_2 h (impPrimeGt (primeFactorsCardMem D.n three_pos))) (factorialBoundIdentity D C 3 T o m three_pos dvd_rfl is).2)
    (maxGt_2 (logLeNatAbs D C 3 T o m three_pos dvd_rfl is).2.1 (mk D C 3 T o m three_pos dvd_rfl is))) fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d, e⟩ =>
      ⟨is, P, a, c.1, b, e, fun N j A r s t => (c.2.2.2.2 N j A r s t).imp_right And.left, c.2.1, d⟩⟩
def AIdentityRationalPointCondition (C : D.BaseBaseIsAlgebraicYData) (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) (x : T.X) (σ : ℂ ≃+* ℂ) : Prop := σ (C.ζ 3) = C.ζ 3 ∧
  (∃ u, C.SrcTgtCoreConditionToRData σ (o.pr x) (o.pr x) u) ∧ RationalPointAlgebraicNumbers_4 C o m x σ ∧ ∀ x' i, o.pr x' = o.pr x → T.ev x' (m.z i) = 1 → RationalPointAlgebraicNumbers_4 C o m x' σ
theorem aIdentity_5 (fkImpl : ContainsSpecialLinearExistsSingle) (traceEqZero : SubringExistsSingleCondition) (is : Is o 1 C 3 m) (r : m.RationalPointInProof AlgebraicNumbersImpl x) (cm : D.FiniteDimensionalStarCondition (o.pr x)) :
    (expAevalIdentity fun _ v => ∀ σ, IsAlgebraicCoeffCondition v.V 1 σ → AIdentityRationalPointCondition C o m x σ) ∧ FiniteDimensionalValuationSubring fun p v => ∀ σ, IsAlgebraicCoeffCondition v.V p σ → AIdentityRationalPointCondition C o m x σ := by
  obtain ⟨K, _, hGt_21, fx⟩ := evalEqZero_22 is r
  obtain ⟨K', _, fx'⟩ := traceEqZero D C _ 3 cm three_pos dvd_rfl
  have k : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K ⊔ K', σ a = a) → AIdentityRationalPointCondition C o m x σ := fun σ f => by
    have a := fx' σ fun a t => f a (le_sup_right (a := K) t)
    have b := fx σ fun a t => f a (le_sup_left (b := K') t)
    refine ⟨a.1, a.2.1, b x hGt_21, fun x' i q z => b x' fun l => ?_⟩
    obtain ⟨t, rfl⟩ := (o.im.2 _ _).1 q.symm
    have w := fun l => (m.z1Impl l t x).trans (congrArg (· * _) (pow_one _))
    exact (w l).symm.subst (motive := (· ∈ K)) (mul_mem (eq_inv_of_mul_eq_one_left ((w i).symm.trans z) ▸ inv_mem (hGt_21 i)) (hGt_21 l))
  exact ⟨impMulPos (fkImpl.1 _ inferInstance) fun _ _ _ f σ F => k σ (f σ (.inl F)),
    impValuationSubring (maxGt (primeImp (fkImpl.1 _ inferInstance)) (onePosMatrixGt _)) fun _ _ _ f σ F => k σ (f.1 σ (.inr ⟨f.2, F⟩))⟩
theorem aevalIdentity_150 (canonicalHeights_5 : AddSubgroupMatrixCondition_4) (ev : subringInProof_10 C o m E v) {s Φ I τ w A' z} (B : endInProof m v.V (p ^ e) s g Φ x I τ) (W : submoduleInProof_3 m v.V τ w) (F : IsAlgebraicCoeffCondition v.V (p ^ e) σ)
    (f : RationalPointAlgebraicNumbers_4 C o m x σ) (n₀ : ∃ u, C.SrcTgtCoreConditionToRData σ (o.pr x) (o.pr x) u) (rc : unpairPair v C (o.pr x) (p ^ e) (o.mat g) (3 * N) j) (k : N.Coprime p)
    (l : SubalgebraCondition_5 v o (3 * N) j A) (L : subringInProof m A) (etaleLam : m.Et v.V A) (le : A' ≤ A ⊓ cjImpl g A) (h : γ ∈ D.subMembership 3) (q : o.pr z = arithmeticAction γ y)
    (on : subringInProof_3 m v.V w A' z) (pt : m.Pt v.V (s • g • z)) (coeffIffRange : subringPadicAlgCl m v.V Φ A' z)
    (fr : ∀ f ∈ m.B v.V A, v.V.valuation (σ (T.ev z f) - T.ev z f ^ p ^ e) < 1) (n : C.SrcTgtCoreConditionToRData σ y y' u) : ∃ β ∈ D.subMembership 3,
      submoduleAddSubmonoid v C (3 * N) j (algebraicIndependentEqZero (isAlgebraicIff β.1 * o.mat g * isAlgebraicIff γ.1) y) y' ∧ ValuationAlgebraMapCondition v (3 * N) j (isAlgebraicIff β.1 * o.mat g * isAlgebraicIff γ.1) (isAlgebraicIff (u (3 * N * p ^ j))) := by
  obtain ⟨u₀, n₀⟩ := n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (nPos ev.G.1 k)) (pow_pos ev.G.1.pos j)
  have z1Impl := Nat.mul_pos three_pos z0
  obtain ⟨y₂, lamSubmodule, n₂, c⟩ := (linExpSym C).tot _ σ _ _ u₀ z1Impl (Dvd.intro _ rfl) n₀ _ (subMembershipMatMem z)
  obtain ⟨β, b, rfl, c'⟩ := existsSubMembershipY n₂ (q ▸ arithmeticActionGtMul_4 n h)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (gMemA_2 ev.P ev.i l) z x₂ lamSubmodule n₂ c
  obtain ⟨t, cg⟩ := canonicalHeights_5 T m v.V p ev.G e s g Φ x I τ σ Ψ A B F (mulPosThreePos_2 ev.P ev.i ev.G.1 ev.mk' f n₀ k l L.2.1 a) L etaleLam w A' z _ W le on
    pt coeffIffRange mv fr
  obtain ⟨b', r, r'⟩ := matIdentity_2 ev.is b
  refine ⟨β, b, ?_, ?_⟩
  · have := ((ev.factorialBoundIdentity N j A k l etaleLam).2 (b' • g • z) (b' • x₂)).2 ⟨t, s', by simpa only [T.mvPolynomialNeAeval] using expSym_17 L r cg⟩
    rwa [arithmeticActionIdentity_41 r' x₂, o.eqv, o.eqv, q, r', ← arithmeticActionMulIdentity, ← mulIdentity_6, ← mulIdentity_6] at this
  · have := eqvSubmodule_4 ev.P ev.i γ h (eqvENoncommRing ev.P ev.i (eqvSubmodule_3 ev.P ev.i β.1 (rc σ u₀ F n₀)) (mulIdentity_7 β.1 _ ▸ eqvExpSym ev.P ev.i (isSymmInProof
      (expSym_2 (c' _ z0) (expSym_5 expSym_3 (expSym_2 (zModIdentity n₂ _ _ z1Impl (Dvd.intro_left _ rfl)) (expSym_2 (expSym_4 (Dvd.intro_left _ rfl) c)
        (isSymmInProof (zModIdentity n₀ _ _ z1Impl (Dvd.intro_left _ rfl))))))))))
    rwa [← mulIdentity_7, Units.inv_mul_cancel_right] at this
theorem isAlgebraicInProof_147 {k : dualNumber} (r : m.RationalPointInProof k x) (f : T.R) : IsAlgebraic k (T.ev x f) :=
  IsIntegral.isAlgebraic ((SiegelModularVarieties.IntegralClosureBounds.isIntegralIffPolynomial (algebraMap k ℂ)).2 fun O h => m.xMemO (T.ev x : T.R →+* ℂ) O
    (m.powBoundInProof_5 (S := O.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ O))
      ((SiegelModularVarieties.IntegralClosureBounds.isIntegralIffPolynomial (algebraMap k ℂ)).1 ((mem_algebraicClosure_iff.1 c.2).tower_top k).isIntegral O h)) fun i => h ⟨_, r i⟩) (m.isIntegralInProof_2 f))
theorem valuationEqOne_20 (h : m.Pt V x) {i} (u : V.valuation (T.ev x (m.z i)) = 1) : ∃ t : ℂˣ, m.Pt V (t • x) ∧
    ∀ l, T.ev (t • x) (m.z l) = T.ev x (m.z l) / T.ev x (m.z i) :=
  ⟨(Units.mk0 (T.ev x (m.z i)) fun z => by simp [z] at u)⁻¹, motiveMulMem h (by simp [u]), fun l => (m.z1Impl l _ x).trans (by simp [div_eq_inv_mul])⟩
theorem formallyUnramifiedFiniteType (inj : ValuationSubringAevalCondition) (matrixMemSubgroup : SubmoduleValuationCondition) (aevalEqSubring : ValuationSubringCondition_5) (canonicalHeights_5 : AddSubgroupMatrixCondition_4) (ev : subringInProof_10 C o m E v) (r : m.RationalPointInProof AlgebraicNumbersImpl x) (pt : m.Pt v.V x)
    (fx : ∀ σ, IsAlgebraicCoeffCondition v.V 1 σ → AIdentityRationalPointCondition C o m x σ) (rc : unpairPair v C (o.pr x) 1 1 (3 * N) j) (k : N.Coprime p) (l : SubalgebraCondition_5 v o (3 * N) j A) (L : subringInProof m A)
    (etaleLam : m.Et v.V A) : ValuationSubringIdealCondition v C N j := by
  intro K σ y u rtImpl valuationLtOne_6 integrableGt n
  have F : IsAlgebraicCoeffCondition v.V 1 σ := fun a h al => by rw [pow_one]; exact valuationLtOne_6 a h (al.tower_top K)
  obtain ⟨I, τ, c⟩ := (inj T m v.V p ev.G _).1 pt
  obtain ⟨w, W⟩ := matrixMemSubgroup T m v.V p ev.G x I τ c
  obtain ⟨z, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
  obtain ⟨t, h⟩ := (ev.pt z).1 integrableGt
  obtain ⟨i, un⟩ := valuationEqOne_23 h
  obtain ⟨t', h', q⟩ := valuationEqOne_20 h un
  obtain ⟨g, a, on⟩ := aevalEqSubring T m v.V p ev.G w W.1 A L.1 _ h'
  obtain ⟨γ, b, b'⟩ := (subMembershipIff_3 ev.is).1 a
  have rk : m.RationalPointInProof K (g • t' • t • z) := fun l => by
    obtain ⟨_, ε, aevalIdentity_18, -⟩ := ev.is.aevalIdentity_18
    obtain ⟨s, aevalIdentity_18⟩ := aevalIdentity_18 (t • z)
    rw [← m.fMembership_2 l g a, T.algebraicNumbersIdentity, q, aevalIdentity_18, aevalIdentity_18, mul_div_mul_left _ _ fun z => by simp [aevalIdentity_18, z] at un, ← Finset.prod_div_distrib, adjoinIff, secAdjoinIffEq]
    exact prod_mem fun _ _ => rtImpl _ _
  obtain ⟨β, d, sp, elimMono⟩ := aevalIdentity_150 canonicalHeights_5 ev (algEquivRefl inj ev.G c r) W (by simpa using F) (fx σ F).2.2.1 (fx σ F).2.1 (by simpa using rc) k l L etaleLam
    (le_inf le_rfl fun _ h => by simpa using h) b (by rw [arithmeticActionIdentity_41 b', secAdjoinIffEq, secAdjoinIffEq]) on (by simpa using on.1)
    ⟨1, one_mem _, by simp, fun i => by simpa using m.topBound L.2.1 (m.lamMembership _ i)⟩
    (fun f h => by simpa using valuationLtOne_6 _ (vMembership_2 on.1.1 h) (isAlgebraicInProof_147 rk f)) n
  rw [map_one, mul_one, ← mulIdentity_7, ← Units.val_mul] at sp elimMono
  have := (powIffEqv ev.P ev.i ev.G.1 (Nat.mul_pos three_pos (nPos ev.G.1 k)) (zModIdentity n)).1 (eqvENoncommRing ev.P ev.i (eqvNoncommRing ev.P ev.i
    (eqvMemPts (((ev.factorialBoundIdentity N j A k l etaleLam).1 _ _ (impMulDivCancel integrableGt)).2 _ (mul_mem d b) (arithmeticActionMulIdentity (β * γ) _ ▸ sp)))) elimMono)
  exact ⟨(expSymIff_2 (zModIdentity n) (Nat.mul_pos three_pos (nPos ev.G.1 k)) (Dvd.intro_left _ rfl)).2 (isSymmInProof (expSym_13 k (eqvInProof_21
    (Dvd.intro_left _ rfl) this.1))), matrixEqOne_5 (n := D.n) ▸ (iffElimCondition ev.P ev.i).2 (((iffElimCondition ev.P ev.i).1 this.2).existsCharZeroIsAlgClosed.subringLinearMap (by noncomm_ring))⟩
theorem matrixEqMul_14 {S : EvenAevalIdentityValuationData} (al : matrixInProof_3.PrimeValuationSubringCondition_2 S) (D : Dt) :
    expAevalIdentity fun _ v => ∀ d α y, DenEqvCondition D D d α → MvPolynomialIsHomogeneousCondition_4 v (S.C D) y → MvPolynomialIsHomogeneousCondition_4 v (S.C D) (algebraicIndependentEqZero α y) :=
  (al D D).imp fun _ h => ⟨h.1, fun p a b V _ l => (h.2 p a b ⟨V, l⟩).2.1⟩
theorem detMatrixInj_4 (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (e2 : GaloisActionOnPoints.OfRealCondition) : SubgroupZModModelCondition_6 := by
  intro _ tendstoGtAtTop_2 detMatrix powDvdIdeal subtypeEqIdeal _ inj _ matrixMemSubgroup aevalEqSubring canonicalHeights_5 factorialBoundIdentity fkImpl traceEqZero pderivGt logLeNatAbs mk rec mvPolynomialIff valuationEqMinpoly S al D c 𝔱 factorialBound
  obtain ⟨T, o, m, is⟩ := towerImpl detMatrix (S.C D)
  obtain ⟨x, rfl, r⟩ := (factorialBoundIdentity D _ 3 T o m three_pos dvd_rfl is).1 c (pderivGt D c 𝔱 factorialBound).1
  obtain ⟨E, ev⟩ := mulIdentity_304 epImpl e2 tendstoGtAtTop_2 factorialBoundIdentity logLeNatAbs mk is
  have h := maxGt_2 (maxGt_2 ev (impPrimeGt ((subtypeEqIdeal T m m).2 x r))) (aIdentity_5 fkImpl traceEqZero is r (pderivGt D _ 𝔱 factorialBound).1).1
  obtain ⟨⟨r1, r2⟩, -⟩ := rec D (S.C D) _ 𝔱 ⟨S⟩ factorialBound
  refine ⟨impMulPos (maxGt_2 h r1) ?_, impValuationSubring (maxGt (maxGt r2 (valuationEqMinpoly S al D _ 𝔱 3 T o m factorialBound three_pos dvd_rfl is))
    (primeImp (maxGt_2 h (maxGt_2 (mvPolynomialIff D _ 3 T o m three_pos dvd_rfl is) (matrixEqMul_14 al D))))) ?_⟩
  · rintro p v hp ⟨⟨⟨ev, pt⟩, fx⟩, rc⟩ M a
    obtain ⟨A, l, L, ixImpl, -⟩ := ev.logLeNatAbs M 0 (coprimeInProof hp a)
    exact formallyUnramifiedFiniteType inj matrixMemSubgroup aevalEqSubring canonicalHeights_5 ev r pt fx (rc _ (subringCard_2 ev.p3Impl a)) (coprimeInProof hp a) l L (powDvdIdeal T m v.V p ev.G A L (ixImpl rfl a))
  rintro p v hp ⟨⟨rc, etaleLam⟩, ⟨⟨ev, pt⟩, fx⟩, mvPolynomialIff, valuationLePow⟩ M j k
  obtain ⟨A, l, L, -, le⟩ := ev.logLeNatAbs M j k
  have bAImpl := ev.factorialBoundIdentity M j A k l (etaleLam M j A k l)
  refine ⟨bAImpl.1, formallyUnramifiedFiniteType inj matrixMemSubgroup aevalEqSubring canonicalHeights_5 ev r pt fx (rc _ j ((coprimeInProof hp ev.p3Impl).mul_left k)).1 k l L (etaleLam M j A k l),
    fun d k' α y y' hk sp => ?_⟩
  obtain ⟨η, rfl⟩ := (o.inj.2 α).2 ⟨d, hk⟩
  obtain ⟨z, rfl⟩ := o.im.1.ge sp.choose_spec.1.1
  obtain ⟨z', rfl⟩ := o.im.1.ge sp.choose_spec.2.1.1
  have k2Impl := k.mul_left (k'.pow_left 2)
  obtain ⟨A', l', -⟩ := ev.logLeNatAbs _ j k2Impl
  obtain ⟨t, t', cg⟩ := ((ev.factorialBoundIdentity _ j A' k2Impl l' (etaleLam _ j A' k2Impl l')).2 z z').1 (mul_assoc 3 M _ ▸ sp)
  have iso := (mvPolynomialIff valuationLePow d k' (.inr fun N => etaleLam N 0) η hk η (Subgroup.mem_zpowers η)).1
  rw [← o.eqv, ← o.eqv]
  refine (bAImpl.2 _ _).2 ⟨t, t', T.mvPolynomialNeAeval η t z ▸ T.mvPolynomialNeAeval η t' z' ▸ ⟨(iso.2 _).2 cg.1, (iso.2 _).2 cg.2.1, fun f h => ?_⟩⟩
  simpa only [smulInvSmulMulIdentityEq, inv_inv] using cg.2.2 (T.ρ η⁻¹ f) (m.valuationBound_12.2 ⟨fun a q => by
    rw [← mulIdentity_26, show a * η⁻¹ = η⁻¹ * (η * a * η⁻¹) by group, mulIdentity_26,
      (m.valuationBound_12.1 h).1 (η * a * η⁻¹) (le d η A' k' hk ((mul_assoc 3 M _).symm ▸ l') q)],
    (m.valuationBound_12.1 ((iso.1 _).1 ((fIdentity_3 η f).symm ▸ cardLePow_5 bot_le h))).2⟩)
theorem sumBound_8 {w A'} (le : A' ≤ A) (h : subringInProof_3 m V w A' x) : subringInProof_3 m V w A x := ⟨h.1, fun f r => h.2 f (cardLePow_5 le r)⟩
theorem subringMembership_57 (aevalEqSubring : ValuationSubringCondition_5) (G : TwoFamGenSymData m V p) {w} (W : m.valuationInProof V w) (op : A ∈ T.Op) (pt : m.Pt V x) :
    ∃ g ∈ m.Γ, ∀ A' ∈ T.Op, ∃ η ∈ A, subringInProof_3 m V w A' ((η * g) • x) := by
  by_contra! h
  haveI := m.haveISubgroupOf op
  choose B b1Impl b2Impl using fun q : m.SubringAlgebraMapCondition A => h _ (inv_mem q.out.2)
  obtain ⟨g, a, on⟩ := aevalEqSubring T m V p G w W _ (m.haveIOfFiniteMem B b1Impl) x pt
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨g, a⟩⁻¹
  exact b2Impl (⟨g, a⟩⁻¹ : m.Γ) t.1.1 t.2 (by simpa [e] using sumBound_8 (inf_le_right.trans (iInf_le B _)) on)
theorem canonicalHeightsPderivGt (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (e2 : GaloisActionOnPoints.OfRealCondition) : SubgroupZModModelCondition_4 := by
  rintro _ tendstoGtAtTop_2 _ _ _ _ aevalEqSubring canonicalHeights_5 factorialBoundIdentity fkImpl traceEqZero pderivGt logLeNatAbs mk rec valuationEqMinpoly S al D c 𝔱 _ T o m factorialBound M0 M3Impl is rfl
  obtain ⟨x₀, rfl, r⟩ := (factorialBoundIdentity D _ 3 T o m M0 M3Impl is).1 c (pderivGt D c 𝔱 factorialBound).1
  obtain ⟨E, ev⟩ := mulIdentity_304 epImpl e2 tendstoGtAtTop_2 factorialBoundIdentity logLeNatAbs mk is
  refine impValuationSubring (maxGt (maxGt (rec D (S.C D) _ 𝔱 ⟨S⟩ factorialBound).1.2 (valuationEqMinpoly S al D _ 𝔱 3 T o m factorialBound M0 M3Impl is))
    (maxGt (primeImp ev) (aIdentity_5 fkImpl traceEqZero is r (pderivGt D _ 𝔱 factorialBound).1).2)) ?_
  rintro p v hp ⟨⟨rc, etaleLam⟩, ev, fx⟩ s δ Φ x I τ w y ty pxImpl z1Impl B W pt h
  have op := (T.up _ m.op.1).2.1 _ (mulAssocSubgroupMem m.op.1 δ)
  obtain ⟨g, a, k⟩ := subringMembership_57 aevalEqSubring ev.G W.1 op pt
  refine ⟨g, a, let ⟨η, b, on⟩ := k _ op; ⟨pt.smul a, fun f q l => by
    rw [← T.algebraicNumbersIdentity η, (m.valuationBound_12.1 q).1 η b, ← mul_smul]; exact on.2 f q l⟩, fun σ y' u F n M j c => ?_⟩
  obtain ⟨A, l, L, -⟩ := ev.logLeNatAbs M j c
  obtain ⟨η, b, on⟩ := k _ ((T.up _ L.1).2.1 _ (mulAssocSubgroupMem L.1 δ))
  have le : A ⊓ cjImpl δ A ≤ m.Γ ⊓ cjImpl δ m.Γ := inf_le_inf L.2.1 (Subgroup.comap_mono L.2.1)
  obtain ⟨p1, ε, e1, e2, e3Impl⟩ := h _ (mul_mem b.1 a) (sumBound_8 le on)
  obtain ⟨γ, d, d'⟩ := (subMembershipIff_3 is).1 (mul_mem b.1 a)
  obtain ⟨γ', f, f'⟩ := (subMembershipIff_3 is (g := δ * η * δ⁻¹)).1 b.2
  have F' : IsAlgebraicCoeffCondition v.V p σ := fun a h _ => F a h
  obtain ⟨β, q, sp, elimMono⟩ := aevalIdentity_150 (e := 1) canonicalHeights_5 ev (by simpa using B) W (by simpa using F') ((fx σ F').2.2.2 x _ pxImpl z1Impl) (pxImpl ▸ (fx σ F').2.1)
    (by simpa [pxImpl] using (rc _ j ((coprimeInProof hp ev.p3Impl).mul_left c)).2 _ ty) c l L (etaleLam M j A c l) le_rfl d (arithmeticActionIdentity_41 d' y) on p1
    ⟨ε, cardLePow_5 le e1, e2, fun i => cardLePow_5 le (e3Impl i)⟩ (fun f h => by simpa using F _ (vMembership_2 on.1.1 h)) n
  rw [show isAlgebraicIff β.1 * o.mat δ * isAlgebraicIff γ.1 = isAlgebraicIff (β * γ').1 * o.mat (δ * g) by
    rw [Units.val_mul, mulIdentity_7, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group] at sp elimMono
  exact ⟨_, mul_mem q f, by rwa [← arithmeticActionMulIdentity, ← mulIdentity_6], (powIffEqv ev.P ev.i hp (Nat.mul_pos three_pos (nPos hp c)) (zModIdentity n)).1 elimMono⟩

end PureShimura.HeckeFrobenius.Q
