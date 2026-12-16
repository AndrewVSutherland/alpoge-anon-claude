import P.PureShimuraBounds.AlgebraicPointConditions.Lift
import P.MixedShimuraVarieties.CutOutByForms.ModExistsDim
import P.MixedShimuraVarieties.CutOutByForms.PtrHp
import P.MixedShimuraVarieties.MixedShimuraBounds.LamCondition
import P.PureShimuraBounds.AlgebraicPointConditions.TrdegSubmoduleCondition
import P.MixedShimuraVarieties.DatumProducts.ProveClosedDistanceConstraints
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace MixedShimuraBounds.subringInProof_2
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MvPolynomial PureShimuraBounds.K PureShimuraBounds.U.polynomialInProof_3 Set R2Impl
open PureShimuraBounds (ContainsSpecialLinearImpl A submoduleCompletion casesZero mvPolynomialPolynomial ElimCardValuationSubringCondition MatrixCardCondition mvPowerSeries_3)
open SiegelOptimalBounds (Le E integralBoundEqMin)
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity)
open MixedSiegelBounds (MatrixAttributeFromColsData ZModTailDistSigData)

theorem constPrimrec (coeffEqSign : SubringAddSubmonoidCondition) {κ₁ κ₂ μ₁ μ₂ ν₁ ν₂ : Type} [Fintype κ₁] [Fintype κ₂] [Fintype μ₁] [Fintype μ₂] [Fintype ν₁] [Fintype ν₂] {j R : ℕ} (b : ContainsSpecialLinearImpl R)
    (l : j ≤ R) (c₁ : Fintype.card κ₁ ≤ R) (c₂ : Fintype.card κ₂ ≤ R) (m₁ : Fintype.card μ₁ ≤ R) (m₂ : Fintype.card μ₂ ≤ R)
    (n₁ : Fintype.card ν₁ ≤ R) (n₂ : Fintype.card ν₂ ≤ R) {C₁ : (μ₁ × μ₂ → ℂ) → Prop} {C₂ : (ν₁ × ν₂ → ℂ) → Prop}
    {G : Fin j → (ν₂ → ℂ) × (κ₂ → ℂ) → Prop} (d₁ : ElimCardValuationSubringCondition R C₁) (d₂ : ElimCardValuationSubringCondition R C₂) (g : ∀ i, ElimCardValuationSubringCondition R (G i)) (ι : κ₁ → μ₁) (π : Fin j → ν₁ → μ₁) :
    ElimCardValuationSubringCondition (A 45 R) fun p : ((Fin j → κ₁ × κ₂) → ℂ) × (ν₁ × ν₂ → ℂ) => C₂ p.2 ∧ ∃ (x : Fin j → μ₁ → ℂ) (v' : Fin j → μ₂ → ℂ) (v : Fin j → κ₂ → ℂ)
      (y : ν₂ → ℂ) (s : ℂ), ¬s = 0 ∧ (∀ i, C₁ (fun k => x i k.1 * v' i k.2) ∧ G i (y, v i)) ∧
        (∀ c, p.1 c = s * ∏ i, x i (ι (c i).1) * v i (c i).2) ∧ ∀ k, p.2 k = (∏ i, x i (π i k.1)) * y k.2 := by
  have := SubringEqvCondition.sAImpl coeffEqSign b
  have : mulIdentity (sAImpl b) j 0 := ⟨l⟩
  have : mulIdentity (sAImpl b) (Fintype.card κ₁) 0 := ⟨c₁⟩
  have : mulIdentity (sAImpl b) (Fintype.card κ₂) 0 := ⟨c₂⟩
  have : mulIdentity (sAImpl b) (Fintype.card μ₁) 0 := ⟨m₁⟩
  have : mulIdentity (sAImpl b) (Fintype.card μ₂) 0 := ⟨m₂⟩
  have : mulIdentity (sAImpl b) (Fintype.card ν₁) 0 := ⟨n₁⟩
  have : mulIdentity (sAImpl b) (Fintype.card ν₂) 0 := ⟨n₂⟩
  have := (logDet.subringLinearMap (s := sAImpl b) d₁).comp
  have := (logDet.subringLinearMap (s := sAImpl b) d₂).comp
  have := fun i => (logDet.subringLinearMap (s := sAImpl b) (g i)).comp
  exact aMembership_2 (sAImpl b) 45
def LinearMapRangeCondition : Prop := ∀ M, 0 < M → 3 ∣ M → ∀ (D E : Dt) j (e : Fin j × Fin D.n ≃ Fin E.n), PureShimuraBounds.U.submoduleInProof_12 e → ∀ p q,
  PureShimuraBounds.U.fromBlocksIdentity e q ∈ PureShimura.fixedFieldMemIcc (E.subMembership M) {PureShimuraBounds.U.fromBlocksIdentity e p} → ∀ i, q i ∈ PureShimura.fixedFieldMemIcc (D.subMembership M) {p i}
theorem cardBound_4 {g r M R : ℕ} (b : ContainsSpecialLinearImpl R) (l : g + r ≤ R) (m : M ≤ R) : Fintype.card (OptimalSubvarieties.elimAddCases g r M) ≤ E 1 R := integralBoundEqMin b (by
  have r' : ∀ {j}, Le j R r := Le.subInProof_2 (by omega)
  have g' : ∀ {j}, Le j R g := Le.subInProof_2 (by omega)
  refine Le.lamInProof_2 (b := (r * r + 1) * M ^ (g + g)) ?_ (((r'.mul r').add Le.ackBound).mul ((Le.subInProof_2 m).pow (g'.add g')))
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp))) (by simp))
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} {g r M R m n k : ℕ}
theorem factorialBoundIdentity (γ : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (m : ℕ) : ContainsSpecialLinearImpl (F^[m] R) := b.trans (powBoundInProof_28 (m := 0) γ (Nat.zero_le m) R)
theorem mulEqDiagonal {x : ℕ} (γ : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (m : ℕ) (h : Le 99 (F^[m] R) x) : x ≤ F^[m + 1] R := (integralBoundEqMin (factorialBoundIdentity γ b m) h).trans (ackBoundPowBound γ (factorialBoundIdentity γ b m) le_rfl)
theorem mulBoundInProof {x : ℕ} (γ : submoduleCompletion F) (n : ℕ) (h : x ≤ F^[m] R) (l : k ≤ 9 * n := by omega) : A k x ≤ F^[n + m] R :=
  (powBoundInProof_5 γ l x).trans ((γ.mono.iterate n h).trans_eq (Function.iterate_add_apply F n m R).symm)
theorem subMembershipBound {D : Dt} (d : m ∣ n) : D.subMembership n ≤ D.subMembership m :=
  Subgroup.closure_mono fun _ h => And.intro h.1 fun a c => (Int.natCast_dvd_natCast.2 d).trans (h.2 a c)
theorem subringInProof_214 (h : MixedSiegelBounds.subringInProof 9 g M) : MixedSiegelBounds.subringInProof 7 g M := ⟨h.1, (Nat.factorial_dvd_factorial (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by omega) _)).trans h.2⟩
theorem subringInProof_30 (h : MixedSiegelBounds.subringInProof 9 g M) : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (SiegelOptimalBounds.rBound 9 _))).trans h.2
theorem matrixContainsSpecialLinear (a : SubmoduleFrameSubalgebraEmbGraphData) (lm : SubringBaseCondition_2) (fa : ForAllDataIdealCondition F S) (h : MixedSiegelBounds.subringInProof 9 g M) (r : ℕ) (B : SubmoduleFinAttributeCandData g) : matrixInProof_25 B r M ((S.C B.D).θ M) ∧
    ∃ (𝒟 : OptimalSubvarieties.distLeAdd g r M ⊥) (ε : Fin 𝒟.n ≃ OptimalSubvarieties.elimAddCases g r M) (f : AddSubgroupDiffDifferentiableData S ⟨r, ⊥, 𝒟, B⟩), (∀ T i, 𝒟.θ T i = OptimalSubvarieties.co M T (ε i)) ∧
      ∀ Q R, ContainsSpecialLinearImpl Q → g + r ≤ Q → M ≤ Q → E 95 Q ≤ R → genSubgroupEquiv B R → repEqTop ⟨r, ⊥, 𝒟, B⟩ R ∧ addSubgroupLam f.aevalIdentity_2 (F R) := by
  have l := lm g M (subringInProof_214 h) r B _ _ _ ((S.C B.D).base M h.1 (subringInProof_30 h)).1
  obtain ⟨c, hMinpolyIdentityPar, valuationLtOne⟩ := l.subMembership.2.2.1
  obtain ⟨⟨hBaseInProof_4, minpolyIdentity⟩, -⟩ := a.b.conjInProof_5 _ r _ c hMinpolyIdentityPar valuationLtOne
  obtain ⟨𝒟, ε, d, q⟩ := MixedSiegelBounds.BaseSubalgebraCondition.matrixGt_7 a.l.extInProof_3 (a.b.extInProof_2 _ _ _ c hMinpolyIdentityPar valuationLtOne) minpolyIdentity
  obtain ⟨f, k⟩ := fa g M h ⟨r, ⊥, 𝒟, B⟩
  refine ⟨l, 𝒟, ε, f, q, fun Q R b u v w s => (and_iff_left_of_imp (k R)).2 ⟨⟨⟨(SiegelOptimalBounds.stepIffWIdentityLe 95 v).trans w, u.trans ((SiegelOptimalBounds.rBound 95 Q).trans w)⟩,
    ((Fintype.card_fin _).symm.trans (Fintype.card_congr ε)).trans_le ((SiegelOptimalBounds.up (cardBound_4 b u v)).trans w), fun i => (d i).trans_le (PureShimuraBounds.K.P.starIdentity s.1.1), bot_le⟩, s⟩⟩
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (fx : SiegelOptimalBounds.subgroupRingAut) (p1 : SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring) (coeffEqSign : SubringAddSubmonoidCondition) (colLeSpan : ContainsSpecialLinearCardCondition) (denIsIntegral : IsIntegralFactorialCondition) (detIdentity_2 : ContainsSpecialLinearNcardCondition) (finrankEqSubmodule : PureShimuraBounds.U.submoduleBinaryPolynomial) (sl : LinearMapRangeCondition) (bL : OptimalSubvarieties.matrixInProof_45.CharZeroGeneralTypeCondition)
  (lm : SubringBaseCondition_2) (pxImpl : MatrixSubmoduleCondition_12) (mapDomainEqDegree : MatrixUnivCondition) (x : MvPolynomialCarrier_2 F S) (fa : ForAllDataIdealCondition F S) (zp : SubringConditionCondition F S)
include a fx p1 coeffEqSign colLeSpan denIsIntegral detIdentity_2 finrankEqSubmodule sl bL lm pxImpl mapDomainEqDegree x fa zp
theorem pow {B : SubmoduleFinAttributeCandData g} (lv : MixedSiegelBounds.subringInProof 9 g M) {Q j : ℕ} (u : g + r ≤ Q) (v : M ≤ Q) (s : genSubgroupEquiv B Q) (l : j ≤ Q) : ∃ setInProof_3 hEqInProof_40,
    submoduleInProof_12 (B.X r) (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M)) (subMembershipSubalgebra M ⊥) (submoduleInProof_61 M ⊥) j ((g + r) ^ 2 + B.E.n) setInProof_3 hEqInProof_40 ∧ ∀ R ≤ Q, ∀ 𝒢, MatrixAttributeFromColsData R 𝒢 →
      NcardUnivCondition_2 (MvPolynomialSubgroupCondition_13.pXImpl j (B.X r)) (MvPolynomialSubgroupCondition_13.finrankEqSubmodule (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M))) setInProof_3 (F^[30] Q)
        (ZModTailDistSigData (MvPolynomialSubgroupCondition_13.pXImpl j (B.X r)) (MvPolynomialSubgroupCondition_13.finrankEqSubmodule (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M))) 𝒢 (0 : Fin 0 → ℂ)) := by
  have γ := x.grImpl.tosubmoduleCompletion
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] Q ≤ F^[n] Q := fun h => powBoundInProof_28 γ h Q
  have q1Impl : Q * Q + 65536 ≤ F^[1] Q := mulEqDiagonal γ b 0 (((Le.subInProof_2 le_rfl).mul (Le.subInProof_2 le_rfl)).add Le.ackBound)
  have q2Impl : g * j + r * j ≤ Q * Q := (add_mul _ _ _).ge.trans (Nat.mul_le_mul u l)
  obtain ⟨D', e, p, toNNRealInProof⟩ := finrankEqSubmodule B.D j
  obtain ⟨B', rfl, s'⟩ := x.ambientImpl_2 (g * j) D' (Q * Q) (by omega) (toNNRealInProof Q s.1 l)
  obtain ⟨M', d, natAbsInProof_2, v'⟩ : ∃ M', M ∣ M' ∧ MixedSiegelBounds.subringInProof 9 (g * j) M' ∧ M' ≤ F^[3] Q := ⟨_, dvd_mul_right M _, ⟨Nat.mul_pos lv.1 (Nat.factorial_pos _),
    dvd_mul_left _ _⟩, mulEqDiagonal γ b 2 ((Le.subInProof_2 (v.trans (up (m := 0) (by omega)))).mul (Le.subInProof_2 (ackBoundPowBound (m := 1) γ le_add_self (by omega))).primrecGtFactorial)⟩
  obtain ⟨h, -⟩ := matrixContainsSpecialLinear a lm fa lv r B
  obtain ⟨-, ptrInProof, ε₁, f₁, e₁, k₁⟩ := matrixContainsSpecialLinear a lm fa ⟨natAbsInProof_2.1, lv.2.trans d⟩ r B
  obtain ⟨h', 𝒟, ε, f, e₂, k₂⟩ := matrixContainsSpecialLinear a lm fa natAbsInProof_2 (r * j) B'
  have w : E 95 (F^[3] Q) ≤ F^[4] Q := ackBoundPowBound γ (factorialBoundIdentity γ b 3) le_rfl
  replace s' := matrixInProof_221 s' ((powBoundInProof_66 (m := 1) γ (by omega)).trans (up (n := 4) (by omega)))
  replace s := matrixInProof_221 s (up (m := 0) (n := 4) (by omega))
  obtain ⟨t₁, -, -, -, c₁⟩ := k₁ _ _ (factorialBoundIdentity γ b 3) (u.trans (up (m := 0) (by omega))) v' w s
  obtain ⟨t₂, n₂, -, -, c₂⟩ := k₂ _ _ (factorialBoundIdentity γ b 3) ((q2Impl.trans (le_self_add.trans q1Impl)).trans (up (by omega))) v' w s'
  have L : PureShimuraBounds.subringInProof M (F^[4] Q) := ⟨lv.1, subringInProof_30 lv, v.trans (up (m := 0) (by omega))⟩
  have L' : PureShimuraBounds.subringInProof M' (F^[4] Q) := ⟨natAbsInProof_2.1, subringInProof_30 natAbsInProof_2, v'.trans (up (by omega))⟩
  have powBoundInProof_12 : F (F^[4] Q) = F^[5] Q := (Function.iterate_succ_apply' F 4 Q).symm
  have G := fun i => x.nm.grImpl _ _ (inlGtInr e i) 0 M' M _ s'.1 s.1 L' L (fun a k => leTransPolynomial s.1.1 (by
    simp only [inlGtInr, Matrix.of_apply]; split_ifs <;> simp)) (fun _ => leTransPolynomial s.1.1 (mul_zero (0 : ℝ))) (submoduleIdentity_190 p i).1
  simp only [(submoduleIdentity_190 p _).2] at G
  have hOfRealEqDet := (x.nm.nm _ M _ s.1 L).r
  have r2 := (x.nm.nm _ M' _ s.1 L').r
  have addBound := (x.nm.nm _ M' _ s'.1 L').r
  rw [powBoundInProof_12] at c₁ c₂ n₂ G hOfRealEqDet r2 addBound
  obtain ⟨π, hπ⟩ := (bL g r j M').1
  obtain ⟨ι, hι⟩ := (bL g r j M).2 M' natAbsInProof_2.1 d
  have matrixInProof_58 := ((cardBound_4 b u v).trans (ackBoundPowBound (m := 0) γ b le_rfl)).trans (up (n := 5) (by omega))
  have matrixSubmodule_3 := l.trans (up (m := 0) (n := 5) (by omega))
  have traceEqZero : ∀ {n c}, n ≤ c → Fintype.card (Fin n) ≤ c := (Fintype.card_fin _).trans_le
  have submoduleInProof_8 : ∀ z ∈ MvPolynomialSubgroupCondition_13.pXImpl j (B.X r), fromBlocksIdentity e z ∈ B'.X (r * j) := fun z m => ⟨(hπ _ fun i => (m i trivial).1).1, (p.2.1 _).2 fun i => (m i trivial).2⟩
  have gp : ElimCardValuationSubringCondition (F^[10] Q) (MatrixCardCondition (MvPolynomialSubgroupCondition_13.pXImpl j (B.X r)) (MvPolynomialSubgroupCondition_13.finrankEqSubmodule (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M))) fun z => f.aevalIdentity_2.θ (fromBlocksIdentity e z)) := by
    refine PureShimuraBounds.K.P.eqvAddSubmonoid ((congrArg (ElimCardValuationSubringCondition _) (funext fun z => propext ⟨?_, ?_⟩)).mpr (constPrimrec coeffEqSign (factorialBoundIdentity γ b 5) matrixSubmodule_3 matrixInProof_58 (traceEqZero hOfRealEqDet) (traceEqZero (t₁.1.2.1.trans (up (by omega))))
      (traceEqZero r2) (traceEqZero (t₂.1.2.1.trans (up (by omega)))) (traceEqZero addBound) c₁ c₂ G (ε₁.symm ∘ ι) fun i => ε₁.symm ∘ π i ∘ ε)) (mulBoundInProof γ 5 le_rfl)
    · rintro ⟨z, m, t, t', t0, t1, rfl⟩
      refine ⟨⟨_, submoduleInProof_8 z m, t', t1, rfl⟩, fun i => ptrInProof.θ (z i).1, fun i => (S.C B.D).θ M' (z i).2, fun i => (S.C B.D).θ M (z i).2,
        t' • (S.C B'.D).θ M' (fromBlocksIdentity e z).2, t, t0, fun i => ⟨⟨z i, m i trivial, 1, one_ne_zero, (one_smul _ _).symm⟩, _, (submoduleInProof_8 z m).2, t', 1, t1,
          one_ne_zero, Prod.ext rfl ((congrArg _ (equivSymmApplyApplyGt (fun i => (z i).2) i).symm).trans (one_smul _ _).symm)⟩, fun c => ?_, fun k => ?_⟩
      · simp only [e₁, Function.comp, Equiv.apply_symm_apply, ← hι]; rfl
      · simp only [e₁, Function.comp, Equiv.apply_symm_apply, ← (hπ _ fun i => (m i trivial).1).2, ← e₂]
        exact mul_left_comm _ _ _
    rintro ⟨⟨z₀, m₀, finiteIndexInProof_14⟩, X, V', V, y, t, t0, o, oneMemPow, powBoundInProof⟩
    rw [funext powBoundInProof] at finiteIndexInProof_14
    obtain ⟨τ, mvPowerSeriesConstantCoeff_5, rfl⟩ := (residueIffSub (a := 𝒟.θ z₀.1) (b := (S.C B'.D).θ M' z₀.2) (x := fun k => ∏ i, X i (ε₁.symm (π i (ε k)))) (y := y) finiteIndexInProof_14 (f.model.ne z₀ m₀)).2
    choose T m₁ o₁ using fun i => (o i).1
    choose α α0 hα using fun i => (residueIffSub (a := ptrInProof.θ (T i).1) (b := (S.C B.D).θ M' (T i).2) (x := X i) (y := V' i) (o₁ i) (f₁.model.ne _ (m₁ i))).1
    choose Y m σ σ' hValueNonneg_29 σ1 q using fun i => (o i).2
    have matrixLog : ∀ z ∈ B'.D.X, ∀ i, (fun a => z (e (i, a))) ∈ B.D.X := fun z m => (p.2.1 _).1 ((zIdentity_28 z).symm ▸ m)
    choose β hValuePos_27 hβ using fun i => show IdealIndRenameBindData ((S.C B.D).θ M fun a => z₀.2 (e (i, a))) ((S.C B.D).θ M fun a => Y i (e (i, a))) from
      let ⟨γ, g, k⟩ := (((S.C B'.D).base M' L'.1 L'.2.1).1.sep _ m₀.2 _ (m i)).1 ⟨(σ i)⁻¹ * τ, mul_ne_zero (inv_ne_zero (hValueNonneg_29 i)) mvPowerSeriesConstantCoeff_5, by
        rw [mul_smul, eq_inv_smul_iff₀ (hValueNonneg_29 i)]; exact (congrArg Prod.fst (q i) :).symm⟩
      let ⟨δ, c, _, w, z⟩ := sl M L.1 L.2.1 _ _ j e p _ _ ⟨γ, subMembershipBound d g,
        _, (zIdentity_28 _).symm, (zIdentity_28 _).trans k⟩ i
      (((S.C B.D).base M L.1 L.2.1).1.sep _ (matrixLog _ m₀.2 i) _ (matrixLog _ (m i) i)).2 ⟨δ, c, w ▸ z⟩
    refine ⟨fun i => ((T i).1, fun a => z₀.2 (e (i, a))), fun i _ => ⟨(m₁ i).1, matrixLog _ m₀.2 i⟩, t * ∏ i, α i * (σ' i * β i), (∏ i, α i) * τ,
      mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (α0 i) (mul_ne_zero (σ1 i) (hValuePos_27 i))),
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => α0 i) mvPowerSeriesConstantCoeff_5, Prod.ext (funext fun c => (oneMemPow c).trans ?_) (funext fun k => (powBoundInProof k).trans ?_)⟩
    · show _ = _ * ∏ i, OptimalSubvarieties.co M (T i).1 (c i).1 * (S.C B.D).θ M (fun a => z₀.2 (e (i, a))) (c i).2
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      refine congrArg (t * ·) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hα, show V i = σ' i • (S.C B.D).θ M fun a => Y i (e (i, a)) from congrArg Prod.snd (q i), hβ, hι]
      simp only [e₁, Function.comp, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · show _ = _ * (𝒟.θ (OptimalSubvarieties.matrixInProof_45.fromBlocksIdentity j fun i => (T i).1) k.1 * (S.C B'.D).θ M' (PureShimuraBounds.U.fromBlocksIdentity e fun i a => z₀.2 (e (i, a))) k.2)
      rw [zIdentity_28, e₂, (hπ _ fun i => (m₁ i).1).2, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hα]
      exact congrArg (α i * ·) ((e₁ _ _).trans (congrArg _ (ε₁.apply_symm_apply _)))
  have eeImpl : ∀ z k, f.aevalIdentity_2.θ z k = intermediateFieldIdentity (OptimalSubvarieties.co M') ((S.C B'.D).θ M') z (ε k.1, k.2) := fun x i => congrArg (· * (S.C B'.D).θ M' x.2 i.2) (e₂ x.1 i.1)
  have ringHomEqMatrix : isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M') ((S.C B'.D).θ M')) = isHomogeneousIdentity f.aevalIdentity_2.θ :=
    (OptimalSubvarieties.matrixInProof_45.formsEqEvalIff (ε.prodCongr (.refl _)) eeImpl _).symm
  have n₁ : Fintype.card (Fin j → OptimalSubvarieties.elimAddCases g r M × Fin ((S.C B.D).r M)) ≤ F^[6] Q := mulEqDiagonal γ b 5 (by
    rw [Fintype.card_fun, Fintype.card_prod]; exact ((Le.subInProof_2 matrixInProof_58).mul (Le.subInProof_2 (traceEqZero hOfRealEqDet))).pow (Le.subInProof_2 (traceEqZero matrixSubmodule_3)))
  obtain ⟨𝒯, finsuppAntidiagIffDegree⟩ := h.mod
  obtain ⟨finiteSet, measurableGtMvPolynomial⟩ := MvPolynomialSubgroupCondition_13.xLePow_6 finsuppAntidiagIffDegree j
  obtain ⟨x1, x2Impl⟩ := pxImpl g r j B B' e p M _ _ _ _ _ d h h'
  refine ⟨_, _, x1, fun R lR 𝒢 i => ?_⟩
  have cl := (mapDomainEqDegree g r j B B' e p M _ _ _ _ _ d h h').1 _ (closedInProof_8 i)
  replace x2Impl := fun W => x2Impl _ W (closedInProof_8 i)
  obtain ⟨U, u1, primrecGtUnpair⟩ := matrixEqEval_2 (X := MvPolynomialSubgroupCondition_13.pXImpl j (B.X r)) (θ := MvPolynomialSubgroupCondition_13.finrankEqSubmodule (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M))) p1 i
    ((mulEqDiagonal γ b 0 (Le.pow Le.ackBound (Le.subInProof_2 lR))).trans (up (n := 10) (by omega)))
  rw [ringHomEqMatrix] at cl x2Impl
  have ratFuncEqTop : ∀ {κ} (v : κ → ℂ), IdealIndRenameBindData v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨𝒢', c, g1, ⟨K, existsNumberFieldFinrank, c', g2, continuousLinearMapInProof, subgroupInProof_2⟩, decayLog⟩ := indexDistinct_3 coeffEqSign (factorialBoundIdentity γ b 10) (n₁.trans (up (by omega))) (n₂.trans (up (by omega))) colLeSpan gp denIsIntegral detIdentity_2 u1 cl
    (fun w m => by
      obtain ⟨γ, a, δ, c, _, ⟨z, n, rfl⟩, o⟩ := id m
      obtain ⟨t, t0, o'⟩ := (h'.sep _ (submoduleInProof_8 z n.1) w (cl.elim fun _ u => (u.2.le m).1)).2 ⟨γ, a, δ, c, _, rfl, o⟩
      exact ⟨z, primrecGtUnpair ▸ n, t, t0, _root_.funext fun k => (eeImpl w k).trans ((congrFun o' (ε k.1, k.2)).trans
        (congrArg (t * ·) (eeImpl _ k).symm))⟩)
    fun z n => ⟨_, let ⟨γ, a, δ, c, _, w, o⟩ := (h'.sep _ (submoduleInProof_8 z n.1) _ (submoduleInProof_8 z n.1)).1 (ratFuncEqTop _); ⟨γ, a, δ, c, _, ⟨z, primrecGtUnpair.ge n, w.symm⟩, o⟩, rfl⟩
  have hPowEqMulBound_2 : A 20 (F^[10] Q) ≤ F^[13] Q := mulBoundInProof γ 3 le_rfl
  obtain ⟨ω, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩ := zp _ M' natAbsInProof_2 _ f _ (matrixCastNeZero t₂ ((up (n := 10) (by omega)).trans (PureShimuraBounds.AckLeAckLtAckRightTheory.rBound_3 20 _))) 1
    (PureShimuraBounds.K.P.starIdentity ((factorialBoundIdentity γ b 10).trans (PureShimuraBounds.AckLeAckLtAckRightTheory.rBound_3 20 _))) 𝒢' g1 c _ _ ⟨K, existsNumberFieldFinrank, c', g2, continuousLinearMapInProof, subgroupInProof_2⟩
  have hLogEqBy_63 : ∀ {j}, Le j (F^[14] Q) (A 19 (F^[10] Q)) := Le.subInProof_2 (mulBoundInProof γ 4 le_rfl)
  replace w1Impl : ω ≤ F^[15] Q := le_trans (by exact_mod_cast w1Impl) (mulEqDiagonal γ b 14 (((hLogEqBy_63.add hLogEqBy_63).add (Le.ackBound (a := 2))).pow (Le.subInProof_2 (powBoundInProof_66 γ hPowEqMulBound_2))))
  rw [decayLog] at x2Impl
  have constantCoeffEqAdd : {W | _} ⊆ totalDegreeIffEval e M '' {W | _} := fun W o => (x2Impl W o).imp fun _ v => ⟨v.1, v.2.symm⟩
  refine ⟨(w2Impl.image _).subset constantCoeffEqAdd, (((ncard_le_ncard constantCoeffEqAdd (w2Impl.image _)).trans (ncard_image_le w2Impl)).trans submoduleExpSym).trans (w1Impl.trans (up (by omega))), fun W o => ?_⟩
  obtain ⟨W', o', rfl⟩ := x2Impl W o
  have N : ∀ {j}, Le j (F^[15] Q) (Fintype.card f.aevalIdentity_2.κ) := Le.subInProof_2 (n₂.trans (up (by omega)))
  obtain ⟨Z, z1Impl, z2Impl⟩ := MixedSiegelBounds.A.univCard fx f.model o'.1 ((mulEqDiagonal γ b 5 ((Le.subInProof_2 n₂).add Le.ackBound)).trans (up (n := 15) (by omega))) (MixedSiegelBounds.A.MvPolynomialUnivCondition.mono (submoduleInProof_20 W' o').1 w1Impl)
  obtain ⟨ω', dg⟩ := existsDim_4 fx measurableGtMvPolynomial o.1
  refine MixedSiegelBounds.A.MvPolynomialUnivCondition.mono (isAlgebraicInProof_9 (V := {z ∈ MvPolynomialSubgroupCondition_13.pXImpl j (B.X r) | fromBlocksIdentity e z ∈ W'}) (W := totalDegreeIffEval e M W') coeffEqSign (factorialBoundIdentity γ b 16) (n₂.trans (up (by omega))) (n₁.trans (up (by omega))) colLeSpan
    (PureShimuraBounds.K.P.eqvAddSubmonoid (mulIdentityCard_3 (factorialBoundIdentity γ b 10) (n₁.trans (up (by omega))) (n₂.trans (up (by omega))) gp) (mulBoundInProof γ 6 le_rfl))
    ⟨Z, fun P m => admValuationBound (z1Impl P m) (mulEqDiagonal γ b 15 ((Le.subInProof_2 le_rfl).pow ((Le.pow Le.ackBound ((N.add Le.ackBound).mul (N.add Le.ackBound))).mul
      ((N.add Le.ackBound).pow Le.ackBound)))), Set.ext fun z => and_congr_right fun m => (Set.ext_iff.1 z2Impl _).trans (and_iff_right (submoduleInProof_8 z m))⟩
    (fun z m => ⟨z, fun i => ⟨m.1 i trivial, (h.sep _ (m.1 i trivial) _ (m.1 i trivial)).1 (ratFuncEqTop _)⟩, m.2⟩) (fun q m => ?_) dg) (mulBoundInProof γ 13 (mulBoundInProof γ 1 le_rfl))
  obtain ⟨z, m1, prodEqMul⟩ := id m
  exact ⟨z, ⟨fun i _ => (m1 i).1, prodEqMul⟩, PureShimuraBounds.U.MapBindKerTheory.evalIffAeval fun i => (h.sep _ (m1 i).1 _ ((o.2.1 m).1 i trivial)).2 (m1 i).2⟩

theorem rBound_27 (y : LieCanonicalHeightsAddBoundGraphData) (t : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (grpOverEqSpan : hImageDisjoint) : SubringContainsSpecialLinear_8 (mvPolynomialPolynomial (casesZero F)) S := fun g r M R B lv finiteTypeEqSpec s δ V cVImpl => by
  have γ := x.grImpl.tosubmoduleCompletion
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => powBoundInProof_28 γ h R
  have v := (SiegelOptimalBounds.rBound 95 M).trans finiteTypeEqSpec.1
  obtain ⟨h, 𝒟, ε, f, e, k⟩ := matrixContainsSpecialLinear a lm fa lv r B
  obtain ⟨-, n, -, -, c⟩ := k R _ b finiteTypeEqSpec.2 v (ackBoundPowBound (m := 0) γ b le_rfl) (matrixInProof_221 s (up (m := 0) (by omega)))
  rw [← Function.iterate_succ_apply' F] at n c
  have n' := (Fintype.card_congr (ε.prodCongr (.refl _))).ge.trans n
  obtain ⟨𝒯, finsuppAntidiagIffDegree⟩ := h.mod
  obtain ⟨ω, d⟩ := existsDim_4 fx finsuppAntidiagIffDegree (top a t l1 h)
  replace d := MixedSiegelBounds.A.MvPolynomialUnivCondition.mono (isAlgebraicInProof_9 coeffEqSign (factorialBoundIdentity γ b 3) (n'.trans (up (by omega))) (n'.trans (up (by omega))) colLeSpan (PureShimuraBounds.K.P.eqvAddSubmonoid (self coeffEqSign (factorialBoundIdentity γ b _) n' n
    (ε.prodCongr (.refl _)) (fun x i => congrArg (· * (S.C B.D).θ M x.2 i.2) (e x.1 i.1)) c) (mulBoundInProof γ 1 le_rfl)) ⟨∅, fun _ => False.elim,
      Set.ext fun _ => (and_iff_left fun _ => False.elim).symm⟩ Subset.rfl
    (fun q m => ⟨q, m, 1, one_ne_zero, (one_smul _ _).symm⟩) d) (mulBoundInProof γ 3 (mulBoundInProof γ 1 le_rfl))
  have b4Impl := (mulEqDiagonal γ b 0 (((Le.subInProof_2 finiteTypeEqSpec.2).pow (Le.ackBound (a := 2))).add (Le.subInProof_2 s.2.2.1.2.1.1))).trans (up (n := 3 + (1 + 3)) (by omega))
  have b2Impl := n'.trans (up (n := 3 + (1 + 3)) (by omega))
  have b1Impl := factorialBoundIdentity γ b (3 + (1 + 3))
  have b0Impl := up (m := 0) (n := 3 + (1 + 3)) (by omega)
  have pointSubmoduleLePow : F^[3 + (1 + 3)] R ≤ F^[7] (δ + R) := γ.mono.iterate 7 le_add_self
  generalize F^[3 + (1 + 3)] R = β at *
  have c1 : Monotone fun d => F^[30] (d + R) := fun _ _ l => γ.mono.iterate 30 (Nat.add_le_add_right l R)
  have am : ∀ k, Monotone (A k) := by unfold A; exact (ack_mono_right 6).iterate
  have pairIdentity : ∀ x, A 1 x ≤ A 3 (F^[30] (A 3 (x + β) + R) + x + β) := fun x => (monotoneIterateOfIdLeLtAckRightLe_2 (by decide) x).trans (am 3 (le_add_self.trans le_self_add))
  refine monoModel (traceIdentity_3 fx _ _ _ _ 𝒯 _ β _ finsuppAntidiagIffDegree (top a t l1 h) b1Impl b2Impl d (fun x z l => am 3 (Nat.add_le_add_right (Nat.add_le_add (c1 (am 3
    (Nat.add_le_add_right l β))) l) β)) pairIdentity (grpOverEqSpan _ _ _ _ 𝒯 _ _ β _ finsuppAntidiagIffDegree (modMvPolynomial a t l1 h) (submoduleInProof_305 a y t l1 h)
      (fun Z ⟨l, x, n, e⟩ => ⟨l, x, (((l1 g r B).2 l x).1 n).1, e⟩) b1Impl b2Impl c1 fun R' j l => ?_) δ V cVImpl) ?_
  · obtain ⟨S', s', k, k'⟩ := pow a fx p1 coeffEqSign colLeSpan denIsIntegral detIdentity_2 finrankEqSubmodule sl bL lm pxImpl mapDomainEqDegree x fa zp (Q := R' + R) lv (finiteTypeEqSpec.2.trans le_add_self) (v.trans le_add_self)
      (matrixInProof_221 s le_add_self) (l.trans le_self_add)
    exact ⟨S', s', ⟨k.sub, k.logLeFinrank, fun Y Z p i1Impl i2Impl T i3Impl i4Impl => (k.up Y Z p i1Impl i2Impl T i3Impl i4Impl).imp fun _ v =>
      ⟨v.1, v.2.trans (add_le_add (Nat.cast_le.2 b4Impl) le_rfl)⟩, k.low⟩, k' R' le_self_add⟩
  have f1 : ∀ x, β ≤ x → A 3 (F^[30] (A 3 (x + β) + R) + x + β) ≤ F^[35] x := fun x l => by
    have powBoundCastInjective := b1Impl.trans l
    have u : ∀ {j} m {z}, z ≤ x → Le j (F^[m] x) z := fun m _ h => Le.subInProof_2 (h.trans (powBoundInProof_28 (m := 0) γ (Nat.zero_le m) x))
    exact mulBoundInProof γ 1 (mulEqDiagonal γ powBoundCastInjective (30 + 3) (((Le.subInProof_2 ((γ.mono.iterate 30 (mulEqDiagonal γ powBoundCastInjective 2 ((Le.subInProof_2 (mulBoundInProof γ 1 (mulEqDiagonal γ powBoundCastInjective 0 ((u 0 le_rfl).add (u 0 l))))).add
      (u 2 (b0Impl.trans l))))).trans_eq (Function.iterate_add_apply F 30 3 x).symm)).add (u _ le_rfl)).add (u _ l)))
  generalize hf : (fun x => A 3 (F^[30] (A 3 (x + β) + R) + x + β)) = φ
  have f2 : ∀ n x, β ≤ x → φ^[n] x ≤ F^[35 * n] x := fun n => by
    induction n with
    | zero => exact fun _ _ => le_rfl
    | succ n ih => exact fun x l => (ih _ (hf ▸ l.trans ((PureShimuraBounds.AckLeAckLtAckRightTheory.rBound_3 1 x).trans (pairIdentity x)))).trans (((γ.mono.iterate _ (hf ▸ f1 x l))).trans_eq
        (Function.iterate_add_apply F (35 * n) 35 x).symm)
  have powBoundCastInjective : ContainsSpecialLinearImpl (δ + R) := b.trans le_add_self
  have z1Impl := mulEqDiagonal γ powBoundCastInjective 7 ((Le.subInProof_2 (le_self_add.trans (powBoundInProof_28 (m := 0) γ (Nat.zero_le 7) _))).add (Le.subInProof_2 pointSubmoduleLePow))
  have z2Impl := (mulEqDiagonal γ powBoundCastInjective 7 ((Le.subInProof_2 pointSubmoduleLePow).add (Le.subInProof_2 pointSubmoduleLePow))).trans (powBoundInProof_28 (n := 99) γ (by omega) _)
  refine (f2 _ _ le_add_self).trans (((γ.mono.iterate _ z1Impl).trans_eq (Function.iterate_add_apply F _ _ _).symm).trans ((powBoundInProof_28 γ
    (n := 99 * F^[99] (δ + R)) (by unfold ContainsSpecialLinearImpl at b1Impl; omega) _).trans_eq (congrFun (Function.iterate_mul F 99 _) _)))
omit a fx p1 coeffEqSign colLeSpan denIsIntegral detIdentity_2 finrankEqSubmodule sl bL lm pxImpl mapDomainEqDegree x fa zp
theorem singleIdentity_6 (ch : N.EqvSymCondition) (cn : PureShimura.AutomorphicForms.BasisAevalIdentityCondition) (lv : PureShimura.F.CanonicalHeightsImpl) (base : SubringBaseCondition) (evalGt : CharZeroFamCondition_2) (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) (S : EvenAevalIdentityValuationData) : LinearMapRangeCondition := fun _ m0 maxLeMaxRightMap D _ _ _ h p q =>
  ((PureShimuraBounds.U.MapBindKerTheory.modelIffSubMembership ch cn lv maxLeMaxRightMap base evalGt dq m0 (S.C D) h).2.2.2 p q).1
end MixedShimuraBounds.subringInProof_2
