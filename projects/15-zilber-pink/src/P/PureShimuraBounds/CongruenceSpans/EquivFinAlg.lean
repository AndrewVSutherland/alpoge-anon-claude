import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.PureShimuraBounds.CongruenceSpans.Szpiro

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MBImpl
open PureShimura.AdelicGaloisAction hiding k
open Matrix PureShimura.L PureShimura.AdelicGaloisAction.ShimuraDatumOperations PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.distLeAdd.T
open PureShimura.matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero ActValidCondition valuationSubringInProof MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition)
variable {T : subgroupInProof} {D D' : Dt} {o : SubgroupMatRangeMatData T D} {α : PrimrecConstCondition D'.n D.n ℚ} {C : D'.BaseBaseIsAlgebraicYData} {m : T.AlgebraicNumbersMatrixIntermediate} {x : T.X} {g g' : T.G} {γ γ' : memPts D'.n}
theorem leRflEquivFin {ℱ : ℕ → ℕ} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (sp : PureShimuraBounds.M.SubgroupSubmoduleCondition ℱ) : PureShimuraBounds.M.AlgSubfieldCondition (PureShimuraBounds.casesZero ℱ) := fun T m R h =>
  let ⟨π, s, _, _, _, _, k⟩ := sp T m R h
  PureShimuraBounds.M.impOnePos (k _ le_rfl).2 (fun _ _ hp _ a => ⟨hp, _, π, s, (k _ le_rfl).1, a.1⟩) (equivFinInProof.valuationBound 2)
theorem starIdentityReplace (S : EvenAevalIdentityValuationData) : PureShimuraBounds.M.ExistsSingleSubringCondition S := by
  rintro D C _ T o m R z₀ rfl σ y y' u N A z k p lv l c
  have is := z₀.is
  obtain ⟨b1Impl, b2Impl, -⟩ := mulIdentityAevalIdentity T D D o 1 C m z₀.sz.2.2.2.2 is
  have mk := z₀.dimEqDim
  obtain ⟨Φ, starIdentity_2, subringInProof_8, mv⟩ := mk σ y y' u z k (C.wf _ _ _ _ k).2.2.1
  replace mv := mv N A p fun g γ a b => (lv g).2 ⟨γ, a, b⟩
  have zzImpl : ∀ {x x'}, T.SubgroupEquivSubmoduleCondition σ Φ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => m.fMembership_2 i g (l.le a), subringInProof_8]
  have key : ∀ x x' v, C.SrcTgtCoreConditionToRData σ (mvPolynomialEqAeval (D' := D) o 1 x) (mvPolynomialEqAeval (D' := D) o 1 x') v → expSym (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) →
      T.SubgroupEquivSubmoduleCondition σ Φ A x x' := fun x x' v a b e => by
    obtain ⟨s, q⟩ := mv x x' v a (expSym_2 b (isSymmInProof c))
    simpa [unfoldEqInProof fun i => (zzImpl q i).trans (e i).symm] using q
  refine ⟨Φ, starIdentity_2, subringInProof_8, fun f r g a => fIdentity_2 fun x' => ?_, key⟩
  obtain ⟨_, v, n, e⟩ := totImpMem matrixEqZero_4 (T := linExpSym C) k (Nat.mul_pos three_pos p) (Dvd.intro _ rfl) _ (b2Impl x').1
  obtain ⟨x, rfl, -⟩ := b1Impl _ (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' v n e
  obtain ⟨γ, t, w⟩ := (is.subMembership _).1 (inv_mem a)
  have z1Impl : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [renameEqAeval, ← zzImpl q i]
  rw [← depIdentityEq (Units.map σ.symm.toMonoidHom s⁻¹) x] at n
  rw [key _ _ v n (expSym_2 e c) z1Impl _ (m.valuationBound_12.1 (l.adjoinLeSubmodule ⊤ a (fMemTop_3 r))).1, smulInvSmulMulIdentityEq, smulInvSmulMulIdentityEq]
  refine (key _ _ (fun N => γ.1 * (v N * γ⁻¹.1)) ?_ (expSym_16 γ.mul_inv (expSym_2 e c)) (fun i => by rw [mulIdentity_171 (inv_mem a), mulIdentity_171 (inv_mem a), z1Impl]) f r).symm
  rw [eqvMulIdentityEq w, eqvMulIdentityEq w, arithmeticActionMulIdentity, arithmeticActionMulIdentity]
  exact arithmeticActionGtMul ((matrixEqZero_4 _ (linExpSym C) _ _ _ _ n).2.2.1 γ t).2 t
end PureShimura.MBImpl
namespace PureShimura.MBImpl
open PureShimura.AdelicGaloisAction hiding k
open Matrix PureShimura.L PureShimura.AdelicGaloisAction.ShimuraDatumOperations PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.distLeAdd.T
open PureShimura.matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero ActValidCondition valuationSubringInProof MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition submoduleAddSubmonoid)
theorem equivFinDetMatrix {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (fr : RangeGenCondition) (ta : ForAllDataIsLocalRingCondition) (st : CharZeroIsAlgClosedCondition_4) (colIdentity : AlgRationalPointCondition) (primeInProof : ExistsSingleSubringCondition) (injectiveIdentity : ValuationSubringPrimeCondition_5)
    (detMatrix : PureShimuraBounds.M.SubgroupMvPolynomialCondition ℱ S) (sg : PureShimuraBounds.M.AlgSubfieldCondition ℱ) (selImpl : PureShimuraBounds.M.ValuationSubringTranscendental ℱ) (hk : PureShimuraBounds.M.SubsemiringDepMatrixCondition_3 ℱ S) : PureShimuraBounds.M.AlgSubfieldCondition_2 (PureShimuraBounds.casesZero ℱ) S := by
  classical
  intro D C R e₀ s₀
  have := equivFinInProof.subMemSubmodule s₀.1
  have := s₀.2.1.1
  obtain ⟨T, o, m, z₀⟩ := detMatrix.mapDomainEqDegree e₀ s₀ PureShimuraBounds.M.subringInProof_30
  have is := z₀.is
  obtain ⟨b1Impl, b2Impl, -, -, pointSubmoduleLePow⟩ := colIdentity T D D o 1 C m (hk1Impl D) is
  obtain ⟨ζ, matrixInProof_62, primeInProof⟩ := primeInProof T D D o 1 C m (hk1Impl D) is
  obtain ⟨c, cm, cs⟩ := (selImpl D R s₀).1
  obtain ⟨x₀, q, xs⟩ := (hk _ T D D o 1 3 m z₀.withLpEqStar).2 c cm cs
  obtain rfl : mvPolynomialEqAeval (D' := D) o 1 x₀ = c := q
  have r₀ := xs.totalDegreeEqAeval
  refine PureShimuraBounds.M.impOnePos (PureShimuraBounds.M.maxGt_3 (sg T m _ z₀.mvPolynomialIdentity_20) (PureShimuraBounds.M.maxGt_3 xs.mvPolynomialEqAeval (PureShimuraBounds.M.primeFactorsCardMem equivFinInProof R D.n three_pos))) ?_
  rintro p V hp - ⟨valuationLtOne, p₀, a3⟩ h y al it
  obtain ⟨s, us⟩ := injectiveIdentity D C _ p ⟨V, h⟩ cm hp
  obtain ⟨x, rfl, r, pxImpl⟩ : ∃ x, mvPolynomialEqAeval o 1 x = y ∧ m.RationalPointInProof AlgebraicNumbersImpl x ∧ m.Pt V x := by
    obtain ⟨x, rfl, r⟩ := b1Impl y al.1
    obtain ⟨t, a, b⟩ := existsRationalPointAlgebraicNumbers (r al) (((b2Impl x).2.2.2 p _).2 it).choose_spec
    exact ⟨_, depIdentityEq t x, b, a⟩
  refine ⟨insert ζ (s ∪ topEqLam C 3 (mvPolynomialEqAeval o 1 x) ∪ (Finset.univ.image (fun i => T.ev x (m.z i)) ∪ Finset.univ.image fun i => T.ev x₀ (m.z i))),
    fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  obtain ⟨u, k, -⟩ := existsExpSym_3 auImpl three_pos dvd_rfl al fun a t => f a (by simp [t])
  refine ⟨u, k, fun j => ?_⟩
  have q3Impl := subringCard_2 a3 (powMembership_2 q j)
  have hSubmonoidIdentity := subringCard_2 a3 q3Impl
  obtain ⟨A, lv, l, ixImpl⟩ := pointSubmoduleLePow _ q3Impl.1 (Dvd.intro _ rfl)
  have etaleLam := ta T m V p valuationLtOne A l (ixImpl p hp q3Impl)
  obtain ⟨u₀, k₀, c₀⟩ := (us _ hSubmonoidIdentity).2 σ i fun a t => f a (by simp [t])
  replace c₀ := c₀ 1
  rw [pow_one] at c₀
  obtain ⟨Φ, starIdentity_2, subringInProof_8, co, mv⟩ := primeInProof σ _ _ u₀ _ A (f ζ (by simp) matrixInProof_62) k₀ q3Impl.1 lv l c₀
  obtain ⟨_, w, k', c'⟩ := (linExpSym C).tot _ σ _ _ u₀ hSubmonoidIdentity.1 (Dvd.intro _ rfl) k₀ _ al.1
  obtain ⟨β, b, rfl, e⟩ := existsSubMembershipY k k'
  obtain ⟨g, hg⟩ := (colIdentity T D D o 1 C m (hk1Impl D) is).2.2.1 _ _ (existsRatLogSubsemiringDep b).choose_spec
  have a := (is.subMembership g).2 ⟨β, b, hg⟩
  have m1 := mv x (g • x) w (vMembership_4 hg x ▸ k') (expSym_2 c' c₀) fun i => (mulIdentity_171 a i).trans (f _ (by simp) (isAlgebraicInProof_3 r _)).symm
  have := zModEqOne (matSubMembership lv hg ((fr T m V p valuationLtOne A).1 l.op l.le etaleLam g a x ⟨pxImpl.smul a, pxImpl, fun b t => by
    have := Valuation.map_sub_lt _ (i _ (isAlgebraicInProof_3 r b) (vMembership_2 pxImpl.1 t)) ((st T m V p valuationLtOne A σ Φ x₀ l etaleLam starIdentity_2 i subringInProof_8 co p₀ r₀
      (mv x₀ x₀ u₀ k₀ c₀ fun i => (f _ (by simp) (isAlgebraicInProof_3 r₀ _)).symm) b t).2.2 _ (pxImpl.smul a))
    rwa [map_sub (T.ev _), m1 b (m.valuationBound_12.1 t).1, sub_sub_sub_cancel_left] at this⟩))
  have hPowEqDvd : Q ^ j ∣ 3 * (3 * Q ^ j) := (Dvd.intro_left _ rfl).mul_left 3
  exact (expSymIff_2 (zModIdentity k) hSubmonoidIdentity.1 hPowEqDvd).2 (expSym_15 (expSym_4 (Dvd.intro_left _ rfl) this) (expSym_4 hPowEqDvd (expSym_2 (isSymmInProof (e _ hSubmonoidIdentity.1)) (expSym_2 c' c₀))))
theorem equivFinMulPos {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (finsuppAntidiagIffDegree : IsAlgClosedCharZeroCondition_3) (sp : PureShimuraBounds.M.PolynomialValuationCondition ℱ S) : PureShimuraBounds.M.SubfieldExistsSingleCondition (PureShimuraBounds.casesZero ℱ) S := by
  classical
  intro D C R e₀ s₀
  have := equivFinInProof.subMemSubmodule s₀.1
  obtain ⟨q, _, q0, sp⟩ := sp D C R e₀ s₀
  have q3Impl := Nat.mul_pos three_pos q0
  have := equivFinInProof.mul (ℱ R) (a := 3) (c := q)
  refine ⟨3 * q, by omega, q3Impl, PureShimuraBounds.M.impOnePos sp fun p V hp _ sp h s y un => by_contra fun subringInProof_24 => ?_⟩
  obtain ⟨k, _, hk⟩ := detIdentity_2 (insert (C.ζ 3) s)
  obtain ⟨π, mulIdentity_5, p0, p1, hπ⟩ := valuationIdentity_2 hp V h k
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  have al : ∀ y a, AlgImpl C y → polynomialInProof_4 (p := p) ⟨V, h⟩ C y a → IsAlgebraic ℚ a := fun y a u ⟨i, _, _, A, _, e⟩ =>
    mem_algebraicClosure_iff.1 (e ▸ prod_mem fun j _ => mem_algebraicClosure_iff.2 (u.2 j i))
  have key : ∀ n y a, subfieldInProof_2 V C (3 * q) (insert (C.ζ 3) s) y → ¬ MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ C y → polynomialInProof_4 (p := p) ⟨V, h⟩ C y a →
      V.valuation a ≤ V.valuation π ^ 2 ^ n := fun n => by
    induction n with
    | zero =>
      intro y a u subringInProof_24 dp
      have a1 := al y a u.1 dp
      obtain ⟨i, n, w, A, hA, rfl⟩ := dp
      have lt := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (prod_mem fun j (_ : j ∈ A) => w j)) fun e => subringInProof_24 ⟨i, u.1.1, n, w, A, hA,
        (Finset.prod_eq_one_iff_of_le_one fun j _ => (V.valuation_le_one_iff _).2 (w j)).1 ((map_prod _ _ _).symm.trans e)⟩
      by_contra! c
      obtain ⟨σ, f, j, ne⟩ := SiegelModularVarieties.hPowIdentity_8.existsMvPolynomialTotalDegree k (SiegelModularVarieties.hPowIdentity_8.invMemNonunitsIff SiegelModularVarieties.F.cardinalInProof) V hp.ne_zero h a1 fun b m e => by
        obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
        rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
        rw [← e, e', ← zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ z p1] at c
        simp at c; omega
      obtain ⟨w, m, -⟩ := u.2 σ j ((hk σ).1 f)
      exact ne ((map_prod σ _ _).trans (Finset.prod_congr rfl fun l _ => mapDivExpSymEq three_pos dvd_rfl ((hk σ).1 f _
        (Finset.mem_insert_self _ _) (C.base 3 three_pos dvd_rfl).2) m (C.wf _ _ _ _ m).2.2.1 l i))
    | succ n ih =>
      intro y a u subringInProof_24 dp
      obtain ⟨α, b, k, dbImpl, le, bkImpl⟩ := sp h y u.1.1 a dp
      have d : 3 * q ^ 2 ∣ (3 * q) ^ 2 := ⟨3, by ring⟩
      rw [pow_succ, pow_mul]
      exact le.trans (pow_le_pow_left₀ zero_le (ih _ b (subfieldInProof_23 auImpl finsuppAntidiagIffDegree k q3Impl (Finset.mem_insert_self _ _) u fun σ w _ m c =>
        (expSymIff_2 (zModIdentity m) (pow_pos q3Impl 2) d).2 (expSym_4 d (c 2))) (mt bkImpl subringInProof_24) dbImpl) 2)
  obtain ⟨j, n, w⟩ := existsNeIffValuationBound V.valuation.toMonoidWithZeroHom ((C.base 3 three_pos dvd_rfl).1.model.ne y un.1.1)
  obtain ⟨A, hA, ne⟩ := (C.base 3 three_pos dvd_rfl).1.model.aevalIdentity_3 y un.1.1
  have dp : polynomialInProof_4 (p := p) ⟨V, h⟩ C y _ := ⟨j, n, fun l => (V.valuation_le_one_iff _).1 (w l), A, hA, rfl⟩
  obtain ⟨e, l⟩ := valuationBound_14 hp V h (al _ _ un.1 dp) (SiegelModularVarieties.hPowIdentity_8.isAlgebraicInProof k mulIdentity_5) (Finset.prod_ne_zero_iff.2 fun i t =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 ne i t) n) p1
  exact l.not_ge ((key e y _ (matrixBound_15 (Finset.subset_insert _ _) un) subringInProof_24 dp).trans
    (pow_le_pow_of_le_one zero_le p1.le Nat.lt_two_pow_self.le))
end PureShimura.MBImpl
namespace PureShimura.MBImpl
open PureShimura.AdelicGaloisAction hiding k
open Matrix PureShimura.L PureShimura.AdelicGaloisAction.ShimuraDatumOperations PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.distLeAdd.T PureShimura.IntegralExpansions
open PureShimura.matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero ActValidCondition valuationSubringInProof MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition submoduleAddSubmonoid lamInProof IntermediateFieldIsAlgebraic)
variable {T : subgroupInProof} {D D' E : Dt} {o : SubgroupMatRangeMatData T D} {m m' : T.AlgebraicNumbersMatrixIntermediate} {x x' : T.X} {g : T.G} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {d M p : ℕ}
theorem equivFinAlg {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : F.LieClosureCondition) (natDegreeEqQ : SubMembershipArithmeticAction_3) (fr : RangeGenCondition) (ta : ForAllDataIsLocalRingCondition) (bv : SubgroupRationalPointCondition) (h2 : SubgroupSubsemiringDepCondition) (colIdentity : AlgRationalPointCondition)
    (b2Impl : ValuationSubringExpSymCondition) (finsuppAntidiagIffDegree : IsAlgClosedCharZeroCondition_3) (injectiveIdentity : ValuationSubringPrimeCondition_5) (detMatrix : PureShimuraBounds.M.MatrixMatrixCondition_3 ℱ S) (d1 : PureShimuraBounds.M.SubgroupMvPolynomialCondition ℱ S) (sg : PureShimuraBounds.M.AlgSubfieldCondition ℱ) (valuationEqOne_8 : PureShimuraBounds.M.AlgSubfieldCondition_2 ℱ S) (dl : PureShimuraBounds.M.SubfieldExistsSingleCondition ℱ S) : PureShimuraBounds.M.PrimeValuationSubringCondition_2 (PureShimuraBounds.casesZero ℱ) S := by
  classical
  intro D D' R s₀ s₁
  have := equivFinInProof.subMemSubmodule s₀.1
  have := s₀.2.1.1
  have valuationLePow : ∀ D D' : Dt, PureShimuraBounds.mvPowerSeries_3 D R → PureShimuraBounds.mvPowerSeries_3 D' R → PureShimuraBounds.Ab (ℱ (ℱ R)) fun p V => ∀ h d α y, DenEqvCondition D D' d α → AlgImpl (S.C D) y → MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ (S.C D) y →
      MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ (S.C D') (algebraicIndependentEqZero α y) := fun D D' s₀ s₁ => by
    have := s₀.2.1.1
    obtain ⟨Q, _, q, k⟩ := dl D' _ R rfl s₁
    refine PureShimuraBounds.M.impOnePos (PureShimuraBounds.M.maxGt_3 (valuationEqOne_8 D _ R rfl s₀) (PureShimuraBounds.M.maxGt_3 k (PureShimuraBounds.M.primeFactorsCardMem equivFinInProof (ℱ R) D.n q))) fun p V _ _ ⟨a, b, c⟩ h d α y e al it => ?_
    obtain ⟨s, u⟩ := a h y al it
    have p3Impl := Nat.mul_pos three_pos (pow_pos e.1 2)
    refine b h (insert ((S.C D').ζ 3) (s ∪ topEqLam (S.C D) (3 * d ^ 2) y)) _ (subfieldInProof_23 auImpl finsuppAntidiagIffDegree e q (Finset.mem_insert_self _ _)
      (matrixBound_15 (fun a t => by simp [t]) (u Q c)) fun σ w f n _ => ?_)
    obtain ⟨w', n', c'⟩ := existsExpSym_3 auImpl p3Impl (Dvd.intro _ rfl) al fun a t => f a (by simp [t])
    exact expSym_2 (finsuppEqS natDegreeEqQ n' n p3Impl) c'
  have lv : ∀ {T D D' o α C m}, (∃ d, DenEqvCondition D D' d α) → Is (T := T) (D := D) (D' := D') o α C 3 m → ∀ {p} (v : valuationSubringInProof p) {N}, TwoFamGenSymData m v.V p →
      N ∈ ActValidCondition D'.n p → 3 ∣ N → ∃ A, MatrixZModCondition o α N A ∧ m.subringInProof A ∧ m.Et v.V A ∧ ∀ x x', submoduleAddSubmonoid v C N 0 (mvPolynomialEqAeval o α x) (mvPolynomialEqAeval o α x') ↔
        ∃ s s' : ℂˣ, m.expSym v.V A (s • x) (s' • x') := fun h is p v N valuationLtOne al t =>
    let ⟨A, a, b, c⟩ := (colIdentity _ _ _ _ _ _ _ h is).2.2.2.2 N al.1 t
    have e := ta _ _ _ _ valuationLtOne A b (c p valuationLtOne.1 al)
    ⟨A, a, b, e, b2Impl _ _ _ _ _ _ _ h is p v N A valuationLtOne al.1 t a e⟩
  have t1 : PureShimuraBounds.Ab (ℱ (ℱ R)) fun p V => ∀ h, ∀ M ∈ ActValidCondition D.n p, lamInProof (p := p) ⟨V, h⟩ (S.C D) (3 * M) 0 := by
    obtain ⟨T, o, m, z₀⟩ := d1.mapDomainEqDegree rfl s₀ PureShimuraBounds.M.subringInProof_30
    have is := z₀.is
    obtain ⟨c1, -, c3Impl, -⟩ := colIdentity T D D o 1 _ m (hk1Impl D) is
    refine PureShimuraBounds.M.impOnePos (PureShimuraBounds.M.maxGt_3 (sg T m _ z₀.sz.2.2.2.1) (PureShimuraBounds.M.primeFactorsCardMem equivFinInProof R D.n three_pos)) fun p V _ _ ⟨valuationLtOne, a3⟩ h M al y y' sp => ?_
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    obtain ⟨A₀, l₀, -, -, k₀⟩ := lv (hk1Impl D) is ⟨V, h⟩ valuationLtOne a3 dvd_rfl
    obtain rfl : A₀ = m.Γ := Subgroup.ext fun g => (l₀ g).trans (is.subMembership g).symm
    obtain ⟨A, l, n, etaleLam, k⟩ := lv (hk1Impl D) is ⟨V, h⟩ valuationLtOne (subringCard_2 a3 al) (Dvd.intro _ rfl)
    refine ⟨?_, fun γ a sp => ⟨?_, fun z i _ j => ⟨∑ r, matrixInProof_3.idealEqFinrank (isAlgebraicIff γ.1 - 1) j r * z r, sum_mem fun r _ => mul_mem ?_ (i r), by
      rw [pow_zero, one_mul]; rfl⟩⟩⟩
    · obtain ⟨s, s', c⟩ := (k₀ x x').1 sp
      obtain ⟨g, a, c⟩ := (fr T m V p valuationLtOne A).2 n _ _ c
      obtain ⟨γ, b, e⟩ := (is.subMembership g).1 a
      exact ⟨γ, b, vMembership_4 e x ▸ (k _ _).2 ⟨s, s', T.mvPolynomialNeAeval g s x ▸ c⟩⟩
    · obtain ⟨g, e⟩ := c3Impl _ _ (existsRatLogSubsemiringDep a).choose_spec
      have b := (is.subMembership g).2 ⟨γ, a, e⟩
      obtain ⟨s, s', c⟩ := (k (g • x) x).1 ((vMembership_4 e x).symm ▸ sp)
      exact matSubMembership l e ((fr T m V p valuationLtOne A).1 n.op n.le etaleLam g b _ (addIdentity_85 n.le b c))
    · by_cases c : j = r <;> simp [c, one_apply, sub_mem]
  have t2 : PureShimuraBounds.Ab (ℱ (ℱ R)) fun p V => ∀ h, ∀ y ∈ D.X, D.sd y = 0 → MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ (S.C D) y := by
    obtain ⟨Q, _, q, k⟩ := dl D _ R rfl s₀
    exact PureShimuraBounds.M.impOnePos (PureShimuraBounds.M.maxGt_3 k (PureShimuraBounds.M.primeFactorsCardMem equivFinInProof (ℱ R) D.n q)) fun p V hp _ ⟨a, b⟩ h y i z =>
      let ⟨s, u⟩ := injectiveIdentity D (S.C D) y p ⟨V, h⟩ (((lieClosure D).2.1 y i).2 z) hp; a h s y (u Q b)
  have t3Impl : PureShimuraBounds.Ab (ℱ (ℱ R)) fun p V => ∀ h d α, DenEqvCondition D D' d α → (∀ y, MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ (S.C D) y → MvPolynomialIsHomogeneousCondition_4 (p := p) ⟨V, h⟩ (S.C D') (algebraicIndependentEqZero α y)) ∧
      ∀ M ∈ ActValidCondition D.n p, d ∈ ActValidCondition D.n p → ∀ y y', submoduleAddSubmonoid (p := p) ⟨V, h⟩ (S.C D) (3 * M * d ^ 2) 0 y y' →
        submoduleAddSubmonoid (p := p) ⟨V, h⟩ (S.C D') (3 * M) 0 (algebraicIndependentEqZero α y) (algebraicIndependentEqZero α y') := by
    by_cases ex : ∃ α d, DenEqvCondition D D' d α
    swap
    · exact PureShimuraBounds.M.onePosMulPos fun _ _ _ d α k => absurd ⟨α, d, k⟩ ex
    obtain ⟨α₀, h₀⟩ := ex
    let P : Fin 2 → Σ E : Dt, PrimrecConstCondition E.n D.n ℚ := ![⟨D, 1⟩, ⟨D', α₀⟩]
    obtain ⟨T, o, k⟩ := detMatrix D R 2 (fun i => (P i).1) (fun i => (P i).2) (fun _ => 3) two_pos (by omega) s₀
      (Fin.forall_fin_two.2 ⟨⟨hk1Impl D, s₀, PureShimuraBounds.M.subringInProof_30⟩, h₀, s₁, PureShimuraBounds.M.subringInProof_30⟩)
    obtain ⟨m, z₀⟩ : ∃ m, PureShimuraBounds.M.subalgebraInProof (ℱ R) o 1 (S.C D) 3 m := k 0
    obtain ⟨m', z₁⟩ : ∃ m, PureShimuraBounds.M.subalgebraInProof (ℱ R) o α₀ (S.C D') 3 m := k 1
    clear k P
    have is := z₀.is
    have is' := z₁.is
    obtain ⟨c1, c2, -⟩ := colIdentity T D D o 1 _ m (hk1Impl D) is
    obtain ⟨-, hAddEqBy, -⟩ := colIdentity T D D' o α₀ _ m' h₀ is'
    refine PureShimuraBounds.M.impOnePos (PureShimuraBounds.M.maxGt_3 (PureShimuraBounds.M.maxGt_3 (sg T m _ z₀.sz.2.2.2.1) (sg T m' _ z₁.sz.2.2.2.1)) (PureShimuraBounds.M.maxGt_3 (PureShimuraBounds.M.maxGt_3 (valuationLePow D D' s₀ s₁) (valuationLePow D' D s₁ s₀)) (PureShimuraBounds.M.primeFactorsCardMem equivFinInProof R D.n three_pos)))
      fun p V _ _ ⟨⟨valuationLtOne, relativeInequalityAtValuation⟩, ⟨f, f'⟩, a3⟩ h d α k => ?_
    obtain ⟨β₀, k₀, -, j₀⟩ := mulIdentity_101 h₀.choose_spec
    obtain ⟨β, k', j, -⟩ := mulIdentity_101 k
    obtain ⟨g, e⟩ := (o.inj.2 _).2 (mulApplyOfRealAdd k k₀)
    have e1 : α₀ * o.mat g = α * (1 : FlipCondition D.n ℚ) := by rw [e, ← Matrix.mul_assoc, j₀, Matrix.one_mul, Matrix.mul_one]
    have e2 : (1 : FlipCondition D.n ℚ) * o.mat g⁻¹ = β * α₀ := by
      rw [← j, ← Matrix.mul_one α, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    have w := (bv T m m' V p g valuationLtOne fun x r a => ((hAddEqBy _).2.2.2 p ⟨V, h⟩).2 ((eqvMulIdentityEq e1 x).symm ▸ f h d α _ k ((c2 x).2.1 r)
      (((c2 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have w' := (bv T m' m V p g⁻¹ relativeInequalityAtValuation fun x r a => ((c2 _).2.2.2 p ⟨V, h⟩).2 ((eqvMulIdentityEq e2 x).symm ▸ f' h d β _ k' ((hAddEqBy x).2.1 r)
      (((hAddEqBy x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have q : ∀ x, (∃ s : ℂˣ, m.Pt V (s • x)) ↔ ∃ s : ℂˣ, m'.Pt V (s • g • x) := fun x =>
      ⟨fun ⟨s, a⟩ => let ⟨t, b⟩ := w _ a; ⟨t * s, by rwa [mul_smul, ← T.mvPolynomialNeAeval g s]⟩,
        fun ⟨s, a⟩ => let ⟨t, b⟩ := w' _ a; ⟨t * s, by rwa [T.mvPolynomialNeAeval, inv_smul_smul, ← mul_smul] at b⟩⟩
    refine ⟨fun y it => ?_, fun M al ad y y' sp => ?_⟩
    · obtain ⟨x, rfl, -⟩ := c1 y it.choose_spec.1
      exact eqvMulIdentityEq e1 x ▸ ((hAddEqBy _).2.2.2 p ⟨V, h⟩).1 ((q x).1 (((c2 x).2.2.2 p ⟨V, h⟩).2 it))
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    have n := (subsemiringDep_5 k).2.1
    obtain ⟨A, l, n1, etaleLam, i1Impl⟩ := lv (hk1Impl D) is ⟨V, h⟩ valuationLtOne (subringCard_2 (subringCard_2 a3 al) (powMembership_2 ad 2)) ((Dvd.intro _ rfl).mul_right _)
    obtain ⟨A', l', n2Impl, -, i2Impl⟩ := lv h₀ is' ⟨V, h⟩ relativeInequalityAtValuation (n ▸ subringCard_2 a3 al) (Dvd.intro _ rfl)
    obtain ⟨B, l'', toNNRealSubmodule, et', -⟩ := lv h₀ is' ⟨V, h⟩ relativeInequalityAtValuation (n ▸ subringCard_2 a3 (powMembership_2 ad 2)) (Dvd.intro _ rfl)
    obtain ⟨s, s', c⟩ := (i1Impl x x').1 sp
    rw [← eqvMulIdentityEq e1, ← eqvMulIdentityEq e1]
    refine (i2Impl _ _).2 ⟨s, s', ?_⟩
    rw [← T.mvPolynomialNeAeval, ← T.mvPolynomialNeAeval]
    exact expSym_21 (h2 T m m' V p g A B o.can.1 valuationLtOne relativeInequalityAtValuation n1.le toNNRealSubmodule.le etaleLam et' (fun a r => n2Impl.le (mulMembership_31 e1 k l l' a r))
      (by simpa only [inv_inv] using mulMembership_31 e2 k' l'' is.subMembership) q) (mulMembership_31 e1 k l l') c
  refine PureShimuraBounds.M.impMulPos (PureShimuraBounds.M.impPrimeGt (PureShimuraBounds.M.maxGt_3 t1 (PureShimuraBounds.M.maxGt_3 t2 t3Impl))) fun p v hp ⟨b1Impl, b2Impl, b3Impl⟩ => ?_
  exact ⟨fun M al => ⟨b1Impl v.lt M al, fun d ad α y y' k => (b3Impl v.lt d α k).2 M al ad y y'⟩, fun d α y k => (b3Impl v.lt d α k).1 y, b2Impl v.lt⟩
end PureShimura.MBImpl
