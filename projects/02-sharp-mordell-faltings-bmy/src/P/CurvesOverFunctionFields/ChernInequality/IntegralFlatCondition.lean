import P.CurvesOverFunctionFields.LieDerivativeTraces.DerivationPlaceCondition
import P.CurvesOverFunctionFields.ChernInequality.GenusConditionCondition
import P.CurvesOverFunctionFields.LieDerivativeTraces.FinrankEqGenus
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective

namespace Arithmetic.FunctionFieldCurves.VariantsImpl

open Module LieDerivativeTraces
open scoped Classical NNReal

set_option linter.unusedVariables false

theorem prodGtEqAdd_2 (cl : CardInjectiveSupportMonomialPrimes) (co : PlaceValuationIdentityCondition_4) {L : Type} [Field L] {S : FintFieldAlgRedData L} {z : ∀ β : S.endInProof, S.K β.1}
    (hz : ∀ β : S.endInProof, β.2.valuationIdentity (z β) = 1) {β : S.endInProof} {e : ℕ → S.K β.1} (he : addSubmonoidInProof (S.X β.1) 1 β.2 (z β) e) (j : ℕ)
    (γ : S.endInProof) (i : ℕ) : prodGt_12 S 1 z γ (valuationSubringInProof_2 i) (Pi.single β.1 (e (j + 1))) = if β = γ ∧ j + 1 = i then 1 else 0 := by
  obtain ⟨a, P⟩ := β
  obtain ⟨a', Q⟩ := γ
  by_cases h : a = a'
  · subst h
    simpa [prodGt_12] using prodGtEqAdd (S.X a) cl co (z := fun P => z ⟨a, P⟩) (fun P => hz ⟨a, P⟩) he j Q i
  · rw [prodGt_12, Pi.single_eq_of_ne (Ne.symm h), if_neg fun c => h (congrArg Sigma.fst c.1), ← prodGtIdentity _ co (hz _),
      map_zero]

theorem fMembership_19 (cl : CardInjectiveSupportMonomialPrimes) (matrixIdentity_5 : SkelGaussSumVertexParData) {L : Type} [Field L] {S : FintFieldAlgRedData L} {E : ∀ i, EqnLocallyOpensToBaseData L (S.K i)}
    (hE : ∀ β ∈ S.rangeBound, E β.1 β.2 = 0) {f : ∀ i, S.K i} (hf : ∀ i, f i ∈ (S.X i).R 1 (E i)) : f ∈ S.mvPowerSeries_2 1 E := by
  obtain ⟨-, isUnitComap, ge, -⟩ := matrixIdentity_5.skel L S
  refine Submodule.subset_span ⟨fun i => addLeAddRightLe _ cl 1 (fun P => ?_) (hf i), fun β hβ => ?_⟩
  · rw [Finsupp.add_apply, one_smul, isUnitComap]
    split_ifs <;> omega
  · have a : ∀ γ ∈ S.rangeBound, γ.2.val (f γ.1 * S.gen γ ^ (1 : ℤ)) = 0 := fun γ hγ => by
      have : γ.2.oneLeFinrank 1 (f γ.1 * S.gen γ) := γ.2.leTransInProof (by rw [isUnitComap, if_pos hγ, hE γ hγ]; omega)
        (γ.2.algebraMapInProof_3 cl.unfoldVAdd ((coeffIff_2 cl).1 (hf _) γ.2) (Or.inr (ge γ).2.ge))
      rw [zpow_one, (γ.2.iffAlgebraMap cl (γ.2.leTransInProof zero_le_one this)).2 this]
    rw [a β hβ, a _ (S.topMemRangeBound.2 hβ), mul_zero]

theorem mulEqRangeBound (fl : EndCondition_3) (fromBlocksIdentity : EndCondition_2) (cc : EtaleCoordinatesSourceCondition) (wi : WittVectorSubfieldCarrier) (cl : CardInjectiveSupportMonomialPrimes) (matrixIdentity_5 : SkelGaussSumVertexParData)
    (co : PlaceValuationIdentityCondition_4) (la : DerivationValuationIdentityCondition) (matrixInProof_91 : EndCondition) (ssImpl : ValuationIdentityProdGtCondition) (sg : ProdGtCondition_2) {L ι : Type} [Field L] (S : FintFieldAlgRedData L)
    {f : ∀ i, S.K i} {π : ι → S.endInProof} {D : Finset ι} {z : ∀ β : S.endInProof, S.K β.1} {N : ℕ} (hD : InjOnRangeBoundCondition S π D)
    (hp : ValuationIdentityImageCondition S f π D z N) : ∃ σ : L, ∀ n ≥ (1 : ℤ), ∀ (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i) τ,
      LinearIndependentSubmoduleCondition L q (S.mvPowerSeries_2 n 0) → ((∀ x ∈ D, SingleFinsuppCondition S n (π x) z (e x)) ∨ n = 1 ∧ ∀ x ∈ D, ∀ j β i,
        prodGt_12 S 1 z β (valuationSubringInProof_2 i) (e x (j + 1)) = if π x = β ∧ j + 1 = i then 1 else 0) → ProdGtCondition S n f π D z N e q τ →
      2 * τ = (ofSupportFiniteCoe n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.rangeBound, hkjInProof S f z β := by
  have := (S.aevalEqAlgebraMap S.pos.some).charZeroInProof
  let α : (∀ i, S.K i) → S.endInProof → ℤ → L := fun g β i => β.2.aevalEqZero_4 (z β) i (g β.1 * (S.X β.1).D (z β))
  let x : ∀ i, S.K i := fun i => (S.X i).x
  refine ⟨(castGtDistinct (α 1) (α (x * f)) + castGtDistinct (α f) (α x)) / 6, fun n hn e r q τ hq he hτ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := ssImpl L S n z fun β => (hp β).1
  choose T hT subIsSymm using hT
  have sp : T f + T f = T 1 * T (x * f) - T (x * f) * T 1 + (T f * T x - T x * T f) :=
    LinearMap.ext fun g => funext fun i => by simpa [hT, lieSubValuationIdentity] using someInProof_4.split la (S.X i) n (f i) (g i)
  have polynomialMvPolynomial := fun β => ((co L _ (S.X _) β.2 _ (hp β).1).2.2.2.2.1 _ _).1 (hp β).2
  have ta : MatrixRangeCondition_2 (fun x i => Y.c (π x) i) (T f) n (fun x => α f (π x) 1) D N e q τ := by
    convert hτ using 1
    simp only [ProdGtCondition, MatrixRangeCondition_2, hY, hT, hkjInProof, α]
  rcases he with he | ⟨rfl, he⟩
  · obtain ⟨Γ, existsCastSubmatrix⟩ := sg L ι S n z Y π D e r q hn hY hG ap hD he hq
    have := matrixInProof_91 L _ _ _ Y n _ Γ π D e r q _ _ _ _ _ _ _ _ N τ existsCastSubmatrix (subIsSymm f) (subIsSymm 1) (subIsSymm x) (subIsSymm (x * f)) sp
      (fun β i hi => polynomialMvPolynomial β i (by convert hi)) ta
    simp only [hkjInProof]
    push_cast at this ⊢
    linear_combination this / 6
  have valuationLtOne_3 : ∀ β g (j : ℕ), (∀ γ i, prodGt_12 S 1 z γ (valuationSubringInProof_2 i) g = if β = γ ∧ j + 1 = i then 1 else 0) →
      Y.mNePolynomial g = Finsupp.single (β, j + 1) 1 := fun β g j h =>
    Finsupp.ext fun y => by simp [EvenAevalIdentityValuationData.valuationSubringIdentity, hY, h, Finsupp.single_apply, Prod.ext_iff]
  have := mulEqAdd_26 fl fromBlocksIdentity cc wi ⟨hD.1, hq.1, fun g hg => hq.2.ge (fMembership_19 cl matrixIdentity_5 (by simp) fun i =>
      (coeffIff_2 cl).2 fun P => (hG ⟨i, P⟩ 0 g).1 fun l hl => by
        rw [← show valuationSubringInProof_2 (-l - 1).toNat = l by rw [valuationSubringInProof_2]; omega]
        exact DFunLike.congr_fun hg (_, _)), fun i β j => ?_,
    fun β j => (existsAddSubmonoid_3 _ cl co (hp β).1).elim fun e he => ⟨_, valuationLtOne_3 β _ j (prodGtEqAdd_2 cl co (fun β => (hp β).1) he j)⟩,
    fun x hx j => valuationLtOne_3 _ _ j (he x hx j), fun v => ?_⟩ (subIsSymm f) (subIsSymm 1) (subIsSymm x) (subIsSymm (x * f)) sp
    (fun β i hi => polynomialMvPolynomial β i (by
      by_cases c : β ∈ D.image π
      · simpa [c] using (by convert hi : i < if β ∈ D.image π then 1 - (N : ℤ) else 0)
      · have : i < 0 := by simpa [c] using (by convert hi : i < if β ∈ D.image π then 1 - (N : ℤ) else 0)
        rw [if_neg c]
        split_ifs <;> omega)) ta
  · rw [show ofSupportFiniteCoe 1 = 1 from rfl]
    push_cast
    linear_combination this / 6
  · refine (hG β _ _).2 ((coeffIff_2 cl).1 ((((matrixIdentity_5.skel L S).2.2.2.2.2.1 1 0 _ (by simp)).1
      (hq.2.le (Submodule.subset_span ⟨i, rfl⟩))).1 β.1) β.2) _ ?_
    simp only [Pi.zero_apply, add_zero, one_smul, (matrixIdentity_5.skel L S).2.1, valuationSubringInProof_2]
    split_ifs <;> omega
  · have : ∀ i, ∃ P, (⟨i, P⟩ : S.endInProof) ∈ D.image π := fun i => by
      obtain ⟨x, hx, rfl⟩ := hD.2.2 i
      exact ⟨(π x).2, Finset.mem_image_of_mem _ hx⟩
    choose Q hQ using this
    exact (ap Q v).imp fun g hg y hy => hg y fun h => hy (by convert hQ y.1.1)

theorem isLocalRingIffValuation_3 (cl : CardInjectiveSupportMonomialPrimes) (co : PlaceValuationIdentityCondition_4) {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    {X : Frame k F} {x : PlaceImpl k F} {z q : F} {m : ℤ} (hz : x.valuationIdentity z = 1) (hq : q ∈ X.R 1 (Finsupp.single x m)) :
    prodGt X 1 z x (valuationSubringInProof_2 0) q = 0 := by
  obtain ⟨T, h1, h2⟩ := cl.ratFunc_25 k F X q
  rw [Finset.sum_eq_single x (fun P _ h => cl.ratFunc_16 k F X P q (by
    simpa [Finsupp.single_eq_of_ne h] using (coeffIff_2 cl).1 hq P)) (h1 x), (co k F X x z hz).2.2.2.2.2.2.2.2.2] at h2
  rwa [prodGt, zpow_one]

theorem integrableGtMeasure_3 (cl : CardInjectiveSupportMonomialPrimes) (matrixIdentity_5 : SkelGaussSumVertexParData) (arrGt : SubgroupCoreConditionCondition) (co : PlaceValuationIdentityCondition_4) (rc : RangeBoundValuationIdentityCondition) (natDegreeEqQ : RangeBoundPushCondition) :
    GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ x, M.sp x ∉ S.rangeBound →
      (∀ y ∈ S.mvPowerSeries_2 1 0, ∃ q ∈ X.R 1 0, sSupInProof X 1 b q ≤ 1 ∧ M.ratFuncEqTop X 1 q = y) ∧
      ∃ e, addSubmonoidInProof X 1 x (cenImpl M x) e ∧ (∀ j i, M.mvPolynomialEqEval_2 X 1 i (e j) ≤ 1) ∧ ∀ j β i,
        prodGt_12 S 1 (redPar M) β (valuationSubringInProof_2 i) (M.ratFuncEqTop X 1 (e (j + 1))) = if M.sp x = β ∧ j + 1 = i then 1 else 0 := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM x hx
  obtain ⟨z1Impl, -, -, -, -, isOpenMemTarget⟩ := rc L Ω F t ht hg X b S M hM x hx
  have on := natDegreeEqQ L Ω F t ht hg X b S M hM x hx
  refine ⟨fun y hy => ?_, ?_⟩
  · have le : S.mvPowerSeries_2 1 0 ≤ S.mvPowerSeries_2 1 (M.push (Finsupp.single x 1)) := Submodule.span_mono fun f hf =>
      ⟨fun i => addLeAddRightLe _ cl 1 (fun P => by
        rw [Finsupp.add_apply, Finsupp.add_apply, pushEqSingle, singleIdentity_31 _ ⟨i, P⟩]
        split_ifs <;> simp) (hf.1 i), hf.2⟩
    obtain ⟨q, hq, hvImpl, rfl⟩ := on 1 le_rfl y (le hy)
    have hq' : q ∈ X.R 1 0 := (coeffIff_2 cl).2 fun P => by
      by_cases c : P = x
      · subst c
        refine (mulIffProdGt X co z1Impl 1 0 q).2 fun l hl => (lt_or_eq_of_le (show l ≤ valuationSubringInProof_2 0 by rw [valuationSubringInProof_2]; omega)).elim
          (fun h => (mulIffProdGt X co z1Impl 1 _ q).1 ((coeffIff_2 cl).1 hq P) l (by simpa [valuationSubringInProof_2] using h))
          fun h => h ▸ isLocalRingIffValuation_3 cl co z1Impl hq
      · simpa [Finsupp.single_eq_of_ne c] using (coeffIff_2 cl).1 hq P
    exact ⟨q, hq', (univBound hM arrGt ht hg le_rfl hq' 1).2 hvImpl, rfl⟩
  obtain ⟨y, hy⟩ := existsAddSubmonoid_3 (S.X _) cl co (hM.par (M.sp x)).2.1
  have sp := prodGtEqAdd_2 cl co (z := redPar M) (fun β => (hM.par β).2.1) hy
  have ex : ∀ j : ℕ, ∃ q, q ∈ X.R 1 (Finsupp.single x (((j + 1 : ℕ) : ℤ) + 1)) ∧
      (∀ i, M.mvPolynomialEqEval_2 X 1 i q ≤ 1 ∧ M.ratFuncEqTop X 1 q i = (Pi.single (M.sp x).1 (y (j + 1)) : ∀ i, S.K i) i) ∧
      ∀ i, prodGt X 1 (cenImpl M x) x (valuationSubringInProof_2 i) q = if i = j + 1 then 1 else 0 := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    choose! e e1 e2 e3Impl using ih
    obtain ⟨q, hq, hvImpl, hr⟩ := on (((j + 1 : ℕ) : ℤ) + 1) (by omega) (Pi.single (M.sp x).1 (y (j + 1))) (by
      rw [pushEqSingle]
      refine fMembership_19 cl matrixIdentity_5 (fun β hβ => by rw [singleIdentity_31, if_neg fun c : M.sp x = β => hx (c ▸ hβ)]) fun i => ?_
      by_cases c : i = (M.sp x).1
      · subst c
        simpa using (hy (j + 1)).1
      · simp [Pi.single_eq_of_ne c])
    have finrankEqProd := fun i => isOpenMemTarget 1 q (hvImpl _) (fun y hy _ => by
      simpa [Finsupp.single_eq_of_ne hy] using (coeffIff_2 cl).1 hq y) (valuationSubringInProof_2 i)
    simp only [hr, sp, true_and] at finrankEqProd
    have n1 : CondSuccCondition b.1 (prodGt X 1 (cenImpl M x) x (valuationSubringInProof_2 (j + 1)) q)⁻¹ (1 : L) := by
      simpa [CondSuccCondition] using hOneIdentity_29.subLtOne_6 b.1 (by simpa [CondSuccCondition] using finrankEqProd (j + 1))
    have c0 : prodGt X 1 (cenImpl M x) x (valuationSubringInProof_2 (j + 1)) q ≠ 0 := fun h => by simp [CondSuccCondition, h] at n1
    refine ⟨(prodGt X 1 (cenImpl M x) x (valuationSubringInProof_2 (j + 1)) q)⁻¹ • (q - ∑ l ∈ Finset.range j, prodGt X 1 (cenImpl M x) x (valuationSubringInProof_2 (l + 1)) q • e l),
      Submodule.smul_mem _ _ (sub_mem hq (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _
        (addLeAddRightLe X cl 1 (Finsupp.single_le_single.2 ?_) (e1 l (by simpa using hl))))), fun i => ?_, fun i => ?_⟩
    · have := Finset.mem_range.1 hl
      omega
    · have a1 := sumIdentity_92 hM (Finset.range j) (g := fun _ => 0) fun l hl => by
        simpa [(Finset.mem_range.1 hl).ne'] using etaleCoordinatesSmulDivAssocLe hM (finrankEqProd (l + 1)) (e2 l (by simpa using hl) i).1
      have a2 := subIdentity_79 hM (hvImpl i) a1.1
      simpa [a2.2, a1.2, hr] using etaleCoordinatesSmulDivAssocLe hM n1 a2.1
    · rw [← prodGtIdentity X co z1Impl 1 (valuationSubringInProof_2 i), map_smul, map_sub, map_sum, Finset.sum_congr rfl fun l hl => by
        rw [map_smul, prodGtIdentity, e3Impl l (by simpa using hl)], prodGtIdentity]
      rcases i with _ | i
      · simp [isLocalRingIffValuation_3 cl co z1Impl hq]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, add_left_inj, Finset.sum_ite_eq, Finset.mem_range]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne]
      · simp [c0]
      · rw [if_neg h.not_gt, if_neg h.ne', sub_zero,
          (mulIffProdGt X co z1Impl 1 _ q).1 ((coeffIff_2 cl).1 hq x) (valuationSubringInProof_2 (i + 1)) (by rw [Finsupp.single_eq_same, valuationSubringInProof_2]; omega),
          mul_zero]
  choose e e1 e2 e3Impl using ex
  refine ⟨fun j => j.casesOn 0 e, ?_, ?_, fun j β i => ?_⟩
  · rintro (_ | j)
    exacts [⟨zero_mem _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨e1 j, Or.inr (e3Impl j)⟩]
  · rintro (_ | j) i
    exacts [by simp [EtaleCoordinates.mvPolynomialEqEval_2], (e2 j i).1]
  · rw [← sp, ← show M.ratFuncEqTop X 1 (e j) = _ from funext fun i => (e2 j i).2]

def IntegralFlatCondition_3 : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ∀ n ≥ (1 : ℤ), ∀ (e : PlaceImpl Ω F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ j, q j ∈ X.R n 0) →
    UnivSupCondition b (sSupInProof X n b) q → (∀ x ∈ D, addSubmonoidInProof X n x (cenImpl M x) (e x) ∧ ∀ j i, M.mvPolynomialEqEval_2 X n i (e x j) ≤ 1) →
    ProdGtLieSubCondition X n a D (cenImpl M) N e q τ → ∃ l, CondSuccCondition b τ l ∧
      ProdGtCondition S n (redInProof_2 M a) M.sp D (redPar M) N (fun x j => M.ratFuncEqTop X n (e x j)) (fun j => M.ratFuncEqTop X n (q j)) l

theorem redCondition : CardInjectiveSupportMonomialPrimes → SubgroupCoreConditionCondition → PlaceValuationIdentityCondition_4 → DerivationPlaceCondition → PairSubCondition_2 → RangeBoundValuationIdentityCondition → RedCondition_2 → IntegralFlatCondition → IntegralFlatCondition_3 := by
  intro cl arrGt co lo pderivGt rc fractionRingAlgebraMap ratFuncEqTop L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf n hn e r q τ hq hon he ⟨m, hm, hτ⟩
  have aevalEqPolynomial := fun i => (fractionRingAlgebraMap L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).2 n
  have submoduleMatrix_20 : ∀ j i, M.mvPolynomialEqEval_2 X n i (q j) ≤ 1 := fun j => (univBound hM arrGt ht hg hn (hq j) 1).1 ((sumBound_8 hon).1 j).le
  have isOpenMemTarget : ∀ x ∈ D, ∀ h, (∀ i, M.mvPolynomialEqEval_2 X n i h ≤ 1) → (∀ y ∉ D, y.oneLeFinrank (-(n * X.K y)) h) → ∀ j,
      CondSuccCondition b.1 (prodGt X n (cenImpl M x) x j (lieSub X n a h))
        (prodGt_12 S n (redPar M) (M.sp x) j (lieSubValuationIdentity S n (redInProof_2 M a) (M.ratFuncEqTop X n h))) := fun x hx h hvImpl hr j => by
    rw [← show M.ratFuncEqTop X n (lieSub X n a h) = _ from funext fun i => (aevalEqPolynomial i h (hvImpl i)).2]
    refine (rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)).2.2.2.2.2 n _ (aevalEqPolynomial _ h (hvImpl _)).1 (fun y hy e => ?_) j
    have hyDImpl : y ∉ D := fun hyDImpl => hy (hI.marks.1 hyDImpl hx e)
    exact (((lo Ω F X d a hI.lift).2 y _ (y.evalIdentity_6 cl.ratFunc_3)).2.1 (hI.rangeMemNonunits.2 y hyDImpl) h).2 n (hr y hyDImpl)
  have instValuationSubringMax := fun x hx j => isOpenMemTarget x hx (q j) (submoduleMatrix_20 j) fun y _ => by simpa using (coeffIff_2 cl).1 (hq j) y
  have tail := fun j i => sumIdentity_92 hM (n := n) (i := i) D fun x hx => sumIdentity_92 hM (Finset.range N) fun l _ =>
    etaleCoordinatesSmulDivAssocLe hM (instValuationSubringMax x hx j (valuationSubringInProof_2 l)) ((he x hx).2 l i)
  have auxTerm : ∀ j j', ∃ l : L, CondSuccCondition b.1 (m j j') l := fun j j' => by
    refine ((pderivGt L Ω F t ht hg X b S M hM).1 _).1 (((sumBound_8 hon).2 (m j) j').trans ?_)
    rw [univBound hM arrGt ht hg hn (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hq l)),
      ← sub_eq_iff_eq_add.2 (hm j)]
    exact fun i => (subIdentity_79 hM (aevalEqPolynomial i _ (submoduleMatrix_20 j i)).1 (tail j i).1).1
  choose m' hm' using auxTerm
  refine ⟨_, ?_, Matrix.of m', fun j => funext fun i => ?_, rfl⟩
  · rw [hτ]
    refine (sumMembership_18 _ fun j _ => hm' j j).add (sumMembership_18 _ fun x hx => sumMembership_18 _ fun j _ =>
      (isOpenMemTarget x hx _ ((he x hx).2 j) (fun y hy => ?_) _).intermediateFieldGt
        (((ratFuncEqTop L Ω F t ht hg X b S M hM d a D N hI hf).2.1 x hx).mul (arithmeticInProof_90 _)))
    have hNeInProof : y ≠ x := fun h => hy (h ▸ hx)
    simpa [Finsupp.single_eq_of_ne hNeInProof] using (coeffIff_2 cl).1 ((he x hx).1 j).1 y
  · have hd := sumIdentity_92 hM (n := n) (i := i) Finset.univ fun l _ => etaleCoordinatesSmulDivAssocLe hM (hm' j l) (submoduleMatrix_20 l i)
    have := (addIdentity_345 hM hd.1 (tail j i).1).2
    rw [hd.2, (tail j i).2, ← hm j, (aevalEqPolynomial i _ (submoduleMatrix_20 j i)).2] at this
    simpa [Finset.sum_apply] using this

theorem sSupGt_2 (arrGt : SubgroupCoreConditionCondition) (pderivGt : PairSubCondition_2) : GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ n ≥ (1 : ℤ),
    (∀ y ∈ S.mvPowerSeries_2 n 0, ∃ q ∈ X.R n 0, sSupInProof X n b q ≤ 1 ∧ M.ratFuncEqTop X n q = y) → ∀ (r : ℕ) (q : Fin r → F),
    Submodule.span Ω (Set.range q) = X.R n 0 → UnivSupCondition b (sSupInProof X n b) q →
      LinearIndependentSubmoduleCondition L (fun j => M.ratFuncEqTop X n (q j)) (S.mvPowerSeries_2 n 0) := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM n hn on r q hq hon
  have idealSpan_2 : ∀ j, q j ∈ X.R n 0 := fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩
  have submoduleMatrix_20 : ∀ j i, M.mvPolynomialEqEval_2 X n i (q j) ≤ 1 := fun j =>
    (univBound hM arrGt ht hg (by omega) (idealSpan_2 j) 1).1 ((sumBound_8 hon).1 j).le
  have comb : ∀ (c : Fin r → Ω) (l : Fin r → L), (∀ j, CondSuccCondition b.1 (c j) (l j)) → ∀ i, _ := fun c l h i =>
    sumIdentity_92 hM (n := n) (i := i) Finset.univ fun j _ => etaleCoordinatesSmulDivAssocLe hM (h j) (submoduleMatrix_20 j i)
  refine ⟨Fintype.linearIndependent_iff.2 fun l hl j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · refine (algebraMapInProof_17 (b := b) (l j)).isomorphicImpl ?_
    rw [CondSuccCondition, map_zero, sub_zero]
    refine ((sumBound_8 hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ?_
    rw [(arrGt L Ω F t ht hg X b S M hM).2.2.2.1 n (by omega) _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (idealSpan_2 l)), Finset.sup_lt_iff (by simp)]
    intro i _
    obtain ⟨h1, h2⟩ := comb _ l (fun j => algebraMapInProof_17 _) i
    exact (hM.polynomialIdentityEqZero i _ h1).1 (h2.trans (by simpa [Finset.sum_apply] using congrFun hl i))
  · rintro _ ⟨j, rfl⟩
    simpa [pushEqZero] using ((arrGt L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).1 _ (idealSpan_2 j) (submoduleMatrix_20 j)
  · obtain ⟨s, hs, h1, rfl⟩ := on y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq.ge hs)
    choose l hl using fun j => ((pderivGt L Ω F t ht hg X b S M hM).1 _).1 (((sumBound_8 hon).2 c j).trans h1)
    exact (Submodule.mem_span_range_iff_exists_fun L).2 ⟨l, funext fun i => by
      simpa [Finset.sum_apply] using (comb c l hl i).2.symm⟩

end Arithmetic.FunctionFieldCurves.VariantsImpl
