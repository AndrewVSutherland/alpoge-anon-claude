import P.MixedShimuraVarieties.MixedSiegelBounds.ArithmeticAbelianHeightsDualData
import P.MixedShimuraVarieties.DatumProducts.ExistsSwapElim
import P.MixedShimuraVarieties.CutOutByForms.PtrHp
import P.MixedShimuraVarieties.MixedShimuraBounds.LamCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.OfNotNotOfModuleFiniteTheory
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MixedShimura.NumberFieldFinrankCondition_4
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open SiegelModularVarieties.F (ClosedConditionDimCondition_2 isHomogeneousIdentity ClosedConditionDimCondition)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht logDiscr_2 NotInPrimeSubalgebraCondition submoduleInProof_3 MvPolynomialAevalCondition LieTCondition SubValuationSubringCondition DimFinrankCondition numberFieldHeight IsAlgebraicValuationCondition mvPolynomialInProof_7 mulDivMulLeftEq simpAllOneNeZero subNeIffGt valueNonneg_2 logIdentity_2 adjoinIffMvPolynomial numberFieldIntermediateField)
open MixedSiegelBounds (NumberFieldFinrankCondition_4 MatrixAttributeFromColsData ZModTailDistSigData)
open MixedSiegelBounds.P (prodMemF matrixLeT sumLeCardNsmulNsmulEqMul heightLogHeight_6 subgroupEquivIdentity_2)
open SiegelOptimalBounds (E Le integralBoundEqMin)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MvPolynomial hiding funext
open PureShimuraBounds (IsAlgebraicSubringCondition submoduleCompletion casesZero)

theorem aevalIff_72 {μ κ κ' : Type} [Fintype μ] [Fintype κ] [Fintype κ'] {m R : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ × κ') ℤ)} (h : MatrixAttributeFromColsData R 𝒢)
    (c : κ') (e : μ ⊕ κ' × κ' ≃ Fin m) : ∃ 𝒢' : Set (MvPolynomial (Fin m ⊕ κ) ℤ), MatrixAttributeFromColsData (2 * R) 𝒢' ∧
      ∀ (a : μ → ℂ) (x : κ → ℂ) (y : κ' → ℂ), y c ≠ 0 → ((∀ G ∈ 𝒢', aeval (Sum.elim (Sum.elim a (rtImpl y) ∘ e.symm) x) G = 0) ↔
        ∀ G ∈ 𝒢, aeval (Sum.elim a fun i => x i.1 * y i.2) G = 0) := by
  let s : μ ⊕ κ × κ' → MvPolynomial (Fin m ⊕ κ) ℤ :=
    Sum.elim (fun i => .X (.inl (e (.inl i)))) fun i => .X (.inr i.1) * .X (.inl (e (.inr (i.2, c))))
  refine ⟨bind₁ s '' 𝒢, ?_, fun a x y n => Set.forall_mem_image.trans (forall₂_congr fun G m => ?_)⟩
  · rintro _ ⟨G, m, rfl⟩
    obtain ⟨p, k, q⟩ := h G m
    refine ⟨fun t ρ u v => ?_, k, ?_⟩
    · rw [aeval_bind₁, pow_mul ρ]
      refine (p _ (ρ ^ 2) (one_le_pow₀ u) ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (by positivity))
      rintro (i | i)
      · exact (congrArg _ (aeval_X _ _)).trans_le ((v _).trans (le_self_pow₀ u two_ne_zero))
      · rw [show s (.inr i) = .X _ * .X _ from rfl, map_mul, aeval_X, aeval_X, norm_mul, sq]
        exact mul_le_mul (v _) (v _) (norm_nonneg _) (zero_le_one.trans u)
    · rw [← aeval_eq_bind₁, aeval_def, eval₂_eq']
      refine IsWeightedHomogeneous.sum _ _ _ fun d w => ?_
      rw [← q (mem_support_iff.1 w), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← zero_add (∑ _, _)]
      refine (isWeightedHomogeneous_C _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun i _ => IsWeightedHomogeneous.pow ?_ (d i))
      rcases i with i | i
      exacts [isWeightedHomogeneous_X ℤ _ _, (isWeightedHomogeneous_X ℤ _ (Sum.inr i.1)).mul (isWeightedHomogeneous_X ℤ _ (Sum.inl _))]
  · obtain ⟨-, k, q⟩ := h G m
    rw [aeval_bind₁, ← MixedSiegelBounds.P.aevalIff_31 a q ⟨(y c)⁻¹, inv_ne_zero n, rfl⟩]
    refine iff_of_eq (congrArg (fun z => aeval z G = 0) (funext ?_))
    rintro (i | i) <;> simp [s, rtImpl, div_eq_inv_mul, mul_left_comm]

theorem elimEqAdd_3 {μ κ : Type} [Fintype μ] [Fintype κ] {m : ℕ} (e : μ ⊕ κ ≃ Fin m) {k : snocLast} [NumberField k] (a : μ → k) (b : κ → k) :
    ht (Sum.elim a b ∘ e.symm) = ht a + ht b := by
  rw [ht, ht, ht, ← add_div, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [Function.comp_apply, e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

theorem valuationBound_44 {c R r : ℕ} (b : SiegelOptimalBounds.ContainsSpecialLinearImpl c) (h1 : R ≤ c) (h2 : r ≤ c) : 8 * R ^ 2 ≤ E 1 c ∧ 2 * (c + 1) ≤ E 1 c ∧ 2 * R ≤ E 1 c ∧
    R + r * r ≤ E 1 c ∧ R + R * r * (R * r) ≤ E 1 c ∧ c.factorial ≤ E 1 c := by
  have h5 := le_refl c
  refine ⟨integralBoundEqMin b ?_, integralBoundEqMin b ?_, integralBoundEqMin b ?_, integralBoundEqMin b ?_, integralBoundEqMin b ?_, (Nat.factorial_le_pow c).trans (integralBoundEqMin b ?_)⟩ <;>
  repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (apply Le.mvPolynomialOfNat; decide) | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow

attribute [local irreducible] SiegelOptimalBounds.E in
theorem matrixConsSubring (a : SubmoduleFrameSubalgebraEmbGraphData) (y : SubgroupZModSpanIdentityDerivation) (cjImpl : LieValuationPrimesCondition_2) (l1 : LieMinpolyIdentityCondition) (fl : PureShimuraBounds.K.ContainsSpecialLinearNcardCondition) (asIdealLeFinrank : ContainsSpecialLinearCardCondition_27) (go : OptimalSubvarieties.InfinitePlaceValuationCondition 8) (al : ModSpecTheory.MatrixOptCondition 8)
    (recInProof_15 : ModSpecTheory.InfinitePlaceClosedCondition_2 8) (li : OptimalSubvarieties.ThetaGaloisOrbits.SubringConditionSubmoduleSubmodule) (hb : MixedSiegelBounds.SubringConditionMvPolynomial_2) (idealMembership : MixedSiegelBounds.SubringSubCondition_5) {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (grImpl : submoduleCompletion F) (nm : PureShimuraBounds.ExplicitInequalitiesImpl F S)
    (mk : SubringFilterCondition F S) (subMembershipBound : SubringNumberFieldCondition_5 F S) (cutHsPolynomialIdentity : SubringConditionUnivCondition F S) (expIdentity_23 : SubringSubCondition_5 F S) (hyperfilterInProof_2 : SubmoduleCompletionExplicitCondition F S) (addBound_54 : NumberFieldSubalgebraCondition_8 F S) : SubringConditionMvPolynomial (casesZero F) S := by
  intro g M lv i f R finiteTypeEqSpec μ hμ 𝒢 pr α d H t p hp A1 A2 matrixCons
  have M3Impl := MatrixSpanBoundCondition.subringInProof_30 lv
  have powerSeriesCardLe : MixedSiegelBounds.subringInProof 7 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨c₀, 𝒯, hg⟩ := go g M lv
  obtain ⟨f', z'⟩ := MatrixSpanBoundCondition.existsSwapElim grImpl nm a y cjImpl l1 fl go al lv f
  replace z' := z' R finiteTypeEqSpec
  have hAckBound := finiteTypeEqSpec.2.1.1
  have CoreConditionGeneralPosition : M ≤ R := (SiegelOptimalBounds.rBound 95 M).trans finiteTypeEqSpec.1.1.1
  have SubmoduleValuationConditionCondition : PureShimuraBounds.subringInProof M R := ⟨lv.1, M3Impl, CoreConditionGeneralPosition⟩
  have SubmoduleFinrankCondition : PureShimuraBounds.subringInProof 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) hAckBound⟩
  have up := fun (m n : ℕ) (h : m ≤ n) => powBoundInProof_28 grImpl h R
  have factorialBoundIdentity : ∀ n, PureShimuraBounds.ContainsSpecialLinearImpl (F^[n] R) := fun n => hAckBound.trans (up 0 n n.zero_le)
  have rc := (nm.nm _ M R finiteTypeEqSpec.2.1 SubmoduleValuationConditionCondition).r
  obtain ⟨k1Impl, k2Impl, k3, k4, k5, k6⟩ := valuationBound_44 (factorialBoundIdentity 1) (up 0 1 zero_le_one) rc
  have E2 : E 1 (F^[1] R) ≤ F^[2] R := ackBoundPowBound grImpl (factorialBoundIdentity 1) le_rfl
  replace k1Impl := k1Impl.trans E2
  replace k2Impl := k2Impl.trans E2
  replace k3 := k3.trans E2
  replace k4 := k4.trans E2
  replace k5 := (k5.trans E2).trans (up 2 5 (by norm_num))
  replace k6 := (k6.trans E2).trans (up 2 5 (by norm_num))
  obtain ⟨ρ, hMetricContinuousIff, hMvPowerSeries_11, -⟩ := asIdealLeFinrank _ (factorialBoundIdentity 2)
  have hPowEqPowBound_31 : PureShimuraBounds.A 20 (F^[2] R) ≤ F^[5] R := (monotoneIterateOfIdLeLtAckRightLe_2 (show 20 ≤ 9 * 3 by norm_num) _).trans (powBoundInProof_22 grImpl 3 _)
  obtain ⟨c1, subalgebraMatrixOfReal, idealMembership⟩ := idealMembership g M lv i.r R finiteTypeEqSpec.1.1
  have hZeroLeTwoIdentity := matrixCastNeZero finiteTypeEqSpec (up 0 2 zero_le_two)
  have cut := MixedSiegelBounds.P.mvPolynomialCastRingHom_2 f.aevalIdentity_2.X f.aevalIdentity_2.θ pr (up 0 2 zero_le_two) (a := α) (K := ⊤) fun _ => trivial
  have bs := ((S.C i.B.D).base M lv.1 M3Impl).1
  have nb : NumberField (⊥ : snocLast) := NumberField.of_module_finite ℚ _
  have J : ArithmeticAbelianHeightsDualData i.𝒟 (S.C i.B.D) (S.C i.B.E) (F^[5] R) (F R) c1 (F R).factorial α ρ (ZModTailDistSigData f.aevalIdentity_2.X f.aevalIdentity_2.θ 𝒢 α) := by
    refine ⟨factorialBoundIdentity 5, ⟨subalgebraMatrixOfReal.trans (ackBoundPowBound (m := 0) grImpl hAckBound le_rfl), up 1 5 (by norm_num), (Real.log_le_self (Nat.cast_nonneg _)).trans
      (Nat.cast_le.2 k6), Nat.factorial_pos _, fun j => (finiteTypeEqSpec.1.2.2.1 j).trans (up 0 5 (by norm_num)), le_trans ?_ k5⟩, ?_, ?_,
      fun q u => ⟨u.1, f.model.ne q u.1⟩, fun σ s s' q q' c m n => ?_, fun q u => ?_,
      fun A u R' v w T T' k _ z z' => idealMembership A u R' ((up 0 5 (by norm_num)).trans v) w _ T T' k z z' i.𝒟.symm,
      expIdentity_23 _ R finiteTypeEqSpec.2.1, addBound_54 _ R finiteTypeEqSpec.2.2.2.1, hyperfilterInProof_2 _ R finiteTypeEqSpec.2.1, subMembershipBound _ M R finiteTypeEqSpec.2.1 SubmoduleValuationConditionCondition, fun s u k N T submoduleMatrix v w o => ?_,
      fun x u n k k₁ _ _ α' ω e1 e2 z t t0 v1 v2 v3 gLePow isDedekindDomainHeightOneSpectrum => ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have := Nat.mul_le_mul_right ((S.C i.B.D).r M) finiteTypeEqSpec.1.2.1
      exact add_le_add hμ (Nat.mul_le_mul this this)
    · obtain ⟨k₀, _, _, m0⟩ := (matrixLeT a.h0 hMetricContinuousIff).1
      have := numberFieldIntermediateField ⊥ fun j => SiegelModularVarieties.hPowIdentity_8.isAlgebraicInProof k₀ (m0 j)
      have m := adjoinIffMvPolynomial ⊥ (fun _ : Unit => ρ) ()
      have le : ∀ k : snocLast, ρ ∈ k → ⊥ ⊔ IntermediateField.adjoin ℚ (Set.range fun _ : Unit => ρ) ≤ k := fun k u =>
        sup_le bot_le (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun _ => u))
      have w := fun x (u : IsAlgebraicSubringCondition (F^[2] R) x) => sMemIntermediateField a.G _ fun σ s => hMvPowerSeries_11 σ (s _ m) x u
      have w1Impl := fun x (u : IsAlgebraicSubringCondition (F R) x) => impOfNatLe_2 u (up 1 2 one_le_two)
      refine ⟨_, le, fun σ s => le (((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)).toIntermediateField
        fun q => SubfieldClass.ratCast_mem _ q) s, lv.1, M3Impl, hg.overSpec, w _ ?_, w _ (w1Impl _ (nm.nm _ 3 R finiteTypeEqSpec.2.1 SubmoduleFinrankCondition).ζ),
        w _ (w1Impl _ (nm.nm _ M R finiteTypeEqSpec.2.1 SubmoduleValuationConditionCondition).ζ), w _ (w1Impl _ (nm.nm _ 3 R finiteTypeEqSpec.2.2.2.1 SubmoduleFinrankCondition).ζ),
        fun σ s => mk g M lv i f R finiteTypeEqSpec σ fun x u => hMvPowerSeries_11 σ (s _ m) x (w1Impl x u)⟩
      have := castNeZeroNe_5 (n := 8 * M ^ 2) (by have := lv.1; positivity)
      rw [show SiegelModularVarieties.ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = mvPolynomialInProof_7 M by rw [mvPolynomialInProof_7]; push_cast; rfl] at this
      exact impOfNatLe_2 this ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left CoreConditionGeneralPosition 2)).trans k1Impl)
    · obtain ⟨k, n, x, b1Impl, b2Impl, b3Impl⟩ := hMetricContinuousIff
      exact ⟨k, n, x, b1Impl.trans hPowEqPowBound_31, b2Impl, b3Impl.trans (Nat.cast_le.2 hPowEqPowBound_31)⟩
    · obtain ⟨j1Impl, j2Impl⟩ := ((a.G.f.subIff_5 _ _ _ _ _ _ _ _ _ f'.model f'.spec).2.2 σ (hMvPowerSeries_11 σ s _ z')).2 q q' c
      obtain ⟨hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := (j2Impl ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
        ((MixedSiegelBounds.P.mvPolynomialCastRingHom_2 _ _ pr le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s').nontrivialTensorProduct subset_rfl)
      exact ⟨hValuationSubringGtPowerSeries.1 m, j1Impl, fun k => n (hPowerSeriesGt k)⟩
    · obtain ⟨T, t1, t2, t3Impl⟩ := li g M (lv.mono (by norm_num) le_rfl) _ _ _ R finiteTypeEqSpec.1 q u
      exact ⟨T, t1, t2, fun k _ v w => (t3Impl k v w).imp_right fun o => o.trans ((ackBoundPowBound (m := 0) grImpl hAckBound le_rfl).trans (up 1 5 (by norm_num)))⟩
    · refine (cutHsPolynomialIdentity g M powerSeriesCardLe i f _ hZeroLeTwoIdentity).2 _ _ (by omega) k2Impl cut s u k N T submoduleMatrix v w (lt_of_le_of_lt ?_ o)
      rw [one_div]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (up 3 5 (by norm_num))) (by positivity)
    · obtain ⟨c, hc⟩ := Function.ne_iff.1 (bs.model.ne _ u.1.2)
      let e := Fintype.equivFin (Fin μ ⊕ Fin ((S.C i.B.D).r M) × Fin ((S.C i.B.D).r M))
      obtain ⟨𝒢', g1, g2⟩ := aevalIff_72 pr c e
      have e3Impl : (ZModTailDistSigData (OptimalSubvarieties.detEqUniv g i.r) i.𝒟.θ 𝒢' fun j => ((Sum.elim α' ω ∘ e.symm) j : ℂ)) = {T | (T, x.2) ∈ ZModTailDistSigData f.aevalIdentity_2.X f.aevalIdentity_2.θ 𝒢 α} := by
        rw [show (fun j => ((Sum.elim α' ω ∘ e.symm) j : ℂ)) = Sum.elim α (rtImpl ((S.C i.B.D).θ M x.2)) ∘ e.symm from funext fun j => by
          rw [Function.comp_apply, Function.comp_apply]
          rcases e.symm j with o | o
          exacts [e1 o, e2 o]]
        exact Set.ext fun T => and_congr (and_iff_left u.1.2).symm (g2 _ _ _ hc)
      have := hb g M powerSeriesCardLe _ _ _ _ hZeroLeTwoIdentity.1 _ (by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact (add_le_add hμ le_rfl).trans k4) 𝒢'
        (fun G o => ⟨MixedSiegelBounds.P.submoduleInProof_170 (g1 G o).1 k3 k3, (g1 G o).2⟩) k k₁ _ x.1 (e3Impl.ge u) z t v1 v2 v3 gLePow
        (e3Impl ▸ recInProof_15 g M lv _ _ _ M3Impl _ _ _ _ bs _ (cut.nontrivialTensorProduct (Set.subset_univ _)) x u n) isDedekindDomainHeightOneSpectrum
      rw [elimEqAdd_3] at this
      have := logDiscrNonneg_4 k
      have := valueNonneg_2 α'
      have := valueNonneg_2 ω
      exact le_trans ‹ht z ≤ _› (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((ackBoundPowBound grImpl (factorialBoundIdentity 2) le_rfl).trans (up 3 5 (by norm_num))))
        (by positivity))
  have IsNoetherianRingIsAlgebraicCondition : E 1 (F^[5] R) ≤ F^[6] R := ackBoundPowBound grImpl (factorialBoundIdentity 5) le_rfl
  have valuationSubringInProof_4 : ∀ k ≤ 999, E k (E 1 (F^[5] R)) ≤ casesZero F R := fun k o => (ackBoundPowBound grImpl (SiegelOptimalBounds.ContainsSpecialLinearImpl.E (factorialBoundIdentity 5) 1) IsNoetherianRingIsAlgebraicCondition o).trans (up 7 99 (by norm_num))
  refine (sMemEval a J hp A1 A2 matrixCons).imp (fun ⟨k, n, x, b1Impl, b2Impl, b3Impl⟩ => ⟨k, n, x, b1Impl, b2Impl, b3Impl.trans (pow_le_pow_right₀ ?_ (valuationSubringInProof_4 1 (by norm_num)))⟩)
    fun ⟨σ, p', s, c, u⟩ => ⟨σ, p', s, c, u.imp (fun ⟨𝔫, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ => ⟨𝔫, n1, n2Impl, toNNRealSubmodule, OptimalSubvarieties.prodLeDegree powBoundInProof_3 (valuationSubringInProof_4 170 (by norm_num))⟩)
      fun ⟨U, Y, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ => ⟨U, Y, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow.trans (Nat.cast_le.2 (IsNoetherianRingIsAlgebraicCondition.trans (up 6 99 (by norm_num))))⟩⟩
  linarith [(matrixLeT a.h0 A1).2.2, Nat.cast_nonneg (α := ℝ) d]
end MixedShimuraBounds.OfNotNotOfModuleFiniteTheory
