import P.TranscendenceValuations.SmoothHypersurfaceCharts.Count2
import P.ShafarevichVarieties.GoodReductionOfForms.IsForm
import P.ShafarevichVarieties.SmoothVarietyCounts.HeightTransfer3
import P.ShafarevichVarieties.ComputableHeightBounds.IdealLeOne
import P.ShafarevichVarieties.ComputableHeightBounds.TransitionMap
import P.ShafarevichVarieties.ComputableHeightBounds.CenterInvariant
import P.ShafarevichVarieties.ComputableHeightBounds.ComputableMap
import P.ShafarevichVarieties.FlatIntegralModels.ComputableMap

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl ProjectiveVarieties.E ProjectiveVarieties.E.CharZeroIsAlgClosedCondition_6
open Filter hiding map

namespace ProjectiveVarieties.K.ProjectiveVarietiesCondition_3

def InrGtCondition (D : CardSubMembershipCondition) (k E : ℕ) : Prop := 0 < D.a ∧ True → D.MatrixMvPolynomialMatrixZeroLocus k → CoeffMatrixCondition (existsNeZeroInjective D.y) (D.N - (D.n + 1)) D.e (inrGt_2 D.G) →
  ∃ p ≤ k, ∃ τ : Fin p → ℂ, ValConditionCondition E k D.y τ ∧ MatrixAlgCondition k (inrGt_2 D.G) D.y τ

def FinrankDiscrCondition_5 : Prop := NumberFieldCondition_42 fun _ c _ N n d _ _ K _ _ F => True → ∀ M : ℕ, 0 < M →
  (subalgebraMvPolynomial M fun O => MvPolynomialSubtypeCondition (N - (n + 1)) d O F) → NumberFieldFinrankCondition_66 (c * finrank ℚ K) (valuationLePow c (finrank ℚ K) (M * |(discr K : ℝ)|)) F

theorem powEqDet (o : CramerGeneratesSolutionsGlobalData) (e : SizedSizedTransferSearchData) (valuationLtIsAlgebraic : ValuationSubringCondition_7) : IsHomogeneousCondition_2 → E.CoeffFinrankCondition → FinrankCondition_2 → PrimrecNumberFieldCondition → ComputableCondition_4 InrGtCondition → FinrankDiscrCondition_5 := by
  rintro gi ⟨c1, h1, H1⟩ ⟨cm, hm, MvPolynomialIsHomogeneousCondition⟩ ⟨E, pE, c3Impl, h3, H3Impl⟩ fd
  obtain ⟨c2, h2, H2⟩ := fd (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.searchInProof _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.searchInProof _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have isUnitComap : Computable fun σ => σ + c2 (σ + c1 σ + c1 σ) := ad i0 (h2.comp (ad (ad i0 h1) h1))
  have cW : Computable fun u => cm u * (1 + 1) + ((c3Impl u + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 :=
    ad (ad (mu hm (cs _)) (ad (ad (mu (ad h3 (cs 1)) (cs _)) (ad (ad ((e.searchInProof _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)
  refine ⟨_, cW.comp isUnitComap, fun σ s N n d a b K _ _ F sz a0 g b0Impl M M0 valuationLtOne => ?_⟩
  obtain ⟨H, H0, hH⟩ := CharZeroIsAlgClosedCondition_6.factorialBound o.smoothHypersurfaces_3 F
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH valuationLtOne
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, hDLeG, instLogDetMax, ap, gc'⟩ := existsMvPolynomialIdeal o valuationLtIsAlgebraic gi g φ y gc
  obtain ⟨k, powEqMul_2, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (instLogDetMax j).trans (by omega)⟩
  obtain ⟨p, mulIdentity_5, τ', traceEqZero, mv⟩ := P ⟨a0, b0Impl⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, hComputable_24⟩ := ((e.transfer _ K ℂ φ (E k) k p y).2 τ').1 traceEqZero
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c2 (σ + c1 σ + c1 σ) := ⟨_, rfl⟩
  have ht := H3Impl u k p _ _ K y τ (by omega) mulIdentity_5 (Nat.mul_pos M0 d.factorial_pos) hComputable_24 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have injectiveNeSubmatrix : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  simp only [← hu]
  exact monoPowLePowLeft (Nat.mul_le_mul_right _ (by omega)) ((e.searchInProof_2 (cm u) _ _ _ 1 _ 1 r1 injectiveNeSubmatrix).2.2.2.2.2.2.1 (one_mul _).ge).1
    (MvPolynomialIsHomogeneousCondition u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (injectiveNeSubmatrix.trans (e.searchInProof_2 _ 0 _ 0 0 _ 1 r1 injectiveNeSubmatrix).1) (hDLeG ▸ mv) fun i =>
      impInProof_5 ((Real.exp_le_exp.2 (ht i)).trans (CharZeroIsAlgClosedCondition_6.up e.searchInProof_2 (c3Impl u) r1 M0 D1 (u := u) (by omega))) (o.smoothHypersurfaces_3 K _).1)


theorem trueGt : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ProjectiveVarietiesCondition_17 → FinrankDiscrCondition_5 → FinrankDiscrCondition_4 → E.FinrankDiscrCondition fun _ _ _ => True := by
  rintro - e ⟨c₁, k₁, h₁⟩ ⟨c₂, k₂, h₂⟩ ⟨c₃, k₃, h₃⟩
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.searchInProof _ _).2 a b).1
  have mu : ∀ {f : ℕ → ℕ}, Computable f → Computable fun σ => f σ * (1 + 1) := fun a => ((e.searchInProof _ _).2 a (.const _)).2.1
  have ke := ad (ad (mu k₂) (ad (ad k₁ k₁) (.const 1))) (.const 1)
  refine ⟨_, ad (ad (mu (k₃.comp (ad .id k₂))) (ad (ad ke ke) (.const 1))) (.const 1), fun σ s N n d a b K _ _ F l a0 g b0Impl M M0 o => ?_⟩
  obtain ⟨p, f⟩ := h₁ σ s N n d a b K F l a0 g
  have r : 1 ≤ finrank ℚ K := finrank_pos
  have D : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have X : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast M0) D
  have X' : (1 : ℝ) ≤ (M * c₁ σ : ℕ) * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos M0 p) D
  have st : ∀ (c c' : ℕ) (H : ℝ), 1 ≤ H → H ≤ valuationLePow c' (finrank ℚ K) (M * |(discr K : ℝ)|) →
      valuationLePow c (finrank ℚ K) (M * |(discr K : ℝ)| * H) ≤ valuationLePow (c * (1 + 1) + (c' + c' + 1) + 1) (finrank ℚ K) (M * |(discr K : ℝ)|) := fun c c' H H1 h => by
    have t := (e.searchInProof_2 c' c' _ 0 0 _ 0 r X).1
    exact ((e.searchInProof_2 c c _ _ 0 _ _ r (one_le_mul_of_one_le_of_one_le X H1)).2.2.1 le_rfl le_rfl ((mul_le_mul t h (by linarith) (by linarith)).trans
      (e.searchInProof_2 c' c' _ 0 0 _ 0 r X).2.2.2.1)).trans ((e.searchInProof_2 c _ _ _ 1 _ 0 r X).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨L, i₁, i₂, i₃, u, hL, hu⟩ := h₂ σ s N n d a b K F l a0 g b0Impl (M * c₁ σ) (Nat.mul_pos M0 p) fun O v => by
    rw [Nat.cast_mul, map_mul] at v
    have m := (O.valuation_le_one_iff _).2 (natCast_mem O M)
    have m' := (O.valuation_le_one_iff _).2 (natCast_mem O (c₁ σ))
    exact f O (m'.antisymm (v.ge.trans (mul_le_of_le_one_left' m))) (o O (m.antisymm (v.ge.trans (mul_le_of_le_one_right' m'))))
  have H1 := X'.trans (e.searchInProof_2 (c₂ σ) 0 _ 0 0 _ 0 r X').1
  obtain ⟨w, hw⟩ := h₃ (σ + c₂ σ) s N n d a b K F (l.trans (Nat.le_add_right _ _)) a0 g M _ M0 H1 o
    ⟨L, i₁, i₂, i₃, u, hL.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), hu⟩
  refine ⟨w, fun α => ⟨(hw α).1, fun ι => ((hw α).2 ι).trans (st _ _ _ H1 ?_)⟩⟩
  rw [Nat.cast_mul, mul_right_comm]
  exact st _ _ _ (by exact_mod_cast p) (e.searchInProof_2 0 0 _ 0 _ _ 0 r X).2.1

open EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43 in
theorem arrGt (f : LogPairUnpairMoreSearchData) (ge : ProjectiveVarietiesCondition_23) (go : InrGtCondition_5) (finsuppAntidiagIffDegree : InrGtCondition_4) : ProjectiveVarietiesCondition_13 InrGtCondition :=
  centerInvariant_5.centerInvariant f.toSchemeBranchSmoothCurveIntegralData ge go finsuppAntidiagIffDegree (fun _ => True) (fun _ _ h => continuousAtGt (normLeHouse f.toSchemeBranchSmoothCurveIntegralData h h) fun _ => by simp)
    (fun _ _ E k y τ => ValConditionCondition E k y τ) fun Γ _ E b p y τ hT => f.searchInProof_7 Γ _ (fractionRingSubring f.toSchemeBranchSmoothCurveIntegralData hT) E b p y τ

theorem all (o : CramerGeneratesSolutionsGlobalData) (e : SizedSizedTransferSearchData) (gi : IsHomogeneousCondition_2) (valuationLtIsAlgebraic : ValuationSubringCondition_7) (fg : ProjectiveVarietiesCondition_42) (fib : CharZeroValuationSubringCondition_4) (aevalMemSubmodule_2 : CharZeroAdjoinCondition_2) :
    E.SubMonotoneRelRelMapData InrGtCondition := by
  intro D
  rcases D.b.eq_zero_or_pos with b0Impl | b0Impl
  · exact (fibSwapMap o e gi valuationLtIsAlgebraic fg D).imp fun _ h E a => h E ⟨a.1, b0Impl⟩
  by_cases h : ∀ e, IsHomogeneousSubalgebraCondition D.n D.d D.a D.b e D.G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ g => (hk (g k le_rfl)).elim⟩
  by_cases c : (0 < D.a ∧ True) ∧ CoeffMatrixCondition (existsNeZeroInjective D.y) (D.N - (D.n + 1)) D.e (inrGt_2 D.G)
  swap
  · exact ⟨0, fun _ a _ b => (c ⟨a, b⟩).elim⟩
  obtain ⟨K, _, _, _, z, F, eyImpl, top, iooCarrier, aMemIntermediateField, mod⟩ := NormedAddCommGroupNormedSpace_11.transitionMapImpl o gi valuationLtIsAlgebraic D h c.2
  obtain ⟨p, m', τ, π, g, algebraicIndependentElim, hAlgebraMapNeZero_2, ga, finiteTypeEqSpec⟩ := fib _ _ _ _ _ _ K F {Set.range z} c.1.1 b0Impl aMemIntermediateField (Set.finite_singleton _)
    fun T q O _ l => mod O (Set.mem_singleton_iff.1 q ▸ l)
  obtain ⟨m, f, pairIdentity, fr⟩ := aevalMemSubmodule_2 K p m' _ τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range z, top⟩)
    (Set.finite_singleton _) (fun T q => by rw [q]; exact ⟨Set.finite_range z, top⟩) algebraicIndependentElim hAlgebraMapNeZero_2 finiteTypeEqSpec
  obtain ⟨k, l, u, v⟩ := ((eventually_ge_atTop p).and ((fg.2.2.2 _ K p m z τ f top algebraicIndependentElim pairIdentity fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q).and
      (NormedAddCommGroupNormedSpace_11.atTopAlgebraMap o e.sized top ga))).exists
  refine ⟨k, fun E _ _ _ => ⟨p, l, algebraMap K ℂ ∘ τ, ?_⟩⟩
  rw [eyImpl, iooCarrier]
  exact ⟨((e.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, u E⟩, v⟩

theorem computableGoodReductionFiniteness (k : PrimrecFactorialCondition) (cm : ComputableMonotoneCondition_2) (cn : E.NumberFieldIdealCondition_10) (up : W.CharZeroIdealCondition_4) (la : W.ModelCondition) (sumLeMul : F.NumberFieldIdealCondition_2)
    (sz : E.NumberFieldHeightOneSpectrum_21 fun _ _ _ => True) : CompactnessTopTheory.CharZeroIntermediateFieldCondition_2 := by
  obtain ⟨c, hc, h⟩ := LogIntCastNonnegLogAbsTheory.existsComputableEffectiveCase cn sz
  obtain ⟨U, hU, h'⟩ := W.hLtInProof_17.existsComputableEffectiveCase up
  obtain ⟨g, x, m, l⟩ := cm (fun σ => c σ + (2 * σ * σ + 4)) ((k _ _).2 hc ((k _ _).2 ((k _ _).2
    ((k _ _).2 (Computable.const 2) Computable.id).2.1 Computable.id).2.1 (Computable.const 4)).1).1
  exact ⟨fun σ => g (σ + U σ) + U σ, ((k _ _).2 (x.comp ((k _ _).2 Computable.id hU).1) hU).1, fun a b a0 =>
    F.fieldCase la sumLeMul (h' a b _ _ (h a b (fun N d _ => N + d + a + b) _ a0 fun N d r => ⟨le_rfl, trivial, le_rfl⟩)
      fun N d r r1 => ⟨N + d + a + b, by omega, le_add_self.trans (Nat.lt_pow_self (by omega)).le,
        Nat.pow_le_pow_right (by omega) (((l _).trans (m (by omega))).trans le_self_add)⟩)⟩

theorem addGt_16 (o : CramerGeneratesSolutionsGlobalData) (e : SizedSizedTransferSearchData) (f : LogPairUnpairMoreSearchData) (q : E.ConductorLevelGenConditionSearchData) (irredInProof_7 : IrredImpl) (searchInProof_15 : ProjectiveVarieties.IsAlgClosedMatrixCondition) (searchInProof_16 : CharZeroValuationSubringCondition_14)
    (fg : ProjectiveVarietiesCondition_42) (fib : CharZeroValuationSubringCondition_4) (aevalMemSubmodule_2 : CharZeroAdjoinCondition_2) (ch : PrimrecNumberFieldCondition) (up : W.CharZeroIdealCondition_4) (la : W.ModelCondition) (sumLeMul : F.NumberFieldIdealCondition_2) :
    CompactnessTopTheory.CharZeroIntermediateFieldCondition_2 :=
  have residueInProof := q.effectiveInProof_7 o e
  have hSearch_23 := q.hMap_84 o e
  have hConductorIdentity := q.conductor o e residueInProof hSearch_23
  have powLePowRight_3 := q.level o e hConductorIdentity
  have hSearch_17 := q.shafarevichVarietiesIffRoot o e
  have hSearch_18 := q.hMap_113 o e
  have hGenConditionIdentity := q.genCondition o e
  have hSearch_22 := q.irredGenCondition o e irredInProof_7 powLePowRight_3 hSearch_17 hSearch_18 hGenConditionIdentity
  have hEffectiveIdentity_3 := q.effectiveInProof_13 o e residueInProof
  have hSearch_4 := q.hMap_151 o e
  have hSearch := q.hMap_142 o e
  have hSearch_9 := q.hMap_140 o e
  have hEffectiveIdentity := q.effectiveInProof_4 f
  have hEffectiveIdentity_6 := q.effectiveInProof_3 f
  have hSearch_19 := q.hMap_147 f hEffectiveIdentity_6
  have hSearch_13 := q.hMap_108 f hEffectiveIdentity hEffectiveIdentity_6
  have hEffectiveIdentity_4 := q.effectiveInProof_9 f hEffectiveIdentity hEffectiveIdentity_6
  have hSearch_5 := q.hMap_120 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_19 hSearch_13 hEffectiveIdentity_4
  have hSearch_3 := q.hMap_130 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_19
  have hSearch_6 := q.hMap_131 f hEffectiveIdentity hEffectiveIdentity_6
  have hSearch_20 := q.hMap_145 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_19
  have hSearchIdentity := q.search f
  have hSearch_24 := q.hMap_122 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_19
  have hSubalgebraConditionIdentity := q.subalgebraCondition_4 f hEffectiveIdentity hEffectiveIdentity_6 hSearch_5 hSearch_6
  have hSearch_8 := q.hMap_107 o e
  have hSubalgebraConditionIdentity_2 := q.subalgebraCondition_3 o e hSearch_22 hSearch_9
  have hSearch_10 := hSearchIdentity _ hSearch_24 hSearch_8
  have hSearch_21 := hSearchIdentity _ hSubalgebraConditionIdentity hSubalgebraConditionIdentity_2
  have hEffectiveIdentity_5 := q.effectiveInProof_14 o e
  have hEffectiveIdentity_2 := q.effectiveInProof_12 o e hEffectiveIdentity_5
  have supportedInProof_2 := q.normLePow o e
  have hSearch_11 := q.hMap_115 o e hEffectiveIdentity_3 hEffectiveIdentity_2 supportedInProof_2
  have hFinrankConditionIdentity := q.finrankCondition_3 o e
  have hDetConditionIdentity_2 := q.detCondition_3 o e searchInProof_15
  have hDetConditionIdentity := q.detCondition_4 o e searchInProof_16 hDetConditionIdentity_2
  have hComputableConditionIdentity := q.computableCondition_14 o e hSearch_10
  have hSearch_14 := q.computableConditionSubalgebra o e hSearch_22 hSearch_21
  have hSearch_16 := q.hMap_112 o e hSearch hSearch_14
  have hSearch_7 := q.hMap_104 o e
  have hSearch_2 := q.hMap_134 o e hComputableConditionIdentity hSearch_16 hSearch_7
  have hSearch_15 := q.hMap_111 o e
  have hMonotoneIdentity_4 := q.monotoneInProof_31 o e hSearch_15
  have hSearch_12 := q.hMap_114 o e
  computableGoodReductionFiniteness e.searchInProof (q.effectiveInProof_5 o e) hSearch_12 up la sumLeMul (hMonotoneIdentity_4 _ (fun _ _ => monotone_const) (trueGt o e hDetConditionIdentity
    (powEqDet o e hSearch_4 hSearch_22 hSearch_11 hFinrankConditionIdentity ch (hSearchIdentity _ (arrGt f hSearch_5 hSearch_3 hSearch_20)
      (all o e hSearch_22 hSearch_4 fg fib aevalMemSubmodule_2))) hSearch_2))

end ProjectiveVarieties.K.ProjectiveVarietiesCondition_3
