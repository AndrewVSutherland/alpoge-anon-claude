import P.TranscendenceValuations.SmoothHypersurfaceCharts.Count2
import P.ShafarevichVarieties.EffectiveVarietyCounts.EffectiveData2
import P.ShafarevichVarieties.EffectiveVarietyCounts.AddBoundPderivGtMap
import P.ShafarevichVarieties.EffectiveVarietyCounts.PrimrecComputable

set_option autoImplicit false
noncomputable section

open MvPolynomial NumberField SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl ProjectiveVarieties.E ProjectiveVarieties.B ProjectiveVarieties.C
open Filter hiding map

namespace ProjectiveVarieties.K.GeneralPositionImpl

def HFCondition (D : CardSubMembershipCondition) (k E : ℕ) : Prop := 0 < D.a ∧ D.n + 1 ≤ D.N → (∀ j, (D.G j).IsHomogeneous D.d) →
  (∀ e ≤ k, EvalSubalgebraConditionCondition (D.N - (D.n + 1)) D.d e D.G) → TotalDegreeEvalCondition k D.G → IsHomogeneousEvalCondition_6 D.n D.d D.a D.e D.G →
  SubalgebraSubalgebraCondition (existsNeZeroInjective D.y) (D.N - (D.n + 1)) D.e D.G → ∃ p ≤ k, ∃ τ : Fin p → ℂ, ValConditionCondition E k D.y τ ∧ SubalgebraEffectiveFormCondition D.n k D.G D.y τ

theorem all : ConductorGenConditionEffectiveData → CharZeroAlgebraicClosureCondition_2 → GeneralTypeCondition → GenIsPrimeCondition → CharZeroAdjoinCondition_2 → CharZeroIntermediateFieldCondition_17 → CharZeroAlgebraicClosureCondition_4 → ValuationSubringCondition_6 → E.SubMonotoneRelRelMapData HFCondition := by
  rintro o fb valuationLtIsAlgebraic ii aevalMemSubmodule_2 traceEqZero bi pderivGt ⟨s, N, n, d, a, b, e, T, G, y, g⟩
  by_cases h1 : ∀ k, EvalSubalgebraConditionCondition (N - (n + 1)) d k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h1
    exact ⟨k, fun _ _ _ h => (hk (h k le_rfl)).elim⟩
  by_cases h2 : ∀ k, TotalDegreeEvalCondition k G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h2
    exact ⟨k, fun _ _ _ _ h => (hk h).elim⟩
  by_cases h3 : (0 < a ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧ IsHomogeneousEvalCondition_6 n d a e G ∧ SubalgebraSubalgebraCondition (existsNeZeroInjective y) (N - (n + 1)) e G
  swap
  · exact ⟨0, fun _ p q _ _ r t => (h3 ⟨p, q, r, t⟩).elim⟩
  obtain ⟨⟨a0, hN⟩, hG, gt, rc⟩ := h3
  have smImpl := (o.shafarevichVarietiesIffRoot N d ℂ _ G hG _).2 h1
  have pr := (ii N d ℂ _ G hG _ smImpl).2 h2
  have fa : IsHomogeneousGenCondition n d 0 0 G := ⟨hG, smImpl, 0, (o.genCondition N d ℂ _ G hG n 0 0 0 hN smImpl).1 ⟨fun _ _ => 1,
    fun _ _ => by simpa using isHomogeneous_one (Fin N) ℂ, fun x _ => ⟨⟨⟨n, hN⟩, Fin.elim0, by simp⟩,
      fun _ _ _ _ _ _ => by simp⟩⟩⟩
  obtain ⟨K, _, _, _, z, rfl, top⟩ := SmoothHypersurfaces.EffectiveFormImpl.derivativeEqSubmodule.gen y
  have sub : ∀ O : Set K, 0 ∈ O → (∀ i, z i ∈ O) → existsNeZeroInjective (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' O := fun O analyticAtInProof l => by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨0, analyticAtInProof, map_zero _⟩, ⟨z i, l i, rfl⟩]
  obtain ⟨G₀, rfl, hG₀⟩ := IooHasDerivAtCondition.transitionMapImpl (algebraMap K ℂ) G
    (fun j α => Set.image_subset_range _ _ (sub Set.univ trivial (fun _ => trivial) ((rc.1 j).2 α))) hG
  obtain ⟨φ, hφ⟩ := IooHasDerivAtCondition.lift (K := K)
  have f₀ := IooHasDerivAtCondition.evalEqZero_3 o.hMap_49 _ G₀ hG₀ fa
  obtain ⟨R, _, _, x, g₀, t₀, ge⟩ := o.effectiveInProof_2 N n d K _ G₀ f₀ (IooHasDerivAtCondition.degreeOfEqMinpoly o.field o.gen φ _ (by rwa [IooHasDerivAtCondition.bbImpl, hφ]))
  obtain ⟨pt, -, -, ex⟩ := o.effectiveInProof N d K R _ G₀ x hG₀ g₀
  obtain ⟨R₁, _, _, j₁, l₁⟩ := (ex _ (algebraMap K (AlgebraicClosure K))).1
  obtain ⟨R₂, _, _, j₂, l₂⟩ := (ex ℂ (algebraMap K ℂ)).1
  obtain ⟨g₂, -, q₂⟩ := (ex ℂ _).2 R₂ j₂ ge l₂
  obtain ⟨w, hw⟩ := IooHasDerivAtCondition.trdegEqCardinal (l₂.2.2.trans t₀)
  obtain ⟨D, hD⟩ := (o.vEqZero ℂ R₂ (o.effectiveInProof N d ℂ R₂ _ _ _ hG g₂).2.1 (Fin n) w hw).1.exists
  obtain ⟨p, m, τ, π, i1Impl, i2Impl, i3Impl, i4Impl⟩ := fb N n d K R R₁ _ _ z G₀ x j₁ top f₀ pt t₀ ge
    (q₂.1 (valuationLtIsAlgebraic N n d ℂ R₂ _ _ _ w D fa g₂ hD a e a0 gt)) l₁
  obtain ⟨M, f, pairIdentity, fr⟩ := aevalMemSubmodule_2 K p m {Set.range z} τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range z, top⟩)
    (Set.finite_singleton _) (fun T q => by rw [q]; exact ⟨Set.finite_range z, top⟩) i1Impl i2Impl fun O hO => by
      have h := i4Impl O hO
      rw [show {u | (∀ i, z i ∈ O) ∧ SubtypeCondition (N - (n + 1)) O G₀ → O.valuation u = 1} =
        {u | (∀ i, z i ∈ O) → O.valuation u = 1} from Set.ext fun u => ⟨fun k l => k ⟨l,
          (pderivGt.1 N _ e K ℂ _ _ G₀).2 O _ (sub O O.zero_mem l) rc⟩, fun k l => k l.1⟩] at h
      simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using h
  have c1 := traceEqZero _ K p M z τ f top i1Impl pairIdentity fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q
  have c2 := bi N n d p _ K R₁ _ φ z τ (toAffinePoint _ G₀) _ top (fun j => (hG₀ j).map _) ((ex _ _).2 R₁ j₁ ge l₁).1 (l₁.2.2.trans t₀) i3Impl
  rw [IooHasDerivAtCondition.bbImpl, ← Function.comp_assoc, ← Function.comp_assoc, ← RingHom.coe_comp, hφ] at c2
  obtain ⟨k, ⟨k1Impl, k2Impl⟩, k3⟩ := ((c1.and c2).and (eventually_ge_atTop p)).exists
  exact ⟨k, fun E _ _ _ _ _ _ => ⟨p, k3, _, ((o.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, k1Impl E⟩, k2Impl⟩⟩


theorem aMemIntermediateField : ConductorGenConditionEffectiveData → GenGeneralTypeCondition → GenIsPrimeCondition → PrimrecNumberFieldCondition → NumberFieldFinrankCondition_84 → ValuationSubringCondition_6 → ComputableCondition_4 HFCondition → NumberFieldFinrankCondition_85 := by
  rintro o ⟨cm, pm, hm⟩ ir ⟨E, pE, ch, primrecGtUnpair_2, hh⟩ ⟨cbImpl, pb, hb⟩ ⟨r1, ce, valuationLtOne_3, r2⟩ arrGt
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((o.searchInProof _ _).2 a b).1
  obtain ⟨cf, pf, hf⟩ := arrGt (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  obtain ⟨g, subringInProof_22, lamBinEntropy, logLeNatAbs⟩ := o.effectiveInProof_5 (fun u => (2 * u) ^ ch u)
    ((o.searchInProof _ _).2 ((o.searchInProof _ _).2 (Computable.const 2) Computable.id).2.1 primrecGtUnpair_2).2.2.1
  obtain ⟨e₀, p0, e0⟩ : ∃ e₀ : ℕ → ℕ, Computable e₀ ∧ ∀ σ, e₀ σ = ce (σ + σ + 1) :=
    ⟨_, valuationLtOne_3.comp (ad (ad .id .id) (.const 1)), fun _ => rfl⟩
  obtain ⟨s₁, p1, e1⟩ : ∃ s₁ : ℕ → ℕ, Computable s₁ ∧ ∀ σ, s₁ σ = σ + σ + cm σ + e₀ σ + e₀ σ :=
    ⟨_, ad (ad (ad (ad .id .id) pm) p0) p0, fun _ => rfl⟩
  obtain ⟨s₂, p2, e2⟩ : ∃ s₂ : ℕ → ℕ, Computable s₂ ∧ ∀ σ, s₂ σ = s₁ σ + cf (s₁ σ) + cf (s₁ σ) :=
    ⟨_, ad (ad p1 (pf.comp p1)) (pf.comp p1), fun _ => rfl⟩
  refine ⟨fun σ => cbImpl (s₂ σ) * (g (s₂ σ) + 1), ((o.searchInProof _ _).2 (pb.comp p2) (ad (subringInProof_22.comp p2) (.const 1))).2.1, ?_⟩
  intro σ N n d s M K _ _ G hσ M0 finsuppAntidiagIffDegree gt go
  have nN := ((o.bGt N n K _).2 ((o.bGt N n K _).1 d 0 0 finsuppAntidiagIffDegree).1).2.2 inferInstance
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨e, le, y, rc, derivationGtGt⟩ := r2 (σ + σ + 1) N _ d (s + 1) M K G (by omega) M0 gt.1.1 go
  have submoduleArgProdGt := (r1 N _ e K ℂ _ φ G).1 _ rc
  rw [existsNeZeroInjective, Set.image_insert_eq, map_zero, ← Set.range_comp] at submoduleArgProdGt
  have fa := ((o.gen N K _ G).2.2.2 ℂ φ).2.2.2 n d 0 0 gt.1
  have modelInProof_6 := ((o.sat N K _).2.2.2.2.2.2 ℂ φ).2.2.2.2 n d 0 0 finsuppAntidiagIffDegree
  rw [IsAlgebraicAffineHeightCondition.inrBoundIdentity_9 o] at modelInProof_6
  have pr : (inrBound (gen (toAffinePoint φ G))).IsPrime := by
    obtain ⟨P, a, b, -⟩ := finsuppAntidiagIffDegree.integral ℂ φ
    rwa [← IsAlgebraicAffineHeightCondition.inrBoundIdentity_9 o, ← show P = inrBound _ from Ideal.ext b]
  have ga : IsHomogeneousEvalCondition_6 n d (cm σ) e (toAffinePoint φ G) := by
    obtain ⟨pairIdentity, R, _, _, x, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := gt
    obtain ⟨⟨R', _, _, j, valuationEqMatrix⟩, up⟩ := (o.effectiveInProof N d K R _ G x pairIdentity.1 g1).2.2.2 ℂ φ
    obtain ⟨a, -, b⟩ := up R' j continuousLinearMapInProof valuationEqMatrix
    obtain ⟨z, hz⟩ := IsAlgebraicAffineHeightCondition.trdegEqCardinal (valuationEqMatrix.2.2.trans g2)
    have := charZero_of_injective_algebraMap (algebraMap ℂ R').injective
    obtain ⟨D, hD⟩ := (o.smoothHypersurfaces ℂ R').2.1 n z hz.1
    refine (hm σ).2 N n d ℂ R' _ _ _ z D fa a ⟨(o.effectiveInProof N d ℂ R' _ _ _ fa.1 a).2.1, hz, hD⟩ (by omega) modelInProof_6 (b.2 subgroupInProof_2) e fun l => ?_
    obtain ⟨q, -, u⟩ := submoduleArgProdGt.2 l
    exact Ideal.mem_span_range_iff_exists_fun.2 ⟨q, u.symm⟩
  have a0 := e0 σ
  have a1 := e1 σ
  have a2 := e2 σ
  obtain ⟨k, prodEqZero, h⟩ := hf (s₁ σ) ⟨s, N, n, d, cm σ, 0, e, ce (σ + σ + 1), toAffinePoint φ G, φ ∘ y, 1⟩ ⟨show s + N + n + d + cm σ + 0 + e + ce (σ + σ + 1) ≤ s₁ σ by omega,
    fun j => (fa.1 j).totalDegree_le.trans (show d ≤ s₁ σ by omega)⟩
  obtain ⟨p, lp, τ, c1, c2⟩ := h ⟨(hm σ).1, nN⟩ fa.1 (fun e _ => (o.shafarevichVarietiesIffRoot N d ℂ _ _ fa.1 _).1 fa.2.1 e)
    ((ir N d ℂ _ _ fa.1 _ fa.2.1).1 pr k) ga submoduleArgProdGt
  obtain ⟨τ, rfl, c3Impl⟩ := ((o.transfer _ K ℂ φ _ k p y).2 τ).1 c1
  have l1 : (1 : ℝ) ≤ 1 + Real.log M + Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    linarith [Real.log_natCast_nonneg M, Real.log_intCast_nonneg (discr K)]
  have hτ := fun a => (hh (s₁ σ + k + k) k p M _ K y τ (by omega) lp M0 c3Impl derivationGtGt a).trans (mul_le_mul_of_nonneg_right
    (show ((2 * Module.finrank ℚ K : ℝ)) ^ ch (s₁ σ + k + k) ≤ ((2 * (s₁ σ + k + k)) ^ ch (s₁ σ + k + k) : ℕ) by
      exact_mod_cast Nat.pow_le_pow_left (by omega) _) (zero_le_one.trans l1))
  beta_reduce
  generalize 1 + Real.log M + Real.log |(discr K : ℝ)| = B at l1 hτ ⊢
  refine IsAlgebraicAffineHeightCondition.up (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (le_of_eq (by rw [Nat.cast_mul, mul_assoc]))
    (hb (s₂ σ) N n d k _ p K _ φ G y τ ((g (s₂ σ) + 1 : ℕ) * B) (by omega)
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (Nat.succ_pos _)) l1) gt c2 fun a => (hτ a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((logLeNatAbs (s₁ σ + k + k)).trans (lamBinEntropy (show s₁ σ + k + k ≤ s₂ σ by omega))).trans (Nat.le_succ _))) (zero_le_one.trans l1)))


section
open EffectiveDefinability EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43
attribute [local irreducible] EvalSubalgebraConditionCondition TotalDegreeEvalCondition IsHomogeneousEvalCondition_6 ValConditionCondition SubalgebraEffectiveFormCondition SubalgebraCondition subalgebraInProof elimInProof_7 existsNeZeroInjective TotalDegreeMatrixCondition EffectiveDefinability.subalgebraInProof_5.matrixInProof_24 MatrixPderivGtNotAndCases Dt PrimrecPrimrecRelCondition EncPrimrecCondition

theorem arrGt : EffectiveData → ProjectiveVarietiesCondition_40 → ProjectiveVarietiesCondition_27 → ProjectiveVarietiesCondition_13 HFCondition := by
  intro o gt bi Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have K : SchemeBranchSmoothCurveIntegralData := o.toLogPairUnpairMoreSearchData.toSchemeBranchSmoothCurveIntegralData
  have y := fractionRingSubring K hN
  have s1 : PrimrecPredEncCondition Γ fun z => (D z).s + 1 := addGt_3 K hs (coeffEqSupport 1)
  have n1 : PrimrecPredEncCondition Γ fun z => (D z).n + 1 := addGt_3 K hn (coeffEqSupport 1)
  have hc : PrimrecPredEncCondition Γ fun z => (D z).N - ((D z).n + 1) := subGt_4 K hN n1
  have fromRowsEqMul := fractionRingSubring K s1
  have aevalIff_5 := fractionRingSubring K hT
  have a1 := analyticAtGtPolynomial K (normLeHouse K (coeffEqSupport 1) ha) (normLeHouse K n1 hN)
  have sz := (o.effectiveInProof_4.1 Γ _ aevalIff_5).1 (fun z => (D z).y) hy
  have m := sigmaInProof_2 K Γ fun z => Fin ((D z).s + 1)
  have q := fun Z b hZImpl hb => (o.effectiveInProof_4.1 (Γ.ixImpl fun z => Fin ((D z).s + 1)) _ (pYImpl K m y)).2 Z (fun z => (D z.1).G z.2) b hZImpl hG hb
  have a2 := natGt K fromRowsEqMul (q (fun _ => Set.univ) (fun z => (D z.1).d) (CardMvPolynomialCondition_2.univMembership_4 K _) (oneLtValuation K m hd :)).2.2.1
  have a3 := ClosedConditionSubmoduleCondition.mvPolynomialUnivLe K hk (Φ := fun z e => EvalSubalgebraConditionCondition ((D z).N - ((D z).n + 1)) (D z).d e (D z).G) fun Δ σ c e heImpl =>
    (o.effectiveInProof_9 Δ _ (pYImpl K c fromRowsEqMul) (fun b => (D (σ b)).N) (fun b => (D (σ b)).G) (oneLtValuation K c hN :) (CardMvPolynomialCondition_2.morMvPolynomialGt K c (G := fun z => (D z).G) hG :)
      (fun b => (D (σ b)).N - ((D (σ b)).n + 1)) (fun b => (D (σ b)).d) e (oneLtValuation K c hc :) (oneLtValuation K c hd :) heImpl).1
  have g := gt Γ _ fromRowsEqMul (fun z => (D z).N) (fun z => (D z).G) hN hG (fun z => (D z).n) (fun z => (D z).d) fun z => (D z).a
  have a4Impl := (g k hn hd ha hk).1
  have ackBound_2 := (g (fun z => (D z).e) hn hd ha he).2
  have ackBound_3 := natGt K fromRowsEqMul (q (fun z => existsNeZeroInjective (D z.1).y) (fun z => (D z.1).e)
    (pS K m (S := fun z => {u : Unit → ℂ | u () ∈ existsNeZeroInjective (D z).y}) sz :) (oneLtValuation K m he :)).2.1
  have sg := (o.effectiveInProof_3.2 Γ _ fromRowsEqMul (fun z => (D z).N) (fun z => (D z).G) hN hG).2 _ hc
  have mvPowerSeries_4 := derivationGtGt_2 K fromRowsEqMul (submoduleZMod_12 K (derivationGt K fromRowsEqMul hc) (derivationGt K y hc))
  have a7 := algebraicIndependentElim K y (Φ := fun z l => SubalgebraCondition (existsNeZeroInjective (D z).y) (D z).e (elimInProof_7 ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ (D z).e)) fun Δ σ c l hl => by
    have p := o.effectiveInProof_3.1 Δ _ (pYImpl K c y)
    have x := p.1 l hl
    exact o.effectiveInProof_4.2.1 Δ _ (pYImpl K c mvPowerSeries_4) (fun b => (D (σ b)).N) (fun b => elimInProof_7 ((D (σ b)).N - ((D (σ b)).n + 1)) (D (σ b)).G) (oneLtValuation K c hN :)
      (CardMvPolynomialCondition_2.morMvPolynomialGt K c (G := fun z => elimInProof_7 ((D z).N - ((D z).n + 1)) (D z).G) sg :) (fun b => existsNeZeroInjective (D (σ b)).y) (fun b => (D (σ b)).e)
      (fun b => X (l b) ^ (D (σ b)).e) (pS K c (S := fun z => {u : Unit → ℂ | u () ∈ existsNeZeroInjective (D z).y}) sz :) (oneLtValuation K c he :)
      ((p.2.2.1 _ _ x x).2.2.2.1 (fun b => (D (σ b)).e) (oneLtValuation K c he :))
  have ackBound_5 := bddSigmaLe K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, ValConditionCondition (E z) (k z) (D z).y τ ∧ SubalgebraEffectiveFormCondition (D z).n (k z) (D z).G (D z).y τ)
    fun Δ σ c p hp => nodeInProof K (fractionRingSubring K hp) (Φ := fun b τ => ValConditionCondition (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
      SubalgebraEffectiveFormCondition (D (σ b)).n (k (σ b)) (D (σ b)).G (D (σ b)).y τ) fun Θ ρ c' τ hτ => by
      have u := renameEqCoeff K c c'
      have v := pV K u (x := fun z => (D z).y) hy
      have p' := oneLtValuation K c' hp
      exact analyticAtGtPolynomial K (o.searchInProof_7 Θ _ (pYImpl K u aevalIff_5) (fun b => E (σ (ρ b))) (fun b => k (σ (ρ b))) (fun b => p (ρ b)) (fun b => (D (σ (ρ b))).y) τ (oneLtValuation K u hE :)
        (oneLtValuation K u hk :) p' v hτ) (bi Θ (fun b => D (σ (ρ b))) (fun b => k (σ (ρ b))) (oneLtValuation K u hs :) (oneLtValuation K u hN :) (oneLtValuation K u hn :) (oneLtValuation K u hd :)
        (oneLtValuation K u ha :) (oneLtValuation K u hb :) (oneLtValuation K u he :) (oneLtValuation K u hT :) (oneLtValuation K u hk :) (CardMvPolynomialCondition_2.morMvPolynomialGt K u (G := fun z => (D z).G) hG :) v
        (pV K u (x := fun z (w : Fin (D z).N × Fin (D z).N) => (D z).g w.1 w.2) hg :) (fun b => p (ρ b)) τ p' hτ)
  exact continuousAtGt (integrableGtNorm K a1 (integrableGtNorm K a2 (integrableGtNorm K a3 (integrableGtNorm K a4Impl (integrableGtNorm K ackBound_2 (integrableGtNorm K (analyticAtGtPolynomial K ackBound_3 a7) ackBound_5)))))) fun _ => Iff.rfl

end

theorem schemeSettingTop (o : ConductorGenConditionEffectiveData) (f : EffectiveData) (q : GaugeEffectiveData) (starIdentity_2 : E.ComputableConditionCondition) (fb : CharZeroAlgebraicClosureCondition_2) (aevalMemSubmodule_2 : CharZeroAdjoinCondition_2) (traceEqZero : CharZeroIntermediateFieldCondition_17)
    (ch : PrimrecNumberFieldCondition) : ComputableSizedCondition_2.ComputableNumberFieldCondition :=
  have ga := q.gauge o
  have sz := q.hMap_116 o (aMemIntermediateField o (q.hMap_80 o ga (q.dualInProof_17 o)) (q.hMap_99 o) ch (q.hMap_136 o) (q.hMap_85 o)
    (starIdentity_2 _ (arrGt f (q.effectiveData_2 f) (q.effectiveData f)) (all o fb (q.hMap_87 o ga) (q.hMap_99 o) aevalMemSubmodule_2 traceEqZero (q.hMap_101 o) (q.hMap_85 o))))
    (q.hMap_100 o)
  q.effective o sz (q.hMap_125 o sz) (q.hMap_106 o) (q.hMap_141 o) (q.hMap_91 o)

end ProjectiveVarieties.K.GeneralPositionImpl
