import P.TranscendenceValuations.PrimeReductionFilters.HImageDisjoint
import P.TranscendenceValuations.ResidueMaps.Image2MulLinearIndependentOption
import P.TranscendenceValuations.ResidueMaps.IndFinBasis
import P.TranscendenceValuations.PrimeReductionFilters.ValRevRev
import P.TranscendenceValuations.DerivativeValuationBounds.UniformBounds2
import P.TranscendenceValuations.DerivativeValuationBounds.LeMulOfOneLeRightVars
import P.TranscendenceValuations.PrimeReductionFilters.ProveClosedDistanceConstraints
import P.TranscendenceValuations.DerivativeValuationBounds.VsIsIntegralCoeffOfDvd2

set_option autoImplicit false
namespace UniformBounds.IsAlgebraicFieldHomCongrTheory
open IntermediateField Submodule Set Filter subringInProof_27
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition ValuationCondition evalEqPow indFinBasis)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv

variable {k L σ : Type} [Field k] [Field L] [Algebra k L]

theorem degreeOfEqMinpoly [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} {u : σ → L} {i : σ} (d : IsTranscendenceBasisValuation k O u i) :
    PrImpl u (MvPolynomial.X i : MvPolynomial σ k) O := by
  have le : ∀ a : MvPolynomial σ k, O.valuation (MvPolynomial.aeval u a) ≤ 1 := fun a =>
    (O.valuation_le_one_iff _).2 (aevalMemAdjoin (elimBound_3 d) (zModIff d) a)
  refine ⟨le, by rw [MvPolynomial.aeval_X]; exact d.2.1, fun a n => ?_⟩
  obtain ⟨Q, P, rfl⟩ := IsAlgebraicFieldHomCongrTheory.split i a
  have h : O.valuation (MvPolynomial.aeval u (MvPolynomial.rename Subtype.val P)) = 1 := by
    rw [MvPolynomial.aeval_rename]
    exact mvPolynomialIdentity d P fun z => n (by rw [z, map_zero, add_zero]; exact dvd_mul_right _ _)
  rw [map_add, ← h]
  refine O.valuation.map_add_eq_of_lt_right (LT.lt.trans_eq ?_ h.symm)
  rw [map_mul, map_mul, MvPolynomial.aeval_X]
  exact (mul_le_of_le_one_right' (le Q)).trans_lt d.2.1

theorem submoduleGt_4 {W : Wf k} (R : KillingFormToSubmoduleCondition W) (L : Type) [Field L] [Algebra k L] [subringPadicAlgCl k L] : FilterSubringData filterInProof fun p => submoduleInProof_2 (W L p) :=
  ⟨fun _ => submoduleEqZero, fun _ => submoduleEqW, fun a b => ((R.mem L a).and (R.mem L b)).mono fun _ h => submoduleIdentity_15 h.1 h.2,
    fun a b => ((R.mem L a).and (R.mem L b)).mono fun _ h => submoduleIdentity_6 h.1 h.2⟩

theorem isLocalRingIffValuation [CharZero k] [Algebra.IsAlgebraic ℚ k] (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (existsMvPolynomialTotalDegree : UniformBounds.IsIntegralComapCondition) {W : Wf k} (R : KillingFormToSubmoduleCondition W) [g : subringPadicAlgCl k L] [Fintype σ] [DecidableEq σ]
    (u : σ → L) (s r : ℕ) (G H : Submodule k L) (subgroupInProof_16 : G.FG) (frameIsForm : H.FG) (S : Type) [Field S] [Algebra k S] [subringPadicAlgCl k S] (O : ValuationSubring L) (i : σ)
    (φ : O →+* S) (w : {j // j ≠ i} → S) (M : Submodule k L) (d : IsTranscendenceBasisValuation k O u i) (un : IooCarrierCondition O (u i)) (varLocalHeight : IsLocalHom φ)
    (hc : ∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) (hw : ∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) (ptsImage : M.FG) (mG : ∀ g ∈ G, g ∈ O)
    (logInProof_21 : ∀ g ∈ H ⊔ M, u i * g ∈ O) (valuationLtOne : UniformBoundedness.RelativeReductionModP.ValuationCondition W u s G {r} (fun _ => H) M) :
    UniformBoundedness.RelativeReductionModP.ValuationCondition W w s (span k (integrableGtNorm φ G)) {r} (fun _ => span k (integrableGtNorm φ ((u i * ·) '' H))) (integrableGtNorm φ ((u i * ·) '' M)) := by
  obtain rfl : w = fun j => φ ⟨u j.1, zModIff d j.1⟩ := funext fun j => (hw j).2.symm
  have : subringPadicAlgCl k k := { fg := fg_top_iff.2 inferInstance, reg := fun a _ => ⟨a, rfl⟩ }
  have : subringPadicAlgCl k (adjoin k (range u)) := UniformBoundedness.RelativeReductionModP.FgDefMulInvCancelRightTheory.adjoinRange_9 u
  obtain ⟨⟨D, f, -⟩, -⟩ := vEqZero k L g.fg σ u d.1
  have := fg_top_iff.1 g.fg
  have := d.1.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range u)) L
  have fr : frameInProof (k := k) u D := ⟨f.dual, d.1.1, Algebra.finite_of_essFiniteType_of_isAlgebraic, inferInstance⟩
  obtain ⟨θ, χ, top, etaleLam⟩ := (existsMvPolynomialTotalDegree k L g.fg σ O u i d).2 un
  obtain ⟨t0, t1, t2, t3Impl⟩ := presImpl O θ χ etaleLam.1 etaleLam.2.1 etaleLam.2.2.1 etaleLam.2.2.2 top
  have finsuppAntidiagIffDegree := natDegreeIdentity_9 (minpoly.monic (A := adjoin k (range u)) (x := θ) ⟨χ, etaleLam.1, etaleLam.2.1⟩)
  obtain ⟨n₁, g₁, a₁, e₁, rfl, i₁⟩ := gen φ hc subgroupInProof_16 1 fun g m => (one_mul g).symm ▸ mG g m
  obtain ⟨n₂, g₂, a₂, e₂, rfl, i₂⟩ := gen φ hc frameIsForm (u i) fun g m => logInProof_21 g (mem_sup_left m)
  obtain ⟨n₃, g₃, a₃, e₃, rfl, i₃⟩ := gen φ hc ptsImage (u i) fun g m => logInProof_21 g (mem_sup_right m)
  simp only [one_mul, image_id'] at i₁
  have aevalEqZero := rangeEqIdeal φ hc (submoduleGt_4 R L) (submoduleGt_4 R S) (fun j => ⟨u j, zModIff d j⟩) (range (algebraMap (adjoin k (range u)) L))
    (fun l : Fin (minpoly (adjoin k (range u)) θ).natDegree => ⟨_, t1 l⟩) ⟨θ, t0⟩ (fun l => ⟨_, rfl⟩) (by
      rintro _ ⟨a, rfl⟩ o
      obtain ⟨P, Q, -, e, q⟩ := qDivisibility d.1.1 a.2
      exact ⟨P, Q, (degreeOfEqMinpoly d).2.2 Q (q _ O MvPolynomial.X_prime (degreeOfEqMinpoly d) o), e⟩)
    ((aevalEqAlgebraMap_10 _ θ).symm.trans ((congrArg _ finsuppAntidiagIffDegree.symm).trans (minpoly.aeval _ _)))
    ((congrArg O.valuation ((aevalEqExpIdentity _ θ).symm.trans (congrArg (fun q => Polynomial.aeval θ (Polynomial.derivative q)) finsuppAntidiagIffDegree.symm))).trans t2) t3Impl
    (Sum.elim a₁ (Sum.elim a₂ a₃))
  have z : φ ⟨u i, zModIff d i⟩ = 0 := by_contra fun n =>
    d.2.1.ne ((O.valuation_eq_one_iff _).1 (varLocalHeight.map_nonunit _ (Ne.isUnit n)))
  unfold integrableGtNorm
  rw [← i₁, ← i₂, ← i₃, span_eq, span_eq]
  have realInProof_67 := evalEqPow W R k L
  have codRestrictDual := evalEqPow W R k S
  filter_upwards [valuationLtOne, aevalEqZero, realInProof_67.1, (evalEqPow W R (adjoin k (range u)) L).1, R.ind (adjoin k (range u)) L _ _ (linearIndependent_pow θ),
    (indFinBasis W R L L).2 σ u D fr, realInProof_67.2.2.1 _ (finite_range g₁), realInProof_67.2.2.1 _ (finite_range g₂), realInProof_67.2.2.1 _ (finite_range g₃),
    codRestrictDual.2.2.1 _ (finite_range (φ ∘ a₁)), codRestrictDual.2.2.1 _ (finite_range (φ ∘ a₂)), codRestrictDual.2.2.1 _ (finite_range (φ ∘ a₃)),
    (mem_inf_of_right (mem_principal_self _) : {p : ℕ | p.Prime} ∈ filterInProof), R.mem L θ, eventually_all.2 fun l => (submoduleGt_4 R L).mul (u i) (g₂ l),
    eventually_all.2 fun l => (submoduleGt_4 R L).mul (u i) (g₃ l)] with p valuationLtOne aevalEqZero ⟨⟨o⟩, ch, pf⟩ ⟨⟨o'⟩, _⟩ li k2Impl b₁ b₂ b₃ c₁ c₂ c₃ hp hMvPolynomialIsHomogeneous m₂ m₃ finiteIndexInProof_20 C' hC' j r' hr' e y hy
  obtain ⟨D', fr', -⟩ := k2Impl
  obtain ⟨C, hC⟩ := UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra p (ValuationSubringOverCondition (W k p)) _ σ _ D' hp fr'
  obtain ⟨B, grImpl, cs, measureInProof_2, mu, ge⟩ := aevalEqZero (ValuationSubringOverCondition (W k p)) hp (fun c => ⟨submoduleInProof_2 _ c, submoduleEqAlgebraMap c, submoduleEqAlgebraMap c⟩) fr'.ind
    (algebraMap (ValuationSubringOverCondition (W (adjoin k (range u)) p)) (ValuationSubringOverCondition (W L p))).fieldRange (fun c => by
      obtain ⟨c, -, rfl⟩ := surjectiveSubmodule c
      exact ⟨submoduleInProof_2 _ (algebraMap k _ c), (submoduleEqAlgebraMap _).symm.trans (submoduleEqAlgebraMap c)⟩)
    (fun j => ⟨submoduleInProof_2 _ ⟨u j, subset_adjoin _ _ ⟨j, rfl⟩⟩, (submoduleEqAlgebraMap _).symm⟩) fun b m q l => by
      choose b' hb using m
      rw [← hb l, Fintype.linearIndependent_iff.1 li b' (Eq.trans (Finset.sum_congr rfl fun l _ => by
        rw [Algebra.smul_def, hb l, Function.comp_apply, submoduleIdentity_13 hMvPolynomialIsHomogeneous]) q) l, map_zero]
  have t : submoduleInProof_2 (W L p) (u i) ≠ 0 := fr'.ind.ne_zero i
  have caImpl := detNeSingle (U := fun j => (submoduleInProof_2 (W L p) (u j), submoduleInProof_2 (W S p) (φ ⟨u j, zModIff d j⟩))) hp.pos hC.lin hC.mon hC'.lin hC'.mon t
    ((congrArg _ z).trans submoduleEqZero) mu ge
  rw [c₁.1, c₂.1, ← range_comp, ← range_comp] at hy
  have la := algebraMapMemEval (F := ValuationSubringOverCondition (W k p)) grImpl cs t caImpl (a := submoduleInProof_2 (W L p) ∘ g₁) (b := submoduleInProof_2 (W L p) ∘ g₂) (d := submoduleInProof_2 (W L p) ∘ g₃) (d' := submoduleInProof_2 (W S p) ∘ φ ∘ a₃)
    (fun l => by
      have q := measureInProof_2 (.inl l)
      rw [Sum.elim_inl, e₁, one_mul] at q
      rw [one_mul]
      exact q) (fun l => by
      have q := measureInProof_2 (.inr (.inl l))
      rw [Sum.elim_inr, Sum.elim_inl, e₂, m₂] at q
      exact q) (fun l => by
      have q := measureInProof_2 (.inr (.inr l))
      rw [Sum.elim_inr, Sum.elim_inr, e₃, m₃] at q
      exact q) j (fun x m => by
      rw [range_comp, range_comp, ← b₁.1, ← b₂.1] at m
      rw [range_comp, ← b₃.1]
      exact subset_span (valuationLtOne C hC j r' hr' e x m)) y hy
  rw [range_comp, ← c₃.1] at la
  obtain ⟨x, m, -, q⟩ := submoduleIff_13.1 la
  exact ⟨x, m, q⟩

theorem uniformBounds_95 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (existsMvPolynomialTotalDegree : UniformBounds.IsIntegralComapCondition) : UniformBounds.MvPolynomialExpCondition := by
  intro W R L σ _ _ _ _ _ u s r G H _ subgroupInProof_16 frameIsForm S _ _ _ O i φ w M d un _ varLocalHeight
  have : Algebra.IsAlgebraic ℚ DynamicalSetting.AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
  exact isLocalRingIffValuation vEqZero existsMvPolynomialTotalDegree R u s r G H subgroupInProof_16 frameIsForm S O i φ w M d un varLocalHeight

end UniformBounds.IsAlgebraicFieldHomCongrTheory
