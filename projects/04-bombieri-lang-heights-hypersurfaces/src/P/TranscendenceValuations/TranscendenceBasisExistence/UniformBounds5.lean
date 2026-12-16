import P.TranscendenceValuations.TranscendenceBasisExistence.GeneralPositionUniformBounds
import P.TranscendenceValuations.TranscendenceBasisExistence.SumAlgEquivAlgebraicIndepOn
set_option autoImplicit false

open MvPolynomial Set IntermediateField GT

namespace UniformBounds.FiniteRangeIntermediateFieldTheory

theorem existsMvPolynomialAeval_8 (natDegreeBound : UniformBounds.SubalgebraIsTranscendenceBasis) (uniformBounds : UniformBounds.UpdateSubringCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (natDegreeEqQ : UniformBounds.ValuationSubringIsTranscendence) {k Ω R L ι ν μ : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field Ω] [Field R] [Field L] [Finite ι] [Finite ν] [Finite μ] [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    [Algebra Ω R] [Algebra R L] [Algebra k R] [IsScalarTower Ω R L] [IsScalarTower k R L] [IsScalarTower k Ω R]
    (c : ι → Ω) (top : adjoin k (range c) = ⊤) (ξ : ν → L) (e : μ → ν) (η : μ → R) (submoduleInProof_73 : adjoin Ω (range η) = ⊤)
    (hη : ∀ m, algebraMap R L (η m) = ξ (e m)) :
    ∃ s : MvPolynomial ι k, aeval c s ≠ 0 ∧ ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (finiteIndexInProof : ν → L'), aeval c' s ≠ 0 →
      (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim (algebraMap k L' ∘ c') finiteIndexInProof) Q = 0) →
      (∀ x : ν → k, (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim c' x) Q = 0) →
        ∀ P : MvPolynomial ν k, aeval finiteIndexInProof P = 0 → aeval x P = 0) → GeneralType k (adjoin k (range (finiteIndexInProof ∘ e))) → GeneralType Ω R := by
  classical
  obtain ⟨Y, hY⟩ := IntermediateFieldAllSubringXData.linearIndependentMemSubmodule η submoduleInProof_73
  obtain ⟨Z, hZImpl⟩ := IntermediateFieldAllSubringXData.linearIndependentMemSubmodule c top
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite Z
  obtain ⟨s, s0, h⟩ := IntermediateFieldAllSubringXData.pre c top ξ e η hη (Subtype.val : Y → μ) hY.1
  refine ⟨s, s0, fun c' L' _ _ finiteIndexInProof s1 spec pts gt => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h c' L' finiteIndexInProof s1 spec pts
  by_cases eq : ∀ i, c i = algebraMap k Ω (c' i)
  · obtain ⟨j, hj⟩ := IntermediateFieldAllSubringXData.lift (finiteIndexInProof ∘ e) η (h1 eq)
    exact sub k Ω R _ j gt (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 submoduleInProof_73) (IntermediateFieldAllSubringXData.vanishingIdealIff hY _ fun o => subset_adjoin _ _ (hj _))
  obtain ⟨A, a, specInProof, measureInProof_2, a0, ia, hA⟩ := IntermediateFieldAllSubringXData.valuationLtOne_4 c c' h0 (not_forall.1 eq)
  obtain ⟨valuationSubringRatFunc_4, t, i, d₀, submoduleSubfield_3, va⟩ := natDegreeBound k Ω (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 top) Z _ A a hZImpl specInProof measureInProof_2 a0 ia
  obtain ⟨O, lt, hO, N, U⟩ := h2 valuationSubringRatFunc_4 (fun x => submoduleSubfield_3 (A.algebraMap_mem x)) (hA valuationSubringRatFunc_4 submoduleSubfield_3 va)
  have d : IsTranscendenceBasisValuation k O (Sum.elim (algebraMap Ω R ∘ t) fun j : Y => η j) (.inl i) :=
    ⟨IntermediateFieldAllSubringXData.trdegEqCardinal d₀.1 hY, lt _ d₀.2.1, U Z t i d₀.2.2⟩
  have submoduleZMod_10 : IntermediateFieldCharZeroCondition k R := IntermediateFieldAllSubringXData.intermediateFieldInProof_44 (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 top) (IntermediateFieldAllSubringXData.intermediateFieldEqTop_2 submoduleInProof_73)
  obtain ⟨comapInProof, valuationSubringInProof_7, -, -, -, submoduleInProof_2⟩ := uniformBounds k R submoduleZMod_10 (Z ⊕ Y) O _ _ d
  obtain ⟨S, _, _, φ, injectiveIdentity, lo, hc, ev⟩ := IntermediateFieldAllSubringXData.finrankBound (σ := μ) comapInProof.2
  obtain ⟨dualInProof_2, mvPowerSeries_4⟩ := submoduleInProof_2 S φ (fun o => φ ⟨_, valuationSubringInProof_7 o.1⟩) injectiveIdentity lo hc fun o => ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := IntermediateFieldAllSubringXData.lift (finiteIndexInProof ∘ e) (fun m => φ ⟨η m, hO m⟩) fun P => (ev η hO P).trans (N P)
  refine natDegreeEqQ k Ω R S Z Y t _ i O φ (fun o => φ ⟨_, valuationSubringInProof_7 (.inl o.1)⟩) submoduleZMod_10 d₀.1 d injectiveIdentity lo hc (fun o => ⟨_, rfl⟩)
    (sub k _ S _ j gt (IntermediateFieldAllSubringXData.intermediateFieldInProof_45 dualInProof_2) (IntermediateFieldAllSubringXData.vanishingIdealIff mvPowerSeries_4 _ ?_))
  rintro ⟨o | o, n⟩
  · have m : φ ⟨_, valuationSubringInProof_7 (.inl o)⟩ ∈ adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, valuationSubringInProof_7 (.inl o.1)⟩) :=
      subset_adjoin k _ ⟨⟨o, fun z => n (congrArg _ z)⟩, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, m⟩ : adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, valuationSubringInProof_7 (.inl o.1)⟩))
  · exact subset_adjoin _ _ (hj o)

theorem uniformBounds_92 (natDegreeBound : UniformBounds.SubalgebraIsTranscendenceBasis) (uniformBounds : UniformBounds.UpdateSubringCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (natDegreeEqQ : UniformBounds.ValuationSubringIsTranscendence) : UniformBounds.ElimAlgebraMapCondition := by
  intro k _ _ _ L ι ν μ _ _ _ _ _ c ξ e
  obtain ⟨_, _, -⟩ := IntermediateFieldAllSubringXData.mapDomainEqDegree (adjoin k (range c)) (adjoin (adjoin k (range c)) (range (ξ ∘ e)))
  obtain ⟨s, s0, h⟩ := existsMvPolynomialAeval_8 natDegreeBound uniformBounds sub natDegreeEqQ (k := k) (L := L) _ (IntermediateFieldAllSubringXData.gen c) ξ e _
    (IntermediateFieldAllSubringXData.gen (k := adjoin k (range c)) (ξ ∘ e)) fun _ => rfl
  have mem : ∀ {σ M : Type} [Field M] [Algebra k M] (y : σ → M) (P : MvPolynomial σ k), P ∈ ValuationHeightToolkit.colLeSpan k y ↔ aeval y P = 0 :=
    fun _ _ => RingHom.mem_ker
  refine ⟨s, fun z => s0 ?_, fun c' L' _ _ finiteIndexInProof s1 spec pts gt => h c' L' finiteIndexInProof (fun z => s1 ((mem _ _).2 z))
    (fun Q z => (mem _ Q).1 (spec ((mem _ Q).2 z)))
    (fun x hx P z => (mem _ P).1 (pts x (fun Q m => (mem _ Q).2 (hx Q ((mem _ Q).1 m))) ((mem _ P).2 z))) gt⟩
  rw [← _root_.map_eq_zero (algebraMap (adjoin k (range c)) L), ← aeval_algebraMap_apply]
  exact (mem _ _).1 z

end UniformBounds.FiniteRangeIntermediateFieldTheory
