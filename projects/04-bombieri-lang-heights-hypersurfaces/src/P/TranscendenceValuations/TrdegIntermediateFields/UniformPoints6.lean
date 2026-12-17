import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.SeparableDerivations.UniformBounds4
import P.TranscendenceValuations.TrdegIntermediateFields.IsTranscendenceBasisCardinalMkEqTrdeg

set_option autoImplicit false
noncomputable section
namespace UniformPoints.CompEquivIsTranscendenceBasisTheory_2.C
open IntermediateField Set Submodule UniformBoundedness.ReductionModP.J UniformBounds.FramesAddNatLeAddNatIffTheory UniformBounds.IsLowerSetToDegLexTheory
open UniformBounds (subringInProof_4 IntermediateFieldCharZeroCondition BoundedByJacobianPower KillKillData Box EvalSubmoduleCondition NumberFieldHeightOneSpectrum ht finrankBound zeroLocusGt isTranscendenceBasisElim)
open UniformPoints.C (submoduleInProof_184 submoduleInProof_30 castInProof_2 RelativeInequalityAtValuation_2 AddSubgroupEncardCondition pull valuationEqMatrix)
open DynamicalSetting (AlgebraicClosureCarrier)
theorem isDedekindDomainNeIsIntegral (uniformBounds_42 : UniformBounds.BoxConditionBoxCondition) (canonicalHeights_17 : UniformPoints.C.LogFinrankCondition) (valueNeZero_48 : UniformPoints.C.ValuationSubringInsertCondition) (uniformPoints_38 : UniformPoints.C.ValuationSubringInsertCondition_2) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (pderivGt : UniformBounds.MvPolynomialCardCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) {k K M F σ β κ : Type} [Field k] [CharZero k] [Field K] [Field M] [Field F]
    [Algebra k K] [Algebra K M] [Algebra k M] [IsScalarTower k K M] [Algebra k F] [Algebra F M] [IsScalarTower k F M] [Algebra AlgebraicClosureCarrier k] [Algebra AlgebraicClosureCarrier F] [IsScalarTower AlgebraicClosureCarrier k F]
    [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {z : σ → K} {D : σ → Derivation k K K} {y : M} {E : Option σ → Derivation k M M} (f : subringInProof_4 z D)
    (top : adjoin K {y} = ⊤) (submoduleZMod : subringInProof_4 (Option.elim · y (algebraMap K M ∘ z)) E) (fkImpl : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k) (ge : NumberFieldHeightOneSpectrum k K) {μ : ValuationSubring K → ℕ} (singleMembership : AddSubgroupEncardCondition k μ) {n N : ℕ}
    (powBoundCastInjective : Box k F (submoduleInProof_184 D μ y n : Set M) N) {s : β → F} {v : κ → M} {Dv : κ → Derivation F M M} (existsSubalgebraIsAlgebraic : IsTranscendenceBasis AlgebraicClosureCarrier s) (stepSub : subringInProof_4 v Dv) :
    ∃ (S τ : Type) (_ : Field S) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Algebra M S) (_ : Algebra F S) (_ : Algebra AlgebraicClosureCarrier S) (_ : IsScalarTower F M S) (_ : IsScalarTower AlgebraicClosureCarrier F S)
      (ξ : τ → S) (Δ : β ⊕ τ ⊕ κ → Derivation AlgebraicClosureCarrier S S) (a c : M), subringInProof_4 (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap M S ∘ v))) Δ ∧ a ≠ 0 ∧ (y ^ 2)⁻¹ * c ≠ 0 ∧
      (∀ O, KillKillData F O → ∀ m g, BoundedByJacobianPower E O m g 1 → BoundedByJacobianPower Dv O m (g * c ^ m) 1) ∧ ∀ p (x : Fin p → M), ∃ Ψ : ℕ → ℕ → Submodule F S,
        castInProof_2 Δ (algebraMap M S ((y ^ 2)⁻¹ * c)) (algebraMap M S ∘ x) Ψ ∧ EvalSubmoduleCondition (Ψ n 0) (algebraMap M S a) ξ N ∧ (∀ w, ∀ g ∈ submoduleInProof_184 D μ y w, algebraMap M S g ∈ Ψ w 0) ∧
        (IsEmpty κ → ∀ w, (∀ i, ξ i ∈ Ψ w 0) → Algebra.IsAlgebraic (adjoin k (submoduleInProof_184 D μ y w : Set M)) M) ∧
        ∀ w, ∀ q ∈ submoduleInProof_184 D μ y w, (∀ i, q * x i ∈ submoduleInProof_184 D μ y w) → ∀ w' d g, algebraMap M S g ∈ Ψ w' d → q ^ d * g ∈ span F (submoduleInProof_184 D μ y (w' + w * d) : Set M) := by
  obtain ⟨Ω, L, S, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, O, φ, t, z', ξ, finiteIndexInProof, j, a, fr, tendstoGtAtTop_2, hξ, intermediateFieldInProof_47, tt, valuationEqOne_13, un, injectiveIdentity, lo, hc, hs, hx, hj, hF, algebraicIndependentElim, hV, a0, hγ⟩ :=
    uniformBounds_42 k F M fkImpl submoduleZMod.fg (aMemIntermediateField f.tb ge top submoduleZMod.tb) _ N powBoundCastInjective β κ s v existsSubalgebraIsAlgebraic stepSub.tb
  have := zeroLocusGt k Ω
  obtain ⟨IdealIsAdicCompleteCondition, inlInProof_2, -⟩ := (vEqZero AlgebraicClosureCarrier L intermediateFieldInProof_47 _ _ valuationEqOne_13.1).1
  obtain ⟨c, E', c0, g', tr, tg⟩ := mvPolynomialIff_4 vEqZero pderivGt submoduleZMod tendstoGtAtTop_2 stepSub fr tt hξ inlInProof_2
  obtain ⟨K', j', fr', hFrHj, hj', top'⟩ := intermediateFieldGt j f.tb top fr.1 (g'.tb.1.comp some (Option.some_injective σ))
  obtain ⟨D', f', -⟩ := (vEqZero Ω K' (intermediateFieldInProof_49 j' f.fg fr'.1) _ _ hFrHj).1
  obtain ⟨𝒱, I, valuationSubringInProof_2, hIntegralClosureEqAddMem, mU⟩ := valueNeZero_48 Ω K' L σ _ D' (j y) E' f' top' (by rw [opt j j' hj' y z]; exact g') (pull μ j'.toRingHom)
  have R : ∀ w, submoduleInProof_184 D' (pull μ j'.toRingHom) (j y) w = span Ω (j '' submoduleInProof_184 D μ y w) := coneImpl j hj' (fun m => (canonicalHeights_17 k Ω K' K j' ge fr' σ z D D' f f').1 μ m singleMembership) y
  simp only [R] at mU
  have hValueNeZero_37 : (y ^ 2)⁻¹ * c ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (submoduleZMod.tb.1.ne_zero none))) c0
  have hY : ∀ i, ∃ h, φ ⟨Sum.elim ξ (j ∘ v) i, h⟩ = Sum.elim finiteIndexInProof (algebraMap M S ∘ v) i := by
    rintro (i | i)
    exacts [hx i, hj _]
  obtain ⟨intermediateFieldAdjoin_10, hUniformBoundsIntermediateField⟩ := isTranscendenceBasisElim_2 uniformBounds intermediateFieldInProof_47 valuationEqOne_13 injectiveIdentity lo hc (s := algebraMap F S ∘ s) hs hY
  obtain ⟨Δ, hHasFiniteSupportIdentity, -⟩ := (vEqZero AlgebraicClosureCarrier S intermediateFieldAdjoin_10 _ _ hUniformBoundsIntermediateField).1
  refine ⟨S, τ, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, finiteIndexInProof, Δ, a, c, hHasFiniteSupportIdentity, a0, hValueNeZero_37, tr, fun p x => ?_⟩
  obtain ⟨ε, hε⟩ := inlEqElim (u := algebraMap Ω L ∘ t) (s := algebraMap F S ∘ s) hs hY
  have gj : ∀ g, (j g, algebraMap M S g) ∈ grImpl φ := fun g => iffInjIsLocalHom.2 (hj g)
  obtain ⟨hΘ, hEqInProof_53⟩ : ∃ h, φ ⟨algebraMap Ω L (t none) * ((algebraMap Ω L (t none))⁻¹ * j ((y ^ 2)⁻¹ * c)), h⟩ = algebraMap M S ((y ^ 2)⁻¹ * c) :=
    iffInjIsLocalHom.1 (by rw [mul_inv_cancel_left₀ un.1]; exact gj _)
  obtain ⟨Ψ, differentiableOnIdentity, hΨ⟩ := uniformPoints_38 L S (Option β ⊕ τ ⊕ κ) (β ⊕ τ ⊕ κ) O φ (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ v))) (Sum.inl none) IdealIsAdicCompleteCondition ε _ Δ injectiveIdentity lo hc inlInProof_2 valuationEqOne_13 un hε hHasFiniteSupportIdentity 𝒱 I ((algebraMap Ω L (t none))⁻¹ * j ((y ^ 2)⁻¹ * c)) (j y) hΘ F (Fin p)
    (fun i => ⟨j (x i), (hj (x i)).1⟩) (fun U m => ⟨UniformBounds.KillKillData.transitionMapImpl (valuationSubringInProof_2 U m).1, tg U y _ (tt.1.ne_zero none) (valuationSubringInProof_2 U m).1 (valuationSubringInProof_2 U m).2⟩) hIntegralClosureEqAddMem (hEqInProof_53.trans_ne ((map_ne_zero _).2 hValueNeZero_37))
    (hF.le.trans (image_mono fun g q U m => by
      obtain ⟨r, q⟩ := q
      rw [← q]
      exact (valuationSubringInProof_2 U m).1.2 r))
  have ex : (φ ∘ fun i => (⟨j (x i), (hj (x i)).1⟩ : O)) = algebraMap M S ∘ x := funext fun i => (hj (x i)).2
  replace differentiableOnIdentity : castInProof_2 Δ (algebraMap M S ((y ^ 2)⁻¹ * c)) (algebraMap M S ∘ x) Ψ := by rw [← ex, ← hEqInProof_53]; exact differentiableOnIdentity
  have hValuationIff_6 : ∀ w d b, b ∈ Ψ w d ↔ ∃ g, ((∀ U ∈ 𝒱, U.valuation g ≤ ht (j ∘ x) U ^ d) ∧ I.valuation g ≤ I.valuation (j y) ^ w * ht (j ∘ x) I ^ d) ∧ (g, b) ∈ grImpl φ := fun w d b => by
    rw [← SetLike.mem_coe, hΨ, finrankBoundIff_7]
    rfl
  have m0 : ∀ w b, b ∈ Ψ w 0 ↔ ∃ g ∈ span Ω (j '' submoduleInProof_184 D μ y w), (g, b) ∈ grImpl φ := fun w b => by
    simp only [hValuationIff_6, pow_zero, mul_one, mU, ValuationSubring.valuation_le_one_iff]
  refine ⟨Ψ, differentiableOnIdentity, ⟨(map_ne_zero _).2 a0, fun γ l => (m0 _ _).2 (finrankBoundIff_7.1 (hγ γ l))⟩, fun w g m => (m0 _ _).2 ⟨j g, subset_span ⟨g, m, rfl⟩, gj g⟩, fun _ w h => ?_, fun w q q1Impl q2Impl w' d g h => ?_⟩
  · choose G m e' using fun i => (m0 _ _).1 (h i)
    refine isAlgebraicAdjoin_19 j _ (isTranscendenceBasisElim tendstoGtAtTop_2 stepSub.tb) (up (φ := φ) (E := M) (fun c b h => ?_) e' algebraicIndependentElim) (fun i => gMemAdjoin (m i)) (by simp)
    obtain ⟨d, rfl⟩ := hF.ge (finrankBoundIff_7.2 ⟨_, ⟨c, rfl⟩, h⟩)
    exact ⟨_, (IsScalarTower.algebraMap_apply F M S d).symm⟩
  · obtain ⟨G, ⟨b1Impl, b2Impl⟩, e'⟩ := (hValuationIff_6 _ _ _).1 h
    have p1 := (mU w _).1 (subset_span ⟨q, q1Impl, rfl⟩)
    have p2 := fun i => (mU w (j q * (j ∘ x) i)).1 (subset_span ⟨_, q2Impl i, map_mul _ _ _⟩)
    refine algebraMapIdentity_4 algebraicIndependentElim (hV _ (finrankBoundIff_7.2 ⟨j q ^ d * G, (mU _ _).2 ⟨fun U m => (U.valuation_le_one_iff _).1 ?_, ?_⟩, ?_⟩))
    · exact (isKillingDistinct ((U.valuation_le_one_iff _).2 (p1.1 U m)) (fun i => (U.valuation_le_one_iff _).2 ((p2 i).1 U m)) ((b1Impl U m).trans_eq (one_mul _).symm)).trans_eq (by rw [one_pow, one_mul])
    · rw [pow_add, pow_mul]
      exact isKillingDistinct p1.2 (fun i => (p2 i).2) b2Impl
    · rw [map_mul, ← map_pow]
      exact mul_mem (gj (q ^ d)) e'
theorem uniformPoints_55 (uniformBounds_42 : UniformBounds.BoxConditionBoxCondition) (canonicalHeights_17 : UniformPoints.C.LogFinrankCondition) (valueNeZero_48 : UniformPoints.C.ValuationSubringInsertCondition) (uniformPoints_38 : UniformPoints.C.ValuationSubringInsertCondition_2) (finiteDimensionalEqFinrank : UniformPoints.C.SubmoduleLamCondition) (uniformPoints_6 : UniformPoints.C.ValuationSubringOverCondition_3) (uniformPoints_17 : UniformPoints.C.ValuationSubringOverCondition_6) (integralIdentity : UniformPoints.C.ValuationSubringContainsSpecial) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (pderivGt : UniformBounds.MvPolynomialCardCondition)
    (uniformBounds : UniformBounds.UpdateSubringCondition) : UniformPoints.C.LamBoxCondition := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f top submoduleZMod _ μ l F _ _ _ _ fkImpl ge _ singleMembership lw lam W submoduleInProof_24 powBoundCastInjective
  classical
  have := zeroLocusGt k F
  let _ : Algebra AlgebraicClosureCarrier F := ((algebraMap k F).comp (algebraMap AlgebraicClosureCarrier k)).toAlgebra
  have : IsScalarTower AlgebraicClosureCarrier k F := .of_algebraMap_eq fun _ => rfl
  have submoduleZMod_2 : IntermediateFieldCharZeroCondition k F := by
    obtain ⟨_, _, _, _, _, _, _, _, T, -⟩ := powBoundCastInjective
    exact T.fg
  have ptsImage := UniformBounds.IntermediateFieldCharZeroCondition.top F submoduleZMod.fg
  obtain ⟨β, _, s, existsSubalgebraIsAlgebraic⟩ := UniformBounds.StopLinTheory.existsIsTranscendenceBasis (fkImpl.trans submoduleZMod_2)
  have := Fintype.ofFinite β
  refine ⟨fun injectiveIdentity => ?_, fun ι κ _ _ b g w m m0 hb hh => ?_⟩
  · let v : Empty → M := Empty.elim
    have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) M := ⟨fun a => by
      obtain ⟨c, rfl⟩ := injectiveIdentity a
      exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F (range v)) c)⟩
    obtain ⟨Dv, stepSub, -⟩ := (vEqZero F M ptsImage _ _ (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v (by simp))).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, c, hHasFiniteSupportIdentity, a0, hValueNeZero_37, -, H⟩ := isDedekindDomainNeIsIntegral uniformBounds_42 canonicalHeights_17 valueNeZero_48 uniformPoints_38 vEqZero pderivGt uniformBounds f top submoduleZMod fkImpl ge singleMembership powBoundCastInjective existsSubalgebraIsAlgebraic stepSub
    obtain ⟨Ψ, differentiableOnIdentity, subringInProof_18, -, H, -⟩ := H 0 Fin.elim0
    refine H inferInstance _ fun i => ?_
    obtain ⟨g, q1Impl, q2Impl, q3Impl, q4Impl⟩ := vMembership_4 rfl hHasFiniteSupportIdentity injectiveIdentity hValueNeZero_37 submoduleInProof_24 subringInProof_18.1 subringInProof_18.2 i
    exact q4Impl _ (differentiableOnIdentity.ext _ 1 g W 1 lam (lam * W) 0 q1Impl submoduleInProof_24 rfl 0 (by simp) (by rwa [mul_comm W lam, mul_zero]) q3Impl)
  · obtain ⟨κ', _, v, fderivEqAdd⟩ := UniformBounds.StopLinTheory.existsIsTranscendenceBasis ptsImage
    have := Fintype.ofFinite κ'
    obtain ⟨Dv, stepSub, -⟩ := (vEqZero F M ptsImage _ _ fderivEqAdd).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, c, hHasFiniteSupportIdentity, a0, hValueNeZero_37, tr, H⟩ := isDedekindDomainNeIsIntegral uniformBounds_42 canonicalHeights_17 valueNeZero_48 uniformPoints_38 vEqZero pderivGt uniformBounds f top submoduleZMod fkImpl ge singleMembership powBoundCastInjective existsSubalgebraIsAlgebraic stepSub
    obtain ⟨N, x, hUniformPointsPtsImage⟩ := uniformPoints_17 F M ptsImage κ' v Dv stepSub ι κ _ b g m (uniformPoints_6 F M ptsImage κ' v Dv stepSub ι κ _ b g m m0 hValueNeZero_37 fun O d j h => ⟨fun π u => by
      rw [mul_pow, ← mul_assoc, mul_right_comm]
      exact tr O d _ _ ((hh O d j h).1 π u), fun q => by
      rw [mul_pow, ← mul_assoc]
      exact tr O d _ _ ((hh O d j h).2 q)⟩)
    obtain ⟨Ψ, differentiableOnIdentity, subringInProof_18, mem, -, H⟩ := H N x
    obtain ⟨d, hd⟩ := finiteDimensionalEqFinrank F M S β τ κ' s ξ v Dv Δ existsSubalgebraIsAlgebraic stepSub hHasFiniteSupportIdentity N x Ψ ι κ _ a b g m w lam W differentiableOnIdentity hValueNeZero_37 hUniformPointsPtsImage (fun i => mem _ _ (hb i)) ⟨subringInProof_18.1, fun γ h => subringInProof_18.2 γ fun i => (h i).trans (by omega)⟩
    obtain ⟨v1, J₀, -, v2, -⟩ := integralIdentity k K M σ z D y E f top submoduleZMod μ l singleMembership lw
    obtain ⟨w₀, q, q0, q1Impl, q2Impl⟩ := den (U := submoduleInProof_184 D μ y) (subset_span ⟨0, le_rfl, 1, subset_span fun O _ π _ => UniformBounds.mvPolynomialEqZero_2.2 (by simp), by simp⟩) (fun c c' => (v1 c c').2) v2 x Finset.univ
    refine ⟨w₀ * d, fun J => ⟨q ^ d * a ^ (m * J), mul_ne_zero (pow_ne_zero _ q0) (pow_ne_zero _ a0), fun u h => ?_⟩⟩
    rw [mul_assoc (q ^ d)]
    exact H w₀ q q1Impl (fun i => q2Impl i (Finset.mem_univ i)) _ d _ (hd J u h)
end UniformPoints.CompEquivIsTranscendenceBasisTheory_2.C
