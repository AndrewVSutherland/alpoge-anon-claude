import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis
import P.TranscendenceValuations.TaylorEmbeddings.Count2

set_option autoImplicit false
noncomputable section
namespace UniformBounds.IsLowerSetToDegLexTheory
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set Module UniformBounds.FramesAddNatLeAddNatIffTheory
open DynamicalSetting (AlgebraicClosureCarrier)
theorem finrankBoundIff_7 {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ finrankBound φ G ↔ ∃ g ∈ G, (g, b) ∈ grImpl φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, iffInjIsLocalHom.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (iffInjIsLocalHom.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem isDedekindDomainNeIsIntegral (vEqZero : MatrixIsHomogeneousCondition) (uniformBounds : UpdateSubringCondition) (factorialBound : NumberFieldFinrankCondition_2) (uniformBounds_7 : SubringSpanCondition) (uniformBounds_3 : SubringIsAlgebraicCondition) (psi : RangeAlgebraMapCondition) (uniformBounds_42 : BoxConditionBoxCondition) {k F K σ β κ : Type} [Field k] [CharZero k] [Field F] [Field K] [Algebra k F]
    [Algebra F K] [Algebra k K] [IsScalarTower k F K] [Algebra AlgebraicClosureCarrier k] [Algebra AlgebraicClosureCarrier F] [IsScalarTower AlgebraicClosureCarrier k F] (fkImpl : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier k) (ge : NumberFieldHeightOneSpectrum k K) [Fintype σ] [DecidableEq σ]
    {z : σ → K} {D : σ → Derivation k K K} (f : subringInProof_4 z D) {n N : ℕ} (powBoundCastInjective : Box k F (ratFuncSubmodule D n : Set K) N) [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {s : β → F} {y : κ → K}
    (existsSubalgebraIsAlgebraic : IsTranscendenceBasis AlgebraicClosureCarrier s) (ty : IsTranscendenceBasis F y) :
    ∃ (S τ : Type) (_ : Field S) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Algebra K S) (_ : Algebra F S) (_ : Algebra AlgebraicClosureCarrier S) (_ : IsScalarTower F K S) (_ : IsScalarTower AlgebraicClosureCarrier F S)
      (ξ : τ → S) (Δ : β ⊕ τ ⊕ κ → Derivation AlgebraicClosureCarrier S S) (a : K), subringInProof_4 (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ ∧ a ≠ 0 ∧ ∀ M (x : Fin M → K),
      ∃ Ψ : ℕ → ℕ → Submodule F S, Ab (algebraMap F S ∘ s) Δ (algebraMap K S ∘ x) Ψ ∧ EvalSubmoduleCondition (Ψ n 0) (algebraMap K S a) ξ N ∧
        (IsEmpty κ → ∀ w, 1 ∈ Ψ w 0 → (∀ i, ξ i ∈ Ψ w 0) → subringInProof k K w) ∧
        (GeneralType k K → ∃ m, ∀ w c, ∃ θ ≠ 0, ∀ g, algebraMap K S g ∈ Ψ w c → θ * g ∈ span F (ratFuncSubmodule D (w + c * m) : Set K)) := by
  obtain ⟨Ω, L, S, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, O, φ, t, z', ξ, finiteIndexInProof, j, a, fr, tendstoGtAtTop_2, hξ, intermediateFieldInProof_47, tt, valuationEqOne_13, un, injectiveIdentity, lo, hc, hs, hx, hj, hF, algebraicIndependentElim, hV, a0, hγ⟩ :=
    uniformBounds_42 k F K fkImpl f.fg ge _ N powBoundCastInjective β κ s y existsSubalgebraIsAlgebraic ty
  have := zeroLocusGt k Ω
  have hIsTranscendenceBasisEqRange : IsTranscendenceBasis Ω (Sum.elim ξ (j ∘ y)) := rangeInclusion_2 valuationEqOne_13.1 tt.isAlgebraic_field (by
    rintro _ ⟨i | i, rfl⟩
    exacts [Subalgebra.algebraMap_mem _ _, Algebra.subset_adjoin ⟨i, rfl⟩]) (by rw [Fintype.card_sum (α := Option β), add_comm])
  obtain ⟨idealInProof_7, fL, -⟩ := (vEqZero Ω L (IntermediateFieldCharZeroCondition.top Ω intermediateFieldInProof_47) _ _ hIsTranscendenceBasisEqRange).1
  obtain ⟨D', f', -⟩ := (vEqZero k K f.fg _ _ (isTranscendenceBasisElim tendstoGtAtTop_2 ty)).1
  obtain ⟨c, c0, hc0⟩ := (uniformBounds_3 k K f.fg σ z D f 0).2.2.1 _ _ D' f'
  have R := rel uniformBounds_7 ge fr f' fL (by
    rintro (i | i)
    exacts [hξ i, ⟨1, one_ne_zero, 0, by simp⟩])
  have hY : ∀ i, ∃ h, φ ⟨Sum.elim ξ (j ∘ y) i, h⟩ = Sum.elim finiteIndexInProof (algebraMap K S ∘ y) i := by
    rintro (i | i)
    exacts [hx i, hj _]
  obtain ⟨intermediateFieldAdjoin_10, hUniformBoundsIntermediateField⟩ := isTranscendenceBasisElim_2 uniformBounds intermediateFieldInProof_47 valuationEqOne_13 injectiveIdentity lo hc (s := algebraMap F S ∘ s) hs hY
  obtain ⟨Δ, hHasFiniteSupportIdentity, -⟩ := (vEqZero AlgebraicClosureCarrier S intermediateFieldAdjoin_10 _ _ hUniformBoundsIntermediateField).1
  refine ⟨S, τ, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, finiteIndexInProof, Δ, c ^ n * a, hHasFiniteSupportIdentity, mul_ne_zero (pow_ne_zero _ c0) a0, fun M x => ?_⟩
  obtain ⟨Ψ, differentiableOnIdentity, hΨ⟩ := psi Ω L S β (τ ⊕ κ) O φ t _ idealInProof_7 (algebraMap F S ∘ s) _ Δ intermediateFieldInProof_47 tt fL valuationEqOne_13 un injectiveIdentity lo hc hs hY hHasFiniteSupportIdentity F (Fin M) (fun i => ⟨j (x i), (hj (x i)).1⟩) hF.le
  have ex : (φ ∘ fun i => (⟨j (x i), (hj (x i)).1⟩ : O)) = algebraMap K S ∘ x := funext fun i => (hj (x i)).2
  rw [ex] at differentiableOnIdentity
  have hValuationIff_6 : ∀ w c b, b ∈ Ψ w c ↔ ∃ g, TwoFamGenSymData idealInProof_7 w (fun O' => ht (j ∘ x) O' ^ c) g ∧ (g, b) ∈ grImpl φ := fun w c b => by
    rw [← SetLike.mem_coe, hΨ, finrankBoundIff_7]
    rfl
  have m0 : ∀ w b, b ∈ Ψ w 0 ↔ ∃ g ∈ span Ω (j '' ratFuncSubmodule D' w), (g, b) ∈ grImpl φ := fun w b => by
    simp only [hValuationIff_6, pow_zero, ← R, iffRelativeInequalityAt]
  have gj : ∀ g, (j g, algebraMap K S g) ∈ grImpl φ := fun g => iffInjIsLocalHom.2 (hj g)
  refine ⟨Ψ, differentiableOnIdentity, ⟨(map_ne_zero _).2 (mul_ne_zero (pow_ne_zero _ c0) a0), fun γ l => ?_⟩, fun _ w h1 h2 => ?_, fun gt => ?_⟩
  · obtain ⟨G, m, e⟩ := finrankBoundIff_7.1 (hγ γ l)
    refine (m0 _ _).2 ⟨j (c ^ n) * G, mulMemB _ ?_ m, ?_⟩
    · rintro _ ⟨g, p, rfl⟩
      exact subset_span ⟨_, (hc0 n g).1 p, map_mul _ _ _⟩
    · rw [map_mul, mul_assoc]
      exact mul_mem (gj (c ^ n)) e
  · obtain ⟨G, m, e⟩ := (m0 _ _).1 h1
    choose G' m' e' using fun i => (m0 _ _).1 (h2 i)
    have ne : ratFuncSubmodule D' w ≠ ⊥ := fun q => by
      have : G = 0 := by simpa [q] using m
      exact one_ne_zero (bEqZero (this ▸ e))
    refine (uniformBounds_3 k K f.fg _ _ D' f' w).2.2.2.1.2 ⟨ne, isAlgebraicAdjoin_19 j _ f'.tb (up (φ := φ) (E := K) (fun c b h => ?_) (r' := finiteIndexInProof) (fun i => ?_) algebraicIndependentElim) (fun i => matrixIdentity_3 j ne (m' i) m) (by simp)⟩
    · obtain ⟨d, rfl⟩ := hF.ge (finrankBoundIff_7.2 ⟨_, ⟨c, rfl⟩, h⟩)
      exact ⟨_, (IsScalarTower.algebraMap_apply F K S d).symm⟩
    · simpa using mul_mem (e' i) (valuationLeOneIffMapInvMem e one_ne_zero)
  · obtain ⟨m, -, g, g0Impl, hg⟩ := (factorialBound k K f.fg _ _ D' f' _ x).1 gt
    have hg' : TwoFamGenSymData idealInProof_7 m (fun O => (ht (j ∘ x) O)⁻¹) (j g) := valuationEqOne_2.2 fun o => by
      rw [R]
      refine subset_span ⟨_, valuationEqOne_2.1 hg o, ?_⟩
      cases o <;> simp
    refine ⟨m, fun w c' => ⟨(c ^ (w + c' * m))⁻¹ * g ^ c', mul_ne_zero (inv_ne_zero (pow_ne_zero _ c0)) (pow_ne_zero _ g0Impl), fun u p => ?_⟩⟩
    obtain ⟨G, q, e⟩ := (hValuationIff_6 _ _ _).1 p
    have r := aevalElim hg' q
    rw [R] at r
    have e' : (j g ^ c' * G, algebraMap K S (g ^ c' * u)) ∈ grImpl φ := by
      rw [map_mul, ← map_pow]
      exact mul_mem (gj (g ^ c')) e
    rw [mul_assoc]
    refine mulMemB _ (fun v p => subset_span ((hc0 _ _).2 ?_)) (algebraMapIdentity_4 algebraicIndependentElim (hV _ (finrankBoundIff_7.2 ⟨_, r, e'⟩)))
    rwa [mul_inv_cancel_left₀ (pow_ne_zero _ c0)]

theorem uniformBounds_58 : UniformBounds.SpanAdjoinCondition_2 := by
  intro vEqZero uniformBounds _ factorialBound _ uniformBounds_7 uniformBounds_3 psi uniformBounds_38 uniformBounds_51 uniformBounds_55 uniformBounds_42 k F K _ _ _ _ _ _ _ _ _ _ _ fkImpl fg ge σ _ _ z D lam W f submoduleInProof_24 powBoundCastInjective
  classical
  have := zeroLocusGt k F
  have submoduleZMod_2 : IntermediateFieldCharZeroCondition k F := by
    obtain ⟨_, _, _, _, _, _, _, _, T, -⟩ := powBoundCastInjective
    exact T.fg
  obtain ⟨β, _, s, existsSubalgebraIsAlgebraic⟩ := StopLinTheory.existsIsTranscendenceBasis (fkImpl.trans submoduleZMod_2)
  have := Fintype.ofFinite β
  refine ⟨fun injectiveIdentity => ?_, fun gt m m0 d lv aevalLeMul => ?_⟩
  · let y : Empty → K := Empty.elim
    have : Algebra.IsAlgebraic (Algebra.adjoin F (range y)) K := ⟨fun a => by
      obtain ⟨c, rfl⟩ := injectiveIdentity a
      exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F (range y)) c)⟩
    have ty : IsTranscendenceBasis F y := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F y (by simp)
    obtain ⟨algebraMapIdentity_8, xEqZero, -⟩ := (vEqZero F K (IntermediateFieldCharZeroCondition.top F fg) _ _ ty).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, hHasFiniteSupportIdentity, a0, H⟩ := isDedekindDomainNeIsIntegral vEqZero uniformBounds factorialBound uniformBounds_7 uniformBounds_3 psi uniformBounds_42 fkImpl ge f powBoundCastInjective existsSubalgebraIsAlgebraic ty
    obtain ⟨Ψ, differentiableOnIdentity, subringInProof_18, H, -⟩ := H 2 ![1, a]
    have sc : ∀ (u : K) w b, b ∈ Ψ w 0 → algebraMap K S u * b ∈ Ψ w 0 := fun u w b p => by
      obtain ⟨c, rfl⟩ := injectiveIdentity u
      rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ p
    have sc' : ∀ (u : K) w b, algebraMap K S u * b ∈ Ψ w 0 → u ≠ 0 → b ∈ Ψ w 0 := fun u w b p n => by
      have := sc u⁻¹ _ _ p
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ n, map_one, one_mul] at this
    have j1Impl : evalInProof algebraMapIdentity_8 y = 1 := Matrix.det_isEmpty
    have st := uniformBounds_38 F K S β τ Empty s ξ y algebraMapIdentity_8 Δ existsSubalgebraIsAlgebraic xEqZero hHasFiniteSupportIdentity 2 ![1, a] Ψ a 1 1 (fun _ => a) y (fun _ => 1) lam W 1 0 0 0 differentiableOnIdentity (by
        rintro _ (rfl | ⟨i, -⟩)
        exacts [⟨0, rfl⟩, i.elim]) (top_le_iff.1 fun u _ => (injectiveIdentity u).elim fun c e => e ▸ IntermediateField.algebraMap_mem _ c)
      ⟨⟨one_ne_zero, fun _ => a0⟩, ⟨⟨0, rfl⟩, fun _ => ⟨1, by simp⟩⟩, ⟨by simp, fun i => i.elim⟩⟩ (j1Impl.trans_ne one_ne_zero) submoduleInProof_24 subringInProof_18
      (fun v _ => by simpa using sc v _ _ differentiableOnIdentity.one.1)
    have st' : ∀ γ : τ → ℕ, (∀ i, γ i ≤ 1) → ∏ i, ξ i ^ γ i ∈ Ψ (lam + 1) 0 := fun γ l => by
      have := sc' _ _ _ (st γ l 1 (by simp)) (by simp [logLeNatAbs, j1Impl, a0, zpow_ne_zero])
      rwa [zero_add] at this
    refine H inferInstance _ (by simpa using st' 0 fun _ => Nat.zero_le _) fun i => ?_
    have := st' (Pi.single i 1) fun j => by rw [Pi.single_apply]; split_ifs <;> simp
    rwa [Finset.prod_eq_single i (fun j _ n => by simp [n]) (by simp), Pi.single_eq_same, pow_one] at this
  · obtain ⟨κ, _, _, y, algebraMapIdentity_8, xEqZero, g, g0Impl, hg⟩ := lv
    obtain rfl : Fintype.card κ = d := by
      rw [← xEqZero.tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at aevalLeMul
      exact_mod_cast aevalLeMul
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, hHasFiniteSupportIdentity, a0, H⟩ := isDedekindDomainNeIsIntegral vEqZero uniformBounds factorialBound uniformBounds_7 uniformBounds_3 psi uniformBounds_42 fkImpl ge f powBoundCastInjective existsSubalgebraIsAlgebraic xEqZero.tb
    let e := (Fintype.equivFin (Option κ)).symm
    obtain ⟨M, x, varAtlas⟩ := uniformBounds_51 F K xEqZero.fg κ y algebraMapIdentity_8 xEqZero m m0 a a0 _ (fun i => g * (e i).elim 1 y) fun i => valuationEqOne_2.1 hg _
    obtain ⟨Ψ, differentiableOnIdentity, subringInProof_18, -, H⟩ := H M x
    obtain ⟨c, hc⟩ := uniformBounds_55 F K S β τ κ s ξ y algebraMapIdentity_8 Δ existsSubalgebraIsAlgebraic xEqZero hHasFiniteSupportIdentity M x Ψ a m _ _ lam W differentiableOnIdentity varAtlas submoduleInProof_24 subringInProof_18
    obtain ⟨m', H⟩ := H gt
    refine ⟨c * m', fun J => ?_⟩
    obtain ⟨θ, t0, H⟩ := H ((lam + 1) * m * W * J) c
    obtain ⟨T, hT⟩ := (uniformBounds_3 k K fg σ z D f ((lam + 1) * m * W * J + c * m')).1
    refine countImpl xEqZero.tb.1 g0Impl (mul_ne_zero t0 (pow_ne_zero (m * J) a0)) ⟨T, by rw [← hT, span_span_of_tower]⟩ (U := aevalIdentity_2 F fun i => g * (e i).elim 1 y)
      (fun o => subset_span ⟨e.symm o, by simp⟩) fun u p => ?_
    rw [mul_assoc θ]
    exact H _ (hc J u p)

end UniformBounds.IsLowerSetToDegLexTheory
