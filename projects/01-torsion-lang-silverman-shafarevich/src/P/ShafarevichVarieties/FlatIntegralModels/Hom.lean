import P.ShafarevichVarieties.FlatIntegralModels.CutOutInWeight
import P.ShafarevichVarieties.FlatIntegralModels.IsLocalRingLiftsAndDegreeEqAndMonic
import P.ShafarevichVarieties.FlatIntegralModels.IdealMapLeIffLeComap
import P.ShafarevichVarieties.FlatIntegralModels.Sig
import P.ShafarevichVarieties.FlatIntegralModels.Transfer
set_option autoImplicit false

noncomputable section
open MvPolynomial Set IsLocalRing SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl ProjectiveVarieties.E ProjectiveVarieties.SmoothCase

namespace ProjectiveVarieties.W
namespace hMap_35
variable {N n d a b σ D : ℕ} {K : Type} [Field K] {O : ValuationSubring K} {I : Ideal (AddSubmonoidSubmoduleCarrier N K)}

theorem hom (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∀ f ∈ I.comap (map O.subtype), ∀ m, homogeneousComponent m f ∈ I.comap (map O.subtype) :=
  fun f p m => Ideal.mem_comap.2 (by rw [bindEqAlgebraMap_2]; exact h _ p m)

theorem sMemEval [CharZero K] [IsAlgClosed K] (o : CramerGeneratesSolutionsGlobalData) (la : ModelCondition) (sr : CharZeroValuationSubringCondition_2) (grImpl : IsLocalRingIdealCondition)
    (dbImpl : ∀ c ≤ σ, ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L] (G : Fin c → AddSubmonoidSubmoduleCarrier c F) (x : Fin c → L) (t : AddSubmonoidSubmoduleCarrier c F),
      (∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) → aeval x (adjugateEqPerm G id id) ≠ 0 → t.totalDegree ≤ 1 →
        ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ D ∧ Polynomial.aeval (aeval x t) χ = 0)
    (le : N + d ≤ σ) (minpolyIdentity : IdealMvPolynomialCutMoveData n d a b I) {κ : Fin (N - (n + 1)) → Fin N} (i : κ.Injective)
    (singleMembership : ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) z, subringInProof_3 (I.comap (map O.subtype)) (φ.comp (residue O)) z → ∃ l ∉ range κ, z l ≠ 0)
    {x : Fin N → ResidueField O} (x0 : x ≠ 0)
    (ta : subringInProof_3 (I.comap (map O.subtype)) (residue O) x → ∀ v ∈ tangent (I.comap (map O.subtype)) (residue O) x, (∀ l ∉ range κ, v l = 0) → v = 0)
    (va : ∀ f ∈ I.comap (map O.subtype), f.IsHomogeneous D → eval₂ (residue O) x f = 0) : subringInProof_3 (I.comap (map O.subtype)) (residue O) x ∧
      ∃ G : Fin (N - (n + 1)) → AddSubmonoidSubmoduleCarrier N O, (∀ j, G j ∈ I.comap (map O.subtype) ∧ (G j).IsHomogeneous D) ∧ eval₂ (residue O) x (adjugateEqPerm G id κ) ≠ 0 := by
  classical
  have := nontrivialTensorProduct O
  obtain ⟨smImpl, hI, -⟩ := (la N n K I).1 d a b minpolyIdentity
  have nN := ((la N n K I).2 smImpl).2.2 inferInstance
  have equivRefl : I = inrBound (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext minpolyIdentity.cut
  obtain ⟨P, pr, hP, ln⟩ := minpolyIdentity.integral K (RingHom.id K)
  obtain rfl : P = I := Ideal.ext fun f => by
    rw [hP, show (map (RingHom.id K) : AddSubmonoidSubmoduleCarrier N K →+* AddSubmonoidSubmoduleCarrier N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id, ← submoduleMatrix_10.inrBoundIffIsSaturated, equivRefl, submoduleMatrix_10.subsetAntisymmWInclusionEq]
  obtain ⟨L, _, _, ξ, genIdentity, hξ⟩ := specIdentity P
  have on : subringInProof_3 P (algebraMap K L) ξ := ⟨fun z => X_ne_zero (R := K) (⟨0, by omega⟩ : Fin N) (ln _ ((hξ _).2 (by simp [z])) (isHomogeneous_X _ _)), fun f m => (hξ f).1 m⟩
  have hJImpl : ∀ f, f ∈ P.comap (map O.subtype) ↔ aeval ξ (map O.subtype f) = 0 := fun f => hξ _
  have finiteIndexInProof_19 : ∀ f, eval₂ ((algebraMap K L).comp O.subtype) ξ f = aeval ξ (map O.subtype f) := fun f => (eval₂_map _ _ _ _).symm
  have it := grImpl N O L ((algebraMap K L).comp O.subtype) _ (range κ)ᶜ ξ (hom hI) (fun f m => (finiteIndexInProof_19 f).trans ((hJImpl f).1 m)) singleMembership
  obtain ⟨Z, hValuationSubringEqRangeStep, hZImpl⟩ := mvPolynomialLeFinrank _ (residue O) x it
  rw [show range ((algebraMap K L).comp O.subtype) = algebraMap K L '' O from Set.ext fun y =>
    ⟨fun ⟨u, e⟩ => ⟨u, u.2, e⟩, fun ⟨u, m, e⟩ => ⟨⟨u, m⟩, e⟩⟩] at it
  obtain ⟨w, li, hw⟩ := smImpl.smooth L _ ξ on.1 on.2
  have lF : Subring.closure (algebraMap K L '' O ∪ ξ '' (range κ)ᶜ) ≤ (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)).toSubring := Subring.closure_le.2
    (union_subset (image_subset_iff.2 fun u _ => IntermediateField.algebraMap_mem _ u) (IntermediateField.subset_adjoin K _))
  obtain ⟨inj, algebraicIndependentElim⟩ := vEqAlgebraicIndependent o.derive o.smoothHypersurfaces i genIdentity (by omega) li (fun v m f z => hw.le m f ((hξ f).2 z)) fun l =>
    ((it l).map_of_comp_eq (T := IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) ((Subring.subtype _).codRestrict _ fun u => lF u.2) (RingHom.id L) rfl).isAlgebraic
  obtain ⟨G, mG, instLogDetMax⟩ := submatrixNeZero_2 (algebraMap K L) ξ {g | g ∈ P ∧ g.IsHomogeneous d} i fun v h => inj v (hw.ge (by
    have s : Ideal.span {g | g ∈ P ∧ g.IsHomogeneous d} ≤ submoduleMatrix_10.idealInProof_2 (algebraMap K L) ξ v := Ideal.span_le.2 fun f m => (submoduleMatrix_10.idealIffEval _ _ _ f).2 ⟨on.2 f m.1, h f m⟩
    rw [equivRefl, submoduleMatrix_10.tangentIdentity _ _ _ ⟨on.1, fun f m => ((submoduleMatrix_10.idealIffEval _ _ _ f).1 (s m)).1⟩]
    exact fun f m => ((submoduleMatrix_10.idealIffEval _ _ _ f).1 (s m)).2))
  obtain ⟨θ, hθ⟩ := aevalIdentity_4 (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) i fun l m => IntermediateField.subset_adjoin K _ ⟨l, m, rfl⟩
  have : CharZero (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) := algebraRat.charZero _
  obtain ⟨l, xl⟩ := Function.ne_iff.1 x0
  have one : ∀ s : Fin N → ResidueField O, (∀ u ∈ (· - x) '' Z, ∑ i, s i * u i = 0 → u = 0) → subringInProof_3 (P.comap (map O.subtype)) (residue O) x ∧
      ∃ f, (f ∈ P.comap (map O.subtype) ∧ f.IsHomogeneous D) ∧ ∃ u ≠ 0, ∀ j, eval₂ (residue O) x (pderiv (κ j) f) = u * s (κ j) := fun s hs => by
    choose t ht using fun l => residue_surjective (s l)
    obtain ⟨χ, hYIdentity, hNatDegreeLeD, polynomialAeval_28⟩ := dbImpl _ (by omega) _ L (fun j => θ (G j)) (ξ ∘ κ) (θ (∑ l, C (t l : K) * X l))
      (fun j => ⟨(hθ _).2.1.trans ((mG j).2.totalDegree_le.trans (by omega)), (hθ _).1.trans ((hξ _).1 (mG j).1)⟩)
      (by
        rw [show adjugateEqPerm (fun j => θ (G j)) id id = θ (adjugateEqPerm G id κ) from (congrArg Matrix.det (Matrix.ext fun p q => (hθ (G p)).2.2 q)).trans (θ.map_det _).symm, (hθ _).1]
        exact instLogDetMax)
      ((hθ _).2.1.trans (IsHomogeneous.sum _ _ 1 fun l _ => isHomogeneous_C_mul_X _ l).totalDegree_le)
    rw [(hθ _).1, show aeval ξ (∑ l, C (t l : K) * X l : AddSubmonoidSubmoduleCarrier N K) = ∑ l, (t l : K) • ξ l by simp [Algebra.smul_def]] at polynomialAeval_28
    obtain ⟨f, memSupportIffCoeffSum, m, explicitBounds_10, hf, f1, f2⟩ := sr N _ D K L O ξ κ _ t x χ hJImpl (hom hI) algebraicIndependentElim it hYIdentity hNatDegreeLeD polynomialAeval_28 fun k _ φ z p q r => by
      obtain ⟨y, my, rfl⟩ := hZImpl k φ z (fun f e => p f ((hJImpl f).2 ((finiteIndexInProof_19 f).symm.trans e))) q
      rw [sub_eq_zero.1 (hs _ ⟨y, my, rfl⟩ (φ.injective (by simpa [ht] using r)))]
    have mF : X l ^ (D - m) * f ∈ P.comap (map O.subtype) ∧ (X l ^ (D - m) * f).IsHomogeneous D :=
      ⟨Ideal.mul_mem_left _ _ memSupportIffCoeffSum, by simpa [Nat.sub_add_cancel explicitBounds_10] using (isHomogeneous_X_pow l (D - m)).mul hf⟩
    have z := va _ mF.1 mF.2
    rw [eval₂_mul, eval₂_pow, eval₂_X] at z
    replace z := (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ xl)
    have hSubringIdentity_2 : subringInProof_3 (P.comap (map O.subtype)) (residue O) x := ⟨x0, fun g p => by_contra fun q => f1 ⟨g, p, q⟩ z⟩
    obtain ⟨H, logInProof_21, memPowIdealOfVarsIff⟩ := submatrixNeZero_2 (residue O) x (P.comap (map O.subtype)) i (ta hSubringIdentity_2)
    obtain ⟨u, u0, hu⟩ := f2 H logInProof_21 hSubringIdentity_2.2 memPowIdealOfVarsIff
    refine ⟨hSubringIdentity_2, _, mF, x l ^ (D - m) * u, mul_ne_zero (pow_ne_zero _ xl) u0, fun j => ?_⟩
    rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, z, hu, ht, eval₂_pow, eval₂_X]
    ring
  obtain ⟨s₀, h₀⟩ := equivLeCard (hValuationSubringEqRangeStep.image (· - x))
  obtain ⟨s, hs, morSubalgebraEndGt⟩ := aevalEqMvPolynomial_5 (hValuationSubringEqRangeStep.image (· - x)) i
  choose f memSupportIffCoeffSum u u0 hu using fun p => (one _ (hs p)).2
  refine ⟨(one _ h₀).1, f, memSupportIffCoeffSum, ?_⟩
  rw [show eval₂ (residue O) x (adjugateEqPerm f id κ) = (Matrix.of fun p j => u p * (Matrix.of fun p j => s p (κ j)) p j).det from
    ((eval₂Hom (residue O) x).map_det _).trans (congrArg Matrix.det (Matrix.ext hu)), Matrix.det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun p _ => u0 p) morSubalgebraEndGt
end hMap_35
open hMap_35

theorem evalIdentityComputableMap : CramerGeneratesSolutionsGlobalData → PrimrecFactorialCondition → ModelCondition → CharZeroTotalDegreeCondition → CharZeroValuationSubringCondition_2 → IsAlgClosedIdealCondition_2 → IsLocalRingIdealCondition → IsAlgClosedResidueFieldCondition := by
  rintro o e la ⟨c, cc, dbImpl⟩ sr evalIdentity_4 grImpl
  refine ⟨fun σ => σ + c σ, ((e id c).2 Computable.id cc).1, fun σ => ⟨Nat.le_add_right _ _, fun N n d a b K _ _ O I le minpolyIdentity smImpl cl x x0 va => ?_⟩⟩
  have := nontrivialTensorProduct O
  have constantCoeffEqAdd := o.subst
  have hJImpl := hom (O := O) ((la N n K I).1 d a b minpolyIdentity).2.1
  have nN := ((la N n O _).2 smImpl).2.2 inferInstance
  obtain ⟨w, li, hw⟩ : ∃ w : Fin (n + 1) → Fin N → ResidueField O, LinearIndependent (ResidueField O) w ∧ (subringInProof_3 (I.comap (map O.subtype)) (residue O) x →
      (Submodule.span (ResidueField O) (range w) : Set _) = tangent (I.comap (map O.subtype)) (residue O) x) := by
    by_cases h : subringInProof_3 (I.comap (map O.subtype)) (residue O) x
    · exact (smImpl.smooth _ _ x h.1 h.2).imp fun w p => ⟨p.1, fun _ => p.2⟩
    · exact ⟨_, (Pi.basisFun (ResidueField O) (Fin N)).linearIndependent.comp _ (Fin.castLE_injective nN), fun p => absurd p h⟩
  obtain ⟨g', κ, i, singleMembership, ta⟩ := evalIdentity_4 N n _ _ w (((la N n O _).2 smImpl).2.1 _ (residue O)) (fun f p m => by
    obtain ⟨f, q, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ residue_surjective)).1 p
    rw [← bindEqAlgebraMap_2]
    exact Ideal.mem_map_of_mem _ (hJImpl f q m)) li
  obtain ⟨g, rfl⟩ := lift g'
  have mv : (move (Matrix.GeneralLinearGroup.map O.subtype g) I).comap (map O.subtype) = move g (I.comap (map O.subtype)) := Ideal.ext fun f => by
    rw [Ideal.mem_comap, BallSigCondition.moveIffSmoothHypersurfaces constantCoeffEqAdd, BallSigCondition.moveIffSmoothHypersurfaces constantCoeffEqAdd, Ideal.mem_comap, ((constantCoeffEqAdd N O f).2.2.2.2.2.1 K O.subtype).1, ← map_inv]
    rfl
  have mvPolynomialInProof_10 : (g.val.map (residue O)).mulVec ((g⁻¹.val.map (residue O)).mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  have k := sMemEval (D := σ + c σ) (O := O) (x := (g⁻¹.val.map (residue O)).mulVec x) o la sr grImpl
    (fun r h F L _ _ _ _ G y t p q s => (dbImpl σ r h F L G y t p q s).imp fun χ u => ⟨u.1, u.2.1.trans (Nat.le_add_left _ _), u.2.2⟩) le
    ((o.smoothHypersurfaces_4 N n a b K I (Matrix.GeneralLinearGroup.map O.subtype g)).2 d minpolyIdentity) i
  rw [mv] at k
  obtain ⟨hSubringIdentity_2, G, mG, instLogDetMax⟩ := k (fun k _ φ z p => singleMembership k φ z (by rw [← BallSigCondition.moveIdentity_25 constantCoeffEqAdd]; exact (submoduleMatrix_10.subringIff_5 _ _ φ z).2 p))
    (fun z => x0 (by rw [← mvPolynomialInProof_10, z, Matrix.mulVec_zero])) (fun p v q => ta v (by
      rw [BallSigCondition.subringIff_13 constantCoeffEqAdd, mvPolynomialInProof_10] at p
      rw [BallSigCondition.tangentIff_2 constantCoeffEqAdd, mvPolynomialInProof_10, ← hw p] at q
      exact q)) fun f p q => by
      rw [← BallSigCondition.mvPolynomialIdentity_31]
      exact va _ ((BallSigCondition.moveIffSmoothHypersurfaces constantCoeffEqAdd g _ f).1 p) ((constantCoeffEqAdd N O f).2.2.1 _ _ q)
  rw [BallSigCondition.subringIff_13 constantCoeffEqAdd, mvPolynomialInProof_10] at hSubringIdentity_2
  obtain ⟨κ', h⟩ := CardBallCondition.evalNeZero_30 _ x constantCoeffEqAdd g⁻¹ instLogDetMax
  exact ⟨hSubringIdentity_2, _, κ', fun j => ⟨(BallSigCondition.moveIffSmoothHypersurfaces constantCoeffEqAdd g _ _).1 (mG j).1, (constantCoeffEqAdd N O _).2.2.1 _ _ (mG j).2⟩, h⟩
end ProjectiveVarieties.W
