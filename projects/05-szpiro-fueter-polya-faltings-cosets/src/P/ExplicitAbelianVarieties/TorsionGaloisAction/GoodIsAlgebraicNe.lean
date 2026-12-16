import Mathlib
import P.ExplicitAbelianVarieties.TorsionGaloisAction.FromBlocks
import P.ExplicitAbelianVarieties.TorsionGaloisAction.ValuationIffNorm
import P.ExplicitAbelianVarieties.TorsionGaloisAction.ExplicitBoundsCondition
import P.ExplicitAbelianVarieties.SearchProcedure.AlgebraicNumbersFixedClassesPadic
import P.ExplicitAbelianVarieties.ThetaHeightBounds.ActionF
import P.ExplicitAbelianVarieties.ThetaFunctions.OverSpecCondition
import P.ExplicitAbelianVarieties.ThetaConstants.RootInfinitePlace

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitAbelianVarieties

open NumberField IntermediateField Matrix

variable {K : intermediateFieldInProof_5} [NumberField K] {n : ℕ}

theorem vMemSubmodule_7 {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosureCarrier →+* PadicAlgCl p} {v : Fin n → AlgebraicClosureCarrier}
    (h : ∀ γ : explicitBoundsDimCondition K, ExplicitBoundsDimConditionCondition ι 1 γ.1 → ∀ i,
      γ.1 (v i) = v i) {M : Submodule (abc_and_logarithmicRadicalBound ι) (Fin n → AlgebraicClosureCarrier)}
    (hM : ∀ γ : explicitBoundsDimCondition K, γ.1 ∘ v ∈ M) :
      v ∈ Submodule.span (abc_and_logarithmicRadicalBound ι) {u ∈ M | ∀ i, u i ∈ K} := by
  classical
  have := isGaloisAlgebraicClosure K
  let L := adjoin K (Set.range v)
  have : FiniteDimensional K L :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField L := .of_module_finite K L
  let x (i) : L := ⟨v i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have int (τ : L →ₐ[K] AlgebraicClosureCarrier) (y : 𝓞 L) : τ y ∈ abc_and_logarithmicRadicalBound ι :=
    PlaceImpl.normLeOneInProof (ι.comp τ.toRingHom) y
  have sep (τ : L →ₐ[K] AlgebraicClosureCarrier) : ∃ y : 𝓞 L, τ ≠ L.val → 1 ≤ ‖ι (L.val y - τ y)‖ := by
    by_contra! c
    refine (c 0).1 (AlgHom.ext fun z =>
      ι.injective (RingHom.congr_fun (existsMaxRingOfIntegersEq (ι := ι.comp L.val.toRingHom)
      (τ := ι.comp τ.toRingHom) (fun z => ?_) fun y =>
        (congrArg norm (map_sub ι _ _)).ge.trans_lt (c y).2) z).symm)
    obtain ⟨w, e⟩ := PlaceImpl.isAlgClosureAlgebraicClosure K p ι z fun γ f =>
      (adjoin_le_iff (F := K) (T := ((γ.1 : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier).eqLocusField
      (RingHom.id AlgebraicClosureCarrier)).toIntermediateField fun a : K =>
        γ.2 a a.2)).2 (Set.range_subset_iff.2 (h γ f)) z.2
    exact ⟨algebraMap K L w, e, congrArg ι (τ.commutes w)⟩
  choose y hy using sep
  have key (S : Finset (L →ₐ[K] AlgebraicClosureCarrier)) :
    ∀ a : 𝓞 L, ∑ τ : L →ₐ[K] AlgebraicClosureCarrier, ((∏ s ∈ S, (τ (y s) - s (y s))) * τ a) • τ ∘ x ∈
      Submodule.span (abc_and_logarithmicRadicalBound ι) {u ∈ M | ∀ i, u i ∈ K} := by
    induction S using Finset.induction_on with
    | empty =>
      refine fun a => Submodule.subset_span ⟨sum_mem fun τ _ => ?_, fun i => ?_⟩
      · let γ := AlgEquiv.ofBijective (τ.liftNormal AlgebraicClosureCarrier) (AlgHom.normal_bijective K AlgebraicClosureCarrier AlgebraicClosureCarrier _)
        rw [Finset.prod_empty, one_mul, show τ ∘ x = γ ∘ v from funext fun i =>
          (τ.liftNormal_commutes AlgebraicClosureCarrier (x i)).symm]
        exact M.smul_mem ⟨_, int τ a⟩ (hM ⟨γ.toRingEquiv, fun z m => γ.commutes ⟨z, m⟩⟩)
      · simp only [Finset.prod_empty, one_mul, Finset.sum_apply, Pi.smul_apply, Function.comp,
          smul_eq_mul, ← map_mul,
          ← trace_eq_sum_embeddings]
        exact Subtype.mem _
    | insert s S o ih =>
      intro a
      convert sub_mem (ih (y s * a)) (Submodule.smul_mem _ ⟨_, int s (y s)⟩ (ih a)) using 1
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change _ = _ - (s (y s) : AlgebraicClosureCarrier) • (_ : Fin n → AlgebraicClosureCarrier)
      push_cast
      rw [Finset.prod_insert o, map_mul, smul_smul, ← sub_smul]
      congr 1
      ring
  have := key (Finset.univ.erase L.val) 1
  rw [Finset.sum_eq_single L.val (fun τ _ o => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨o, Finset.mem_univ _⟩) (sub_self _), zero_mul,
      zero_smul])
    fun o => (o (Finset.mem_univ _)).elim] at this
  generalize hu : (∏ s ∈ _, _ : AlgebraicClosureCarrier) * _ = u at this
  have one : 1 ≤ ‖ι u‖ := by
    rw [← hu, show L.val (1 : 𝓞 L) = 1 from rfl, mul_one, map_prod, norm_prod]
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun s m => hy s (Finset.ne_of_mem_erase m)
  convert Submodule.smul_mem _ ⟨u⁻¹, by
    rw [abcAndLogarithmicRadicalBoundIffIs, map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ one⟩ this
  exact (inv_smul_smul₀ (fun o : u = 0 => by
    rw [o, map_zero, norm_zero] at one; exact one.not_gt one_pos) v).symm

theorem abcAndLogarithmicRadicalBound {w : heightOneSpectrum_2 K} (E : CharZeroIsAlgClosedCondition_7 w) (e : AlgebraicClosureCarrier →+* ℂ) {T : Type}
    {v : T → Fin n → AlgebraicClosureCarrier}
    (int : ∀ t i, v t i ∈ abc_and_logarithmicRadicalBound E.e) (intermediateFieldAlgebraicNumbers : ∀ (γ : explicitBoundsDimCondition K) t, ∃ t',
      γ.1 ∘ v t = v t')
    (fixed : ∀ γ : explicitBoundsDimCondition K, ExplicitBoundsDimConditionCondition E.e 1 γ.1 → ∀ t i, γ.1 (v t i) = v t i) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) AlgebraicClosureCarrier) (B : Matrix (Fin n) (Fin m) AlgebraicClosureCarrier),
      (∀ l i, A l i ∈ K) ∧
      (∀ t, B *ᵥ A *ᵥ v t = v t ∧ ∀ l, (A *ᵥ v t) l ∈ abc_and_logarithmicRadicalBound E.e) ∧ ∀ c : Fin m → ℂ,
        (∀ t, c ⬝ᵥ e ∘ (A *ᵥ v t) ∈ (abc_and_logarithmicRadicalBound E.e).toSubring.map e) → ∀ l,
          c l ∈ (abc_and_logarithmicRadicalBound E.e).toSubring.map e := by
  have val {a : K} : a ∈ localRingImpl w ↔ (a : AlgebraicClosureCarrier) ∈ abc_and_logarithmicRadicalBound E.e :=
    valuationIffNorm_3 ⟨E.p, E.e, E.above⟩
  let N := Submodule.span (abc_and_logarithmicRadicalBound E.e) (Set.range v)
  let M : Submodule (localRingImpl w) (Fin n → localRingImpl w) :=
    { carrier := {u | (fun i => ((u i : K) : AlgebraicClosureCarrier)) ∈ N}
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun a _ => N.smul_mem ⟨_, val.1 a.2⟩ }
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun _ _) M
  obtain ⟨f, hf⟩ := (Matrix.of fun i l => ((b l).1 i : K)).mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (mulVec_injective_iff.2
      ((LinearIndependent.iff_fractionRing (localRingImpl w) K).1
      (b.linearIndependent.map' ((Algebra.linearMap _ K).compLeft _ ∘ₗ M.subtype)
        (LinearMap.ker_eq_bot.2
        fun x y q => Subtype.ext (funext fun i => Subtype.ext (congrFun q i)))))))
  replace hf := congrArg (fun g => (LinearMap.toMatrix' g).map (algebraMap K AlgebraicClosureCarrier)) hf
  simp only [LinearMap.toMatrix'_comp, ← toLin'_apply', LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_id,
    Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hf
  set A := (LinearMap.toMatrix' f).map (algebraMap K AlgebraicClosureCarrier)
  set B := (Matrix.of fun i l => ((b l).1 i : K)).map (algebraMap K AlgebraicClosureCarrier)
  refine ⟨m, A, B, fun _ _ => Subtype.mem _, fun t => ?_, fun c h l => ?_⟩
  · have := vMemSubmodule_7 (M := N) (fun γ q => fixed γ q t) fun γ =>
      (intermediateFieldAlgebraicNumbers γ t).elim fun t' q => Submodule.subset_span ⟨t', q.symm⟩
    generalize v t = u at this
    induction this using Submodule.span_induction with
    | mem u q =>
      have all : N ≤ Submodule.pi Set.univ fun _ =>
        LinearMap.range (Algebra.linearMap (abc_and_logarithmicRadicalBound E.e) AlgebraicClosureCarrier) :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun t i _ => ⟨⟨_, int t i⟩, rfl⟩)
      let u' : M :=
        ⟨fun i => ⟨⟨u i, q.2 i⟩, val.2 ((all q.1 i trivial).elim fun z (r : z.1 = u i) =>
        r ▸ z.2 :)⟩, q.1⟩
      rw [show u = B *ᵥ fun l => ((b.repr u' l : K) : AlgebraicClosureCarrier) from funext fun i => by
        refine (congrArg (fun z => ((z.1 i : K) : AlgebraicClosureCarrier)) (b.sum_repr u')).symm.trans ?_
        generalize b.repr u' = c
        simp [B, mulVec, dotProduct, mul_comm],
        mulVec_mulVec _ A, hf, one_mulVec]
      exact ⟨rfl, fun l => val.1 (Subtype.mem _)⟩
    | zero => simp
    | add _ _ _ _ p q => exact ⟨by rw [mulVec_add, mulVec_add, p.1, q.1], fun l => by
        rw [mulVec_add]
        exact add_mem (p.2 l) (q.2 l)⟩
    | smul a _ _ p => exact ⟨by rw [mulVec_smul, mulVec_smul, p.1], fun l => by
        rw [mulVec_smul]
        exact mul_mem a.2 (p.2 l)⟩
  have all (u) (q : u ∈ N) : c ⬝ᵥ e ∘ (A *ᵥ u) ∈ (abc_and_logarithmicRadicalBound E.e).toSubring.map e := by
    induction q using Submodule.span_induction with
    | mem _ q => exact q.elim fun t r => r ▸ h t
    | zero => simp [dotProduct]
    | add _ _ _ _ p q =>
      simpa [mulVec_add, dotProduct, mul_add, Finset.sum_add_distrib,
        -Subring.mem_map] using add_mem p q
    | smul a u _ p =>
      rw [mulVec_smul, show e ∘ (a • A *ᵥ u) = e a • e ∘ (A *ᵥ u) from funext fun _ =>
        map_mul e _ _, dotProduct_smul]
      exact mul_mem ⟨a, a.2, rfl⟩ p
  have := all (B *ᵥ Pi.single l 1) (mulVec_single_one B l ▸ (b l).2)
  rw [mulVec_mulVec, hf, one_mulVec] at this
  simpa [dotProduct, Pi.single_apply, apply_ite e, -Subring.mem_map] using this

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.TorusAlgebraization
namespace ExplicitAbelianVarieties

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace

private theorem clopensInProof (X : Type) [TopologicalSpace X] [NoetherianSpace X] :
    Finite (Clopens X) := by
  have := (NoetherianSpace.finite_irreducibleComponents (α := X)).to_subtype
  let f (U : Clopens X) : Set (irreducibleComponents X) := {Z | Z.1 ⊆ (U : Set X)}
  have le {U V : Clopens X} (h : f U = f V) : U ≤ V := fun x hx =>
    (Set.ext_iff.1 h ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩).1
      (isIrreducible_irreducibleComponent.2.isPreconnected.subset_isClopen U.isClopen ⟨x,
        mem_irreducibleComponent, hx⟩)
      mem_irreducibleComponent
  exact .of_injective _ fun U V h => le_antisymm (le h) (le h.symm)

private theorem connectedSpaceInProof_2 {κ : Type} [Field κ] [IsAlgClosed κ]
    (H : Over (Spec (.of κ))) [GrpObj H]
    [IsProper H.hom] (h : ∀ n : ℕ, n ≠ 0 → Surjective (𝟙 H ^ n).left) : ConnectedSpace H.left := by
  have := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have := QuasiCompact.compactSpace_of_compactSpace H.hom
  have : IsNoetherian H.left := {}
  have := clopensInProof H.left
  have := LocallyOfFiniteType.jacobsonSpace H.hom
  let o : Spec (.of κ) := IsLocalRing.closedPoint κ
  have point {C : Set H.left} (hC : IsClosed C) (ne : C.Nonempty) :
    ∃ x : 𝟙_ _ ⟶ H, x.left o ∈ C := by
    obtain ⟨z, hz, closed⟩ := nonempty_inter_closedPoints ne hC.isLocallyClosed
    exact ⟨Over.homMk _ (pointOfClosedPoint_comp H.hom z closed),
      (pointOfClosedPoint_apply H.hom z closed o).symm ▸ hz⟩
  let t (x : 𝟙_ _ ⟶ H) : H ⟶ H := 𝟙 H * toUnit H ≫ x
  let _ : MulAction (𝟙_ _ ⟶ H) (Clopens H.left) :=
    { smul x U := ⟨(t x).left ⁻¹' U, U.isClopen.preimage (t x).left.continuous⟩
      one_smul U :=
        Clopens.ext (congrArg (fun f : H ⟶ H => f.left ⁻¹' U) (show t 1 = 𝟙 H by simp [t]))
      mul_smul x y U :=
        Clopens.ext (congrArg (fun f : H ⟶ H => f.left ⁻¹' U) (show t (x * y) = t x ≫ t y by
        simp [t, comp_mul, _root_.mul_assoc, ← Category.assoc])) }
  have fixed (x : 𝟙_ _ ⟶ H) (U : Clopens H.left) : x • U = U := by
    have := h _ (Nat.card_pos (α := Equiv.Perm (Clopens H.left))).ne'
    have : IsClosedImmersion x.left :=
      isClosedImmersion_of_comp_eq_id (Y := Spec (.of κ)) H.hom _ (Over.w x)
    obtain ⟨y, hy⟩ :=
      point (C := (𝟙 H ^ Nat.card (Equiv.Perm (Clopens H.left))).left ⁻¹' Set.range x.left)
      (x.left.isClosedEmbedding.isClosed_range.preimage (Scheme.Hom.continuous _))
      ((Set.nonempty_of_mem (Set.mem_range_self o)).preimage (Scheme.Hom.surjective _))
    obtain rfl : y ≫ 𝟙 H ^ _ = x :=
      Over.OverMorphism.ext (ext_of_apply_closedPoint_eq H.hom (Over.w _) (Over.w _)
      (hy.choose_spec.symm.trans (congrArg x.left (Subsingleton.elim (α := Spec (.of κ)) _ _))))
    rw [comp_pow, ← MulAction.toPerm_apply, ← MulAction.toPermHom_apply, map_pow, pow_card_eq_one',
      Equiv.Perm.one_apply]
  refine { isPreconnected_univ := fun u v hu hvImpl cover ⟨a, _, ha⟩ ⟨b, _, hb⟩ => by_contra fun c => ?_
           toNonempty := ⟨η[H].left o⟩ }
  obtain rfl : v = uᶜ :=
    Set.ext fun z => ⟨fun p q => c ⟨z, trivial, q, p⟩, (cover trivial).resolve_left⟩
  obtain ⟨x, hx⟩ := point (isOpen_compl_iff.1 hvImpl) ⟨a, ha⟩
  obtain ⟨y, hy⟩ := point hu.isClosed_compl ⟨b, hb⟩
  have : (x ≫ t (x⁻¹ * y)).left o ∈ u := (fixed (x⁻¹ * y) ⟨u, isOpen_compl_iff.1 hvImpl, hu⟩).ge hx
  rw [show x ≫ t (x⁻¹ * y) = y by simp [t, comp_mul, ← Category.assoc]] at this
  exact hy this

variable {K : intermediateFieldInProof_5} {A : OverSpecGrpData K} {O : ValuationSubring K}
    {G : Grp (Over (Spec (.of O)))}

private theorem isDominant (A : OverSpecGrpData K) {n : ℕ} (n₀ : n ≠ 0) :
    IsDominant (𝟙 A.X ^ n).left := by
  refine ⟨dense_iff_inter_open.2 fun U hU ne => ?_⟩
  obtain ⟨_, ⟨P, rfl⟩, hP⟩ :=
    rangeGt_2 (algebraMap K AlgebraicClosureCarrier) A.X _ U isClosed_univ hU (by
      rwa [Set.univ_inter])
  obtain ⟨Q, rfl⟩ : ∃ Q, Q ≫ 𝟙 A.X ^ n = P :=
    ((explicitBoundsAbelianVariety K (IsAlgClosedValuationPrimesCondition.grpProper A) n n₀).1 P).imp fun Q h => by
    rw [comp_pow, Category.comp_id]
    exact h
  exact ⟨_, (hP ⟨IsLocalRing.closedPoint AlgebraicClosureCarrier, rfl⟩).2, Q.left _, rfl⟩

theorem geometricallyConnected [IsProper G.X.hom] [Flat G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (specInProof_5 O.subtype)).mapGrp.obj G) :
      GeometricallyConnected G.X.hom := by
  have power {S : Scheme} (f : S ⟶ _) (n : ℕ) :
      (Over.pullback f).map (𝟙 G.X ^ n) = 𝟙 ((Over.pullback f).mapGrp.obj G).X ^ n := by
    let _ : GrpObj ((Over.pullback f).obj G.X) := Functor.grpObjObj
    exact (map_pow (Over.pullback f).homMonoidHom _ n).trans
      (congrArg (· ^ n) ((Over.pullback f).map_id _))
  have gEqInl (n : ℕ) (n₀ : n ≠ 0) : Surjective (𝟙 G.X ^ n).left := by
    have := isSchemeTheoreticallyDominantSpec_2 O
    have := isDominant A n₀
    have : IsIso φ.hom.hom.hom.left := (((Grp.forget _) ⋙ Over.forget _).mapIso φ).isIso_hom
    let f : A.X.left ⟶ pullback G.X.hom (specInProof_5 O.subtype) := φ.hom.hom.hom.left
    have : IsIso f := this
    have e : φ.hom.hom.hom ≫ 𝟙 _ ^ n = (𝟙 _ ^ n) ≫ φ.hom.hom.hom := by
      rw [comp_pow, pow_comp, Category.comp_id, Category.id_comp]
    replace e : f ≫ ((Over.pullback _).map (𝟙 G.X ^ n)).left = (𝟙 A.X ^ n).left ≫ f :=
      congrArg Over.Hom.left ((congrArg _ (power _ n)).trans e)
    have : IsDominant ((f ≫ pullback.fst _ _) ≫ (𝟙 G.X ^ n).left) := by
      rw [show (f ≫ pullback.fst _ _) ≫ (𝟙 G.X ^ n).left = ((𝟙 A.X ^ n).left ≫ f) ≫ pullback.fst _
        _ by
        simp [← e, pullback.lift_fst]]
      infer_instance
    have := IsDominant.of_comp (f ≫ pullback.fst _ _) (𝟙 G.X ^ n).left
    have : IsProper ((𝟙 G.X ^ n).left ≫ G.X.hom) := by rwa [Over.w]
    have := IsProper.of_comp (𝟙 G.X ^ n).left G.X.hom
    exact surjective_of_isDominant_of_isClosed_range _ (Scheme.Hom.isClosedMap _).isClosed_range
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.2 fun k _ y => ?_⟩
  let i := specInProof_5 (algebraMap k (AlgebraicClosure k))
  have : Surjective i := ⟨Function.surjective_to_subsingleton _⟩
  have : IsProper ((Over.pullback (i ≫ y)).mapGrp.obj G).X.hom :=
    inferInstanceAs (IsProper (pullback.snd _ _))
  have : ConnectedSpace (pullback G.X.hom (i ≫ y) :) := connectedSpaceInProof_2
    ((Over.pullback (i ≫ y)).mapGrp.obj G).X fun n n₀ =>
      power _ n ▸ MorphismProperty.overPullbackMap _ _ (gEqInl n n₀)
  exact ((pullbackLeftPullbackSndIso G.X.hom y i).inv ≫ pullback.fst _ _).surjective.connectedSpace
    (Scheme.Hom.continuous _)

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.TorusAlgebraization ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open NumberField MvPolynomial

variable {K : intermediateFieldInProof_5} {B : OverSpecGrpData K} {ι F : Type} [Field F] {c : MatrixLinearIndependentCondition B.X ι}
    {R : Subring F}

theorem MatrixLinearIndependentCondition.AevalIdentityCondition.iffInvSmulSmulToPIdentity {P : AlgebraicGeometry.Spec (.of F) ⟶ B.X.left} {x y : ι → F}
    (h : c.AevalIdentityCondition P x) : c.AevalIdentityCondition P y ↔ ∃ a : Fˣ, y = a • x :=
  OverSpecOpensFromSpecData.PrimeValCondition.iffChartSmulApply ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ h

theorem MatrixLinearIndependentCondition.AevalIdentityCondition.sizeBound {e : AlgebraicClosureCarrier →+* ℂ} {P : AdditiveOverSpecCarrier B
    (e.comp (algebraMap K AlgebraicClosureCarrier))} {x : ι → ℂ} {y : ι → AlgebraicClosureCarrier}
    (h : c.AevalIdentityCondition P.specInProof_2 x) (hy : ∀ i, e (y i) = x i) :
      ∃ Q : AlgebraMapCarrier_2 B, c.AevalIdentityCondition Q.specInProof_2 y := by
  obtain rfl := funext hy
  exact (OverSpecOpensFromSpecData.PrimeValCondition.sizeBound ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7,
    c.8⟩ (algebraMap K AlgebraicClosureCarrier) e (P := P.overSpec_3) h).imp
    fun _ => And.left

theorem localRingIffMvPolynomial [NumberField K] {w : heightOneSpectrum_2 K} (E : CharZeroIsAlgClosedCondition_7 w) (z : K) :
    z ∈ localRingImpl w ↔ ‖E.e z‖ ≤ 1 := by
  have : w = PlaceImpl.heightOneSpectrum_5 (E.e.comp (algebraMap K AlgebraicClosureCarrier)) :=
    IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext E.above)
  exact (congrArg (z ∈ localRingImpl ·) this).to_iff.trans (PlaceImpl.valuationIffNorm _)

theorem evalLtOne {p : ℕ} [Fact p.Prime] {ε : AlgebraicClosureCarrier →+* PadicAlgCl p} {O : Subring K}
    (mem : ∀ z : K, z ∈ O ↔ ‖ε (algebraMap K AlgebraicClosureCarrier z)‖ ≤ 1) {π : O} (hπ : Irreducible π) {y : ι →
      AlgebraicClosureCarrier}
    (int : ∀ i, y i ∈ abc_and_logarithmicRadicalBound ε) {Φ Ψ : MvPolynomial ι O} {l : ℕ}
    (zero : aeval y (map O.subtype (Φ ^ l - C π * Ψ)) = 0) :
    ‖ε (eval₂ ((algebraMap K AlgebraicClosureCarrier).comp O.subtype) y Φ)‖ < 1 := by
  have small : ‖ε (algebraMap K AlgebraicClosureCarrier π)‖ < 1 :=
    not_le.1 fun h => hπ.not_isUnit (.of_mul_eq_one ⟨(π : K)⁻¹, by
    rw [mem, map_inv₀, map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ h⟩ (Subtype.ext (mul_inv_cancel₀ fun z =>
      hπ.ne_zero (Subtype.ext z))))
  rw [aeval_def, eval₂_map, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, sub_eq_zero] at zero
  refine lt_of_pow_lt_pow_left₀ l zero_le_one ?_
  rw [one_pow, ← norm_pow, ← map_pow, zero, map_mul, norm_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) small (abcAndLogarithmicRadicalBoundIffIs.1 ?_)
  rw [eval₂_eq]
  exact sum_mem fun m _ => mul_mem (abcAndLogarithmicRadicalBoundIffIs.2 ((mem _).1 (Ψ.coeff m).2)) (prod_mem fun i _ =>
    pow_mem (int i) _)

theorem generatesIff {x : ι → F} {a : Fˣ} : GeneratesInProof R (a • x) 1 ↔ GeneratesInProof R x (a⁻¹ : Fˣ) := by
  simp [GeneratesInProof, Units.smul_def, div_eq_mul_inv, mul_comm]

section
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {ψ : ι → FinInProof (Fin g) →
    ℂ} {S : Type} [CommRing S]

private theorem formInProof {q : ℕ} {F : FinInProof (Fin g) → ℂ} (h : ActionCondition X.Ω X.lattice q F) :
    WittVectorMvPolynomialCondition (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : ExplicitBoundsCarrier (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ submoduleInProof_55 (Fin g) :=
    ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • explicitBounds_2 l = explicitBounds_6 (2 • k • m) := by
    ext <;> simp [explicitBounds_6, explicitBounds_2, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

private theorem latticeGtEval {q : ℕ} (h : ∀ l, ActionCondition X.Ω X.lattice q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : ActionCondition X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(WittVectorMvPolynomialCondition.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l =>
    formInProof (h l)) fun d hd => ?_).differentiableAtGtTop,
    fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = expInProof_3 ((q : ℝ) * explicitBounds (explicitBounds_6 l) a) • (ψ ·
      (a + explicitBounds_6 l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, mvPolynomialIdentity_5 hQ, expDifferentiable, ← zpow_natCast, ← expIdentity_17]
    push_cast
    rw [mul_assoc]

theorem latticeGtEval_2 {q n : ℕ} (h : ∀ i, ActionCondition X.Ω X.lattice q (ψ i)) (f : S →+* ℂ)
    {Φ : MvPolynomial ι S} (hΦ : Φ.IsHomogeneous n) :
      ActionCondition X.Ω X.lattice (n * q) (fun a => eval₂ f (ψ · a) Φ) ∧
      ∀ z : ℂ, ActionCondition X.Ω X.lattice (n * q) (z • fun a => eval₂ f (ψ · a) Φ) := by
  have form := latticeGtEval h (hΦ.map f)
  simp only [eval_map] at form
  exact ⟨form, fun z => (submoduleInProof_79 X.Ω X.lattice (n * q)).smul_mem z form⟩

theorem actionGtEval {σ : Γ} (h : ∀ i, ActionCondition_2 σ.1 (X.action σ) (ψ i) (ψ i))
    {f : S →+* ℂ}
    (hf : ∀ s, σ.1 (f s) = f s) (Φ : MvPolynomial ι S) :
    ActionCondition_2 σ.1 (X.action σ) (fun a => eval₂ f (ψ · a) Φ) fun a => eval₂ f (ψ · a) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C s => exact fun a => ⟨1, one_ne_zero, fun _ _ => by simp [hf]⟩
  | add p q hp hq =>
    intro a
    obtain ⟨⟨n, n₀, hn⟩, m, m₀, hm⟩ := And.intro (hp a) (hq a)
    exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' k => by
      simp only [eval₂_add, map_add, hn a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
        hm a' (k.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))]⟩
  | mul_X p i hp => simpa only [eval₂_mul, eval₂_X, Pi.mul_def] using X.actionInProof_6 hp (h i)

end

theorem goodIsAlgebraicNe {r : ℕ} (hr : r.Prime) (scheme : NumberFieldIrreducibleCondition) (regular : NumberFieldAlgebraicNumbersCondition_9)
    (iso : NumberFieldIsomorphicCondition) (formInProof_11 : MatrixSubringCondition_11 r) (retract : NumberFieldAlgebraicNumbersCondition_7 r)
      (basis : NumberFieldAlgebraicNumbersCondition_11)
    (bounded : NumberFieldAlgebraicNumbersCondition_12 r) (model : NumberFieldAlgebraicNumbersCondition_8) : NumberFieldCondition_26 (· ≠ r) := by
  intro K _ A w E ne good
  have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (AlgebraicClosureCarrier →+* ℂ) := ⟨(IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, X, cont, existsMvPolynomialTotalDegree, model⟩ := model K A e
  replace existsMvPolynomialTotalDegree := existsMvPolynomialTotalDegree w E r hr ne.symm good
  have nd : ¬ E.p ∣ r := fun d => ne ((Nat.prime_dvd_prime_iff_eq Fact.out hr).1 d)
  obtain ⟨W, N, Q', Q, q, n, κ, existsMatrix, bal⟩ := retract K e _ k X E.p E.e nd existsMvPolynomialTotalDegree cont
  obtain ⟨infinitePlaceInProof, -, -, low⟩ := bounded K e _ k X E.p E.e nd existsMvPolynomialTotalDegree cont
  obtain ⟨π, hπ⟩ : ∃ π : (localRingImpl w).toSubring, Irreducible π :=
    IsDiscreteValuationRing.exists_irreducible (localRingImpl w)
  have s₀ : 16 * r ^ 2 * q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hr.ne_zero)) existsMatrix.ne_zero
  have even : Even (16 * r ^ 2 * q) := ⟨8 * r ^ 2 * q, by ring⟩
  obtain ⟨⟨m, ψ, b, rat⟩, step⟩ := basis K e _ k X w E r _ π hr.two_le s₀ even hπ existsMvPolynomialTotalDegree cont
    ⟨infinitePlaceInProof, fun z => (low 0).2.2.elim fun _ h => h.1 (by simp [z]), fun a => by
      have b₀ : FactorialCarrier (Fin (topologicalKrullDimUnbotD A)) r := (low 0).2.2.choose
      simpa using (low (a - explicitBounds_9 b₀)).2.1 b₀⟩
  obtain ⟨B, c, u, i, gEqInl, co⟩ := model _ m ψ s₀ ⟨r ^ 2 * q, mul_assoc ..⟩ b.form (fun F h => by
    obtain ⟨x, rfl, -⟩ := b.genInProof F h
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,
      rfl⟩)) rat
  refine iso K A B w i (scheme K B w _ c π hπ (regular K B w E e _ c π fun R _ hR => ?_))
  have key := formInProof_11 _ _ k _ X W N Q' Q q n κ _ R m ψ existsMatrix bal
    (Subring.map_le_iff_le_comap.2 hR.ge) b
  refine ⟨fun P P' x y hx hy mvPolynomialInProof_10 gy => ?_, fun Φ Ψ d l hΦ hΨ rel P x hx mvPolynomialInProof_10 => ?_⟩
  · obtain ⟨⟨a, rfl⟩, a', rfl⟩ := And.intro (gEqInl P) (gEqInl P')
    obtain ⟨⟨μ, rfl⟩, ν, rfl⟩ := And.intro ((co a).iffInvSmulSmulToPIdentity.1 hx) ((co a').iffInvSmulSmulToPIdentity.1 hy)
    obtain ⟨ξ, h⟩ := (key a _ (generatesIff.1 mvPolynomialInProof_10)).1 a' _ (generatesIff.1 gy)
    exact ⟨(Units.mk0 ξ h.1)⁻¹ • (ψ · (a - a')), map_sub u a a' ▸ (co _).iffInvSmulSmulToPIdentity.2 ⟨_, rfl⟩,
      generatesIff.2 h⟩
  obtain ⟨a, rfl⟩ := gEqInl P
  obtain ⟨μ, rfl⟩ := (co a).iffInvSmulSmulToPIdentity.1 hx
  let f := (e.comp (algebraMap K AlgebraicClosureCarrier)).comp (localRingImpl w).toSubring.subtype
  have form := latticeGtEval_2 b.form f hΦ
  have low : X.IntegralAtImpl r ((abc_and_logarithmicRadicalBound E.e).toSubring.map e) ((f π)⁻¹ • fun a =>
    eval₂ f (ψ · a) Φ) := by
    intro j t ht
    choose y int hy using fun i => b.integral i j t ht
    obtain ⟨P, p⟩ := (co (explicitBounds_6 t)).sizeBound hy
    rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
    have fix : ∀ (σ : subgroupRingAut_2 (e '' K)) s, σ.1 (f s) = f s :=
      fun σ s => σ.2 _ (Set.mem_image_of_mem e s.1.2)
    have val : eval₂ f (ψ · (explicitBounds_6 t)) Φ = e
      (eval₂ ((algebraMap K AlgebraicClosureCarrier).comp (localRingImpl w).toSubring.subtype) y Φ) := by
      rw [eval₂_comp_left, show e ∘ y = (ψ · (explicitBounds_6 t)) from funext hy, ← RingHom.comp_assoc]
    have lt := evalLtOne (O := (localRingImpl w).toSubring) (localRingIffMvPolynomial E) hπ int (rel P y p)
    exact step _ (fun a => eval₂ f (ψ · a) Φ) ((even.pow_of_ne_zero two_ne_zero).mul_left d) form.1
      (fun σ => actionGtEval (rat σ) (fix σ) Φ) j t ht _ val lt
  have := (key a _ (generatesIff.1 mvPolynomialInProof_10)).2 d _ (form.2 _) low
  rw [Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, inv_pow, div_inv_eq_mul, mul_assoc,
    ← div_eq_inv_mul, mul_comm] at this
  rwa [Units.smul_def, evalIdentity_96 _ hΦ]

end ExplicitAbelianVarieties

end
