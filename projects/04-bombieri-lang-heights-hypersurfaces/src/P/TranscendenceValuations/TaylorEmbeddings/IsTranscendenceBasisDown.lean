import P.TranscendenceValuations.TranscendenceBasisValuations.IsLocalHomAdjoin
import P.TranscendenceValuations.UltraproductPlaces.OfPrimeLocalSubring
set_option autoImplicit false

noncomputable section
namespace UniformBounds.IsEquivIffValLeOneFgAdjoinOfFiniteTheory
open IntermediateField Set MvPolynomial

theorem isAlgebraicInProof_78 {A B X Y : Type} [CommRing A] [CommRing B] [Field X] [Field Y] [Algebra A X] [Algebra B Y] [FaithfulSMul A X] [FaithfulSMul B Y] (f : X →+* Y)
    (h : ∀ a, f (algebraMap A X a) ∈ range (algebraMap B Y)) {x : X} (a : IsAlgebraic A x) : IsAlgebraic B (f x) := by
  have i := FaithfulSMul.algebraMap_injective B Y
  choose g e using h
  let G : A →+* B := ⟨⟨⟨g, i (by simp [e])⟩, fun _ _ => i (by simp [e])⟩, i (by simp [e]), fun _ _ => i (by simp [e])⟩
  refine a.ringHom_of_comp_eq G f (fun a b c => ?_) (RingHom.ext e)
  exact FaithfulSMul.algebraMap_injective A X (f.injective ((e a).symm.trans ((congrArg _ c).trans (e b))))
theorem isAlgebraicInProof_124 {B X Y : Type} [CommRing B] [Field X] [Field Y] [Algebra B X] [Algebra B Y] (f : X →ₐ[B] Y) {x : X} (a : IsAlgebraic B (f x)) : IsAlgebraic B x :=
  (isAlgebraic_algHom_iff f f.toRingHom.injective).1 a
theorem rangeInclusion_2 {q E κ : Type} [Field q] [Field E] [Algebra q E] (T : IntermediateField q E) (y : κ → T) (i : AlgebraicIndependent q (Subtype.val ∘ y))
    (h : ∀ x ∈ T, IsAlgebraic (Algebra.adjoin q (range (Subtype.val ∘ y))) x) : IsTranscendenceBasis q y := by
  refine (AlgebraicIndependent.of_comp T.val i).isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun x => isAlgebraicInProof_124 (IsScalarTower.toAlgHom _ T E) (isAlgebraicInProof_78 (RingHom.id E) ?_ (h x x.2))⟩
  rintro ⟨a, m⟩
  rw [range_comp, show Subtype.val '' range y = T.val '' range y from rfl, Algebra.adjoin_image] at m
  obtain ⟨b, m, e⟩ := m
  exact ⟨⟨b, m⟩, e⟩
theorem mid (k₁ k₂ : Type) {K₁ K₂ F E κ : Type} [Field k₁] [Field k₂] [Field K₁] [Field K₂] [Field F] [Field E] [Algebra k₁ K₁] [Algebra k₂ K₂] [Algebra k₁ F] [Algebra k₂ F]
    [Algebra F E] (f₁ : K₁ →+* E) (f₂ : K₂ →+* E) (c₁ : ∀ c, f₁ (algebraMap k₁ K₁ c) = algebraMap F E (algebraMap k₁ F c))
    (c₂ : ∀ c, f₂ (algebraMap k₂ K₂ c) = algebraMap F E (algebraMap k₂ F c)) (fg : (⊤ : IntermediateField k₂ K₂).FG) {y : κ → K₂} (b₂ : IsTranscendenceBasis k₂ y)
    (b : IsTranscendenceBasis F (f₂ ∘ y)) (m : ∀ i, f₂ (y i) ∈ range f₁) (l : ∀ a, f₁ a ∈ adjoin F (range f₂)) :
    ∃ (T : Type) (_ : Field T) (_ : Algebra F T) (_ : Algebra k₁ T) (_ : Algebra k₂ T) (_ : IsScalarTower k₁ F T) (_ : IsScalarTower k₂ F T) (j₁ : K₁ →ₐ[k₁] T) (j₂ : K₂ →ₐ[k₂] T),
      (⊤ : IntermediateField F T).FG ∧ Algebra.IsAlgebraic (adjoin F (range j₁)) T ∧ adjoin F (range j₂) = ⊤ ∧ Algebra.trdeg F T = Algebra.trdeg k₂ K₂ := by
  classical
  let T := adjoin F (range f₂)
  let _ : Algebra k₁ T := ((algebraMap F T).comp (algebraMap k₁ F)).toAlgebra
  let _ : Algebra k₂ T := ((algebraMap F T).comp (algebraMap k₂ F)).toAlgebra
  let j₁ : K₁ →ₐ[k₁] T := { f₁.codRestrict T l with commutes' := fun c => Subtype.ext (c₁ c) }
  let j₂ : K₂ →ₐ[k₂] T := { f₂.codRestrict T fun a => subset_adjoin _ _ ⟨a, rfl⟩ with commutes' := fun c => Subtype.ext (c₂ c) }
  have tb : IsTranscendenceBasis F (j₂ ∘ y) := rangeInclusion_2 T _ b.1 fun x _ => b.isAlgebraic.1 x
  have top : adjoin F (range j₂) = ⊤ := lift_injective T (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, .of_algebraMap_eq fun _ => rfl, .of_algebraMap_eq fun _ => rfl, j₁, j₂, ?_,
    ⟨fun x => isAlgebraicInProof_78 (RingHom.id T) (fun a => ⟨⟨a.1, ?_⟩, rfl⟩) (tb.isAlgebraic_field.1 x)⟩, top, tb.cardinalMk_eq_trdeg.symm.trans b₂.cardinalMk_eq_trdeg⟩
  · obtain ⟨G, hG⟩ := fg
    refine ⟨G.image j₂, top_le_iff.1 (top.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => ?_)))⟩
    have le : adjoin k₂ (G : Set K₂) ≤ ((adjoin F (G.image j₂ : Set T)).toSubfield.comap (j₂ : K₂ →+* T)).toIntermediateField fun c =>
        Subfield.mem_comap.2 ((j₂.commutes c).symm ▸ (adjoin F (G.image j₂ : Set T)).algebraMap_mem (algebraMap k₂ F c)) :=
      adjoin_le_iff.2 fun g hg => subset_adjoin F _ (Finset.mem_coe.2 (Finset.mem_image_of_mem j₂ hg))
    exact le (hG.ge trivial)
  · have le : adjoin F (range (j₂ ∘ y)) ≤ adjoin F (range j₁) := adjoin.mono F _ _ (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨a, e⟩ := m i
      exact ⟨a, Subtype.ext e⟩)
    exact le a.2
section
variable {k R S κ : Type} [Field k] [Field R] [Field S] [Algebra k R] [Algebra k S] {O : ValuationSubring R} (φ : O →+* S)
  (c : ∀ c : k, ∃ h, φ ⟨algebraMap k R c, h⟩ = algebraMap k S c) (y : κ → O)
include c
theorem polynomialIdentity (P : MvPolynomial κ k) : ∃ h, φ ⟨aeval (Subtype.val ∘ y) P, h⟩ = aeval (φ ∘ y) P := by
  suffices h : ∃ a : O, a.1 = aeval (Subtype.val ∘ y) P ∧ φ a = aeval (φ ∘ y) P from h.elim fun a h => ⟨h.1 ▸ a.2, (congrArg φ (Subtype.ext h.1)).symm.trans h.2⟩
  induction P using MvPolynomial.induction_on with
  | C a => exact (c a).elim fun h e => ⟨⟨_, h⟩, (aeval_C _ _).symm, e.trans (aeval_C _ _).symm⟩
  | add P Q h h' => exact h.elim fun a h => h'.elim fun b h' => ⟨a + b, by simp [h, h'], by simp [h, h']⟩
  | mul_X P i h => exact h.elim fun a h => ⟨a * y i, by simp [h], by simp [h]⟩
variable (ker : ∀ a : O, O.valuation a < 1 → φ a = 0) (w : AlgebraicIndependent k (φ ∘ y))
include ker w
theorem mvPolynomialIdentity {P : MvPolynomial κ k} (p : P ≠ 0) : O.valuation (aeval (Subtype.val ∘ y) P) = 1 := (polynomialIdentity φ c y P).elim fun h e =>
  (O.valuation_le_one ⟨_, h⟩).eq_of_not_lt fun l => p (w.eq_zero_of_aeval_eq_zero P (e.symm.trans (ker ⟨_, h⟩ l)))
theorem pEqZero {t : R} (t0 : t ≠ 0) (t1 : O.valuation t < 1) : AlgebraicIndependent k fun o : Option κ => o.elim t (Subtype.val ∘ y) := by
  have i : AlgebraicIndependent k (Subtype.val ∘ y) := algebraicIndependent_iff.2 fun P e => by_contra fun p => by simpa [e] using mvPolynomialIdentity φ c y ker w p
  refine i.option_iff_transcendental t |>.2 fun a => ?_
  obtain ⟨u, m, r, tendstoGtAtTop, e⟩ := a.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero t0)
  have mNePolynomial : ∀ r : Algebra.adjoin k (range (Subtype.val ∘ y)), ∃ P, aeval (Subtype.val ∘ y) P = r.1 := fun r => (Algebra.adjoin_range_eq_range_aeval k _).le r.2
  have mulNotMemNonunits : u ∈ O := by
    clear e
    induction m using Algebra.adjoin_induction with
    | mem x h => exact h ▸ (O.valuation_le_one_iff _).1 t1.le
    | algebraMap r => exact (mNePolynomial r).elim fun P e => (show _ = algebraMap _ R r from e) ▸ (polynomialIdentity φ c y P).1
    | add _ _ _ _ a b => exact O.add_mem _ _ a b
    | mul _ _ _ _ a b => exact O.mul_mem _ _ a b
  obtain ⟨P, hP⟩ := mNePolynomial r
  have := mvPolynomialIdentity φ c y ker w (P := P) fun z => tendstoGtAtTop (Subtype.ext (by rw [← hP, z, map_zero]; rfl))
  rw [hP, show r.1 = t * u from e.symm, map_mul] at this
  exact ((mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 mulNotMemNonunits)).trans_lt t1).ne this
end
theorem zMemRange {k R ι : Type} [Field k] [CharZero k] [Field R] [CharZero R] [Algebra k R] {z : ι → R} (b : IsTranscendenceBasis k z) {G : Set R} (f : G.Finite) :
    ∃ (σ : Type) (_ : Fintype σ) (s : σ → k), AlgebraicIndependent ℚ s ∧ ∀ g ∈ G, IsAlgebraic (Algebra.adjoin ℚ (range z ∪ range (algebraMap k R ∘ s))) g := by
  obtain ⟨τ, B, hB⟩ := exists_isTranscendenceBasis' ℚ k
  have a := (hB.sumElim_comp b).isAlgebraic
  obtain ⟨I, i1Impl, i2Impl, -, i3Impl⟩ := Matroid.exists_subset_finite_closure_of_subset_closure (M := AlgebraicIndependent.matroid ℚ R) f
    (Y := range (Sum.elim z (algebraMap k R ∘ B))) fun g _ => by rw [AlgebraicIndependent.matroid_closure_eq]; exact a.1 g
  have singleMembership := (i2Impl.preimage (f := algebraMap k R ∘ B) ((algebraMap k R).injective.comp hB.1.injective).injOn).fintype
  refine ⟨_, singleMembership, B ∘ Subtype.val, hB.1.comp _ Subtype.val_injective, fun g m => ?_⟩
  have := i3Impl m
  rw [AlgebraicIndependent.matroid_closure_eq] at this
  refine IsAlgebraic.tower_top_of_subalgebra_le (Algebra.adjoin_mono fun x h => ?_) this
  obtain ⟨j | j, rfl⟩ := i1Impl h
  exacts [.inl ⟨j, rfl⟩, .inr ⟨⟨j, h⟩, rfl⟩]
theorem both (q : Type) {k X ι σ : Type} [Field q] [CharZero q] [Algebra.IsAlgebraic ℚ q] [Field k] [CharZero k] [Field X] [CharZero X] [Algebra k X] [Algebra q X]
    {s : σ → k} (a : AlgebraicIndependent ℚ s) {x : ι → X} (b : AlgebraicIndependent k x) : AlgebraicIndependent q (Sum.elim x (algebraMap k X ∘ s)) :=
  (a.sumElim_comp b).extendScalars q
theorem surjectiveIffValuation {R S : Type} [Field R] [Field S] (O : ValuationSubring R) (φ : O →+* S) : ∃ (V : ValuationSubring (AlgebraicClosure R)) (ξ : V →+* AlgebraicClosure S),
    (∀ a : O, ∃ h, ξ ⟨algebraMap R _ a, h⟩ = algebraMap S _ (φ a)) ∧ ∀ a : V, ξ a = 0 ↔ V.valuation a < 1 := by
  let e := O.toSubring.equivMapOfInjective _ (algebraMap R (AlgebraicClosure R)).injective
  obtain ⟨V, h, ξ, h1, h2⟩ := ValuationHeightToolkit.valuationIff_8 _ ((algebraMap S (AlgebraicClosure S)).comp (φ.comp e.symm.toRingHom))
  exact ⟨V, ξ, fun a => ⟨h (e a).2, (h1 (e a)).trans (congrArg (fun x => algebraMap S _ (φ x)) (e.symm_apply_apply a))⟩, h2⟩
theorem algebraMapMemO {k E : Type} [Field k] [Field E] [Algebra k E] (V : ValuationSubring E) (h : ∀ c, algebraMap k E c ∈ V) {a : E} (al : IsAlgebraic k a) : a ∈ V :=
  (V.mem_or_inv_mem a).elim id fun m => inv_inv a ▸ Subalgebra.inv_mem_of_algebraic (K := k) ⟨V.toSubsemiring, h⟩ (x := ⟨a⁻¹, m⟩) al.inv
theorem isAlgClosedIsLocalRing {q E A : Type} [Field q] [Field E] [Algebra q E] [CommRing A] [IsDomain A] [Algebra A E] {s : Set E} (h0 : ∀ c, IsAlgebraic A (algebraMap q E c))
    (h : ∀ x ∈ s, IsAlgebraic A x) (x : E) (m : x ∈ adjoin q s) : IsAlgebraic A x :=
  adjoin_induction q h h0 (fun _ _ _ _ a b => a.add b) (fun _ _ a => a.inv) (fun _ _ _ _ a b => a.mul b) m
theorem comapIffValuation_2 {q X F E : Type} [Field q] [Field X] [Field F] [Field E] [Algebra q X] [Algebra F E] (f : X →+* E) (T : IntermediateField F E) {s : Set X}
    (h0 : ∀ c, f (algebraMap q X c) ∈ T) (h : ∀ x ∈ s, f x ∈ T) (x : X) (m : x ∈ adjoin q s) : f x ∈ T :=
  (adjoin_le_iff (T := (T.toSubfield.comap f).toIntermediateField h0)).2 h m
theorem adjoinEqMvPolynomial {q E : Type} [Field q] [Field E] [Algebra q E] {A : Subalgebra q E} {x : E} (m : x ∈ A) : IsAlgebraic A x := isAlgebraic_algebraMap (⟨x, m⟩ : A)
theorem isAlgebraicAdjoin_41 (F : Type) {q X ι κ : Type} [Field q] [Field F] [Field X] [Algebra q F] [Algebra F X] [Algebra q X] [IsScalarTower q F X] {z : ι → X} {y : κ → X}
    (b : IsTranscendenceBasis q z) (h : ∀ i, z i ∈ Algebra.adjoin F (range y)) : Algebra.IsAlgebraic (Algebra.adjoin F (range y)) X :=
  ⟨fun x => isAlgebraicInProof_78 (RingHom.id X) (fun a => ⟨⟨a.1, Algebra.adjoin_le (S := (Algebra.adjoin F (range y)).restrictScalars q) (range_subset_iff.2 h) a.2⟩, rfl⟩) (b.isAlgebraic.1 x)⟩
theorem isTranscendenceBasisAlgebraic {q X κ : Type} [Field q] [Field X] [Algebra q X] {y : κ → X} (b : IsTranscendenceBasis q y) :
    IsTranscendenceBasis (algebraicClosure q (AlgebraicClosure X)) (algebraMap X (AlgebraicClosure X) ∘ y) :=
  have b' : IsTranscendenceBasis q (algebraMap X (AlgebraicClosure X) ∘ y) := b.algebraMap_comp
  (b'.1.extendScalars _).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraicAdjoin_41 _ b' fun i => Algebra.subset_adjoin ⟨i, rfl⟩)
theorem isAlgebraicInProof_86 (k : Type) {q X : Type} [Field k] [CharZero k] [Field q] [CharZero q] [Algebra.IsAlgebraic ℚ q] [Field X] [CharZero X] [Algebra k X] (f : q →+* X) (c : q) :
    IsAlgebraic k (f c) := ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom f.toRatAlgHom).tower_top k
theorem intermediateFieldInProof_27 (F : Type) {q X : Type} [Field q] [Field F] [Field X] [Algebra q F] [Algebra F X] [Algebra q X] [IsScalarTower q F X] (h : IntermediateFieldCharZeroCondition q X) : IntermediateFieldCharZeroCondition F X :=
  have := fg_top_iff.1 h
  fg_top_iff.2 (.of_comp q F X)
theorem valuationIffComap_3 {L E : Type} [Field L] [Field E] (f : L →+* E) (V : ValuationSubring E) (a : L) : V.valuation (f a) < 1 ↔ (V.comap f).valuation a < 1 :=
  (Valuation.isEquiv_iff_val_le_one (v := V.valuation.comap f) |>.2 fun {_} => (V.valuation_le_one_iff _).trans ((V.comap f).valuation_le_one_iff _).symm).lt_one_iff_lt_one
theorem swap (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (down : UniformBounds.SubringContainsSpecialLinear_2) (k₁ k₂ F : Type) {K₁ K₂ E κ : Type} [Field k₁] [Field k₂] [CharZero k₁] [CharZero k₂] [Field K₁] [Field K₂] [Field F] [Field E]
    [Algebra k₁ K₁] [Algebra k₂ K₂] [Algebra k₁ F] [Algebra k₂ F] [Algebra F E] (f₁ : K₁ →+* E) (f₂ : K₂ →+* E)
    (c₁ : ∀ c, f₁ (algebraMap k₁ K₁ c) = algebraMap F E (algebraMap k₁ F c)) (c₂ : ∀ c, f₂ (algebraMap k₂ K₂ c) = algebraMap F E (algebraMap k₂ F c)) (fg : IntermediateFieldCharZeroCondition k₂ K₂)
    {y : κ → K₂} (b₂ : IsTranscendenceBasis k₂ y) (b : IsTranscendenceBasis F (f₂ ∘ y)) (m : ∀ i, f₂ (y i) ∈ range f₁) (l : ∀ a, f₁ a ∈ adjoin F (range f₂))
    (g : GT.GeneralType k₁ K₁) : GT.GeneralType k₂ K₂ := by
  obtain ⟨T, _, _, _, _, _, _, j₁, j₂, h1, h2, h3, h4⟩ := mid k₁ k₂ f₁ f₂ c₁ c₂ fg b₂ b m l
  exact down k₂ F T K₂ j₂ fg ⟨h3, h4⟩ (sub k₁ F T K₁ j₁ g h1 h2)
open DynamicalSetting (AlgebraicClosureCarrier)
theorem low (uniformBounds : UniformBounds.UpdateSubringCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (down : UniformBounds.SubringContainsSpecialLinear_2) (lift : UniformBounds.SubringMatrixCondition_3) {k S Ω L σ κ : Type} [Field k] [CharZero k] [Field S] [Algebra k S] [Field Ω] [Field L] [Algebra AlgebraicClosureCarrier Ω]
    [Algebra Ω L] [Algebra AlgebraicClosureCarrier L] [IsScalarTower AlgebraicClosureCarrier Ω L] [Fintype σ] [Fintype κ] (fg : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier L) {t : Option σ → Ω} {y : κ → L} (prodEvalIdentity : IsTranscendenceBasis AlgebraicClosureCarrier t)
    (fromBlocksIdentity : IsTranscendenceBasis Ω y) {O : ValuationSubring L} (ξ : O →+* AlgebraicClosure S) (ker : ∀ a, ξ a = 0 ↔ O.valuation a < 1) (idealSpan_2 : ∀ c, algebraMap AlgebraicClosureCarrier L c ∈ O)
    (t1 : O.valuation (algebraMap Ω L (t none)) < 1) {s : σ → k} (hs : AlgebraicIndependent ℚ s) {w : κ → S} (logMax_2 : IsTranscendenceBasis k w)
    (r1 : ∀ j, ∃ h, ξ ⟨algebraMap Ω L (t (some j)), h⟩ = algebraMap k _ (s j)) (r2 : ∀ i, ∃ h, ξ ⟨y i, h⟩ = algebraMap S _ (w i)) {G : Set S} (hG : adjoin k G = ⊤)
    (addBound : ∀ g ∈ G, algebraMap S _ g ∈ range ξ) (gt : GT.GeneralType k S) : GT.GeneralType Ω L := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap k S).injective
  let _ : Algebra AlgebraicClosureCarrier (AlgebraicClosure S) := (ξ.comp ((algebraMap AlgebraicClosureCarrier L).codRestrict O idealSpan_2)).toAlgebra
  let u := Sum.elim (algebraMap Ω L ∘ t) y
  let e : κ ⊕ σ → Option σ ⊕ κ := Sum.elim .inr (.inl ∘ some)
  have b' : IsTranscendenceBasis k (algebraMap S (AlgebraicClosure S) ∘ w) := logMax_2.algebraMap_comp
  choose zModMatrix hvImpl using show ∀ j, ∃ h, ξ ⟨u (e j), h⟩ = Sum.elim (algebraMap S _ ∘ w) (algebraMap k _ ∘ s) j from Sum.rec r2 r1
  have natDegreeBound : IsTranscendenceBasisValuation AlgebraicClosureCarrier O u (.inl none) := ⟨by
    have := (prodEvalIdentity.sumElim_comp fromBlocksIdentity).comp_equiv (Equiv.sumComm _ _)
    rwa [show _ ∘ _ = u from _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)] at this, t1, fun P p0 p1 => by
    obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P e (by rintro (_ | _) (_ | _) <;> simp [e]) (by
      rintro ((_ | j) | j) m
      exacts [absurd m p1, ⟨.inr j, rfl⟩, ⟨.inl j, rfl⟩])
    rw [aeval_rename]
    exact mvPolynomialIdentity ξ (fun c => ⟨idealSpan_2 c, rfl⟩) (fun j => ⟨_, zModMatrix j⟩) (fun a => (ker a).2) ((_root_.funext hvImpl : ξ ∘ _ = _) ▸ both AlgebraicClosureCarrier hs b'.1) fun z => p0 (by rw [z, map_zero])⟩
  obtain ⟨-, mulNotMemNonunits, -, -, -, submoduleInProof_2⟩ := uniformBounds AlgebraicClosureCarrier L fg _ O u _ natDegreeBound
  have lo : IsLocalHom ξ := ⟨fun a h => (O.valuation_eq_one_iff a).2 ((O.valuation_le_one a).eq_of_not_lt fun l => h.ne_zero ((ker a).2 l))⟩
  let S₁ := IsLocalRing.ResidueField O
  let ρ : S₁ →+* AlgebraicClosure S := IsLocalRing.ResidueField.lift ξ
  let _ : Algebra AlgebraicClosureCarrier S₁ := ((IsLocalRing.residue O).comp ((algebraMap AlgebraicClosureCarrier L).codRestrict O idealSpan_2)).toAlgebra
  let r : Option σ ⊕ κ → S₁ := fun j => IsLocalRing.residue O ⟨u j, mulNotMemNonunits j⟩
  obtain ⟨f₁, b₁⟩ := submoduleInProof_2 S₁ (IsLocalRing.residue O) (fun j => r j.1) IsLocalRing.residue_surjective inferInstance (fun c => ⟨idealSpan_2 c, rfl⟩) fun j => ⟨mulNotMemNonunits j.1, rfl⟩
  let s₁ : {j : Option σ // j ≠ none} → S₁ := fun j => r (.inl j.1)
  refine lift Ω L S₁ _ κ t y none O (IsLocalRing.residue O) s₁ fg prodEvalIdentity natDegreeBound IsLocalRing.residue_surjective inferInstance (fun c => ⟨idealSpan_2 c, rfl⟩) (fun j => ⟨mulNotMemNonunits (.inl j.1), rfl⟩) ?_
  let F := algebraicClosure k (AlgebraicClosure S)
  let k₂ := adjoin AlgebraicClosureCarrier (range s₁)
  have := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier k₂).injective
  have mF : ∀ x : k₂, ρ x ∈ F := fun x => comapIffValuation_2 ρ F (fun c => mem_algebraicClosure_iff.2 (isAlgebraicInProof_86 k (ρ.comp (algebraMap AlgebraicClosureCarrier S₁)) c)) (by
    rintro _ ⟨⟨_ | j, h⟩, rfl⟩
    · exact absurd rfl h
    · exact (show _ = ρ (r (.inl (some j))) from (hvImpl (.inr j)).symm) ▸ F.algebraMap_mem _) x.1 x.2
  let _ : Algebra k₂ F := ((ρ.comp (algebraMap k₂ S₁)).codRestrict F mF).toAlgebra
  have vAddRingChar : ρ ∘ r ∘ .inr = algebraMap S _ ∘ w := _root_.funext fun i => hvImpl (.inl i)
  have b : IsTranscendenceBasis F (ρ ∘ r ∘ .inr) := vAddRingChar ▸ isTranscendenceBasisAlgebraic logMax_2
  refine swap sub down k k₂ F (algebraMap S _) ρ (fun c => (IsScalarTower.algebraMap_apply k S _ c).symm) (fun _ => rfl) (intermediateFieldInProof_27 _ f₁)
    ((b.1.of_ringHom_of_comp_eq (algebraMap k₂ F) ρ (algebraMap k₂ F).injective rfl).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraicAdjoin_41 _ b₁ ?_)) b
    (fun i => ⟨w i, (hvImpl (.inl i)).symm⟩) (fun a => comapIffValuation_2 _ _ (fun c => ?_) (fun g m => ?_) a (hG.ge trivial)) gt
  · rintro ⟨j | j, h⟩
    · exact Subalgebra.algebraMap_mem _ (⟨_, subset_adjoin _ _ ⟨⟨j, fun z => h (congrArg _ z)⟩, rfl⟩⟩ : k₂)
    · exact Algebra.subset_adjoin ⟨j, rfl⟩
  · rw [← IsScalarTower.algebraMap_apply]
    exact (adjoin F (range ρ)).algebraMap_mem (algebraMap k F c)
  · obtain ⟨a, h⟩ := addBound g m
    exact subset_adjoin _ _ ⟨IsLocalRing.residue O a, h⟩
section
variable {k Ω R S κ τ : Type} [Field k] [Field Ω] [Field R] [Field S] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Algebra k S]
theorem algebraicIndependent_35 {t : τ → Ω} {y : κ → R} (prodEvalIdentity : IsTranscendenceBasis k t) (i : AlgebraicIndependent k (Sum.elim y (algebraMap Ω R ∘ t))) : AlgebraicIndependent Ω y := by
  have := prodEvalIdentity.isAlgebraic
  have m : ∀ a : Algebra.adjoin k (range t), algebraMap Ω R a ∈ Algebra.adjoin k (range (algebraMap Ω R ∘ t)) := fun a =>
    Algebra.adjoin_le (S := (Algebra.adjoin k (range (algebraMap Ω R ∘ t))).comap (IsScalarTower.toAlgHom k Ω R))
      (range_subset_iff.2 fun j => Algebra.subset_adjoin (s := range (algebraMap Ω R ∘ t)) ⟨j, rfl⟩) a.2
  exact (AlgebraicIndependent.of_ringHom_of_comp_eq (((algebraMap Ω R).comp (Algebra.adjoin k (range t)).val.toRingHom).codRestrict _ m) (RingHom.id R)
    (AlgebraicIndependent.sumElim_iff.1 i).2 (fun a b h => Subtype.ext ((algebraMap Ω R).injective (congrArg Subtype.val h))) (RingHom.ext fun _ => rfl)).extendScalars Ω
theorem gen {t : τ → R} (i : AlgebraicIndependent k t) : IsTranscendenceBasis k fun j => (⟨t j, subset_adjoin _ _ ⟨j, rfl⟩⟩ : adjoin k (range t)) :=
  rangeInclusion_2 _ _ i (isAlgClosedIsLocalRing (fun c => adjoinEqMvPolynomial (Subalgebra.algebraMap_mem _ c)) fun _ m => adjoinEqMvPolynomial (Algebra.subset_adjoin m))
variable {O : ValuationSubring R} (φ : O →+* S)
theorem sumEqMul (lo : IsLocalHom φ) (a : O) (l : O.valuation a < 1) : φ a = 0 := by_contra fun n => l.ne ((O.valuation_eq_one_iff a).1 (lo.1 a (Ne.isUnit n)))
variable [CharZero k] (sj : Function.Surjective φ) (c : ∀ c : k, ∃ h, φ ⟨algebraMap k R c, h⟩ = algebraMap k S c)
include sj c
theorem differentiableAtGtIntegral (uniformBounds : UniformBounds.UpdateSubringCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (down : UniformBounds.SubringContainsSpecialLinear_2) (lift : UniformBounds.SubringMatrixCondition_3) [Fintype κ] (fg : IntermediateFieldCharZeroCondition Ω R) {t : Ω} {y : κ → O} (tm : algebraMap Ω R t ∈ O) (t1 : φ ⟨_, tm⟩ = 0)
    (elimInProof_5 : IsTranscendenceBasis k fun o : Option κ => o.elim (algebraMap Ω R t) (Subtype.val ∘ y)) (fromBlocksIdentity : IsTranscendenceBasis Ω (Subtype.val ∘ y))
    (logMax_2 : IsTranscendenceBasis k (φ ∘ y)) (gt : GT.GeneralType k S) : GT.GeneralType Ω R := by
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  obtain ⟨G, hG⟩ := gt.1
  choose natDegreeEqQ hl using sj
  have subgroupInProof_16 := G.finite_toSet.image fun g => (natDegreeEqQ g).1
  obtain ⟨σ, _, s, hs, al⟩ := zMemRange elimInProof_5 subgroupInProof_16
  obtain ⟨V, ξ, h1, h2⟩ := surjectiveIffValuation O φ
  let E := AlgebraicClosure R
  let _ : Algebra AlgebraicClosureCarrier E := (IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] E).toRingHom.toAlgebra
  have km : ∀ a : k, ∃ h, ξ ⟨algebraMap k E a, h⟩ = algebraMap k _ a := fun a => (c a).elim fun h e => by
    rw [IsScalarTower.algebraMap_apply k R E, IsScalarTower.algebraMap_apply k S (AlgebraicClosure S), ← e]
    exact h1 ⟨_, h⟩
  let T : Option σ → E := fun o => o.elim (algebraMap R E (algebraMap Ω R t)) (algebraMap k E ∘ s)
  have hBoundedDegreeIdentity_2 : AlgebraicIndependent AlgebraicClosureCarrier T := by
    have := (both AlgebraicClosureCarrier hs (elimInProof_5.algebraMap_comp (A := E)).1).comp (fun o : Option σ => o.elim (.inl none) .inr) (by rintro (_ | _) (_ | _) <;> simp)
    rwa [show _ ∘ _ = T from _root_.funext (Option.rec rfl fun _ => rfl)] at this
  let Ω₁ := adjoin AlgebraicClosureCarrier (range T)
  let F := algebraicClosure Ω E
  have mF : ∀ x : Ω₁, x.1 ∈ F := fun x => comapIffValuation_2 (RingHom.id E) F (fun c => mem_algebraicClosure_iff.2 (isAlgebraicInProof_86 Ω (algebraMap AlgebraicClosureCarrier E) c)) (by
    rintro _ ⟨_ | j, rfl⟩
    · exact (show _ = T none from IsScalarTower.algebraMap_apply Ω R E t) ▸ F.algebraMap_mem _
    · exact (show _ = T (some j) from (IsScalarTower.algebraMap_apply k Ω E (s j)).symm) ▸ F.algebraMap_mem _) x.1 x.2
  let _ : Algebra Ω₁ F := ((algebraMap Ω₁ E).codRestrict F mF).toAlgebra
  have b := isTranscendenceBasisAlgebraic fromBlocksIdentity
  let L := adjoin Ω₁ (range (algebraMap R E ∘ Subtype.val ∘ y) ∪ algebraMap R E '' ((fun g => (natDegreeEqQ g).1) '' G))
  let y₁ : κ → L := fun i => ⟨_, subset_adjoin _ _ (.inl ⟨i, rfl⟩)⟩
  have b₁ : IsTranscendenceBasis Ω₁ y₁ := rangeInclusion_2 L y₁ (b.1.of_ringHom_of_comp_eq (algebraMap Ω₁ F) (RingHom.id E) (algebraMap Ω₁ F).injective rfl)
    (isAlgClosedIsLocalRing (fun c => adjoinEqMvPolynomial (Subalgebra.algebraMap_mem _ c)) (by
      rintro _ (m | ⟨g, m, rfl⟩)
      · exact adjoinEqMvPolynomial (Algebra.subset_adjoin m)
      refine isAlgebraicInProof_78 (algebraMap R E) (fun ⟨a, h⟩ => ⟨⟨algebraMap R E a, ?_⟩, rfl⟩) (al g m)
      induction h using Algebra.adjoin_induction with
      | mem x h =>
        obtain ⟨_ | i, rfl⟩ | ⟨j, rfl⟩ := h
        · exact Subalgebra.algebraMap_mem _ (⟨T none, subset_adjoin _ _ ⟨_, rfl⟩⟩ : Ω₁)
        · exact Algebra.subset_adjoin ⟨i, rfl⟩
        · rw [Function.comp_apply, ← IsScalarTower.algebraMap_apply]
          exact Subalgebra.algebraMap_mem _ (⟨T (some j), subset_adjoin _ _ ⟨_, rfl⟩⟩ : Ω₁)
      | algebraMap q =>
        rw [eq_ratCast, map_ratCast, ← map_ratCast (algebraMap Ω₁ E)]
        exact Subalgebra.algebraMap_mem _ _
      | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
      | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b))
  have fL : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier L := by
    have := essFiniteType_iff.2 (fg_adjoin_of_finite (F := AlgebraicClosureCarrier) (finite_range T))
    have := essFiniteType_iff.2 (fg_adjoin_of_finite (F := Ω₁) ((finite_range (algebraMap R E ∘ Subtype.val ∘ y)).union (subgroupInProof_16.image (algebraMap R E))))
    exact fg_top_iff.2 (.comp AlgebraicClosureCarrier Ω₁ L)
  let ξ₁ : V.comap (algebraMap L E) →+* AlgebraicClosure S := ξ.comp (((algebraMap L E).comp (V.comap (algebraMap L E)).subtype).codRestrict V fun a => a.2)
  refine swap sub down Ω₁ Ω F (algebraMap L E) (algebraMap R E) (fun _ => rfl) (fun c => (IsScalarTower.algebraMap_apply Ω R E c).symm) fg fromBlocksIdentity b (fun i => ⟨y₁ i, rfl⟩)
    (fun a => comapIffValuation_2 (RingHom.id E) _ (fun c => (adjoin F (range (algebraMap R E))).algebraMap_mem (algebraMap Ω₁ F c)) (by
      rintro _ (⟨i, rfl⟩ | ⟨g, -, rfl⟩) <;> exact subset_adjoin _ _ ⟨_, rfl⟩) a.1 a.2)
    (low uniformBounds sub down lift fL (gen hBoundedDegreeIdentity_2) b₁ ξ₁ (fun a => (h2 _).trans (valuationIffComap_3 (algebraMap L E) V a.1)) (fun c => algebraMapMemO V (fun a => (km a).1) (isAlgebraicInProof_86 k (algebraMap AlgebraicClosureCarrier E) c))
      ((valuationIffComap_3 (algebraMap L E) V _).1 ((h1 ⟨_, tm⟩).elim fun h e => (h2 ⟨_, h⟩).1 (e.trans (by rw [t1, map_zero])))) hs logMax_2 (fun j => km (s j)) (fun i => h1 (y i)) hG
      (fun g m => (h1 (natDegreeEqQ g)).elim fun h e => ⟨⟨⟨_, subset_adjoin _ _ (.inr ⟨_, ⟨g, m, rfl⟩, rfl⟩)⟩, h⟩, e.trans (congrArg _ (hl g))⟩) gt)
theorem prodEqZero (uniformBounds : UniformBounds.UpdateSubringCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (down : UniformBounds.SubringContainsSpecialLinear_2) (lift : UniformBounds.SubringMatrixCondition_3) [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {y : κ → R} {i : τ}
    {s : {j // j ≠ i} → S} (fg : IntermediateFieldCharZeroCondition k R) (prodEvalIdentity : IsTranscendenceBasis k t) (natDegreeBound : IsTranscendenceBasisValuation k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i)) (lo : IsLocalHom φ)
    (r : ∀ j, ∃ h, φ ⟨algebraMap Ω R (t j.1), h⟩ = s j) (gt : GT.GeneralType (adjoin k (range s)) S) : GT.GeneralType Ω R := by
  obtain ⟨-, mulNotMemNonunits, -, -, -, submoduleInProof_2⟩ := uniformBounds k R fg _ O _ _ natDegreeBound
  obtain ⟨f₁, b₁⟩ := submoduleInProof_2 S φ (fun j => φ ⟨_, mulNotMemNonunits j.1⟩) sj lo c fun j => ⟨mulNotMemNonunits j.1, rfl⟩
  obtain rfl : s = fun j => φ ⟨_, mulNotMemNonunits (.inl j.1)⟩ := _root_.funext fun j => (r j).2.symm
  let y₁ : κ → O := fun j => ⟨_, mulNotMemNonunits (.inr j)⟩
  let v : {j // j ≠ i} → O := fun j => ⟨_, mulNotMemNonunits (.inl j.1)⟩
  have submoduleInProof_59 : AlgebraicIndependent k (Sum.elim (φ ∘ y₁) (φ ∘ v)) := by
    have := b₁.1.comp (Sum.elim (fun j : κ => ⟨.inr j, Sum.inr_ne_inl⟩) fun j : {j // j ≠ i} => ⟨.inl j.1, fun e => j.2 (Sum.inl.inj e)⟩)
      (by rintro (_ | _) (_ | _) <;> simp [Subtype.ext_iff])
    rwa [show _ ∘ _ = Sum.elim (φ ∘ y₁) (φ ∘ v) from _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)] at this
  have lieLeNorm : AlgebraicIndependent k (φ ∘ v) := submoduleInProof_59.comp .inr Sum.inr_injective
  let k₁ := adjoin k (range (φ ∘ v))
  let k₂ := adjoin k (range fun j : {j // j ≠ i} => t j.1)
  have := charZero_of_injective_algebraMap (algebraMap k k₁).injective
  have := charZero_of_injective_algebraMap (algebraMap k k₂).injective
  have m : ∀ x : k₂, algebraMap k₂ R x ∈ O := fun ⟨x, h⟩ => by
    obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff _ _ _).1 h
    have e : ∀ P : MvPolynomial _ k, algebraMap Ω R (aeval (fun j : {j // j ≠ i} => t j.1) P) = aeval (Subtype.val ∘ v) P := fun P => (aeval_algebraMap_apply R _ P).symm
    refine (O.valuation_le_one_iff _).1 (show O.valuation (algebraMap Ω R (_ / _)) ≤ 1 from ?_)
    rcases eq_or_ne Q 0 with rfl | q
    · simp
    · rw [map_div₀, map_div₀, e, e, mvPolynomialIdentity φ c v (sumEqMul φ lo) lieLeNorm q, div_one]
      exact (O.valuation_le_one_iff _).2 (polynomialIdentity φ c v P).1
  let _ : Algebra k₂ S := (φ.comp ((algebraMap k₂ R).codRestrict O m)).toAlgebra
  have : IsScalarTower k k₂ S := .of_algebraMap_eq fun a => (c a).2.symm.trans (congrArg φ (Subtype.ext (IsScalarTower.algebraMap_apply k Ω R a)))
  let g : {j // j ≠ i} → k₂ := fun j => ⟨t j.1, subset_adjoin _ _ ⟨j, rfl⟩⟩
  have top : adjoin k (range g) = ⊤ := lift_injective k₂ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)
  have m₁ : ∀ x, algebraMap k₂ S x ∈ k₁ := fun x => comapIffValuation_2 _ k₁ (fun a => IsScalarTower.algebraMap_apply k k₂ S a ▸ k₁.algebraMap_mem a)
    (by rintro _ ⟨j, rfl⟩; exact subset_adjoin _ _ ⟨j, rfl⟩) x (top.ge trivial)
  let _ : Algebra k₂ k₁ := ((algebraMap k₂ S).codRestrict k₁ m₁).toAlgebra
  have w₁ : IsTranscendenceBasis k₁ (φ ∘ y₁) := (algebraicIndependent_35 (gen lieLeNorm) submoduleInProof_59).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraicAdjoin_41 _ b₁ (by
    rintro ⟨j | j, h⟩
    · exact Subalgebra.algebraMap_mem _ (⟨_, subset_adjoin _ _ ⟨⟨j, fun z => h (congrArg _ z)⟩, rfl⟩⟩ : k₁)
    · exact Algebra.subset_adjoin ⟨j, rfl⟩))
  have w₂ : IsTranscendenceBasis k₂ (φ ∘ y₁) :=
    (w₁.1.of_ringHom_of_comp_eq (algebraMap k₂ k₁) (RingHom.id S) (algebraMap k₂ k₁).injective rfl).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraicAdjoin_41 _ b₁ (by
      rintro ⟨j | j, h⟩
      · exact Subalgebra.algebraMap_mem _ (g ⟨j, fun z => h (congrArg _ z)⟩)
      · exact Algebra.subset_adjoin ⟨j, rfl⟩))
  have isIntegralZMod : AlgebraicIndependent k (Sum.elim y (algebraMap Ω R ∘ t)) := by
    have := natDegreeBound.1.1.comp _ (Equiv.sumComm κ τ).injective
    rwa [show _ ∘ _ = Sum.elim y (algebraMap Ω R ∘ t) from _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)] at this
  refine differentiableAtGtIntegral (k := k₂) φ sj (fun x => ⟨m x, rfl⟩) uniformBounds sub down lift (intermediateFieldInProof_27 Ω fg) (mulNotMemNonunits (.inl i)) (sumEqMul φ lo _ natDegreeBound.2.1)
    ((pEqZero φ (fun x => ⟨m x, rfl⟩) y₁ (sumEqMul φ lo) w₂.1 (natDegreeBound.1.1.ne_zero (.inl i)) natDegreeBound.2.1).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraicAdjoin_41 _ natDegreeBound.1 ?_))
    ((algebraicIndependent_35 prodEvalIdentity isIntegralZMod).isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraicAdjoin_41 _ natDegreeBound.1 (Sum.rec (fun j => Subalgebra.algebraMap_mem _ (t j)) fun j => Algebra.subset_adjoin ⟨j, rfl⟩))) w₂
    (swap sub down k₁ k₂ k₁ (RingHom.id S) (RingHom.id S) (fun _ => rfl) (fun _ => rfl) (intermediateFieldInProof_27 _ f₁) w₂ w₁ (fun _ => ⟨_, rfl⟩) (fun a => subset_adjoin _ _ ⟨a, rfl⟩) gt)
  rintro (j | j)
  · by_cases h : j = i
    · exact Algebra.subset_adjoin ⟨none, h ▸ rfl⟩
    · exact Subalgebra.algebraMap_mem _ (g ⟨j, h⟩)
  · exact Algebra.subset_adjoin ⟨some j, rfl⟩
omit [CharZero k] in
theorem existsIsTranscendenceBasisElim (lo : IsLocalHom φ) (tr : Algebra.trdeg k Ω = 1) {t : Ω} (ht : algebraMap Ω R t ∉ O) (aevalLeMul : Algebra.trdeg k S = Algebra.trdeg Ω R) [Fintype κ] [DecidableEq κ]
    {w : κ → S} (logMax_2 : IsTranscendenceBasis k w) : ∃ (u : Unit → Ω) (y : κ → R), IsTranscendenceBasis k u ∧ IsTranscendenceBasisValuation k O (Sum.elim (algebraMap Ω R ∘ u) y) (.inl ()) := by
  choose natDegreeEqQ hl using sj
  obtain ⟨y, rfl⟩ : ∃ y : κ → O, w = φ ∘ y := ⟨natDegreeEqQ ∘ w, _root_.funext fun i => (hl _).symm⟩
  have a : 1 < O.valuation (algebraMap Ω R t) := not_le.1 fun l => ht ((O.valuation_le_one_iff _).1 l)
  have t1 : O.valuation (algebraMap Ω R t⁻¹) < 1 := by rw [map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ a
  have i0 := pEqZero φ c y (sumEqMul φ lo) logMax_2.1 ((map_ne_zero _).2 (inv_ne_zero fun z => ht (by rw [z, map_zero]; exact O.zero_mem))) t1
  have i1Impl : AlgebraicIndependent k (Sum.elim (algebraMap Ω R ∘ fun _ : Unit => t⁻¹) (Subtype.val ∘ y)) := by
    have := i0.comp (Sum.elim (fun _ : Unit => none) some) (by rintro (_ | _) (_ | _) <;> simp)
    rwa [show _ ∘ _ = Sum.elim (algebraMap Ω R ∘ fun _ : Unit => t⁻¹) (Subtype.val ∘ y) from _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)] at this
  refine ⟨fun _ => t⁻¹, Subtype.val ∘ y, (AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k Ω R) (i1Impl.comp .inl Sum.inl_injective)).isTranscendenceBasis_of_trdeg_le_of_finite
    (by simp [tr]), i1Impl.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← trdeg_add_eq k Ω, tr, ← aevalLeMul, ← logMax_2.cardinalMk_eq_trdeg]; simp), t1, fun P p0 p1 => ?_⟩
  obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P .inr Sum.inr_injective (by
    rintro (_ | j) m
    exacts [absurd m p1, ⟨j, rfl⟩])
  rw [aeval_rename]
  exact mvPolynomialIdentity φ c y (sumEqMul φ lo) logMax_2.1 fun z => p0 (by rw [z, map_zero])
end
theorem ext (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) {k S : Type} [Field k] [CharZero k] [Field S] [Algebra k S] (F : IntermediateField k S) (g : GT.GeneralType k S) : GT.GeneralType F S :=
  sub k F S S (AlgHom.id k S) g (intermediateFieldInProof_27 F g.1) ⟨fun x => isAlgebraic_algebraMap (⟨x, subset_adjoin _ _ ⟨x, rfl⟩⟩ : adjoin F (range (AlgHom.id k S)))⟩

end UniformBounds.IsEquivIffValLeOneFgAdjoinOfFiniteTheory
