import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Restrict2

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting.fibreProper
open hqAlgebraize MvPolynomial SmoothCurve
open scoped TensorProduct
set_option linter.unusedSectionVars false

def ValuationCondition (A B : Type) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  (∃ δ : Derivation A B B, IsDualising δ ∧ IsNodal δ) ∨ ∃ n, Algebra.IsStandardSmoothOfRelativeDimension n A B

def CondSuccCondition (A : Type) {B K : Type} [CommRing A] [CommRing B] [Algebra A B] [Field K] (ρ : B →+* K) : Prop :=
  ∃ g, ρ g ≠ 0 ∧ ∃ (C : Type) (_ : CommRing C) (_ : Algebra B C) (_ : Algebra A C) (_ : IsScalarTower A B C)
    (_ : IsLocalization.Away g C), ValuationCondition A C

variable {A k B B' K : Type} [CommRing A] [Field k] [CommRing B] [CommRing B']
  [Field K] [Algebra A k] [Algebra A B] [Algebra A B'] [Algebra k B'] [Algebra B B'] [IsScalarTower A k B']
  [IsScalarTower A B B'] [Algebra B' K] {n : ℕ} {φ : MvPolynomial (Fin n) k}

theorem CondSuccCondition.algebraMapInProof_116 (f : B) (ρ : Localization.Away f →+* K) (h : CondSuccCondition A ρ) : CondSuccCondition A (ρ.comp (algebraMap B _)) := by
  obtain ⟨g, hg, C, _, _, _, _, _, hC⟩ := h
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj f g
  have hf : IsUnit (algebraMap B (Localization.Away f) f) := IsLocalization.Away.algebraMap_isUnit f
  algebraize [(algebraMap (Localization.Away f) C).comp (algebraMap B (Localization.Away f))]
  have : IsLocalization.Away (algebraMap B (Localization.Away f) x) C :=
    .of_associated (r := g) (hx ▸ associated_mul_unit_right _ _ (hf.pow n))
  refine ⟨x * f, ?_, C, inferInstance, inferInstance, inferInstance, .to₁₂₄ A B (Localization.Away f) C,
    .mul (Localization.Away f) C f x, hC⟩
  rw [RingHom.comp_apply, map_mul, ← hx, map_mul, map_mul]
  exact mul_ne_zero (mul_ne_zero hg ((hf.pow n).map ρ).ne_zero) (hf.map ρ).ne_zero

theorem SubfieldWittVectorCondition.reduce {v : (MvPolynomial (Fin n) k ⧸ Ideal.span {φ}) →ₐ[k] B'} (h : SubfieldWittVectorCondition A B K v) [Module.Flat A B]
    [Algebra.FiniteType A B]
    (H : ∀ (C C' : Type) [CommRing C] [CommRing C'] [Algebra A C] [Algebra A C'] [Algebra k C'] [Algebra C C']
      [IsScalarTower A k C'] [IsScalarTower A C C'] [Algebra C' K] [Module.Flat A C]
      (w : (MvPolynomial (Fin n) k ⧸ Ideal.span {φ}) →ₐ[k] C'), SubfieldWittVectorCondition A C K w →
      (∀ z, algebraMap C' K (w z) = algebraMap B' K (v z)) → ∀ (S : Type) [CommRing S] [Algebra A S] (π : S →ₐ[A] C)
      (g : MvPolynomial (Fin n) A →ₐ[A] S), Function.Surjective π → g.toRingHom.Etale →
        CondSuccCondition A ((algebraMap C' K).comp (algebraMap C C'))) : CondSuccCondition A ((algebraMap B' K).comp (algebraMap B B')) := by
  algebraize [(algebraMap B' K).comp (algebraMap B B')]
  algebraize [(algebraMap B K).comp (algebraMap A B)]
  obtain ⟨s, hs⟩ := h.valueIdentity
  algebraize [(aeval s : _ →ₐ[A] B).toRingHom, (algebraMap B K).comp (aeval s : _ →ₐ[A] B).toRingHom]
  have : Algebra.FiniteType (MvPolynomial (Fin n) A) B := .of_restrictScalars_finiteType A _ B
  have : IsScalarTower A (MvPolynomial (Fin n) A) K := .to₁₂₄ A _ B K
  obtain ⟨f, hf, S, _, _, _, π, hπ⟩ := valuationIdentity_6 (R := MvPolynomial (Fin n) A) (B := B) (K := K) fun D =>
    Derivation.ext fun t => DFunLike.congr_fun (hs (D.restrictScalars A) fun i =>
      (congrArg D (aeval_X s i).symm).trans (D.map_algebraMap (X i))) t
  algebraize [(algebraMap (MvPolynomial (Fin n) A) S).comp (algebraMap A (MvPolynomial (Fin n) A))]
  let C := Localization.Away f
  let C' := Localization.Away (algebraMap B B' f)
  let u : C →+* C' := IsLocalization.Away.map C C' (algebraMap B B') f
  have hu : ∀ b, u (algebraMap B C b) = algebraMap B' C' (algebraMap B B' b) := IsLocalization.map_eq _
  let ρ : C' →+* K := IsLocalization.Away.lift (algebraMap B B' f) (g := algebraMap B' K) (IsUnit.mk0 _ hf)
  have hρ : ∀ b, ρ (algebraMap B' C' b) = algebraMap B' K b := IsLocalization.Away.lift_eq _ _
  algebraize [u, ρ]
  have : IsScalarTower A C C' := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A B C, IsScalarTower.algebraMap_apply A B' C',
      IsScalarTower.algebraMap_apply A B B']
    exact (hu _).symm
  have : Module.Flat A C := .trans A B C
  have l1 : (algebraMap B' C').FormallyEtale := RingHom.formallyEtale_algebraMap.mpr inferInstance
  have := h.fin
  let p : k ⊗[A] B →ₐ[k] k ⊗[A] C := Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom A B C)
  have hp : p.toRingHom.FormallyUnramified := by
    algebraize [p.toRingHom]
    refine Algebra.FormallyUnramified.iff_comp_injective.mpr fun Q _ _ I _ a b _ => AlgHom.ext fun z => ?_
    have e : ∀ y, a (p y) = b (p y) := fun y => (a.commutes y).trans (b.commutes y).symm
    have e' : a.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom =
        b.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom :=
      IsLocalization.ringHom_ext (.powers f) (RingHom.ext fun x => e (1 ⊗ₜ x))
    induction z with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul c x =>
      have : c ⊗ₜ x = p (c ⊗ₜ 1) * 1 ⊗ₜ x := by simp [p]
      rw [this, map_mul, map_mul, e]
      exact congrArg _ (RingHom.congr_fun e' x)
  have e : (evalGtIdentity A k C C').toRingHom.comp p.toRingHom = (algebraMap B' C').comp (evalGtIdentity A k B B').toRingHom :=
    RingHom.ext fun z => by
      induction z with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul c x =>
        change algebraMap k C' c * u (algebraMap B C x) = algebraMap B' C' (algebraMap k B' c * algebraMap B B' x)
        rw [map_mul, hu, IsScalarTower.algebraMap_apply k B' C']
  have := (H C C' ((IsScalarTower.toAlgHom k B' C').comp v) ⟨.of_comp hp (e ▸ h.left.comp l1), h.right.comp l1,
    .trans h.fin inferInstance, fun j => (hρ _).trans (h.elimInProof_7 j)⟩ (fun z => hρ _) S (π.restrictScalars A)
    (IsScalarTower.toAlgHom A _ S) hπ (RingHom.etale_algebraMap.mpr inferInstance)).algebraMapInProof_116 f
  convert this using 1
  exact RingHom.ext fun b => ((congrArg ρ (hu b)).trans (hρ _)).symm

theorem isStandardSmoothOfRelative {S : Type} [CommRing S] [Algebra A S] (g : MvPolynomial (Fin n) A →ₐ[A] S) (hg : g.toRingHom.Etale) :
    Algebra.IsStandardSmoothOfRelativeDimension (0 + n) A S := by
  algebraize [g.toRingHom]
  have := Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp ‹_›
  exact .trans n 0 A (MvPolynomial (Fin n) A) S

variable [IsNoetherianRing A] [Module.Flat A B] [Algebra.FiniteType A B]

theorem SubfieldWittVectorCondition.algebraMapLocalization {v : (MvPolynomial (Fin n) k ⧸ Ideal.span {0}) →ₐ[k] B'} (h : SubfieldWittVectorCondition A B K v) :
    CondSuccCondition A ((algebraMap B' K).comp (algebraMap B B')) := by
  refine h.reduce fun C C' _ _ _ _ _ _ _ _ _ _ w h _ S _ _ π g hπ hg => ?_
  have := isStandardSmoothOfRelative g hg
  have := this.isStandardSmooth
  have := Algebra.FiniteType.isNoetherianRing A S
  obtain ⟨T, _, _, _, _, _, _, _, _, _, x, -, h2, h3, -, -, -, h7⟩ := h.kerEqIdeal π hπ g hg.formallyUnramified
  obtain ⟨s, h8Impl, h9Impl⟩ := sizeBound (K := K) π hπ h2 0 (map_zero _) fun G hG => by
    simpa using Ideal.mem_span_singleton.mp (h7.le (Ideal.mem_map_of_mem _ hG))
  algebraize [π.toRingHom]
  have : IsLocalization.Away s (Localization.Away (algebraMap S C s)) :=
    localizationAwayMap hπ s fun G hG => zero_dvd_iff.mp (h9Impl G hG)
  have := Algebra.IsStandardSmoothOfRelativeDimension.localization_away (S := Localization.Away (algebraMap S C s)) s
  exact ⟨algebraMap S C s, (h3 s).symm.trans_ne h8Impl, Localization.Away (algebraMap S C s), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, .inr ⟨_, .trans (0 + n) 0 A S _⟩⟩

theorem fieldEqRange {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (ρ : T →+* K)
    (I : Ideal S) (w : T) (h : I.map f = Ideal.span {w}) : ∃ F ∈ I, ∃ c, ρ c ≠ 0 ∧ f F = c * w := by
  by_contra! H
  have : I.map f ≤ Ideal.span {w} * RingHom.ker ρ := Ideal.map_le_iff_le_comap.mpr fun F hF => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (h.le (Ideal.mem_map_of_mem f hF))
    exact Ideal.mem_span_singleton_mul.mpr ⟨c, by_contra fun h0 => H F hF c h0 hc.symm, (mul_comm _ _).trans hc⟩
  obtain ⟨c, h1, h2⟩ := Ideal.mem_span_singleton_mul.mp (this (h.ge (Ideal.mem_span_singleton_self w)))
  exact H 0 I.zero_mem (1 - c) (by simp [show ρ c = 0 from h1]) (by rw [map_zero]; linear_combination h2)

theorem SubfieldWittVectorCondition.existsIdealMvPolynomial (hW : PresentationDerivationCondition_2) {v : NodeRing (0 : k) →ₐ[k] B'} (h : SubfieldWittVectorCondition A B K v)
    (hvImpl : ∀ i, algebraMap B' K (v (Ideal.Quotient.mk _ (X i))) = 0) :
    CondSuccCondition A ((algebraMap B' K).comp (algebraMap B B')) := by
  refine h.reduce fun C C' _ _ _ _ _ _ _ _ _ _ w h hw S _ _ π g hπ hg => ?_
  have := (isStandardSmoothOfRelative g hg).isStandardSmooth
  have := Algebra.FiniteType.isNoetherianRing A S
  obtain ⟨T, _, _, _, _, _, _, _, _, _, x, h1, h2, h3, h4, h5, h6Impl, h7⟩ := h.kerEqIdeal π hπ g hg.formallyUnramified
  have hx : ∀ i, algebraMap T K (x i) = 0 := fun i => (h4 i).trans ((hw _).trans (hvImpl i))
  rw [show aeval x (.X 0 * .X 1 - .C (0 : k) : MvPolynomial (Fin 2) k) = x 0 * x 1 by simp] at h7
  obtain ⟨F, hF, c, hc, e⟩ := fieldEqRange _ (algebraMap T K) _ _ h7
  obtain ⟨s, h8Impl, h9Impl⟩ := sizeBound (K := K) π hπ h2 F hF fun G hG => by
    rw [e, (h5 c hc).mul_left_dvd]
    exact Ideal.mem_span_singleton.mp (h7.le (Ideal.mem_map_of_mem _ hG))
  algebraize [(algebraMap T K).comp (algebraMap S T)]
  algebraize [(algebraMap S K).comp (algebraMap A S)]
  choose ex hex using fun E : Derivation A S S => algebraMapIdentity_159 h1 ((Algebra.linearMap S T).compDer E)
  replace hex : ∀ E s, ex E (algebraMap S T s) = algebraMap S T (E s) := hex
  obtain ⟨δ, E, E', d1, d2, d3, mulLePow, valuationIdentity_8, valueEqZero_18, hPrimrecGtZip, eventuallyMem⟩ := hypersurfaceImpl hW (K := K) g hg F
  replace eventuallyMem := eventuallyMem fun D => by
    rw [IsScalarTower.algebraMap_apply S T, ← hex, e]
    simp [hx]
  let ρ₀ : S ⧸ Ideal.span {F} →+* K := Ideal.Quotient.lift _ (algebraMap S K) ((Ideal.span_singleton_le_iff_mem
    (RingHom.ker (algebraMap S K))).mpr (by rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply S T, e]; simp [hx]))
  let J := Ideal.span (Set.range δ)
  let ρ₁ : (S ⧸ Ideal.span {F}) ⧸ J →+* K := Ideal.Quotient.lift _ ρ₀ ((Ideal.span_le (I := RingHom.ker ρ₀)).mpr (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨t, t1, t2⟩ := eventuallyMem z
    rw [t2]
    exact t1))
  algebraize [ρ₁]
  have : IsScalarTower S ((S ⧸ Ideal.span {F}) ⧸ J) K := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A ((S ⧸ Ideal.span {F}) ⧸ J) K := .of_algebraMap_eq fun _ => rfl
  have sj : Function.Surjective (algebraMap S ((S ⧸ Ideal.span {F}) ⧸ J)) :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  obtain ⟨b, b1Impl, b2Impl⟩ := algebraMapDistinct_9 (R := A) (S := (S ⧸ Ideal.span {F}) ⧸ J) (K := K) fun D => by
    obtain ⟨D', hD⟩ := algebraMapIdentity_159 h1 (D.compAlgebraMap S)
    have h0 : ∀ E : Derivation A S S, Ideal.Quotient.mk _ (E F) ∈ Set.range δ → D' (ex E (c * (x 0 * x 1))) = 0 :=
      fun E hE => by
        rw [← e, hex, hD]
        exact (congrArg D (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hE))).trans (map_zero D)
    have := dEqZero_15 (x 0) (x 1) c (algebraMap S T (g (.X 0))) (algebraMap S T (g (.X 1))) (hx 0) (hx 1) hc
      (fun D a b => h6Impl D (Fin.forall_fin_two.mpr ⟨a, b⟩)) (ex E) (ex E') (by rw [hex, mulLePow, map_zero])
      (by rw [hex, valuationIdentity_8, map_zero]) (by rw [hex]; exact valueEqZero_18) (by rw [hex]; exact hPrimrecGtZip) D' (h0 E d2) (h0 E' d3)
    ext z
    obtain ⟨z, rfl⟩ := sj z
    exact (hD z).symm.trans (by rw [this]; rfl)
  obtain ⟨b, rfl⟩ := sj b
  let π' := Ideal.Quotient.liftₐ (Ideal.span {F}) π ((Ideal.span_singleton_le_iff_mem (RingHom.ker π)).mpr hF)
  algebraize [π'.toRingHom]
  let r := Ideal.Quotient.mk (Ideal.span {F}) (b * s)
  have : IsLocalization.Away r (Localization.Away (algebraMap _ C r)) :=
    localizationAwayMap (fun z => (hπ z).elim fun y hy => ⟨Ideal.Quotient.mk _ y, hy⟩) r fun G hG => by
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective G
      refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ?_)
      change F ∣ b * s * G
      rw [mul_assoc]
      exact (h9Impl G hG).mul_left b
  have : IsLocalization.Away (1 : A) A := IsLocalization.away_of_isUnit_of_bijective A isUnit_one Function.bijective_id
  refine ⟨algebraMap _ C r, (h3 (b * s)).symm.trans_ne ?_, Localization.Away (algebraMap _ C r), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, .inl (restrictImpl_2 hW A _ 1 r δ d1 fun m => ?_)⟩
  · rw [map_mul, map_mul]
    exact mul_ne_zero b1Impl h8Impl
  · change algebraMap S ((S ⧸ Ideal.span {F}) ⧸ J) (b * s) • m = 0
    rw [map_mul, mul_smul]
    exact b2Impl _

end Arithmetic.Parshin.SchemeSetting.fibreProper
