import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.GroupTheory.IndexNSmul
import P.ExplicitAbelianVarieties.ThetaFunctions.ExistsRingAutAlgebraicClosure

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry NumberField
variable {K F M : intermediateFieldAlgebraicClosure_2}

theorem specIdentity_23 {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : IrredInlCondition K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : AdditiveOverSpecCarrier_2 A i) :
    (AdditiveOverSpecCarrier_2.toFunAdditive A ψ h P).specInProof_2 = specInProof_4 ψ ≫ P.specInProof_2 := rfl

theorem injectiveInProof_10 {K R R' : Type} [Field K] [Field R] [Field R'] (A : IrredInlCondition K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (AdditiveOverSpecCarrier_2.toFunAdditive A ψ h) := by
  intro P Q e
  have : Flat (specInProof_4 ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (specInProof_4 ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (specInProof_4 ψ)
  exact AdditiveOverSpecCarrier_2.ext ((cancel_epi (specInProof_4 ψ)).mp (congrArg AdditiveOverSpecCarrier_2.specInProof_2 e))

theorem pIdentity_6 (h : IsAlgClosedCardCondition) {A : IrredInlCondition K} {σ : K →+* ℂ}
    {e : algebraicClosureInProof →+* ℂ}
    (he : e.comp (algebraMap K algebraicClosureInProof) = σ) {n : ℕ} (hn : n ≠ 0) {P : AdditiveOverSpecCarrier_2 A σ}
      (hP : n • P = 0) :
    ∃ Q : AlgebraMapCarrier A, AdditiveOverSpecCarrier_2.toFunAdditive A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := AlgebraMapCarrier A) n).ker →
    (nsmulAddMonoidHom (α := AdditiveOverSpecCarrier_2 A σ) n).ker :=
    fun Q => ⟨AdditiveOverSpecCarrier_2.toFunAdditive A e he Q.1, by
      show n • AdditiveOverSpecCarrier_2.toFunAdditive A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A algebraicClosureInProof (algebraMap K algebraicClosureInProof) n hn
  have : Finite (nsmulAddMonoidHom (α := AdditiveOverSpecCarrier_2 A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (injectiveInProof_10 A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem algebraicClosureInProof_17 : Nonempty (algebraicClosureInProof →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : algebraicClosureInProof →ₐ[ℚ] ℂ)⟩

theorem zMemK_3 [NumberField K] {z : algebraicClosureInProof} (h : ∀ g : algebraicClosureInProof_2 K,
    g.1 z = z) : z ∈ K := by
  have := isGaloisAlgebraicClosure K
  have h1 : z ∈ (⊥ : IntermediateField K algebraicClosureInProof) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

end ExplicitBounds.AbelianVarietyImpl

end

section
open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.AbelianVarietyImpl

open CategoryTheory AlgebraicGeometry NumberField
section
section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem subalgebraFgIffFiniteTypeMap {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem valueNeZero_402 {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ :=
    subalgebraFgIffFiniteTypeMap (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have k1Impl : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← k1Impl, map_mul]
  exact mul_eq_zero_of_left e _

theorem algebraMapEqX_13 {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := valueNeZero_402 h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : intermediateFieldAlgebraicClosure_2} {X : IrredInlCondition K}

theorem hIdentity_17 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R}
    {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : AdditiveOverSpecCarrier_2 X i) :
    AdditiveOverSpecCarrier_2.toFunAdditive X ψ h' (AdditiveOverSpecCarrier_2.toFunAdditive X φ h P) = AdditiveOverSpecCarrier_2.toFunAdditive X χ h'' P := by
  apply AdditiveOverSpecCarrier_2.ext
  rw [specIdentity_23, specIdentity_23, specIdentity_23, ← Category.assoc,
    specIdentity_4, e]

theorem ringHomEqP_2 {R : Type} [CommRing R] {i : K →+* R} (h) (P : AdditiveOverSpecCarrier_2 X i) :
    AdditiveOverSpecCarrier_2.toFunAdditive X (RingHom.id R) h P = P := by
  apply AdditiveOverSpecCarrier_2.ext
  rw [specIdentity_23]
  simp [specInProof_4]

theorem injectiveInProof_216 {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (AdditiveOverSpecCarrier_2.toFunAdditive X φ h) := by
  intro P Q e
  have : IsDominant (specInProof_4 φ) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact AdditiveOverSpecCarrier_2.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((specIdentity_8 P).trans (specIdentity_8 Q).symm) (specInProof_4 φ)
      (congrArg AdditiveOverSpecCarrier_2.specInProof_2 e))

variable {Ω : Type} [Field Ω] [Algebra algebraicClosureInProof Ω]

noncomputable abbrev projSpec_3 (K : intermediateFieldAlgebraicClosure_2) (R : Type) [CommRing R]
    [Algebra algebraicClosureInProof R] : K →+* R :=
  (algebraMap algebraicClosureInProof R).comp (algebraMap K algebraicClosureInProof)

theorem projSpecIdentity {R S : Type} [CommRing R] [CommRing S] [Algebra algebraicClosureInProof R]
    [Algebra algebraicClosureInProof S]
    (s : R →ₐ[algebraicClosureInProof] S) : (s : R →+* S).comp (projSpec_3 K R) = projSpec_3 K S :=
  RingHom.ext fun _ => s.commutes _

theorem rangeIdentity_320 (Q : AdditiveOverSpecCarrier_2 X (projSpec_3 K Ω)) :
    ∃ (S : Subalgebra algebraicClosureInProof Ω) (_ : S.FG) (Q' : AdditiveOverSpecCarrier_2 X (projSpec_3 K S)),
    AdditiveOverSpecCarrier_2.toFunAdditive X (S.val : S →+* Ω) (projSpecIdentity _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[algebraicClosureInProof] algebraicClosureInProof =>
      AdditiveOverSpecCarrier_2.toFunAdditive X (s : S →+* algebraicClosureInProof) (projSpecIdentity s) Q').Finite →
      ∃ P : AlgebraMapCarrier X, AdditiveOverSpecCarrier_2.toFunAdditive X (algebraMap algebraicClosureInProof Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.specInProof_2 x))
  have hr : Set.range Q.specInProof_2 ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.specInProof_2 hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.specInProof_2 := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (projSpec_3 K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact specIdentity_8 Q
  have hab' : ∀ y : K, a (b y) = algebraMap algebraicClosureInProof Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin algebraicClosureInProof (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : AdditiveOverSpecCarrier_2 X i, P.specInProof_2 = specInProof_4 c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (specInProof_4 c ≫ j) ?_), rfl⟩
    change (specInProof_4 c ≫ j) ≫ X.X.hom = specInProof_4 i
    rw [Category.assoc, ← hb, ← hc, ← specIdentity_4]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := projSpec_3 K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', AdditiveOverSpecCarrier_2.ext ?_, fun hf => ?_⟩
  · rw [specIdentity_23, hQ', ← Category.assoc, specIdentity_4, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[algebraicClosureInProof] algebraicClosureInProof,
      (AdditiveOverSpecCarrier_2.toFunAdditive X (s : S →+* algebraicClosureInProof) (projSpecIdentity s) Q').specInProof_2 =
        specInProof_4 ((s : S →+* algebraicClosureInProof).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [specIdentity_23, hQ', ← Category.assoc, specIdentity_4]
    have k : ∀ z, ∃ c, algebraMap algebraicClosureInProof S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine algebraMapEqX_13 ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[algebraicClosureInProof] algebraicClosureInProof =>
          AdditiveOverSpecCarrier_2.toFunAdditive X (s : S →+* algebraicClosureInProof) (projSpecIdentity s) Q')
        fun s : S →ₐ[algebraicClosureInProof] algebraicClosureInProof => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg AdditiveOverSpecCarrier_2.specInProof_2 h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of algebraicClosureInProof => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := subalgebraFgIffFiniteTypeMap (S := S) ⟨_, rfl⟩
    refine ⟨AdditiveOverSpecCarrier_2.toFunAdditive X (s : S →+* algebraicClosureInProof) (projSpecIdentity s) Q',
      AdditiveOverSpecCarrier_2.ext ?_⟩
    rw [specIdentity_23]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, specIdentity_4, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap algebraicClosureInProof Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem pIdentity_52 {n : ℕ} {P : AlgebraMapCarrier X}
    {Q : AdditiveOverSpecCarrier_2 X (projSpec_3 K Ω)}
    (h : n • Q = AdditiveOverSpecCarrier_2.toFunAdditive X (algebraMap algebraicClosureInProof Ω) rfl P) :
      ∃ Q₀ : AlgebraMapCarrier X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := rangeIdentity_320 Q
  obtain ⟨s⟩ := subalgebraFgIffFiniteTypeMap hS
  have k : n • Q' = AdditiveOverSpecCarrier_2.toFunAdditive X (algebraMap algebraicClosureInProof S) rfl P := by
    apply injectiveInProof_216 (φ := (S.val : S →+* Ω)) Subtype.val_injective
      (projSpecIdentity _)
    rw [map_nsmul, e, h, hIdentity_17 _ _ _ _ (χ := algebraMap algebraicClosureInProof Ω) rfl]
  refine ⟨AdditiveOverSpecCarrier_2.toFunAdditive X (s : S →+* algebraicClosureInProof) (projSpecIdentity s) Q', ?_⟩
  have := congrArg (AdditiveOverSpecCarrier_2.toFunAdditive X (s : S →+* algebraicClosureInProof) (projSpecIdentity s)) k
  rw [map_nsmul] at this
  exact this.trans ((hIdentity_17 _ (s : S →+* algebraicClosureInProof) _ _ (χ := RingHom.id algebraicClosureInProof)
    (RingHom.ext s.commutes)
    rfl P).trans (ringHomEqP_2 _ P))

theorem kerCard {n : ℕ}
    (hf : Finite (nsmulAddMonoidHom (α := AlgebraMapCarrier X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := AlgebraMapCarrier X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := AdditiveOverSpecCarrier_2 X (projSpec_3 K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P =>
    ⟨AdditiveOverSpecCarrier_2.toFunAdditive X (algebraMap algebraicClosureInProof Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (injectiveInProof_10 X _ rfl (congrArg Subtype.val e)),
      fun Q => ?_⟩
  · show n • AdditiveOverSpecCarrier_2.toFunAdditive X (algebraMap algebraicClosureInProof Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := rangeIdentity_320 Q.1
    have k : n • Q' = 0 := by
      apply injectiveInProof_216 (φ := (S.val : S →+* Ω)) Subtype.val_injective
        (projSpecIdentity _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ :=
      h ((Set.toFinite ((nsmulAddMonoidHom (α := AlgebraMapCarrier X) n).ker : Set
      (AlgebraMapCarrier X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (AdditiveOverSpecCarrier_2.toFunAdditive X (s : S →+* algebraicClosureInProof) (projSpecIdentity s))
          n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, injectiveInProof_10 X (algebraMap algebraicClosureInProof Ω) rfl ?_⟩, Subtype.ext hP⟩
    show AdditiveOverSpecCarrier_2.toFunAdditive X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem surjectiveNsmulAddMonoidHom_2 {I G : Type} [Fintype I] [AddCommGroup G] {u : (I →
    ℂ) →+ G}
    (hs : Function.Surjective u) (h1 : DiscreteTopology u.ker)
    (h2 : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (nsmulAddMonoidHom (α := G) n) ∧
      Nat.card (nsmulAddMonoidHom (α := G) n).ker = n ^ (2 * Fintype.card I) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have d : ∀ z : I → ℂ, n • ((n : ℂ)⁻¹ • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ n0]
  have d' : ∀ z : I → ℂ, (n : ℂ)⁻¹ • (n • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ n0]
  refine ⟨fun P => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hs P
    exact ⟨u ((n : ℂ)⁻¹ • z), (map_nsmul u n _).symm.trans (congrArg u (d z))⟩
  have : DiscreteTopology u.ker.toIntSubmodule := h1
  have : IsZLattice ℝ u.ker.toIntSubmodule := ⟨h2⟩
  have := ZLattice.module_finite ℝ u.ker.toIntSubmodule
  have := ZLattice.module_free ℝ u.ker.toIntSubmodule
  let f : u.ker.toIntSubmodule →+ G :=
    AddMonoidHom.mk' (fun z => u ((n : ℂ)⁻¹ • z.1)) fun z z' => by
      rw [← map_add, ← smul_add]; rfl
  have e1 : f.range = (nsmulAddMonoidHom (α := G) n).ker := by
    ext P
    constructor
    · rintro ⟨z, rfl⟩
      exact ((map_nsmul u n _).symm.trans (congrArg u (d z.1))).trans z.2
    · intro hP
      obtain ⟨z, rfl⟩ := hs P
      exact ⟨⟨n • z, (map_nsmul u n z).trans hP⟩, congrArg u (d' z)⟩
  have e2 : f.ker = (nsmulAddMonoidHom (α := u.ker.toIntSubmodule) n).range := by
    ext z
    constructor
    · exact fun hz => ⟨⟨_, hz⟩, Subtype.ext (d z.1)⟩
    · rintro ⟨y, rfl⟩
      exact (congrArg u (d' y.1)).trans y.2
  rw [← e1, ← AddSubgroup.index_ker, e2, AddSubgroup.index_range_nsmul, ZLattice.rank ℝ]
  simp [Module.finrank_pi_fintype, mul_comm]

end

theorem algebraicClosureToAlgebra_2 (h₁ : ExplicitBoundsAbelianVariety_3) (h₂ : OpensDiscreteTopologyCondition) :
    SurjectiveNsmulAddMonoidHomCondition_2 := by
  intro K X n hn
  obtain ⟨e⟩ := algebraicClosureInProof_17
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (projSpec_3 K ℂ)
  obtain ⟨k1Impl, k2Impl⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := surjectiveNsmulAddMonoidHom_2 hu.surj k1Impl k2Impl hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := AdditiveOverSpecCarrier_2 X (projSpec_3 K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (kerCard ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (AdditiveOverSpecCarrier_2.toFunAdditive X (algebraMap algebraicClosureInProof ℂ) rfl P)
    exact pIdentity_52 hQ
  · refine Finite.of_injective
      (β := (nsmulAddMonoidHom (α := AdditiveOverSpecCarrier_2 X (projSpec_3 K ℂ)) n).ker)
      (fun P => ⟨AdditiveOverSpecCarrier_2.toFunAdditive X (algebraMap algebraicClosureInProof ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (injectiveInProof_10 X _ rfl (congrArg Subtype.val e))
    show n • AdditiveOverSpecCarrier_2.toFunAdditive X (algebraMap algebraicClosureInProof ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem isAlgebraicAlgebraicClosure (h : SurjectiveNsmulAddMonoidHomCondition_2) : IsAlgClosedCardCondition := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K algebraicClosureInProof := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : algebraicClosureInProof →+* Ω, e.comp (algebraMap K algebraicClosureInProof) = i := by
    let _ := i.toAlgebra
    let e : algebraicClosureInProof →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (kerCard (Ω := Ω) (Nat.finite_of_card_ne_zero
    (k ▸ pow_ne_zero _ hn))).symm.trans k

end ExplicitBounds.AbelianVarietyImpl

end
