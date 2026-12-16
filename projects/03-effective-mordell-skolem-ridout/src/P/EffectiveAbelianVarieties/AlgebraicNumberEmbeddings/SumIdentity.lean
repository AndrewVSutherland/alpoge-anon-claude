import P.EffectiveAbelianVarieties.AnalyticCones.XIdentityEqSpecMap
import P.EffectiveAbelianVarieties.AnalyticCones.SurjectiveNsmulAddMonoidHomCondition
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AMemRange

namespace AllData

open CategoryTheory AlgebraicGeometry NumberField AlgebraicNumberSetting
namespace FactorsThroughIffModuleFiniteTheory

section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem algebraMapEqA_8 {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem valueNeZero_404 {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ := algebraMapEqA_8 (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have k1Impl : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← k1Impl, map_mul]
  exact mul_eq_zero_of_left e _

theorem algebraMapEqX {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := valueNeZero_404 h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : snocLast} {X : OverSpecGrpGaloisData K}

theorem hIdentity {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R} {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : Pt X i) :
    Pt.map X ψ h' (Pt.map X φ h P) = Pt.map X χ h'' P := by
  apply Pt.ext
  rw [xIdentityEqSpecMap_2, xIdentityEqSpecMap_2, xIdentityEqSpecMap_2, ← Category.assoc, MvPolynomialAlgebraicNumbers.specMapIdentity_2, e]

theorem homogeneousEqP {R : Type} [CommRing R] {i : K →+* R} (h) (P : Pt X i) :
    Pt.map X (RingHom.id R) h P = P := by
  apply Pt.ext
  rw [xIdentityEqSpecMap_2]
  simp [specMapImpl]

theorem injectiveTensorProduct {R S : Type} [CommRing R] [IsDomain R] [CommRing S] {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (Pt.map X φ h) := by
  intro P Q e
  have : IsDominant (specMapImpl φ) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact Pt.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((MvPolynomialAlgebraicNumbers.xIdentityEqSpecMap P).trans (MvPolynomialAlgebraicNumbers.xIdentityEqSpecMap Q).symm) (specMapImpl φ) (congrArg Pt.xIdentity_2 e))

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

noncomputable abbrev sumIdentity_13 (K : snocLast) (R : Type) [CommRing R] [Algebra AlgebraicNumbers R] : K →+* R :=
  (algebraMap AlgebraicNumbers R).comp (algebraMap K AlgebraicNumbers)

theorem sumIdentityIdentity_8 {R S : Type} [CommRing R] [CommRing S] [Algebra AlgebraicNumbers R] [Algebra AlgebraicNumbers S]
    (s : R →ₐ[AlgebraicNumbers] S) : (s : R →+* S).comp (sumIdentity_13 K R) = sumIdentity_13 K S :=
  RingHom.ext fun _ => s.commutes _

theorem cardBound (Q : Pt X (sumIdentity_13 K Ω)) : ∃ (S : Subalgebra AlgebraicNumbers Ω) (_ : S.FG) (Q' : Pt X (sumIdentity_13 K S)),
    Pt.map X (S.val : S →+* Ω) (sumIdentityIdentity_8 _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[AlgebraicNumbers] AlgebraicNumbers => Pt.map X (s : S →+* AlgebraicNumbers) (sumIdentityIdentity_8 s) Q').Finite →
      ∃ P : MatrixMvPolynomialMatrixZeroLocus X, Pt.map X (algebraMap AlgebraicNumbers Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.xIdentity_2 x))
  have hr : Set.range Q.xIdentity_2 ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.xIdentity_2 hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.xIdentity_2 := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (sumIdentity_13 K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact MvPolynomialAlgebraicNumbers.xIdentityEqSpecMap Q
  have hab' : ∀ y : K, a (b y) = algebraMap AlgebraicNumbers Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin AlgebraicNumbers (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : Pt X i, P.xIdentity_2 = specMapImpl c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (specMapImpl c ≫ j) ?_), rfl⟩
    change (specMapImpl c ≫ j) ≫ X.X.hom = specMapImpl i
    rw [Category.assoc, ← hb, ← hc, ← MvPolynomialAlgebraicNumbers.specMapIdentity_2]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := sumIdentity_13 K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', Pt.ext ?_, fun hf => ?_⟩
  · rw [xIdentityEqSpecMap_2, hQ', ← Category.assoc, MvPolynomialAlgebraicNumbers.specMapIdentity_2, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[AlgebraicNumbers] AlgebraicNumbers, (Pt.map X (s : S →+* AlgebraicNumbers) (sumIdentityIdentity_8 s) Q').xIdentity_2 =
        specMapImpl ((s : S →+* AlgebraicNumbers).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [xIdentityEqSpecMap_2, hQ', ← Category.assoc, MvPolynomialAlgebraicNumbers.specMapIdentity_2]
    have k : ∀ z, ∃ c, algebraMap AlgebraicNumbers S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine algebraMapEqX ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[AlgebraicNumbers] AlgebraicNumbers => Pt.map X (s : S →+* AlgebraicNumbers) (sumIdentityIdentity_8 s) Q')
        fun s : S →ₐ[AlgebraicNumbers] AlgebraicNumbers => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg Pt.xIdentity_2 h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of AlgebraicNumbers => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := algebraMapEqA_8 (S := S) ⟨_, rfl⟩
    refine ⟨Pt.map X (s : S →+* AlgebraicNumbers) (sumIdentityIdentity_8 s) Q', Pt.ext ?_⟩
    rw [xIdentityEqSpecMap_2]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, MvPolynomialAlgebraicNumbers.specMapIdentity_2, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap AlgebraicNumbers Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem sizeBound {n : ℕ} {P : MatrixMvPolynomialMatrixZeroLocus X} {Q : Pt X (sumIdentity_13 K Ω)}
    (h : n • Q = Pt.map X (algebraMap AlgebraicNumbers Ω) rfl P) : ∃ Q₀ : MatrixMvPolynomialMatrixZeroLocus X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := cardBound Q
  obtain ⟨s⟩ := algebraMapEqA_8 hS
  have k : n • Q' = Pt.map X (algebraMap AlgebraicNumbers S) rfl P := by
    apply injectiveTensorProduct (φ := (S.val : S →+* Ω)) Subtype.val_injective (sumIdentityIdentity_8 _)
    rw [map_nsmul, e, h, hIdentity _ _ _ _ (χ := algebraMap AlgebraicNumbers Ω) rfl]
  refine ⟨Pt.map X (s : S →+* AlgebraicNumbers) (sumIdentityIdentity_8 s) Q', ?_⟩
  have := congrArg (Pt.map X (s : S →+* AlgebraicNumbers) (sumIdentityIdentity_8 s)) k
  rw [map_nsmul] at this
  exact this.trans ((hIdentity _ (s : S →+* AlgebraicNumbers) _ _ (χ := RingHom.id AlgebraicNumbers) (RingHom.ext s.commutes)
    rfl P).trans (homogeneousEqP _ P))

theorem normLePadicAlgCl {n : ℕ} (hf : Finite (nsmulAddMonoidHom (α := MatrixMvPolynomialMatrixZeroLocus X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := MatrixMvPolynomialMatrixZeroLocus X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := Pt X (sumIdentity_13 K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P => ⟨Pt.map X (algebraMap AlgebraicNumbers Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (injectiveInProof_3 X _ rfl (congrArg Subtype.val e)), fun Q => ?_⟩
  · show n • Pt.map X (algebraMap AlgebraicNumbers Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := cardBound Q.1
    have k : n • Q' = 0 := by
      apply injectiveTensorProduct (φ := (S.val : S →+* Ω)) Subtype.val_injective (sumIdentityIdentity_8 _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ := h ((Set.toFinite ((nsmulAddMonoidHom (α := MatrixMvPolynomialMatrixZeroLocus X) n).ker : Set (MatrixMvPolynomialMatrixZeroLocus X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (Pt.map X (s : S →+* AlgebraicNumbers) (sumIdentityIdentity_8 s)) n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, injectiveInProof_3 X (algebraMap AlgebraicNumbers Ω) rfl ?_⟩, Subtype.ext hP⟩
    show Pt.map X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem surjectiveNsmulAddMonoidHom {I G : Type} [Fintype I] [AddCommGroup G] {u : (I → ℂ) →+ G}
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

end FactorsThroughIffModuleFiniteTheory

theorem toAlgebraExp (h₁ : EtaleCoordinatesCondition_13) (h₂ : OpensDimCondition) : SurjectiveNsmulAddMonoidHomCondition := by
  intro K X n hn
  obtain ⟨e⟩ := strictMonoEqValuation
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (FactorsThroughIffModuleFiniteTheory.sumIdentity_13 K ℂ)
  obtain ⟨k1Impl, k2Impl⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := FactorsThroughIffModuleFiniteTheory.surjectiveNsmulAddMonoidHom hu.surj k1Impl k2Impl hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := Pt X (FactorsThroughIffModuleFiniteTheory.sumIdentity_13 K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (FactorsThroughIffModuleFiniteTheory.normLePadicAlgCl ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (Pt.map X (algebraMap AlgebraicNumbers ℂ) rfl P)
    exact FactorsThroughIffModuleFiniteTheory.sizeBound hQ
  · refine Finite.of_injective (β := (nsmulAddMonoidHom (α := Pt X (FactorsThroughIffModuleFiniteTheory.sumIdentity_13 K ℂ)) n).ker)
      (fun P => ⟨Pt.map X (algebraMap AlgebraicNumbers ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (injectiveInProof_3 X _ rfl (congrArg Subtype.val e))
    show n • Pt.map X (algebraMap AlgebraicNumbers ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem isAlgebraicAlgebraicNumbers (h : SurjectiveNsmulAddMonoidHomCondition) : IsAlgClosedCardCondition := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K AlgebraicNumbers := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* Ω, e.comp (algebraMap K AlgebraicNumbers) = i := by
    let _ := i.toAlgebra
    let e : AlgebraicNumbers →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (FactorsThroughIffModuleFiniteTheory.normLePadicAlgCl (Ω := Ω) (Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn))).symm.trans k

end AllData
