import P.ArithmeticMiyaokaYau.SmoothCurveCharts.Irreducible

noncomputable section

namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurve TopologicalSpace
open scoped TensorProduct

namespace fieldAlgebraMap
open integralCondition irreducibleAppLE

theorem mBound_7 {A : Type} [CommRing A] [IsDedekindDomain A] {p : Ideal A} (hp : p.IsPrime) {π π' c : A}
    {m m' : ℕ} (h1 : π ∈ p) (h2 : π' ∈ p) (h3 : π' ∉ p ^ 2) (hc : c ∉ p) (h : π ^ m ∣ c * π' ^ m') : m ≤ m' := by
  have h0 : p ≠ ⊥ := by
    rintro rfl
    exact h3 (by rw [Ideal.mem_bot.mp h2]; exact Ideal.zero_mem _)
  have h4 : π' ^ m' ∈ p ^ m :=
    (Ideal.IsPrime.mul_mem_pow p (Ideal.mem_of_dvd _ h (Ideal.pow_mem_pow h1 m))).resolve_left hc
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨p, hp, h0⟩
  have h5 := (v.intValuation_le_pow_iff_mem (π' ^ m') m).mpr h4
  have h6Impl := mt (v.intValuation_le_pow_iff_mem π' 2).mp h3
  have h7 : v.intValuation π' ≠ 0 := fun e => h6Impl (by rw [e]; exact zero_le)
  rw [map_pow, ← WithZero.exp_log h7, ← WithZero.exp_nsmul, WithZero.exp_le_exp] at h5
  rw [← WithZero.exp_log h7, WithZero.exp_le_exp] at h6Impl
  simp only [nsmul_eq_mul] at h5
  have h8Impl : (-1 : ℤ) ≤ WithZero.log (v.intValuation π') := by omega
  have h9Impl := mul_le_mul_of_nonneg_left h8Impl (Int.natCast_nonneg m')
  omega

theorem dualNumberPerm (A B K : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [Algebra.FormallyUnramified A B] [Algebra.FiniteType A B] : Finite (B →ₐ[A] K) := by
  have : Module.Finite K (K ⊗[A] B) := Algebra.FormallyUnramified.finite_of_free K (K ⊗[A] B)
  refine Finite.of_injective (fun φ : B →ₐ[A] K =>
    (Algebra.TensorProduct.lift (Algebra.ofId K K) φ (fun _ _ => Commute.all _ _) : K ⊗[A] B →ₐ[K] K)) ?_
  intro φ ψ h
  ext b
  simpa using DFunLike.congr_fun h (1 ⊗ₜ b)

theorem chartImpl (hI : AlgebraMapIdealCondition) (hL : MvPolynomialElimCondition) (hR : SchemeSpecCondition_3) {A : Type} [CommRing A] [IsDedekindDomain A]
    {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) [LocallyOfFiniteType f] {U : 𝒳.Opens} {δ} (hC : IsChart f U δ)
    (hS : ∀ y ∈ U, (f y).asIdeal = ⊥ → ∃ a, y ∈ 𝒳.basicOpen (δ a)) :
    (∃ c : A, c ≠ 0 ∧ ∀ y ∈ U, (¬∃ a, y ∈ 𝒳.basicOpen (δ a)) → c ∈ (f y).asIdeal) ∧
    (∀ (K : Type) [Field K] [Algebra A K], {p : Spec (.of K) ⟶ 𝒳 |
      p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A K)) ∧ p (IsLocalRing.closedPoint K) ∈ U ∧
        ¬∃ a, p (IsLocalRing.closedPoint K) ∈ 𝒳.basicOpen (δ a)}.Finite) ∧
    ∀ y ∈ U, ((¬∃ a, y ∈ 𝒳.basicOpen (δ a)) ↔ ∃ m, IsThick f (f y).asIdeal y m) ∧
      ∀ m, IsThick f (f y).asIdeal y m → 0 < m ∧ (∀ m', IsThick f (f y).asIdeal y m' → m' = m) ∧
        ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → IsNode f y (π ^ m) := by
  obtain ⟨V, h, hU, hV, d, hd, hD, hN⟩ := hC
  obtain rfl : δ = fun a => d a := funext fun a => (hd a).symm
  let := (f.appLE V U h).hom.toAlgebra
  let a1 : Algebra A Γ(𝒳, U) := (existsMatrixTrace f U).toAlgebra
  let a2 : Algebra A Γ(Spec (.of A), V) := (existsMatrixTrace (𝟙 _) V).toAlgebra
  have mapDomainEqDegree : @IsScalarTower A Γ(Spec (.of A), V) Γ(𝒳, U) a2.toSMul _ a1.toSMul :=
    IsScalarTower.of_algebraMap_eq fun a => by
      have e1 : V ≤ (𝟙 (Spec (.of A)) : _ ⟶ _) ⁻¹ᵁ ⊤ := le_top
      have e2 : U ≤ f ⁻¹ᵁ ⊤ := le_top
      change ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appLE ⊤ U e2).hom a =
        ((Scheme.ΓSpecIso (.of A)).inv ≫ Scheme.Hom.appLE (𝟙 _) ⊤ V e1 ≫ f.appLE V U h).hom a
      rw [Scheme.Hom.appLE_comp_appLE]
      rfl
  have etaleLam : @Algebra.Etale A Γ(Spec (.of A), V) _ _ a2 := by
    have : Etale (Spec.map (CommRingCat.ofHom (existsMatrixTrace (𝟙 (Spec (.of A))) V))) := by
      rw [specEqFromSpec _ _ hV]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
  have hmem : ∀ y (hy : y ∈ U) (a : A),
      algebraMap A Γ(𝒳, U) a ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal ↔ a ∈ (f y).asIdeal := fun y hy a =>
    not_iff_not.mp ((basicOpenIffPrimeIdealOf hU hy _).symm.trans (basicOpenIffAsIdeal f U a y hy))
  have hsingImpl : ∀ y (hy : y ∈ U),
      (¬∃ a, y ∈ 𝒳.basicOpen (d a)) ↔ ∀ a, d a ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := fun y hy => by
    simp only [basicOpenIffPrimeIdealOf hU hy, not_exists, not_not]
  have hspec : ∀ (z : Spec Γ(𝒳, U)) (s : Γ(𝒳, U)), hU.fromSpec z ∈ 𝒳.basicOpen s ↔ s ∉ z.asIdeal := fun z s => by
    change z ∈ hU.fromSpec ⁻¹ᵁ 𝒳.basicOpen s ↔ _
    rw [hU.fromSpec_preimage_basicOpen]
    rfl
  have hc : ∃ c : A, c ≠ 0 ∧ algebraMap A Γ(𝒳, U) c ∈ Ideal.span (Set.range d) := by
    by_contra hn
    push Not at hn
    obtain ⟨q, hq, h1, h2⟩ := Ideal.exists_le_prime_disjoint (Ideal.span (Set.range d))
      ((nonZeroDivisors A).map (algebraMap A Γ(𝒳, U))) (Set.disjoint_right.mpr (by
        rintro _ ⟨c, hc, rfl⟩
        exact hn c (nonZeroDivisors.ne_zero hc)))
    let z : Spec Γ(𝒳, U) := ⟨q, hq⟩
    have hz : hU.fromSpec z ∈ U := by
      have : hU.fromSpec z ∈ Set.range hU.fromSpec := ⟨z, rfl⟩
      rwa [hU.range_fromSpec] at this
    obtain ⟨a, ha⟩ := hS _ hz (by
      refine eq_bot_iff.mpr fun c hc => ?_
      by_contra h0
      exact (basicOpenIffAsIdeal f U c _ hz).mp ((hspec z _).mpr (Set.disjoint_right.mp h2
        ⟨c, mem_nonZeroDivisors_of_ne_zero h0, rfl⟩)) hc)
    exact (hspec z _).mp ha (h1 (Ideal.subset_span ⟨a, rfl⟩))
  refine ⟨?_, fun K _ _ => ?_, fun y hy => ?_⟩
  · obtain ⟨c, h0, hc⟩ := hc
    refine ⟨c, h0, fun y hy hs => (hmem y hy c).mp (Ideal.span_le.mpr ?_ hc)⟩
    rintro _ ⟨a, rfl⟩
    exact (hsingImpl y hy).mp hs a
  · have u1 : Algebra.FormallyUnramified Γ(Spec (.of A), V) (Γ(𝒳, U) ⧸ Ideal.span (Set.range d)) := hN
    have primrecGtUnpair : Algebra.FormallyUnramified A (Γ(𝒳, U) ⧸ Ideal.span (Set.range d)) :=
      Algebra.FormallyUnramified.comp A Γ(Spec (.of A), V) _
    have wittVector : Algebra.FiniteType A Γ(𝒳, U) := finiteTypeInProof_2 f U hU
    have u4 := dualNumberPerm A (Γ(𝒳, U) ⧸ Ideal.span (Set.range d)) K
    refine (Set.finite_range fun φ : (Γ(𝒳, U) ⧸ Ideal.span (Set.range d)) →ₐ[A] K =>
      (Spec.map (CommRingCat.ofHom (φ.toRingHom.comp (Ideal.Quotient.mk _))) ≫ hU.fromSpec :
        Spec (.of K) ⟶ 𝒳)).subset ?_
    rintro p ⟨h1, h2, h3⟩
    have hr : Set.range p ⊆ Set.range hU.fromSpec := by
      rintro _ ⟨x, rfl⟩
      rw [hU.range_fromSpec, Subsingleton.elim x (IsLocalRing.closedPoint K)]
      exact h2
    obtain ⟨g, hg⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec p hr)
    have hp : Spec.map g ≫ hU.fromSpec = p := by rw [hg, IsOpenImmersion.lift_fac]
    subst hp
    rw [Category.assoc, ← specEqFromSpec f U hU, ← Spec.map_comp] at h1
    have h4 := congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
    let ψ : Γ(𝒳, U) →ₐ[A] K := { g.hom with commutes' := fun a => DFunLike.congr_fun h4 a }
    have h5 : Ideal.span (Set.range d) ≤ RingHom.ker g.hom := Ideal.span_le.mpr (by
      rintro _ ⟨a, rfl⟩
      by_contra h0
      refine h3 ⟨a, (hspec (Spec.map g (IsLocalRing.closedPoint K)) _).mpr fun h6Impl => ?_⟩
      have h7 : g.hom (d a) ∈ IsLocalRing.maximalIdeal K := h6Impl
      exact h7 (Ne.isUnit h0))
    exact ⟨Ideal.Quotient.liftₐ _ ψ fun a ha => h5 ha, rfl⟩
  · let q := hU.primeIdealOf ⟨y, hy⟩
    have hq : q.asIdeal.comap (algebraMap A Γ(𝒳, U)) = (f y).asIdeal := Ideal.ext fun a => hmem y hy a
    have elimNode := fun b => hR A 𝒳 f U hU ⟨y, hy⟩ b (specEqFromSpec f U hU).symm
    have k1Impl := fun (π : A) (m : ℕ) (hπ : π ∉ (f y).asIdeal ^ 2) (hn : IsNode f y (π ^ m)) =>
      @hI A Γ(Spec (.of A), V) Γ(𝒳, U) _ _ _ _ a2 a1 _ mapDomainEqDegree etaleLam d q.asIdeal q.isPrime hN (π ^ m)
        (pow_ne_zero m fun e => hπ (e ▸ Ideal.zero_mem _)) ((elimNode _).mp hn)
    have k2Impl : (∀ a, d a ∈ q.asIdeal) → ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → ∃ m, IsNode f y (π ^ m) := by
      intro hs π h1 h2
      obtain ⟨m, hm⟩ := @hL A Γ(Spec (.of A), V) Γ(𝒳, U) _ _ _ _ a2 a1 _ mapDomainEqDegree etaleLam d q.asIdeal q.isPrime hN hD hs hc π
        (hq ▸ h1) (hq ▸ h2)
      exact ⟨m, (elimNode _).mpr hm⟩
    have one : algebraMap A Γ(𝒳, U) 1 ∉ q.asIdeal := by
      rw [map_one]
      exact (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top
    have k3 : ∀ m m', IsThick f (f y).asIdeal y m → IsThick f (f y).asIdeal y m' → m ≤ m' := by
      rintro m m' ⟨π, h1, h2, h3⟩ ⟨π', h1Impl, h2', h3Impl⟩
      obtain ⟨c, h4, h5⟩ := ((k1Impl π m h2 h3).2 _).mp (((k1Impl π' m' h2' h3Impl).2 (π' ^ m')).mpr ⟨1, one, by simp⟩)
      exact mBound_7 (f y).isPrime h1 h1Impl h2' (mt (hmem y hy c).mpr h4) h5
    refine ⟨⟨fun hs => ?_, ?_⟩, fun m hm => ⟨?_, fun m' hm' => le_antisymm (k3 _ _ hm' hm) (k3 _ _ hm hm'), ?_⟩⟩
    · obtain ⟨π, h1, h2⟩ := Ideal.exists_mem_pow_notMem_pow_succ (f y).asIdeal (fun e => hs (hS y hy e))
        (f y).isPrime.ne_top 1
      rw [pow_one] at h1
      obtain ⟨m, hm⟩ := k2Impl ((hsingImpl y hy).mp hs) π h1 h2
      exact ⟨m, π, h1, h2, hm⟩
    · rintro ⟨m, π, h1, h2, h3⟩
      exact (hsingImpl y hy).mpr (k1Impl π m h2 h3).1
    · obtain ⟨π, h1, h2, h3⟩ := hm
      refine Nat.pos_of_ne_zero ?_
      rintro rfl
      obtain ⟨s, hs, hs'⟩ := ((k1Impl π 0 h2 h3).2 1).mpr ⟨1, one, by simp⟩
      have hJImpl : Ideal.span (Set.range d) ≤ q.asIdeal :=
        Ideal.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact (k1Impl π 0 h2 h3).1 x)
      exact hs (by simpa using hJImpl hs')
    · intro π' h1Impl h2'
      have ⟨π, h1, h2, h3⟩ := hm
      obtain ⟨m', hm'⟩ := k2Impl (k1Impl π m h2 h3).1 π' h1Impl h2'
      have ht : IsThick f (f y).asIdeal y m' := ⟨π', h1Impl, h2', hm'⟩
      rwa [le_antisymm (k3 _ _ hm ht) (k3 _ _ ht hm)]

theorem isLocalRingEqP {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A) [P.IsPrime]
    (q : Node f P) : (f (q.1.1 (IsLocalRing.closedPoint _))).asIdeal = P := by
  change ((q.1.1 ≫ f) (IsLocalRing.closedPoint _)).asIdeal = P
  rw [q.2.1]
  ext a
  change algebraMap A (AlgebraicClosure P.ResidueField) a ∈ IsLocalRing.maximalIdeal _ ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not,
    IsScalarTower.algebraMap_apply A P.ResidueField, map_eq_zero, Ideal.algebraMap_residueField_eq_zero]

end fieldAlgebraMap

open fieldAlgebraMap in
theorem fieldAlgebraMap : ArithmeticSmoothCurveCondition_9 := by
  intro _ _ hS hI hL hR E A _ _ _ _ _ _ C 𝒳 f i hM
  let : Algebra A C.field := ((algebraMap E C.field).comp (algebraMap A E)).toAlgebra
  have : IsScalarTower A E C.field := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := hM.proper
  have hs := hS E A C 𝒳 f i hM
  choose U δ hU hC using hM.nodes
  have hc := fun x => chartImpl hI hL hR f (hC x) fun y hy => (hs _ _ (hC x) y hy).2
  refine ⟨fun y => ⟨(not_congr (hs _ _ (hC y) y (hU y)).1).trans ((hc y).2.2 y (hU y)).1,
    ((hc y).2.2 y (hU y)).2⟩, ?_⟩
  have : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => (U y : Set 𝒳)) (fun y => (U y).isOpen)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hU y⟩)
  have maximalIdealIdentity : ∀ (P : PrimeSpectrum A) (q : Node f P.asIdeal), IsThick f
      (f (q.1.1 (IsLocalRing.closedPoint _))).asIdeal (q.1.1 (IsLocalRing.closedPoint _)) q.1.2 := fun P q => by
    rw [isLocalRingEqP f P.asIdeal q]
    exact q.2.2
  have key : ∀ (P : PrimeSpectrum A) (q : Node f P.asIdeal), ∃ x ∈ t, q.1.1 (IsLocalRing.closedPoint _) ∈ U x ∧
      ¬∃ a, q.1.1 (IsLocalRing.closedPoint _) ∈ 𝒳.basicOpen (δ x a) := fun P q => by
    obtain ⟨x, hx, hq⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (q.1.1 (IsLocalRing.closedPoint _))))
    exact ⟨x, hx, hq, ((hc x).2.2 _ hq).1.mpr ⟨_, maximalIdealIdentity P q⟩⟩
  have f1 : ∀ P : PrimeSpectrum A, Finite (Node f P.asIdeal) := fun P => by
    have inj : Function.Injective fun q : Node f P.asIdeal => q.1.1 := fun q q' e => by
      have e' : q.1.1 = q'.1.1 := e
      refine Subtype.ext (Prod.ext e ?_)
      exact (((hc _).2.2 _ (hU _)).2 _ (maximalIdealIdentity P q')).2.1 _ (e' ▸ maximalIdealIdentity P q)
    refine Set.finite_univ_iff.mp (((t.finite_toSet.biUnion fun x _ =>
      (hc x).2.1 (AlgebraicClosure P.asIdeal.ResidueField)).preimage inj.injOn).subset fun q _ => ?_)
    obtain ⟨x, hx, h1, h2⟩ := key P q
    exact Set.mem_iUnion₂.mpr ⟨x, hx, q.2.1, h1, h2⟩
  choose c c0 hcc using fun x => (hc x).1
  have f2 : ∀ x, {P : PrimeSpectrum A | c x ∈ P.asIdeal}.Finite := fun x => by
    have h0 : Ideal.span {c x} ≠ 0 := by simpa using c0 x
    refine ((Ideal.finite_factors h0).image fun v => ⟨v.asIdeal, v.isPrime⟩).subset fun P hP => ?_
    refine ⟨⟨P.asIdeal, P.isPrime, fun e => c0 x ?_⟩, Ideal.dvd_span_singleton.mpr hP, rfl⟩
    have : c x ∈ P.asIdeal := hP
    rwa [e] at this
  have f3Impl : Finite {P : PrimeSpectrum A | Nonempty (Node f P.asIdeal)} :=
    (t.finite_toSet.biUnion fun x _ => f2 x).subset (by
      rintro P ⟨q⟩
      obtain ⟨x, hx, h1, h2⟩ := key P q
      have := hcc x _ h1 h2
      rw [isLocalRingEqP f P.asIdeal q] at this
      exact Set.mem_iUnion₂.mpr ⟨x, hx, this⟩)
  exact Finite.of_surjective (fun s : Σ P : {P : PrimeSpectrum A | Nonempty (Node f P.asIdeal)},
    Node f P.1.asIdeal => (⟨s.1.1, s.2⟩ : Σ P : PrimeSpectrum A, Node f P.asIdeal))
    fun s => ⟨⟨⟨s.1, ⟨s.2⟩⟩, s.2⟩, rfl⟩

end Arithmetic.Parshin.SchemeSetting
