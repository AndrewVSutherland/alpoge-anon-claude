import P.MixedShimuraVarieties.MixedCaseAssembly.ContainsSpecialLinearNumberField

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ}
theorem rationalPointSmul (θ : A → κ → ℂ) (c₀ : κ) (a : A) : F.totalDegreeEqAeval θ c₀ a = (θ a c₀)⁻¹ • θ a := by
  ext c; simp [F.totalDegreeEqAeval, div_eq_inv_mul]
theorem existsImageSubmodule {𝒯 : Finset (Finset κ)} (hm : F.ModelInProof X θ 𝒯) (hd : F.MvPolynomialIsHomogeneousCondition_9 θ F.AlgebraicNumbersImpl X) {x : κ → ℂ} {c₀ : κ}
    (h1 : x c₀ = 1) (hT : ∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) (hr : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      Over F.AlgebraicNumbersImpl P → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) : ∃ q ∈ X, θ q c₀ ≠ 0 ∧ F.totalDegreeEqAeval θ c₀ q = x := by
  obtain ⟨q, hq, s, hs, e⟩ := hm.image x (fun h => by simp [h] at h1) hT fun k P hP h0 => by
    refine Submodule.span_induction (p := fun Q _ => eval x Q = 0) (fun Q h => hr k Q h.1 h.2.1 h.2.2) (map_zero _)
      (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [smul_eval, a, mul_zero]) (hd k P hP h0)
  have h2 : s * θ q c₀ = 1 := by rw [← h1, e]; rfl
  refine ⟨q, hq, right_ne_zero_of_mul_eq_one h2, ?_⟩
  rw [rationalPointSmul, e, (eq_inv_of_mul_eq_one_left h2)]
theorem overMemMvPolynomial {σ : Type} (K : Subfield ℂ) (T : Finset σ) : Over K (∏ i ∈ T, MvPolynomial.X i : MvPolynomial σ ℂ) :=
  specIff.2 ⟨∏ i ∈ T, MvPolynomial.X i, by simp⟩
theorem OverEvalCondition.evalIffFilter {x : ℕ → κ → ℂ} {ξ : κ → ℂ} (h : OverEvalCondition K 𝒰 x ξ) {P : MvPolynomial κ ℂ} (hP : Over K P) :
    eval ξ P ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), eval (x m) P ≠ 0 := by
  rw [Ne, h P hP]; exact Ultrafilter.eventually_not.symm
theorem existsEventuallyOfForall {𝒯 : Finset (Finset κ)} (hm : F.ModelInProof X θ 𝒯) (hd : F.MvPolynomialIsHomogeneousCondition_9 θ F.AlgebraicNumbersImpl X) (hK : F.AlgebraicNumbersImpl ≤ K) {p : ℕ → A}
    (hp : ∀ m, p m ∈ X) {c₀ : κ} {T : Finset κ} (hT : T ∈ 𝒯)
    (ev : ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 ∧ ∏ i ∈ T, θ (p m) i ≠ 0) {ξ : κ → ℂ}
    (h : OverEvalCondition K 𝒰 (fun m => F.totalDegreeEqAeval θ c₀ (p m)) ξ) : ∃ q ∈ X, θ q c₀ ≠ 0 ∧ F.totalDegreeEqAeval θ c₀ q = ξ := by
  refine existsImageSubmodule hm hd ?_ ⟨T, hT, ?_⟩ fun k P a b c => (h P fun m => hK (b m)).2 (Eventually.of_forall fun m => ?_)
  · have := (h (MvPolynomial.X c₀ - 1) (specIff.2 ⟨MvPolynomial.X c₀ - 1, by simp⟩)).2
      (ev.mono fun m y => by simp [F.totalDegreeEqAeval, y.1])
    simpa [sub_eq_zero] using this
  · have := (h.evalIffFilter (overMemMvPolynomial K T)).2 (ev.mono fun m y => by
      simp only [map_prod, eval_X, F.totalDegreeEqAeval]
      exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 y.2 i hi) y.1)
    simpa only [map_prod, eval_X] using this
  · simp only [rationalPointSmul, mvPolynomialIdentity_2 a, c _ (hp m), mul_zero]
theorem filterNeProd [Fintype κ] {𝒯 : Finset (Finset κ)} (hm : F.ModelInProof X θ 𝒯) (𝒰 : Ultrafilter ℕ) {p : ℕ → A} (hp : ∀ m, p m ∈ X) :
    ∃ c₀, ∃ T ∈ 𝒯, ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 ∧ ∏ i ∈ T, θ (p m) i ≠ 0 := by
  obtain ⟨c₀, -, h1⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun c m => θ (p m) c ≠ 0)
    Set.finite_univ).1 (Eventually.of_forall fun m => (Function.ne_iff.1 (hm.ne _ (hp m))).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨T, hT, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun T m => ∏ i ∈ T, θ (p m) i ≠ 0)
    𝒯.finite_toSet).1 (Eventually.of_forall fun m => hm.aevalIdentity_3 _ (hp m))
  exact ⟨c₀, T, hT, h1.and h2⟩
theorem evalIffFilter_2 {κ' : Type} {p : ℕ → A} {q : A} {c₀ : κ} (h : OverEvalCondition K 𝒰 (fun m => F.totalDegreeEqAeval θ c₀ (p m)) (F.totalDegreeEqAeval θ c₀ q))
    (h0 : θ q c₀ ≠ 0) {P : MvPolynomial κ' ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (o : Over K P) (π : κ' → κ)
    {t : κ' → ℂ} (ht : ∀ i, t i ∈ K) : eval (fun i => θ q (π i) * t i) P = 0 ↔
      ∀ᶠ m in (𝒰 : Filter ℕ), eval (fun i => θ (p m) (π i) * t i) P = 0 := by
  have e : ∀ a, θ a c₀ ≠ 0 → (eval (fun i => F.totalDegreeEqAeval θ c₀ a (π i) * t i) P = 0 ↔ eval (fun i => θ a (π i) * t i) P = 0) :=
    fun a ha => by
      have : (fun i => F.totalDegreeEqAeval θ c₀ a (π i) * t i) = (θ a c₀)⁻¹ • fun i => θ a (π i) * t i := by
        ext i; simp only [F.totalDegreeEqAeval, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, mvPolynomialIdentity_2 hP, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero ha))]
  have ev : ∀ᶠ m in (𝒰 : Filter ℕ), θ (p m) c₀ ≠ 0 :=
    ((h.evalIffFilter (overMvPolynomial K c₀)).1 (by simp [F.totalDegreeEqAeval, h0])).mono fun m y z => by simp [F.totalDegreeEqAeval, z] at y
  have := h.accCard (fun i => MvPolynomial.X (π i) * C (t i)) (fun i => (overMvPolynomial K _).mul (overMvPolynomial_2 (ht i))) P o
  simp only [map_mul, eval_X, eval_C] at this
  rw [← e q h0, this]
  exact eventually_congr (ev.mono fun m y => e _ y)
theorem evalIff_12 {𝓕 : Set (A → ℂ)} (hN : F.EmptyClosedUnionDimData X 𝓕) {T : Set (A → ℂ)} (hT : T ⊆ 𝓕) :
    ∃ s ⊆ T, s.Finite ∧ ∀ τ ∈ X, (∀ f ∈ s, f τ = 0) → ∀ f ∈ T, f τ = 0 := by
  obtain ⟨Y, ⟨s, hs, hf, rfl⟩, hm⟩ := hN.wf {Y | ∃ s ⊆ T, s.Finite ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩ (by rintro _ ⟨s, hs, -, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  refine ⟨s, hs, hf, fun τ h h' f hf' => ?_⟩
  have := hm (y := {τ ∈ X | ∀ f' ∈ insert f s, f' τ = 0}) ⟨_, Set.insert_subset hf' hs, hf.insert f, rfl⟩
    fun τ h => ⟨h.1, fun f' h' => h.2 f' (Or.inr h')⟩
  exact (this ⟨h, h'⟩).2 f (Or.inl rfl)
end

theorem hpHT (G : DomIntegralIdentityFinFaceData) (k : ConjData) (b : MvPolynomialSubringCondition_2) : ValuationConditionSubfieldCondition := by
  intro g r M c 𝒯 hg K 𝒰 p hK hQ hp
  obtain ⟨⟨finiteSet, hm⟩, hd⟩ := b.conjInProof_5 g r M c 𝒯 hg
  refine ⟨fun p' hp' => ?_, fun 𝔲 D => ⟨fun q hq c₀ h0 h => ⟨hq, fun f hf => ?_⟩, fun q h => ⟨?_, fun q' h' => h.detLogEqUniv h'⟩⟩⟩
  · obtain ⟨c₀, T, hT, ev⟩ := filterNeProd hm 𝒰 hp
    obtain ⟨tagInProof_10, T', hT', evalEqZero_5⟩ := filterNeProd hm 𝒰 hp'
    obtain ⟨ξ, hξ⟩ := (k.conjInProof_10 _ K 𝒰 (fun m => Sum.elim (F.totalDegreeEqAeval (co M) c₀ (p m)) (F.totalDegreeEqAeval (co M) tagInProof_10 (p' m))) hK).1
    obtain ⟨q, a1, a2, a3⟩ := existsEventuallyOfForall hm hd hQ hp hT ev (hξ.comp Sum.inl)
    obtain ⟨q', b1Impl, b2Impl, b3Impl⟩ := existsEventuallyOfForall hm hd hQ hp' hT' evalEqZero_5 (hξ.comp Sum.inr)
    refine ⟨q, a1, q', b1Impl, c₀, tagInProof_10, a2, b2Impl, ?_⟩
    rw [a3, b3Impl]
    convert hξ using 1
    ext (_ | _) <;> rfl
  · obtain ⟨e, P, h1, h2, rfl⟩ := ((b.conjInProof_4 g r M c 𝒯 hg 𝔲 D).2.1 K).1 hf
    simpa using evalIffFilter_2 h h0 h1 h2 id (t := fun _ => 1) fun _ => K.one_mem
  · obtain ⟨s, s1, s2, s3Impl⟩ := evalIff_12 (D.noeth G) (T := {f ∈ F.mvPolynomialIsHomogeneous_3 D.θ K | f q = 0})
      fun f hf => closedClosedSubset _ (Set.subset_univ _) hf.1
    exact ((eventually_all_finite s2).2 fun f hf => (h.2 f (s1 hf).1).1 (s1 hf).2).mono fun m y =>
      ⟨hp m, fun f hf h0 => s3Impl _ (hp m) y f ⟨hf, h0⟩⟩

theorem subfieldSubsetK (s : Finset ℂ) : ∃ (n : ℕ) (κ : Fin n → ℂ) (K : Subfield ℂ), AlgebraicIndependent ℚ κ ∧
    IsAlgClosed K ∧ Countable K ∧ (∀ j, κ j ∈ K) ∧ (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) ∧
    (s : Set ℂ) ⊆ K := by
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid ℚ ℂ).exists_isBasis (s : Set ℂ) (Set.subset_univ _)
  obtain ⟨h1, h2, h3⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hI
  have := (s.finite_toSet.subset h2).fintype
  let e := (Fintype.equivFin I).symm
  have hr : Set.range (fun j => (e j : ℂ)) = I := by
    rw [show (fun j => (e j : ℂ)) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ]; simp
  have hc : Countable (Subfield.closure I) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max I).trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  have hs : ∀ x ∈ Algebra.adjoin ℚ I, x ∈ Subfield.closure I := fun x hx =>
    Algebra.adjoin_induction (fun x h => Subfield.subset_closure h) (fun q => SubfieldClass.ratCast_mem _ q)
      (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hx
  refine ⟨_, fun j => e j, (algebraicClosure (Subfield.closure I) ℂ).toSubfield, h1.comp e e.injective,
    (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
    ((Algebraic.countable (Subfield.closure I) ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype,
    fun j => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, Subfield.subset_closure (e j).2⟩ : Subfield.closure I)),
    fun t ht => by rw [hr]; exact mem_algebraicClosure_iff.1 ht, fun t ht => mem_algebraicClosure_iff.2 ?_⟩
  obtain ⟨P, hP, h⟩ := h3 t ht
  let f : Algebra.adjoin ℚ I →+* Subfield.closure I := (Algebra.adjoin ℚ I).val.toRingHom.codRestrict _ fun x => hs x x.2
  have hf : Function.Injective f := fun a b e => Subtype.ext (congrArg Subtype.val e :)
  exact ⟨P.map f, (Polynomial.map_ne_zero_iff hf).2 hP, by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact h⟩

theorem clsCondition_2 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) (tendstoGtAtTop_22 : ValuationConditionSubfieldCondition) (em : IsAlgClosedAlgCondition) : ClsCondition := by
  intro cls st optionEquivLeftCoeff g
  refine PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (b.extInProof_13 g) (PrimesPminLogPminData.depGt (b.conjInProof_8 g) (PrimesPminLogPminData.depGt (b.conjInProof_13 g) (PrimesPminLogPminData.depGt (em g) (optionEquivLeftCoeff g))))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, mu, al, em, core⟩ r 𝔲 D V hV hc
  by_contra hinf
  have hs : D.Spec := (al r 𝔲 D).1
  obtain ⟨s, starLeSum⟩ := ((G.f.subgroupInProof_21 _ _ (detEqUniv g r) D.θ).1 V hV.1).1
  obtain ⟨n, κ, K, k1Impl, k2Impl, k3, k4, k5, k6⟩ := subfieldSubsetK s
  have cVImpl : F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 D.θ K) V := closedInProof (Subfield.closure_le.2 k6) starLeSum
  have VX : V ⊆ detEqUniv g r := by obtain ⟨T, -, rfl⟩ := cVImpl; exact fun _ h => h.1
  have BinaryPolynomialImpl := G.f.binaryPolynomial _ _ _ D.θ D.𝒯 D.model
  have fderivGt := b.conjInProof_4 g r M c 𝒯 hg
  have sub : ∀ T ∈ detEqUniv g r, F.Subvariety (detEqUniv g r) D.isHomogeneousIdentity (D.detLog K T) := fun T hT => (BinaryPolynomialImpl.2 (fderivGt 𝔲 D).1 K k2Impl T hT).1
  let W := Set.Infinite.natEmbedding _ hinf
  have opt : ∀ m, ∀ T ∈ V, (W m).1 ⊆ D.detLog K T → D.aevalIdentitySubfield (D.detLog K T) ≤ D.aevalIdentitySubfield (W m).1 → (W m).1 = D.detLog K T :=
    fun m T hT h1 h2 => by
      by_contra hNeInProof
      exact absurd ((W m).2.2.2 _ (sub T (VX hT)) (h1.ssubset_of_ne hNeInProof) (detLogIdentity cVImpl hT)) (not_lt.2 h2)
  choose p p1 p2 using fun m => BinaryPolynomialImpl.1 (W m).1 K (W m).2.1 (Set.countable_coe_iff.1 k3)
  have pV : ∀ m, p m ∈ V := fun m => (W m).2.2.1 (p1 m)
  have hp : ∀ m, p m ∈ detEqUniv g r := fun m => VX (pV m)
  have eW : ∀ m, (W m).1 = D.detLog K (p m) := fun m => opt m _ (pV m) (p2 m) (by
    have e1 : D.aevalIdentitySubfield (W m).1 = D.zilberPinkConjectureEqToL (D.aevalIdentity_2 (p m)) - D.zilberPinkConjectureEqToL (W m).1 :=
      ((G.f.subIff_5 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs).2.1 K k2Impl _ (hp m)).2 _ (p1 m) (p2 m)
    have e2 : D.zilberPinkConjectureEqToL (W m).1 ≤ D.zilberPinkConjectureEqToL (D.detLog K (p m)) := D.submoduleMatrixNoethLe G (p2 m)
    rw [e1, distLeAdd.dimIdentity_4 G hs K (hp m)]
    omega)
  have pl := tendstoGtAtTop_22 g r M c 𝒯 hg K (hyperfilter ℕ) p k3 (algebraicClosureLeMvPolynomial K) hp
  obtain ⟨q₀, hq₀, hSubfield_10, -, c₀, hLevelLamEqMulNonneg, n0, -, hPInProof_7⟩ := pl.1 p hp
  have iterateInProof : OverEvalCondition K (hyperfilter ℕ) (fun m => F.totalDegreeEqAeval (co M) c₀ (p m)) (F.totalDegreeEqAeval (co M) c₀ q₀) := hPInProof_7.comp Sum.inl
  have hIterateIdentity_2 := ((pl.2 𝔲 D).1 q₀ hq₀ c₀ n0 iterateInProof).zModIff cVImpl (Eventually.of_forall pV)
  let φ : subalgebraInProof_3 r ℚ →ₗ[ℚ] subalgebraInProof_3 (r + n) ℚ :=
    { toFun := fun S => (finrankStrictBound r n)ᵀ * S * finrankStrictBound r n
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by simp }
  have hu : ∀ S', S' ∈ 𝔲.map φ ↔ ∃ S ∈ 𝔲, S' = (finrankStrictBound r n)ᵀ * S * finrankStrictBound r n := fun S' =>
    ⟨fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩, fun ⟨S, a, e⟩ => ⟨S, a, e.symm⟩⟩
  obtain ⟨𝔮, T₀, a1, a2, a3, a4Impl⟩ := (st _ _ _ _ _ hc D.symm).2.2.2 n _ hu
  obtain ⟨D'⟩ := mu (r + n) _ (isSymmInProof_9 l a2 a1.2.1)
  obtain ⟨γ, hγ, aMembership⟩ := a4Impl q₀ ⟨hIterateIdentity_2, hq₀⟩
  have hq := arithmeticActionMembership G l (baseVarInProof_2 l hγ) hq₀
  obtain ⟨t, t0, etaleLam⟩ := (((b.extInProof_2 g r M c 𝒯 hg).mem γ).1 hγ).2 q₀ hq₀
  generalize arithmeticActionImpl γ.1 q₀ = q at aMembership hq etaleLam
  have n1 : co M q c₀ ≠ 0 := by rw [etaleLam]; exact mul_ne_zero t0 n0
  have erImpl : F.totalDegreeEqAeval (co M) c₀ q₀ = F.totalDegreeEqAeval (co M) c₀ q := by
    ext i; simp only [F.totalDegreeEqAeval, etaleLam, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  rw [erImpl] at iterateInProof
  have lim := (pl.2 𝔲 D).1 q hq c₀ n1 iterateInProof
  have hw : ∀ (k : ℕ) j, ∃ w, ex (w / 2) = κ j + k := fun k j => by
    have h0 : κ j + k ≠ 0 := fun h => k1Impl.transcendental j (by
      rw [eq_neg_of_add_eq_zero_left h]; exact (isAlgebraic_nat k).neg)
    refine ⟨Complex.log (κ j + k) / (Real.pi * I), ?_⟩
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [ex, ← Complex.exp_log h0, Complex.exp_log h0]
    convert Complex.exp_log h0 using 2
    field_simp
  choose w hw using hw
  obtain ⟨e1, e2⟩ := em r 𝔲 D n _ D' κ hu k1Impl K w k2Impl k4 k5 hw
  obtain ⟨k, hk⟩ := (e2 q hq).2
  obtain ⟨π, τ, finiteIndexInProof_31, hMapRingHomIdentity_2⟩ := e1 k
  have lim' : D'.subfieldInProof_3 F.AlgebraicNumbersImpl (hyperfilter ℕ) (fun m => supIdentity (p m) (w k)) (supIdentity q (w k)) := ⟨(hMapRingHomIdentity_2 q hq).1, fun f hf => by
    obtain ⟨e, P, h1, h2, rfl⟩ := ((b.conjInProof_4 g (r + n) M c 𝒯 hg _ D').2.1 F.AlgebraicNumbersImpl).1 hf
    have x := evalIffFilter_2 iterateInProof n1 h1 (fun m => algebraicClosureLeMvPolynomial K (h2 m)) π finiteIndexInProof_31
    simp only [funext (hMapRingHomIdentity_2 q hq).2, fun m => funext (hMapRingHomIdentity_2 _ (hp m)).2]
    exact x⟩
  have cS := distLeAdd.closedAlgebraicNumbers G (al _ _ D').1 (⟨𝔮, T₀, a1, a2, rfl⟩ : D'.subMembershipSubalgebra _)
  have key := core _ _ D' _ _ _ (fun m => (hMapRingHomIdentity_2 _ (hp m)).1) lim'
    ((st _ _ _ _ _ a3 D'.symm).1 _ (detLogIdentity cS (xMembership _ (a1.submoduleSubmoduleIff.2 (aMembership _)))))
  have comapInProof : ∀ T ∈ detEqUniv g r, D.zilberPinkConjectureEqToL (D.detLog K T) = finrankLeMinpoly K (D.θ T) := fun T hT => (((fderivGt 𝔲 D).2.1 K).2.2 T hT).2.2.1 k2Impl
  have fin : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (W m).1 = D.detLog K q := by
    filter_upwards [key, ((pl.2 𝔲 D).2 q lim).1] with m x y
    refine opt m q (lim.zModIff cVImpl (Eventually.of_forall pV)) (by rw [eW]; exact detLogIdentity (xMemDetLog _ _ _ _) y) ?_
    rw [detLogEqMinpolyIdentity G l (al _ _ D') (hMapRingHomIdentity_2 q hq).1, detLogEqMinpolyIdentity G l (al _ _ D') (hMapRingHomIdentity_2 _ (hp m)).1] at x
    obtain ⟨y1Impl, -⟩ := (e2 q hq).1 k
    obtain ⟨y2, hRLeY⟩ := (e2 _ (hp m)).1 k
    have maxInProof := distLeAdd.aevalIdentityEqMinpolyIdentity l (al r 𝔲 D) hq
    have ofRealInv := distLeAdd.aevalIdentityEqMinpolyIdentity l (al r 𝔲 D) (hp m)
    rw [eW, distLeAdd.dimIdentity_4 G hs K hq, distLeAdd.dimIdentity_4 G hs K (hp m), comapInProof q hq, comapInProof _ (hp m)]
    omega
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm m' hm' => ?_) fin
  exact W.injective (Subtype.ext (hm.trans hm'.symm))
end OptimalSubvarieties
