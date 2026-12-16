module
public import Mathlib

@[expose] public section

open NumberField

namespace ZeroFreeHalfPlane.Field

variable {L : Type*} [Field L] [NumberField L] (P : ℕ) [hP : Fact P.Prime]

theorem ringHomKer_2 (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    (RingHom.ker ι).IsMaximal ∧ (RingHom.ker ι).LiesOver (Ideal.span {(P : ℤ)}) := by
  have hRingHomEqBy_10 : ((P : ℤ) : 𝓞 L) ∈ RingHom.ker ι := by
    rw [RingHom.mem_ker, map_intCast, CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod P)) P]
  have hNeInProof : RingHom.ker ι ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hRingHomEqBy_10
    exact hP.out.ne_zero (by exact_mod_cast hRingHomEqBy_10)
  refine ⟨(RingHom.ker_isPrime ι).isMaximal hNeInProof, ⟨?_⟩⟩
  ext m
  rw [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, eq_intCast, map_intCast,
    CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod P)) P, Ideal.mem_span_singleton]

theorem ringHomIdentity_3 (𝔓 : Ideal (𝓞 L)) [𝔓.IsMaximal] (hIdealMembership : (P : 𝓞 L) ∈ 𝔓) :
    ∃ ι : 𝓞 L →+* AlgebraicClosure (ZMod P), RingHom.ker ι = 𝔓 := by
  let := Ideal.Quotient.field 𝔓
  have : CharP (𝓞 L ⧸ 𝔓) P := (CharP.charP_iff_prime_eq_zero hP.out).2 <| by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]; exact hIdealMembership
  let := ZMod.algebra (𝓞 L ⧸ 𝔓) P
  have hNeInProof : 𝔓 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hIdealMembership
    exact hP.out.ne_zero (by exact_mod_cast hIdealMembership)
  have := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 hNeInProof
  have : Module.Finite (ZMod P) (𝓞 L ⧸ 𝔓) := Module.Finite.of_finite
  let g := IsAlgClosed.lift (M := AlgebraicClosure (ZMod P)) (R := ZMod P) (S := 𝓞 L ⧸ 𝔓)
  refine ⟨(g : 𝓞 L ⧸ 𝔓 →+* AlgebraicClosure (ZMod P)).comp (Ideal.Quotient.mk 𝔓), ?_⟩
  rw [RingHom.ker_comp_of_injective _ (g : 𝓞 L ⧸ 𝔓 →+* AlgebraicClosure (ZMod P)).injective,
    Ideal.mk_ker]

private lemma cardEqRingHom (ι₀ : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    Nat.card (𝓞 L ⧸ RingHom.ker ι₀) = P ^ (RingHom.ker ι₀).inertiaDeg ℤ := by
  have := (ringHomKer_2 P ι₀).2
  have : (RingHom.ker ι₀).IsPrime := RingHom.ker_isPrime ι₀
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← Ideal.natAbs_pow_inertiaDeg (P : ℤ),
    Int.natAbs_natCast]

private lemma ringHomLeD (ι₀ : 𝓞 L →+* AlgebraicClosure (ZMod P)) {d : ℕ} (hd : d ≠ 0)
    (h : ∀ x, ι₀ x ^ P ^ d = ι₀ x) : (RingHom.ker ι₀).inertiaDeg ℤ ≤ d := by
  classical
  have hP1 : 1 < P := hP.out.one_lt
  let q : Polynomial (AlgebraicClosure (ZMod P)) := Polynomial.X ^ P ^ d - Polynomial.X
  have hq0Impl : q ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hd hP1
  have hsub : (ι₀.range : Set (AlgebraicClosure (ZMod P))) ⊆ (q.roots.toFinset : Set _) := by
    rintro _ ⟨x, rfl⟩
    simp [q, Polynomial.mem_roots hq0Impl, h x]
  have hcard : Nat.card ι₀.range ≤ P ^ d := by
    rw [← FiniteField.X_pow_card_pow_sub_X_natDegree_eq (AlgebraicClosure (ZMod P)) hd hP1]
    change Nat.card (ι₀.range : Set (AlgebraicClosure (ZMod P))) ≤ _
    calc Nat.card (ι₀.range : Set (AlgebraicClosure (ZMod P)))
        ≤ Nat.card (q.roots.toFinset : Set (AlgebraicClosure (ZMod P))) :=
          Nat.card_mono (Finset.finite_toSet _) hsub
      _ = q.roots.toFinset.card := Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset _)
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
  rw [← Nat.card_congr (RingHom.quotientKerEquivRange ι₀).toEquiv, cardEqRingHom] at hcard
  exact (Nat.pow_le_pow_iff_right hP1).1 hcard

theorem injectiveGtIterateFrobenius (ι₀ : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    Function.Injective (fun i : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) =>
      (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι₀) := by
  have key : ∀ a b : ℕ, a < b → b < (RingHom.ker ι₀).inertiaDeg ℤ →
      (iterateFrobenius (AlgebraicClosure (ZMod P)) P a).comp ι₀ =
        (iterateFrobenius (AlgebraicClosure (ZMod P)) P b).comp ι₀ → False := by
    intro a b hab hb heq
    have h : ∀ x, ι₀ x ^ P ^ (b - a) = ι₀ x := fun x => by
      have hx := RingHom.congr_fun heq x
      simp only [RingHom.comp_apply, iterateFrobenius_def] at hx
      apply (iterateFrobenius (AlgebraicClosure (ZMod P)) P a).injective
      rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add,
        Nat.sub_add_cancel hab.le, hx]
    have := ringHomLeD P ι₀ (Nat.sub_ne_zero_of_lt hab) h
    omega
  intro i j hij
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · exact (key _ _ h j.2 hij).elim
  · exact Fin.ext h
  · exact (key _ _ h i.2 hij.symm).elim

theorem algebraicClosureEqRange (ι₀ : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} =
      Set.range (fun i : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) =>
        (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι₀) := by
  set 𝔓 := RingHom.ker ι₀
  have : 𝔓.IsMaximal := (ringHomKer_2 P ι₀).1
  let := Ideal.Quotient.field 𝔓
  have hMvPolynomialIdentity_4 : (P : 𝓞 L) ∈ 𝔓 := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have : CharP (𝓞 L ⧸ 𝔓) P := (CharP.charP_iff_prime_eq_zero hP.out).2 <| by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]; exact hMvPolynomialIdentity_4
  let := ZMod.algebra (𝓞 L ⧸ 𝔓) P
  have : Finite (𝓞 L ⧸ 𝔓) := Nat.finite_of_card_ne_zero <| by
    rw [cardEqRingHom]; exact pow_ne_zero _ hP.out.ne_zero
  have : Module.Finite (ZMod P) (𝓞 L ⧸ 𝔓) := Module.Finite.of_finite
  have hrank : Module.finrank (ZMod P) (𝓞 L ⧸ 𝔓) = 𝔓.inertiaDeg ℤ := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod P) (V := 𝓞 L ⧸ 𝔓)
    rw [cardEqRingHom, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hP.out.two_le h).symm
  let φ : {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = 𝔓} →
      (𝓞 L ⧸ 𝔓) →ₐ[ZMod P] AlgebraicClosure (ZMod P) := fun ι =>
    { Ideal.Quotient.lift 𝔓 ι.1 (fun a ha => by rw [← RingHom.mem_ker, ι.2]; exact ha) with
      commutes' := fun r => RingHom.congr_fun
        (Subsingleton.elim ((Ideal.Quotient.lift 𝔓 ι.1 (fun a ha => by
          rw [← RingHom.mem_ker, ι.2]; exact ha)).comp (algebraMap (ZMod P) (𝓞 L ⧸ 𝔓)))
          (algebraMap (ZMod P) (AlgebraicClosure (ZMod P)))) r }
  have hφ : Function.Injective φ := by
    intro ι ι' h
    apply Subtype.ext
    ext x
    exact congrArg (· (Ideal.Quotient.mk 𝔓 x)) h
  have hsub : Set.range (fun i : Fin (𝔓.inertiaDeg ℤ) =>
      (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).comp ι₀) ⊆
        {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = 𝔓} := by
    rintro _ ⟨i, rfl⟩
    exact RingHom.ker_comp_of_injective ι₀
      (iterateFrobenius (AlgebraicClosure (ZMod P)) P i).injective
  have hfin : Finite {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = 𝔓} :=
    Finite.of_injective φ hφ
  symm
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
  rw [Set.ncard_range_of_injective (injectiveGtIterateFrobenius P ι₀), Nat.card_fin,
    ← Nat.card_coe_set_eq, ← hrank]
  exact (Nat.card_le_card_of_injective φ hφ).trans (card_algHom_le_finrank _ _ _)

private lemma cardEqInertiaDeg_3 (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] [𝔓.LiesOver (Ideal.span {(P : ℤ)})] :
    Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = 𝔓} = 𝔓.inertiaDeg ℤ := by
  have hMvPolynomialIdentity_4 : ((P : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h : (P : ℤ) ∈ 𝔓.under ℤ := by
      rw [← Ideal.over_def 𝔓 (Ideal.span {(P : ℤ)})]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using h
  have hNeInProof : 𝔓 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hMvPolynomialIdentity_4
    exact hP.out.ne_zero (by exact_mod_cast hMvPolynomialIdentity_4)
  have : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hNeInProof
  obtain ⟨ι₀, rfl⟩ := ringHomIdentity_3 P 𝔓 (by exact_mod_cast hMvPolynomialIdentity_4)
  change Nat.card {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) | RingHom.ker ι = RingHom.ker ι₀} = _
  rw [algebraicClosureEqRange, Nat.card_range_of_injective (injectiveGtIterateFrobenius P ι₀),
    Nat.card_fin]

theorem cardEqFinrank_2 (hdisc : ¬ (P : ℤ) ∣ discr L) :
    Nat.card (𝓞 L →+* AlgebraicClosure (ZMod P)) = Module.finrank ℚ L := by
  have hp : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hP.out
  have hunr := (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) hp).1 hdisc
  let g : (𝓞 L →+* AlgebraicClosure (ZMod P)) → (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) :=
    fun ι => ⟨RingHom.ker ι, RingHom.ker_isPrime ι, (ringHomKer_2 P ι).2⟩
  have : Fintype ((Ideal.span {(P : ℤ)}).primesOver (𝓞 L)) := Fintype.ofFinite _
  have hSLeUniv : ∀ q, {ι // g ι = q} ≃
      {ι : 𝓞 L →+* AlgebraicClosure (ZMod P) // RingHom.ker ι = q.1} :=
    fun q => Equiv.subtypeEquivRight fun ι => Subtype.ext_iff
  have : ∀ q, Finite {ι // g ι = q} := fun q => by
    have : q.1.IsPrime := q.2.1
    have : q.1.LiesOver (Ideal.span {(P : ℤ)}) := q.2.2
    refine Nat.finite_of_card_ne_zero ?_
    rw [Nat.card_congr (hSLeUniv q), cardEqInertiaDeg_3]
    exact (Ideal.inertiaDeg_pos q.1 ℤ).ne'
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma, ← NumberField.RingOfIntegers.rank,
    ← Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(P : ℤ)}) (𝓞 L)]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : q.1.IsPrime := q.2.1
  have : q.1.LiesOver (Ideal.span {(P : ℤ)}) := q.2.2
  have : Algebra.IsUnramifiedAt ℤ q.1 := hunr q.1 inferInstance <| by
    have h : (P : ℤ) ∈ q.1.under ℤ := by
      rw [← Ideal.over_def q.1 (Ideal.span {(P : ℤ)})]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using h
  rw [Ideal.ramificationIdx_eq_one q.1 ℤ, one_mul, ← cardEqInertiaDeg_3 P q.1]
  exact Nat.card_congr (hSLeUniv q)

theorem linearIndependentGt_2 (hdisc : ¬ (P : ℤ) ∣ discr L) {κ : Type*} (ω : Module.Basis κ ℤ (𝓞 L)) :
    LinearIndependent (AlgebraicClosure (ZMod P))
      (fun ι : 𝓞 L →+* AlgebraicClosure (ZMod P) => fun j => ι (ω j)) := by
  have h1 : LinearIndependent (AlgebraicClosure (ZMod P))
      (fun ι : 𝓞 L →+* AlgebraicClosure (ZMod P) => (ι : 𝓞 L → AlgebraicClosure (ZMod P))) :=
    (linearIndependent_monoidHom (𝓞 L) (AlgebraicClosure (ZMod P))).comp
      (fun ι : 𝓞 L →+* AlgebraicClosure (ZMod P) => (ι : 𝓞 L →* AlgebraicClosure (ZMod P)))
      (fun a b h => RingHom.ext fun x => DFunLike.congr_fun h x)
  let T : (κ → AlgebraicClosure (ZMod P)) →ₗ[AlgebraicClosure (ZMod P)]
      (𝓞 L → AlgebraicClosure (ZMod P)) :=
    { toFun := fun v x => (ω.repr x).sum fun j c => (c : AlgebraicClosure (ZMod P)) * v j
      map_add' := fun v w => by ext x; simp [Finsupp.sum_add, mul_add]
      map_smul' := fun a v => by ext x; simp [Finsupp.mul_sum, mul_left_comm] }
  refine LinearIndependent.of_comp T ?_
  convert h1 with ι
  ext x
  conv_rhs => rw [← ω.linearCombination_repr x]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, T]

omit hP in
private lemma cardEqP_3 : Nat.card (ℤ ⧸ Ideal.span {(P : ℤ)}) = P := by
  rw [Nat.card_congr (Int.quotientSpanNatEquivZMod P).toEquiv, Nat.card_zmod]

theorem powIffIsArithFrobAt (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) (σ : Gal(L/ℚ)) :
    (∀ x : 𝓞 L, ι (σ • x) = ι x ^ P) ↔ IsArithFrobAt ℤ σ (RingHom.ker ι) := by
  have h := (ringHomKer_2 P ι).2
  have hc : Nat.card (ℤ ⧸ (RingHom.ker ι).under ℤ) = P := by
    rw [← h.over, cardEqP_3]
  simp only [IsArithFrobAt, AlgHom.IsArithFrobAt, hc, RingHom.mem_ker, map_sub, map_pow,
    MulSemiringAction.toAlgHom_apply, sub_eq_zero]

theorem powIdentity_36 [IsGalois ℚ L] (hdisc : ¬ (P : ℤ) ∣ discr L)
    (ι : 𝓞 L →+* AlgebraicClosure (ZMod P)) :
    ∃! σ : Gal(L/ℚ), ∀ x : 𝓞 L, ι (σ • x) = ι x ^ P := by
  have hp : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hP.out
  have : (RingHom.ker ι).IsPrime := RingHom.ker_isPrime ι
  have : Finite (𝓞 L ⧸ RingHom.ker ι) := Nat.finite_of_card_ne_zero <| by
    rw [cardEqRingHom]; exact pow_ne_zero _ hP.out.ne_zero
  have hmem : ((P : ℤ) : 𝓞 L) ∈ RingHom.ker ι := by
    rw [RingHom.mem_ker, map_intCast, CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod P)) P]
  have : Algebra.IsUnramifiedAt ℤ (RingHom.ker ι) :=
    (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) hp).1 hdisc _ inferInstance hmem
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) (RingHom.ker ι)
  refine ⟨σ, (powIffIsArithFrobAt P ι σ).2 hσ, fun τ hτ => ?_⟩
  have hQ : (RingHom.ker ι).primeCompl ≤ nonZeroDivisors (𝓞 L) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero fun h => hx (h ▸ (RingHom.ker ι).zero_mem)
  have heq := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt ((powIffIsArithFrobAt P ι τ).1 hτ) hσ hQ
  have := IsGaloisGroup.faithful (G := Gal(L/ℚ)) (A := ℤ) (B := 𝓞 L)
  exact eq_of_smul_eq_smul fun x => by simpa using DFunLike.congr_fun heq x

theorem surjectiveEqIdeal (hdisc : ¬ (P : ℤ) ∣ discr L) (𝔓 : Ideal (𝓞 L)) [𝔓.IsMaximal]
    [𝔓.LiesOver (Ideal.span {(P : ℤ)})] (hf : 𝔓.inertiaDeg ℤ = 1) (n : ℕ) :
    Function.Surjective (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n)) ∧
      RingHom.ker (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n)) = Ideal.span {(P : ℤ) ^ n} := by
  classical
  have hp : Prime (P : ℤ) := Nat.prime_iff_prime_int.mp hP.out
  have hspanImpl : Ideal.span {(P : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hP.out.ne_zero
  have hMvPolynomialIdentity_4 : ((P : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h : (P : ℤ) ∈ 𝔓.under ℤ := by
      rw [← Ideal.over_def 𝔓 (Ideal.span {(P : ℤ)})]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using h
  have hNeInProof : 𝔓 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hMvPolynomialIdentity_4
    exact hP.out.ne_zero (by exact_mod_cast hMvPolynomialIdentity_4)
  have : Algebra.IsUnramifiedAt ℤ 𝔓 :=
    (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) hp).1 hdisc 𝔓 inferInstance hMvPolynomialIdentity_4
  have he : (Ideal.span {(P : ℤ)}).ramificationIdx' 𝔓 = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ 𝔓 hspanImpl, Ideal.ramificationIdx_eq_one 𝔓 ℤ]
  have hvImpl : Irreducible (Ideal.span {(P : ℤ)}) :=
    (Ideal.prime_of_isPrime hspanImpl ((Ideal.span_singleton_prime hp.ne_zero).2 hp)).irreducible
  have hw : Irreducible 𝔓 := (Ideal.prime_of_isPrime hNeInProof inferInstance).irreducible
  have hmem : ∀ m : ℤ, (m : 𝓞 L) ∈ 𝔓 ^ n ↔ (P : ℤ) ^ n ∣ m := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    have hI : Ideal.span {m} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have key := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul hI hvImpl hw hNeInProof
    rw [he, Nat.cast_one, one_mul, Ideal.map_span, Set.image_singleton, eq_intCast] at key
    rw [← Ideal.dvd_span_singleton, pow_dvd_iff_le_emultiplicity, key,
      ← pow_dvd_iff_le_emultiplicity, Ideal.span_singleton_pow, Ideal.dvd_span_singleton,
      Ideal.mem_span_singleton]
  have hkerImpl : RingHom.ker (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n)) = Ideal.span {(P : ℤ) ^ n} := by
    ext m
    rw [RingHom.mem_ker, eq_intCast, ← map_intCast (Ideal.Quotient.mk (𝔓 ^ n)),
      Ideal.Quotient.eq_zero_iff_mem, hmem, Ideal.mem_span_singleton]
  refine ⟨?_, hkerImpl⟩
  have hcard : Nat.card (𝓞 L ⧸ 𝔓 ^ n) = P ^ n := by
    have := Ideal.natAbs_pow_inertiaDeg (P : ℤ) 𝔓
    rw [hf, pow_one, Int.natAbs_natCast] at this
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow, ← this]
  have hcardImpl : Nat.card (ℤ ⧸ RingHom.ker (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n))) = P ^ n := by
    rw [hkerImpl, ← Nat.cast_pow, Nat.card_congr (Int.quotientSpanNatEquivZMod (P ^ n)).toEquiv,
      Nat.card_zmod]
  have : Finite (𝓞 L ⧸ 𝔓 ^ n) := Nat.finite_of_card_ne_zero <| by
    rw [hcard]; exact pow_ne_zero _ hP.out.ne_zero
  have hbij := (RingHom.kerLift_injective (algebraMap ℤ (𝓞 L ⧸ 𝔓 ^ n))).bijective_of_nat_card_le
    (by rw [hcard, hcardImpl])
  intro y
  obtain ⟨x, rfl⟩ := hbij.2 y
  obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨m, (RingHom.kerLift_mk _ m).symm⟩

end ZeroFreeHalfPlane.Field
