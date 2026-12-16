import P.AbcPolynomialMethod.FieldCountingCorollaries.CountingFieldsCondition
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.FieldTheory.Finite.Basic

section

noncomputable section
namespace ExplicitBounds.CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.NumberFieldIsGaloisCondition_41
open CountingFields Equiv Finset

universe u

theorem powIdentity_1081 {α β : Type*} (c : Perm α) (f : α → β) (hf : ∀ x, f (c x) = f x) (n : ℕ)
    (x : α) :
    f ((c ^ n) x) = f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, hf, ih]

theorem univLeSupport {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (c : Perm α)
    (hc : c.IsCycle) (f : α → β) (hf : ∀ x, f (c x) = f x) :
    #(univ.image f) ≤ #(c.supportᶜ.image f) + 1 := by
  obtain ⟨x₀, hx₀⟩ := hc.nonempty_support
  calc #(univ.image f) ≤ #(insert (f x₀) (c.supportᶜ.image f)) := by
        apply card_le_card
        intro b hb
        obtain ⟨x, -, rfl⟩ := mem_image.mp hb
        by_cases hx : x ∈ c.support
        · obtain ⟨n, rfl⟩ := (hc.sameCycle (Perm.mem_support.mp hx₀)
              (Perm.mem_support.mp hx)).exists_nat_pow_eq
          exact mem_insert.mpr (Or.inl (powIdentity_1081 c f hf n x₀))
        · exact mem_insert_of_mem (mem_image_of_mem f (mem_compl.mpr hx))
    _ ≤ _ := card_insert_le _ _

theorem cycleTypeEqSupport {α : Type*} [Fintype α] [DecidableEq α] {c : Perm α} (hc : c.IsCycle) :
    (c.cycleType.map (· - 1)).sum = #c.support - 1 := by
  simp [hc.cycleType]

theorem cycleTypeLeCard {α β : Type u} [Fintype α] [DecidableEq α] [DecidableEq β]
    (σ : Perm α) (f : α → β) (hf : ∀ x, f (σ x) = f x) :
    (σ.cycleType.map (· - 1)).sum + #(univ.image f) ≤ Fintype.card α := by
  induction σ using Perm.cycle_induction_on generalizing β with
  | base_one => simpa using card_image_le (s := (univ : Finset α)) (f := f)
  | base_cycles c hc =>
    have h1 := univLeSupport c hc f hf
    have h2 := card_image_le (s := c.supportᶜ) (f := f)
    have h3 := hc.two_le_card_support
    rw [card_compl] at h2
    rw [cycleTypeEqSupport hc]
    have h4 := card_le_univ c.support
    omega
  | induction_disjoint c τ hd hc _ hτ =>
    have hcx : ∀ x, x ∈ c.support → τ x = x := fun x hx =>
      (hd x).resolve_left (Perm.mem_support.mp hx)
    have hfc : ∀ x, f (c x) = f x := by
      intro x
      by_cases hx : x ∈ c.support
      · have := hf x
        rwa [Perm.mul_apply, hcx x hx] at this
      · rw [Perm.notMem_support.mp hx]
    let f' : α → β ⊕ α := fun x => if x ∈ c.support then Sum.inr x else Sum.inl (f x)
    have hCardLeG : ∀ x, x ∉ c.support → τ x ∉ c.support := by
      intro x hx hInlEqBy
      have h := hcx _ hInlEqBy
      rw [τ.injective h] at hInlEqBy
      exact hx hInlEqBy
    have hf' : ∀ x, f' (τ x) = f' x := by
      intro x
      by_cases hx : x ∈ c.support
      · rw [hcx x hx]
      · have hInlEqBy := hCardLeG x hx
        simp only [f', if_neg hx, if_neg hInlEqBy]
        have := hf x
        rw [Perm.mul_apply, Perm.notMem_support.mp hInlEqBy] at this
        rw [this]
    have hihImpl := hτ f' hf'
    have hsub : (c.supportᶜ.image f).disjSum c.support ⊆ univ.image f' := by
      intro y hy
      rcases mem_disjSum.mp hy with ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
        exact mem_image.mpr ⟨x, mem_univ _, by simp only [f', if_neg (mem_compl.mp hx)]⟩
      · exact mem_image.mpr ⟨a, mem_univ _, by simp only [f', if_pos ha]⟩
    have h5 := card_le_card hsub
    rw [card_disjSum] at h5
    have h1 := univLeSupport c hc f hfc
    have h3 := hc.two_le_card_support
    rw [hd.cycleType_mul, Multiset.map_add, Multiset.sum_add, cycleTypeEqSupport hc]
    omega

section FieldOfModuli
open NumberField IsDedekindDomain Polynomial

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

def mvPolynomialValuation (w : HeightOneSpectrum (𝓞 L)) (τ : K →ₐ[ℚ] L) : 𝓞 K →+* 𝓞 L ⧸ w.asIdeal :=
  (Ideal.Quotient.mk w.asIdeal).comp (RingOfIntegers.mapRingHom τ.toRingHom)

theorem idealIdentity_145 (w : HeightOneSpectrum (𝓞 L)) (τ : K →ₐ[ℚ] L) (x : 𝓞 K) :
    mvPolynomialValuation w τ x = Ideal.Quotient.mk w.asIdeal (RingOfIntegers.mapRingHom τ.toRingHom x) := rfl

theorem algEquivIdentity_2 {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[ℚ] L} (hσ : ValuationCondition_9 w σ)
    (τ : K →ₐ[ℚ] L) : mvPolynomialValuation w (AlgEquiv.arrowCongr AlgEquiv.refl σ τ) = mvPolynomialValuation w τ := by
  ext x
  rw [idealIdentity_145, idealIdentity_145, Ideal.Quotient.eq,
    ← HeightOneSpectrum.intValuation_lt_one_iff_mem,
    ← HeightOneSpectrum.valuation_of_algebraMap (K := L)]
  convert hσ (RingOfIntegers.mapRingHom τ.toRingHom x) using 2
  first
  | rfl
  | (rw [RingOfIntegers.coe_eq_algebraMap, map_sub];
      simp [AlgEquiv.arrowCongr, RingOfIntegers.coe_eq_algebraMap])

theorem idealIdentity_47 [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L)) {p : ℕ} (hp : p.Prime)
    (hAevalEqPow : (p : 𝓞 L) ∈ w.asIdeal) : ∃ g : L ≃ₐ[ℚ] L, ∀ y z : 𝓞 L, (z : L) = g (y : L) →
      Ideal.Quotient.mk w.asIdeal z = Ideal.Quotient.mk w.asIdeal y ^ p := by
  letI := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  haveI := Algebra.isInvariant_of_isGalois ℤ ℚ L (𝓞 L)
  haveI := w.isPrime
  haveI := w.isMaximal
  haveI : Finite (𝓞 L ⧸ w.asIdeal) := by
    first
    | infer_instance
    | exact Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) w.asIdeal
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hw : w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    refine (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under_def, Ideal.mem_comap,
        map_natCast]
    exact hAevalEqPow
  have hcard : Nat.card (ℤ ⧸ w.asIdeal.under ℤ) = p := by
    rw [hw, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  refine ⟨g, fun y z hz => ?_⟩
  have h := hg y
  rw [hcard] at h
  rw [← map_pow, Ideal.Quotient.eq]
  convert h using 2
  apply RingOfIntegers.ext
  rw [hz]
  exact (algebraMap_galRestrict_apply ℤ g y).symm

theorem idealIdentityRingOfIntegersEq {w : HeightOneSpectrum (𝓞 L)} {τ τ' : K →ₐ[ℚ] L} {x : 𝓞 K}
    (h : τ' (x : K) = τ (x : K)) : mvPolynomialValuation w τ' x = mvPolynomialValuation w τ x := by
  rw [idealIdentity_145, idealIdentity_145]
  congr 1
  exact RingOfIntegers.ext h

theorem powIdentity_551 {w : HeightOneSpectrum (𝓞 L)} {p : ℕ} {g : L ≃ₐ[ℚ] L}
    (hg : ∀ y z : 𝓞 L, (z : L) = g (y : L) →
      Ideal.Quotient.mk w.asIdeal z = Ideal.Quotient.mk w.asIdeal y ^ p) (τ : K →ₐ[ℚ] L) (i : ℕ)
      (x : 𝓞 K) :
    mvPolynomialValuation w (((g ^ i : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp τ) x = mvPolynomialValuation w τ x ^ (p ^ i) := by
  induction i with
  | zero =>
    simp only [pow_zero, pow_one]
    exact idealIdentityRingOfIntegersEq (K := K) (w := w) rfl
  | succ i ih =>
    rw [idealIdentity_145, hg (RingOfIntegers.mapRingHom
      ((((g ^ i : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp τ).toRingHom) x), ← idealIdentity_145, ih, ← pow_mul,
      pow_succ]
    simp [pow_succ', AlgEquiv.mul_apply]

theorem ringHomIdentity_13 {w : HeightOneSpectrum (𝓞 L)} {p : ℕ} (hp : p.Prime) {g : L ≃ₐ[ℚ] L}
    (hg : ∀ y z : 𝓞 L, (z : L) = g (y : L) →
      Ideal.Quotient.mk w.asIdeal z = Ideal.Quotient.mk w.asIdeal y ^ p) (τ : K →ₐ[ℚ] L) (i : ℕ) :
    RingHom.ker (mvPolynomialValuation w (((g ^ i : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp τ)) =
        RingHom.ker (mvPolynomialValuation w τ) := by
  haveI := w.isPrime
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker, powIdentity_551 hg]
  exact pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero)

theorem haveIIsPrime_2 {w : HeightOneSpectrum (𝓞 L)} {p : ℕ} (hp : p.Prime)
    (hAevalEqPow : (p : 𝓞 L) ∈ w.asIdeal)
    {g : L ≃ₐ[ℚ] L} (hg : ∀ y z : 𝓞 L, (z : L) = g (y : L) →
      Ideal.Quotient.mk w.asIdeal z = Ideal.Quotient.mk w.asIdeal y ^ p) (τ : K →ₐ[ℚ] L) {f : ℕ}
    (hf : Nat.card (𝓞 K ⧸ RingHom.ker (mvPolynomialValuation w τ)) = p ^ f) {i j : ℕ} (hij : i < j) (hj : j < f)
    (h : mvPolynomialValuation w (((g ^ i : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp τ) =
      mvPolynomialValuation w (((g ^ j : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp τ)) : False := by
  classical
  haveI := w.isPrime
  haveI := Fact.mk hp
  haveI : CharP (𝓞 L ⧸ w.asIdeal) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hAevalEqPow)
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
  have hk : k ≠ 0 := by omega
  have oneLeExpExp : ∀ x, mvPolynomialValuation w τ x ^ (p ^ k) = mvPolynomialValuation w τ x := by
    intro x
    have h1 := congrArg (fun r => r x) h
    simp only [powIdentity_551 hg] at h1
    rw [pow_add, mul_comm, pow_mul] at h1
    have h2 : (mvPolynomialValuation w τ x - mvPolynomialValuation w τ x ^ p ^ k) ^ p ^ i = 0 := by
      rw [sub_pow_char_pow, h1, sub_self]
    exact (sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero) |>.mp h2)).symm
  haveI : Finite (𝓞 K ⧸ RingHom.ker (mvPolynomialValuation w τ)) :=
    Nat.finite_of_card_ne_zero (by rw [hf]; exact pow_ne_zero _ hp.ne_zero)
  letI := Fintype.ofFinite (𝓞 K ⧸ RingHom.ker (mvPolynomialValuation w τ))
  have hZImpl : #(univ.image (RingHom.kerLift (mvPolynomialValuation w τ))) = p ^ f := by
    rw [card_image_of_injective _ (RingHom.kerLift_injective _), card_univ,
        Fintype.card_eq_nat_card, hf]
  haveI := w.isMaximal
  letI := Ideal.Quotient.field w.asIdeal
  have hNeInProof := FiniteField.X_pow_card_pow_sub_X_ne_zero (𝓞 L ⧸ w.asIdeal) hk hp.one_lt
  have hsub : (univ.image (RingHom.kerLift (mvPolynomialValuation w τ))).val ⊆
      (X ^ p ^ k - X : (𝓞 L ⧸ w.asIdeal)[X]).roots := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := mem_image.mp (Finset.mem_val.mp hz)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [RingHom.kerLift_mk, mem_roots hNeInProof, IsRoot, eval_sub, eval_pow, eval_X, oneLeExpExp, sub_self]
  have h3 := card_le_degree_of_subset_roots hsub
  have h4 : (X ^ p ^ k - X : (𝓞 L ⧸ w.asIdeal)[X]).natDegree ≤ p ^ k :=
    (natDegree_sub_le _ _).trans (by
      rw [natDegree_X_pow, natDegree_X]
      exact max_le le_rfl (Nat.one_le_pow _ _ hp.pos))
  have h5 : p ^ k < p ^ f := Nat.pow_lt_pow_right hp.one_lt (by omega)
  rw [hZImpl] at h3
  omega

theorem ringHomEqP_6 [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L)) (τ₀ : K →ₐ[ℚ] L)
    (P : Ideal (𝓞 K))
    [P.IsPrime] (hP : P.under ℤ = w.asIdeal.under ℤ) : ∃ τ : K →ₐ[ℚ] L,
        RingHom.ker (mvPolynomialValuation w τ) = P := by
  haveI := w.isPrime
  letI : Algebra (𝓞 K) (𝓞 L) := (RingOfIntegers.mapRingHom τ₀.toRingHom).toAlgebra
  haveI : IsScalarTower ℤ (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq (fun x => by
    simp [RingHom.algebraMap_toAlgebra])
  haveI : Algebra.IsIntegral (𝓞 K) (𝓞 L) :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral (R := ℤ) x).tower_top⟩
  have hinj : Function.Injective (RingOfIntegers.mapRingHom τ₀.toRingHom) := fun a b h =>
    RingOfIntegers.ext (τ₀.injective (by simpa using congrArg (fun z : 𝓞 L => (z : L)) h))
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal (𝓞 L))
    (Ideal.comap_bot_le_of_injective _ hinj)
  have hAevalEqZero_2 : Q.under ℤ = w.asIdeal.under ℤ := by rw [← hP, ← hQP, Ideal.under_under]
  letI := IsIntegralClosure.MulSemiringAction ℤ ℚ L (𝓞 L)
  haveI := Algebra.isInvariant_of_isGalois ℤ ℚ L (𝓞 L)
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 L) (L ≃ₐ[ℚ] L) Q w.asIdeal hAevalEqZero_2
  refine ⟨((g : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp τ₀, ?_⟩
  ext x
  have hx : RingOfIntegers.mapRingHom ((((g : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp τ₀).toRingHom) x =
      g • algebraMap (𝓞 K) (𝓞 L) x := by
    apply RingOfIntegers.ext
    exact (algebraMap_galRestrict_apply ℤ g (algebraMap (𝓞 K) (𝓞 L) x)).symm
  rw [RingHom.mem_ker, idealIdentity_145, Ideal.Quotient.eq_zero_iff_mem, hx, hg,
    Ideal.smul_mem_pointwise_smul_iff, ← hQP, Ideal.under_def, Ideal.mem_comap]

theorem idealDvdDiscr (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime)
    [(Ideal.span {(p : ℤ)}).IsMaximal] :
    (p : ℤ) ^ (∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        (q.1.ramificationIdx ℤ - 1) * q.1.inertiaDeg ℤ) ∣
      discr K := by
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have hmapImpl : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp0
  have hdvd : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      q.1 ^ (q.1.ramificationIdx ℤ - 1) ∣ differentIdeal ℤ (𝓞 K) := by
    intro q
    haveI := q.2.1
    haveI := q.2.2
    refine pow_sub_one_dvd_differentIdeal ℤ q.1 _ hp0 ?_
    have h := pow_multiplicity_dvd q.1 ((Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)))
    rwa [← Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ q.1 hmapImpl] at h
  have hmax : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1.IsMaximal := fun q => by
    haveI := q.2.1
    haveI := q.2.2
    exact Ideal.IsMaximal.of_liesOver_isMaximal q.1 (Ideal.span {(p : ℤ)})
  have hprodImpl : (∏ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1 ^ (q.1.ramificationIdx ℤ - 1)) ∣
      differentIdeal ℤ (𝓞 K) :=
    Finset.prod_dvd_of_coprime (fun a _ b _ hab => (Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.IsMaximal.coprime_of_ne (hmax a) (hmax b) fun h => hab (Subtype.ext h))).pow)
      fun q _ => hdvd q
  have h := map_dvd Ideal.absNorm hprodImpl
  rw [NumberField.absNorm_differentIdeal K (𝓞 K), map_prod] at h
  have hnorm : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      Ideal.absNorm (q.1 ^ (q.1.ramificationIdx ℤ - 1)) =
          p ^ ((q.1.ramificationIdx ℤ - 1) * q.1.inertiaDeg ℤ) := by
    intro q
    haveI := q.2.1
    haveI := q.2.2
    rw [map_pow, ← Ideal.natAbs_pow_inertiaDeg (p : ℤ) q.1, Int.natAbs_natCast, ← pow_mul, mul_comm]
  simp only [hnorm, Finset.prod_pow_eq_pow_sum] at h
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  exact h

end FieldOfModuli

end ExplicitBounds.CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.NumberFieldIsGaloisCondition_41

namespace ExplicitBounds.CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory
open CountingFields NumberField IsDedekindDomain Finset CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.NumberFieldIsGaloisCondition_41

theorem multisetEquivEquiv : NumberFieldIsGaloisCondition_41 := by
  intro K L _ _ _ _ _ w p σ hp hAevalEqPow hσ
  classical
  have hidx : multisetEquiv K σ = ((Equiv.Perm.cycleType (α := K →ₐ[ℚ] L)
      (AlgEquiv.arrowCongr AlgEquiv.refl σ)).map (· - 1)).sum := by
    unfold multisetEquiv
    congr!
  have h0 := cycleTypeLeCard (AlgEquiv.arrowCongr AlgEquiv.refl σ : Equiv.Perm (K →ₐ[ℚ] L))
    (fun _ => ()) fun _ => rfl
  rcases isEmpty_or_nonempty (K →ₐ[ℚ] L) with hE | hNeInProof
  · rw [Fintype.card_eq_zero] at h0
    have h2 : multisetEquiv K σ = 0 := by omega
    rw [h2, pow_zero]
    exact one_dvd _
  obtain ⟨τ₀⟩ := hNeInProof
  haveI hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  haveI := w.isPrime
  have hw : w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    refine (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under_def, Ideal.mem_comap,
        map_natCast]
    exact hAevalEqPow
  obtain ⟨g, hg⟩ := idealIdentity_47 w hp hAevalEqPow
  have hτ : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), ∃ τ : K →ₐ[ℚ] L,
      RingHom.ker (mvPolynomialValuation w τ) = q.1 := fun q => by
    haveI := q.2.1
    exact ringHomEqP_6 w τ₀ q.1 (by rw [hw]; exact q.2.2.over.symm)
  choose primesOverInProof_3 hCardEqBy_12 using hτ
  have hIdealSpan_2 : ∀ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      Nat.card (𝓞 K ⧸ RingHom.ker (mvPolynomialValuation w (primesOverInProof_3 q))) = p ^ q.1.inertiaDeg ℤ := fun q => by
    haveI := q.2.1
    haveI := q.2.2
    rw [hCardEqBy_12 q, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      ← Ideal.natAbs_pow_inertiaDeg (p : ℤ) q.1, Int.natAbs_natCast]
  let Φ : (Σ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), Fin (q.1.inertiaDeg ℤ)) →
      (𝓞 K →+* 𝓞 L ⧸ w.asIdeal) := fun s =>
    mvPolynomialValuation w (((g ^ (s.2 : ℕ) : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L).comp (primesOverInProof_3 s.1))
  have hΦ : Function.Injective Φ := by
    rintro ⟨q, i⟩ ⟨q', j⟩ h
    have hq : q = q' := by
      apply Subtype.ext
      have h1 := congrArg RingHom.ker h
      simp only [Φ] at h1
      rwa [ringHomIdentity_13 hp hg, ringHomIdentity_13 hp hg, hCardEqBy_12, hCardEqBy_12] at h1
    subst hq
    have hij : (i : ℕ) = j := by
      by_contra hNeInProof
      rcases Nat.lt_or_gt_of_ne hNeInProof with hlt | hlt
      · exact haveIIsPrime_2 hp hAevalEqPow hg (primesOverInProof_3 q) (hIdealSpan_2 q) hlt j.2 h
      · exact haveIIsPrime_2 hp hAevalEqPow hg (primesOverInProof_3 q) (hIdealSpan_2 q) hlt i.2 h.symm
    rw [Fin.ext hij]
  have hsum : ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1.inertiaDeg ℤ ≤
      #(univ.image (mvPolynomialValuation (K := K) w)) := by
    calc ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1.inertiaDeg ℤ =
          Fintype.card (Σ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), Fin (q.1.inertiaDeg ℤ)) := by
          simp [Fintype.card_sigma]
      _ = #(univ.image Φ) := by rw [card_image_of_injective _ hΦ, card_univ]
      _ ≤ #(univ.image (mvPolynomialValuation (K := K) w)) := card_le_card fun r hr => by
          obtain ⟨s, -, rfl⟩ := mem_image.mp hr
          exact mem_image_of_mem _ (mem_univ _)
  have key := cycleTypeLeCard (AlgEquiv.arrowCongr AlgEquiv.refl σ : Equiv.Perm (K →ₐ[ℚ] L))
      (mvPolynomialValuation (K := K) w)
    (algEquivIdentity_2 hσ)
  have hCardEqFinrank : Fintype.card (K →ₐ[ℚ] L) = Module.finrank ℚ K := by
    rw [Fintype.card_eq_nat_card]
    exact AlgHom.natCard_of_splits ℚ K L fun x => by
      rw [← minpoly.algHom_eq τ₀ τ₀.injective x]
      exact Normal.splits inferInstance (τ₀ x)
  have hef : ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ = Module.finrank ℚ K := by
    rw [Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]
  have h1 : ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), (q.1.ramificationIdx ℤ - 1) *
      q.1.inertiaDeg ℤ + ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1.inertiaDeg ℤ = ∑ q :
          (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    haveI := q.2.1
    have he : 0 < q.1.ramificationIdx ℤ := Ideal.ramificationIdx_pos _ ℤ
    obtain ⟨k, hk⟩ : ∃ k, q.1.ramificationIdx ℤ = k + 1 := ⟨q.1.ramificationIdx ℤ - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, add_mul, one_mul]
  have hle : multisetEquiv K σ ≤ ∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      (q.1.ramificationIdx ℤ - 1) * q.1.inertiaDeg ℤ := by
    rw [hidx]
    omega
  exact (pow_dvd_pow _ hle).trans (idealDvdDiscr K hp)

end ExplicitBounds.CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory
