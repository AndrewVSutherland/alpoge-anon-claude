module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.EtaleCoordinates

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations.LocalizationMapSubsingletonKaehlerTheory
open MvPolynomial Arithmetic.EffectiveAlgebra

def computableGtSub_3 (A : Type*) [CommRing A] : Submonoid A := (nonZeroDivisors ℤ).map (Int.castRingHom A)

theorem submonoidMemMapEq {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (computableGtSub_3 A).map f = computableGtSub_3 B := by
  ext x
  simp only [computableGtSub_3, Submonoid.mem_map]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨n, hn, by simp⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, ⟨n, hn, rfl⟩, by simp⟩

theorem isLocalizationInProof {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]
    (hinj : Function.Injective (algebraMap A T)) (hunit : ∀ n : ℤ, n ≠ 0 → IsUnit (n : T))
    (hsurj : ∀ x : T, ∃ (p : A) (n : ℤ), n ≠ 0 ∧ x * n = algebraMap A T p) :
    IsLocalization (computableGtSub_3 A) T := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, hn, rfl⟩
    simpa using hunit n (nonZeroDivisors.ne_zero hn)
  · intro x
    obtain ⟨p, n, hn, h⟩ := hsurj x
    exact ⟨(p, ⟨(n : A), n, mem_nonZeroDivisors_of_ne_zero hn, by simp⟩), by simpa using h⟩
  · intro x y h
    exact ⟨1, by simpa using hinj h⟩

theorem fIdentity_12 {ι T : Type*} [CommRing T] {f f' : MvPolynomial ι ℤ →+* T}
    (h : ∀ i, f (X i) = f' (X i)) : f = f' :=
  MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n) h

theorem mvPolynomialIdentity_7 {ι T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (x : ι → T)
    (p : MvPolynomial ι ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section
variable {K σ ι : Type} [Field K]

theorem aevalMemAdjoin {S : Type} [SetLike S K] [SubringClass S K] (T : S) {v : σ → K} (h : ∀ s, v s ∈ T)
    (p : MvPolynomial σ ℤ) : aeval v p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp => rw [map_mul, aeval_X]; exact mul_mem hp (h s)

theorem nNeAeval [CharZero K] (w : ι → K) {q : K} (hq : q ∈ subalgebraInProof_16 w) :
    ∃ (p : MvPolynomial ι ℤ) (n : ℤ), n ≠ 0 ∧ q * n = aeval w p := by
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨X i, 1, one_ne_zero, by simp⟩
  | algebraMap r =>
    refine ⟨C r.num, r.den, by exact_mod_cast r.den_ne_zero, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast]
    push_cast
    rw [Rat.cast_def]
    field_simp
  | add x y _ _ hx hy =>
    obtain ⟨p, n, hn, h⟩ := hx
    obtain ⟨p', n', hn', h'⟩ := hy
    refine ⟨p * C n' + p' * C n, n * n', mul_ne_zero hn hn', ?_⟩
    simp only [map_add, map_mul, eq_intCast, map_intCast, ← h, ← h']
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p, n, hn, h⟩ := hx
    obtain ⟨p', n', hn', h'⟩ := hy
    refine ⟨p * p', n * n', mul_ne_zero hn hn', ?_⟩
    rw [map_mul, ← h, ← h']
    push_cast
    ring

theorem natAbsMembership (w : ι → K) (a : ℤ) : (a : K)⁻¹ ∈ subringInProof_59 a.natAbs w := by
  have h1 : ((a.natAbs : ℕ) : K)⁻¹ ∈ subringInProof_59 a.natAbs w := Subring.subset_closure (Set.mem_insert _ _)
  rcases Int.natAbs_eq a with h | h
  · have : (a : K) = ((a.natAbs : ℕ) : K) := by rw [h]; simp
    rw [this]
    exact h1
  · have : (a : K) = -((a.natAbs : ℕ) : K) := by rw [h]; simp
    rw [this, inv_neg]
    exact neg_mem h1

theorem powEqAeval_14 (w : ι → K) (a : ℤ) {r : K} (hr : r ∈ subringInProof_59 a.natAbs w) :
    ∃ (p : MvPolynomial ι ℤ) (k : ℕ), r * (a : K) ^ k = aeval w p := by
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · refine ⟨C (a.natAbs : ℤ), 2, ?_⟩
      have hsq : (a : K) ^ 2 = ((a.natAbs : ℕ) : K) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, ← Int.cast_pow, Int.natAbs_sq]
      rw [aeval_C, algebraMap_int_eq, eq_intCast, hsq, Int.cast_natCast]
      by_cases h0 : ((a.natAbs : ℕ) : K) = 0
      · simp [h0]
      · field_simp
    · exact ⟨X i, 0, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨1, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * C (a ^ k') + p' * C (a ^ k), k + k', ?_⟩
    simp only [map_add, map_mul, map_pow, eq_intCast, map_intCast, ← h, ← h']
    ring
  | neg x _ hx =>
    obtain ⟨p, k, h⟩ := hx
    exact ⟨-p, k, by rw [map_neg, ← h]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * p', k + k', ?_⟩
    rw [map_mul, ← h, ← h']
    ring

theorem toSubringBound_2 [CharZero K] (w : ι → K) (n : ℕ) : subringInProof_59 n w ≤ (subalgebraInProof_16 w).toSubring := by
  refine Subring.closure_le.2 ?_
  rintro x (rfl | ⟨i, rfl⟩)
  · have : ((n : K))⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [this]
    exact (subalgebraInProof_16 w).algebraMap_mem _
  · exact Algebra.subset_adjoin ⟨i, rfl⟩

end

section UltrafilterTendstoTendstoCharZero
variable {K σ ι : Type} [Field K] (v : σ → K) (e : ι → σ)

abbrev rangeEqTop (t : MvPolynomial σ ℤ) : Option σ → K := fun o => o.elim (aeval v t)⁻¹ v

abbrev subalgebraInProof_156 (t : MvPolynomial σ ℤ) (n : ℕ) : Subalgebra (subringInProof_59 n (v ∘ e)) K :=
  Algebra.adjoin (subringInProof_59 n (v ∘ e)) (Set.range (rangeEqTop v t))

variable (t : MvPolynomial σ ℤ)

theorem subalgebraMembership_24 (n : ℕ) (s : σ) : v s ∈ subalgebraInProof_156 v e t n :=
  Algebra.subset_adjoin ⟨some s, rfl⟩

theorem aevalMemSubalgebra_3 (n : ℕ) (p : MvPolynomial σ ℤ) : aeval v p ∈ subalgebraInProof_156 v e t n :=
  aevalMemAdjoin _ (subalgebraMembership_24 v e t n) p

theorem rMemSubalgebra (n : ℕ) {r : K} (hr : r ∈ subringInProof_59 n (v ∘ e)) : r ∈ subalgebraInProof_156 v e t n :=
  (subalgebraInProof_156 v e t n).algebraMap_mem (⟨r, hr⟩ : subringInProof_59 n (v ∘ e))

theorem aevalIdentity_557 (a : ℤ) (hu : aeval v t ≠ 0) {b : K} (hb : b ∈ subalgebraInProof_156 v e t a.natAbs) :
    ∃ (p : MvPolynomial σ ℤ) (k : ℕ), b * ((a : K) * aeval v t) ^ k = aeval v p := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨o, rfl⟩ := hx
    cases o with
    | none =>
      refine ⟨C a, 1, ?_⟩
      simp only [rangeEqTop, Option.elim_none, pow_one, eq_intCast, map_intCast]
      field_simp
    | some s => exact ⟨X s, 0, by simp⟩
  | algebraMap r =>
    obtain ⟨q, k, h⟩ := powEqAeval_14 (v ∘ e) a r.2
    refine ⟨rename e q * t ^ k, k, ?_⟩
    change (r : K) * _ = _
    rw [map_mul, map_pow, aeval_rename, ← h, mul_pow]
    ring
  | add x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * (C a * t) ^ k' + p' * (C a * t) ^ k, k + k', ?_⟩
    simp only [map_add, map_mul, map_pow, eq_intCast, map_intCast, ← h, ← h']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * p', k + k', ?_⟩
    rw [map_mul, ← h, ← h']
    ring

variable (I : Ideal (MvPolynomial σ ℤ)) (hI : ∀ p, p ∈ I ↔ aeval v p = 0)

def mvPolynomialInProof_763 : MvPolynomial σ ℤ ⧸ I →+* K :=
  Ideal.Quotient.lift I (aeval v).toRingHom fun p hp => (hI p).1 hp

theorem mvPolynomialEqAeval_45 (p : MvPolynomial σ ℤ) : mvPolynomialInProof_763 v I hI (Ideal.Quotient.mk I p) = aeval v p := by
  simp [mvPolynomialInProof_763]

theorem injectiveMvPolynomial_12 : Function.Injective (mvPolynomialInProof_763 v I hI) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [mvPolynomialEqAeval_45] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((hI p).2 hx)

include hI in
theorem algebraMapEqAeval [CharZero K] (a : ℤ) (ha : a ≠ 0) (hu : aeval v t ≠ 0) :
    ∃ φ : Localization.Away (Ideal.Quotient.mk I (C a * t)) ≃+* subalgebraInProof_156 v e t a.natAbs,
      ∀ p, (φ (algebraMap _ _ (Ideal.Quotient.mk I p)) : K) = aeval v p := by
  have hmem : ∀ x, mvPolynomialInProof_763 v I hI x ∈ subalgebraInProof_156 v e t a.natAbs := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [mvPolynomialEqAeval_45]
    exact aevalMemSubalgebra_3 v e t _ p
  let ψ : MvPolynomial σ ℤ ⧸ I →+* subalgebraInProof_156 v e t a.natAbs := (mvPolynomialInProof_763 v I hI).codRestrict _ hmem
  have hψ : ∀ p, (ψ (Ideal.Quotient.mk I p) : K) = aeval v p := fun p => mvPolynomialEqAeval_45 v I hI p
  let _ : Algebra (MvPolynomial σ ℤ ⧸ I) (subalgebraInProof_156 v e t a.natAbs) := ψ.toAlgebra
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have hloc : IsLocalization (Submonoid.powers (Ideal.Quotient.mk I (C a * t))) (subalgebraInProof_156 v e t a.natAbs) := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (ψ (_ ^ k))
      rw [map_pow]
      refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹ * (aeval v t)⁻¹, mul_mem
        (rMemSubalgebra v e t _ (natAbsMembership _ a)) (Algebra.subset_adjoin ⟨none, rfl⟩)⟩,
        Subtype.ext ?_⟩)
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, hψ, map_mul, eq_intCast, map_intCast]
      push_cast
      field_simp
    · intro x
      obtain ⟨p, k, h⟩ := aevalIdentity_557 v e t a hu x.2
      refine ⟨(Ideal.Quotient.mk I p, ⟨Ideal.Quotient.mk I (C a * t) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (x : K) * (ψ (Ideal.Quotient.mk I (C a * t) ^ k) : K) = ψ (Ideal.Quotient.mk I p)
      rw [map_pow, Subalgebra.coe_pow, hψ, hψ, ← h]
      simp
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      exact injectiveMvPolynomial_12 v I hI (congrArg Subtype.val h)
  refine ⟨(IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I (C a * t)))
    (Localization.Away (Ideal.Quotient.mk I (C a * t))) (subalgebraInProof_156 v e t a.natAbs)).toRingEquiv, fun p => ?_⟩
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
  exact hψ p

def mvPolynomialSubalgebra_2 (n : ℕ) : MvPolynomial ι ℤ →+* subalgebraInProof_156 v e t n :=
  (aeval fun i => (⟨v (e i), subalgebraMembership_24 v e t n (e i)⟩ : subalgebraInProof_156 v e t n)).toRingHom

theorem aevalIdentity_320 (n : ℕ) (p : MvPolynomial ι ℤ) : (mvPolynomialSubalgebra_2 v e t n p : K) = aeval (v ∘ e) p :=
  mvPolynomialIdentity_7 (subalgebraInProof_156 v e t n).val.toRingHom _ p

include hI in
theorem aevalIffNatAbs [CharZero K] (a : ℤ) (ha : a ≠ 0) (hu : aeval v t ≠ 0) :
    (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale ↔
      (mvPolynomialSubalgebra_2 v e t a.natAbs).Etale := by
  obtain ⟨φ, hφ⟩ := algebraMapEqAeval v e t I hI a ha hu
  set Φ := (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom with hΦ
  have h : φ.toRingHom.comp Φ = mvPolynomialSubalgebra_2 v e t a.natAbs := by
    refine fIdentity_12 fun i => Subtype.ext ?_
    rw [aevalIdentity_320]
    simp [Φ, hφ]
  constructor
  · intro hE
    rw [← h]
    exact RingHom.Etale.respectsIso.1 Φ φ hE
  · intro hE
    have h' : Φ = φ.symm.toRingHom.comp (φ.toRingHom.comp Φ) := RingHom.ext fun x => by simp
    rw [h', h]
    exact RingHom.Etale.respectsIso.1 _ φ.symm hE

theorem injectiveAeval_4 (n : ℕ) (hE : (mvPolynomialSubalgebra_2 v e t n).Etale) :
    Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K) := by
  let _ : Algebra (MvPolynomial ι ℤ) (subalgebraInProof_156 v e t n) := (mvPolynomialSubalgebra_2 v e t n).toAlgebra
  have : Algebra.Etale (MvPolynomial ι ℤ) (subalgebraInProof_156 v e t n) := RingHom.etale_algebraMap.1 hE
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hNeInProof
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := subalgebraInProof_156 v e t n)
    (mem_nonZeroDivisors_of_ne_zero hNeInProof)
  have h1 : p • (1 : subalgebraInProof_156 v e t n) = p • (0 : subalgebraInProof_156 v e t n) := by
    rw [smul_zero, Algebra.smul_def, mul_one]
    apply Subtype.ext
    change (mvPolynomialSubalgebra_2 v e t n p : K) = 0
    rw [aevalIdentity_320]
    exact hp
  exact one_ne_zero (hreg h1)

def mvPolynomialInProof_559 (n : ℕ) : MvPolynomial ι ℤ →+* subringInProof_59 n (v ∘ e) :=
  (aeval fun i => (⟨v (e i), Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩ :
    subringInProof_59 n (v ∘ e))).toRingHom

theorem mvPolynomialEqAeval_27 (n : ℕ) (p : MvPolynomial ι ℤ) : (mvPolynomialInProof_559 v e n p : K) = aeval (v ∘ e) p :=
  mvPolynomialIdentity_7 (subringInProof_59 n (v ∘ e)).subtype _ p

theorem mvPolynomialNatAbs [CharZero K] (a : ℤ) (ha : a ≠ 0)
    (hinj : Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K)) :
    (mvPolynomialInProof_559 v e a.natAbs).Etale := by
  let _ : Algebra (MvPolynomial ι ℤ) (subringInProof_59 a.natAbs (v ∘ e)) := (mvPolynomialInProof_559 v e a.natAbs).toAlgebra
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have : IsLocalization.Away (C a : MvPolynomial ι ℤ) (subringInProof_59 a.natAbs (v ∘ e)) := by
    rw [IsLocalization.Away, isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (mvPolynomialInProof_559 v e a.natAbs (_ ^ k))
      rw [map_pow]
      refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, natAbsMembership _ a⟩, Subtype.ext ?_⟩)
      change (mvPolynomialInProof_559 v e a.natAbs (C a) : K) * (a : K)⁻¹ = 1
      rw [mvPolynomialEqAeval_27, aeval_C, algebraMap_int_eq, eq_intCast]
      field_simp
    · intro x
      obtain ⟨p, k, h⟩ := powEqAeval_14 (v ∘ e) a x.2
      refine ⟨(p, ⟨C a ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (x : K) * (mvPolynomialInProof_559 v e a.natAbs (C a ^ k) : K) = mvPolynomialInProof_559 v e a.natAbs p
      rw [mvPolynomialEqAeval_27, mvPolynomialEqAeval_27, map_pow, aeval_C, algebraMap_int_eq, eq_intCast, h]
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      apply hinj
      have h' := congrArg Subtype.val h
      change (mvPolynomialInProof_559 v e a.natAbs x : K) = mvPolynomialInProof_559 v e a.natAbs y at h'
      rwa [mvPolynomialEqAeval_27, mvPolynomialEqAeval_27] at h'
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (C a))

end UltrafilterTendstoTendstoCharZero

section Rational
variable {K σ ι : Type} [Field K] [CharZero K] (v : σ → K) (e : ι → σ) (t : MvPolynomial σ ℤ)

abbrev subalgebraInProof_155 : Subalgebra (subalgebraInProof_16 (v ∘ e)) K := Algebra.adjoin (subalgebraInProof_16 (v ∘ e)) (Set.range (rangeEqTop v t))

theorem xMemSubalgebra_2 (n : ℕ) {x : K} (hx : x ∈ subalgebraInProof_156 v e t n) : x ∈ subalgebraInProof_155 v e t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r => exact (subalgebraInProof_155 v e t).algebraMap_mem (⟨r, toSubringBound_2 _ n r.2⟩ : subalgebraInProof_16 (v ∘ e))
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem mulDistinct_15 (n : ℕ) {b : K} (hb : b ∈ subalgebraInProof_155 v e t) :
    ∃ c ∈ subalgebraInProof_156 v e t n, ∃ m : ℤ, m ≠ 0 ∧ b * m = c := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact ⟨x, Algebra.subset_adjoin hx, 1, one_ne_zero, by simp⟩
  | algebraMap q =>
    obtain ⟨p, m, hm, h⟩ := nNeAeval (v ∘ e) q.2
    exact ⟨aeval (v ∘ e) p, aevalMemAdjoin _ (fun i => subalgebraMembership_24 v e t n (e i)) p, m, hm, h⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, m, hm, h⟩ := hx
    obtain ⟨c', hc', m', hm', h'⟩ := hy
    refine ⟨c * m' + c' * m, add_mem (mul_mem hc (intCast_mem _ _)) (mul_mem hc' (intCast_mem _ _)), m * m',
      mul_ne_zero hm hm', ?_⟩
    rw [← h, ← h']
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, m, hm, h⟩ := hx
    obtain ⟨c', hc', m', hm', h'⟩ := hy
    refine ⟨c * c', mul_mem hc hc', m * m', mul_ne_zero hm hm', ?_⟩
    rw [← h, ← h']
    push_cast
    ring

theorem isUnitZMod_4 {S : Type} [SetLike S K] [SubringClass S K] (T : S) (h : ∀ n : ℤ, (n : K)⁻¹ ∈ T)
    (n : ℤ) (hn : n ≠ 0) : IsUnit (n : T) :=
  isUnit_iff_exists_inv.2 ⟨⟨(n : K)⁻¹, h n⟩, Subtype.ext (by
    push_cast
    exact mul_inv_cancel₀ (Int.cast_ne_zero.2 hn))⟩

theorem algebraMapAlgebraMapMemMem (n : ℤ) : (n : K)⁻¹ ∈ subalgebraInProof_16 (v ∘ e) := by
  have : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
  rw [this]
  exact (subalgebraInProof_16 (v ∘ e)).algebraMap_mem _

theorem subalgebraMembership_32 (n : ℤ) : (n : K)⁻¹ ∈ subalgebraInProof_155 v e t :=
  (subalgebraInProof_155 v e t).algebraMap_mem (⟨_, algebraMapAlgebraMapMemMem v e n⟩ : subalgebraInProof_16 (v ∘ e))

def mvPolynomialInProof_1000 : MvPolynomial ι ℤ →+* subalgebraInProof_16 (v ∘ e) :=
  (aeval fun i => (⟨v (e i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : subalgebraInProof_16 (v ∘ e))).toRingHom

theorem mvPolynomialEqAeval_49 (p : MvPolynomial ι ℤ) : (mvPolynomialInProof_1000 v e p : K) = aeval (v ∘ e) p :=
  mvPolynomialIdentity_7 (subalgebraInProof_16 (v ∘ e)).val.toRingHom _ p

def subalgebraInProof_224 (n : ℕ) : subalgebraInProof_156 v e t n →+* subalgebraInProof_155 v e t :=
  (subalgebraInProof_156 v e t n).val.toRingHom.codRestrict (subalgebraInProof_155 v e t) fun x => xMemSubalgebra_2 v e t n x.2

def subtypeCodRestrict (n : ℕ) : subringInProof_59 n (v ∘ e) →+* subalgebraInProof_16 (v ∘ e) :=
  (subringInProof_59 n (v ∘ e)).subtype.codRestrict (subalgebraInProof_16 (v ∘ e)) fun x => toSubringBound_2 _ n x.2

theorem subalgebraEqX (n : ℕ) (x : subalgebraInProof_156 v e t n) : (subalgebraInProof_224 v e t n x : K) = x := by
  rw [subalgebraInProof_224, RingHom.codRestrict_apply]
  rfl

theorem xIdentity_147 (n : ℕ) (x : subringInProof_59 n (v ∘ e)) : (subtypeCodRestrict v e n x : K) = x := by
  rw [subtypeCodRestrict, RingHom.codRestrict_apply]
  rfl

theorem algebraMapEqQ_4 (q : subalgebraInProof_16 (v ∘ e)) :
    ((algebraMap (subalgebraInProof_16 (v ∘ e)) (subalgebraInProof_155 v e t) q : subalgebraInProof_155 v e t) : K) = q := by
  rw [Subalgebra.coe_algebraMap]
  rfl

omit [CharZero K] in
theorem algebraMapEqR_4 (n : ℕ) (r : subringInProof_59 n (v ∘ e)) :
    ((algebraMap (subringInProof_59 n (v ∘ e)) (subalgebraInProof_156 v e t n) r : subalgebraInProof_156 v e t n) : K) = r := by
  rw [Subalgebra.coe_algebraMap]
  rfl

@[instance_reducible] def mvPolynomialInProof_395 (n : ℕ) : Algebra (MvPolynomial ι ℤ) (subalgebraInProof_156 v e t n) :=
  (mvPolynomialSubalgebra_2 v e t n).toAlgebra
@[instance_reducible] def mvPolynomialInProof_748 : Algebra (MvPolynomial ι ℤ) (subalgebraInProof_16 (v ∘ e)) := (mvPolynomialInProof_1000 v e).toAlgebra
@[instance_reducible] def subalgebraInProof_233 (n : ℕ) : Algebra (subalgebraInProof_156 v e t n) (subalgebraInProof_155 v e t) :=
  (subalgebraInProof_224 v e t n).toAlgebra
@[instance_reducible] def mvPolynomialSubalgebra_3 : Algebra (MvPolynomial ι ℤ) (subalgebraInProof_155 v e t) :=
  ((algebraMap (subalgebraInProof_16 (v ∘ e)) (subalgebraInProof_155 v e t)).comp (mvPolynomialInProof_1000 v e)).toAlgebra

@[instance_reducible] def toAlgebraInstanceReducible (n : ℕ) : Algebra (subringInProof_59 n (v ∘ e)) (subalgebraInProof_16 (v ∘ e)) :=
  (subtypeCodRestrict v e n).toAlgebra
@[instance_reducible] def subalgebraInProof_201 (n : ℕ) : Algebra (subringInProof_59 n (v ∘ e)) (subalgebraInProof_155 v e t) :=
  ((algebraMap (subalgebraInProof_16 (v ∘ e)) (subalgebraInProof_155 v e t)).comp (subtypeCodRestrict v e n)).toAlgebra

theorem algebraMapIdentity_609 (n : ℕ) (x : subringInProof_59 n (v ∘ e)) :
    @algebraMap _ _ _ _ (toAlgebraInstanceReducible v e n) x = subtypeCodRestrict v e n x := rfl
theorem algebraMapIdentity_497 (n : ℕ) (x : subringInProof_59 n (v ∘ e)) :
    @algebraMap _ _ _ _ (subalgebraInProof_201 v e t n) x =
      algebraMap (subalgebraInProof_16 (v ∘ e)) (subalgebraInProof_155 v e t) (subtypeCodRestrict v e n x) :=
  rfl
omit [CharZero K] in
theorem algebraMapIdentity_492 (n : ℕ) (p : MvPolynomial ι ℤ) :
    @algebraMap _ _ _ _ (mvPolynomialInProof_395 v e t n) p = mvPolynomialSubalgebra_2 v e t n p := rfl
theorem algebraMapEqMvPolynomial_7 (p : MvPolynomial ι ℤ) : @algebraMap _ _ _ _ (mvPolynomialInProof_748 v e) p = mvPolynomialInProof_1000 v e p := rfl
theorem algebraMapEqSubalgebra (n : ℕ) (x : subalgebraInProof_156 v e t n) :
    @algebraMap _ _ _ _ (subalgebraInProof_233 v e t n) x = subalgebraInProof_224 v e t n x := rfl
theorem algebraMapIdentity_452 (p : MvPolynomial ι ℤ) :
    @algebraMap _ _ _ _ (mvPolynomialSubalgebra_3 v e t) p = algebraMap (subalgebraInProof_16 (v ∘ e)) (subalgebraInProof_155 v e t) (mvPolynomialInProof_1000 v e p) := rfl

theorem formallyEtaleSubalgebra (n : ℕ) (hE : (mvPolynomialSubalgebra_2 v e t n).Etale)
    (hinj : Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K)) :
    Algebra.FormallyEtale (subalgebraInProof_16 (v ∘ e)) (subalgebraInProof_155 v e t) := by
  let _ := mvPolynomialInProof_395 v e t n
  let _ := mvPolynomialInProof_748 v e
  let _ := subalgebraInProof_233 v e t n
  let _ := mvPolynomialSubalgebra_3 v e t
  have : IsScalarTower (MvPolynomial ι ℤ) (subalgebraInProof_16 (v ∘ e)) (subalgebraInProof_155 v e t) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (MvPolynomial ι ℤ) (subalgebraInProof_156 v e t n) (subalgebraInProof_155 v e t) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [algebraMapIdentity_452, algebraMapIdentity_492, algebraMapEqSubalgebra]
      apply Subtype.ext
      rw [algebraMapEqQ_4, subalgebraEqX, aevalIdentity_320, mvPolynomialEqAeval_49]
  have : Algebra.Etale (MvPolynomial ι ℤ) (subalgebraInProof_156 v e t n) := RingHom.etale_algebraMap.1 hE
  have : IsLocalization (computableGtSub_3 (MvPolynomial ι ℤ)) (subalgebraInProof_16 (v ∘ e)) := by
    refine isLocalizationInProof (fun p q h => hinj ?_) (isUnitZMod_4 _ (algebraMapAlgebraMapMemMem v e)) fun x => ?_
    · rw [algebraMapEqMvPolynomial_7, algebraMapEqMvPolynomial_7] at h
      have h' := congrArg Subtype.val h
      rwa [mvPolynomialEqAeval_49, mvPolynomialEqAeval_49] at h'
    · obtain ⟨p, m, hm, h⟩ := nNeAeval (v ∘ e) x.2
      refine ⟨p, m, hm, ?_⟩
      rw [algebraMapEqMvPolynomial_7]
      apply Subtype.ext
      rw [mvPolynomialEqAeval_49, ← h]
      push_cast
      rfl
  have : IsLocalization ((computableGtSub_3 (MvPolynomial ι ℤ)).map (algebraMap (MvPolynomial ι ℤ) (subalgebraInProof_156 v e t n)))
      (subalgebraInProof_155 v e t) := by
    rw [submonoidMemMapEq]
    refine isLocalizationInProof (fun x y h => ?_) (isUnitZMod_4 _ (subalgebraMembership_32 v e t)) fun x => ?_
    · rw [algebraMapEqSubalgebra, algebraMapEqSubalgebra] at h
      have h' := congrArg Subtype.val h
      rw [subalgebraEqX, subalgebraEqX] at h'
      exact Subtype.ext h'
    · obtain ⟨c, hc, m, hm, h⟩ := mulDistinct_15 v e t n x.2
      refine ⟨⟨c, hc⟩, m, hm, ?_⟩
      rw [algebraMapEqSubalgebra]
      apply Subtype.ext
      rw [subalgebraEqX]
      push_cast
      exact h
  exact Algebra.FormallyEtale.localization_map (S := subalgebraInProof_156 v e t n) (computableGtSub_3 (MvPolynomial ι ℤ))

theorem formallyUnramifiedSubalgebra (n : ℕ)
    [Algebra.FormallySmooth (subringInProof_59 n (v ∘ e)) (subalgebraInProof_156 v e t n)]
    [Algebra.FormallyUnramified (subalgebraInProof_16 (v ∘ e)) (subalgebraInProof_155 v e t)] :
    Algebra.FormallyUnramified (subringInProof_59 n (v ∘ e)) (subalgebraInProof_156 v e t n) := by
  let _ := toAlgebraInstanceReducible v e n
  let _ := subalgebraInProof_233 v e t n
  let _ := subalgebraInProof_201 v e t n
  have : IsScalarTower (subringInProof_59 n (v ∘ e)) (subalgebraInProof_16 (v ∘ e)) (subalgebraInProof_155 v e t) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (subringInProof_59 n (v ∘ e)) (subalgebraInProof_156 v e t n) (subalgebraInProof_155 v e t) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [algebraMapIdentity_497, algebraMapEqSubalgebra]
      apply Subtype.ext
      rw [algebraMapEqQ_4, subalgebraEqX, xIdentity_147, algebraMapEqR_4]
  have : IsLocalization (computableGtSub_3 (subringInProof_59 n (v ∘ e))) (subalgebraInProof_16 (v ∘ e)) := by
    refine isLocalizationInProof (fun x y h => ?_) (isUnitZMod_4 _ (algebraMapAlgebraMapMemMem v e)) fun x => ?_
    · rw [algebraMapIdentity_609, algebraMapIdentity_609] at h
      have h' := congrArg Subtype.val h
      rw [xIdentity_147, xIdentity_147] at h'
      exact Subtype.ext h'
    obtain ⟨p, m, hm, h⟩ := nNeAeval (v ∘ e) x.2
    refine ⟨(⟨aeval (v ∘ e) p, aevalMemAdjoin (subringInProof_59 n (v ∘ e))
      (fun i => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) p⟩ : subringInProof_59 n (v ∘ e)),
      m, hm, ?_⟩
    rw [algebraMapIdentity_609]
    apply Subtype.ext
    rw [xIdentity_147]
    push_cast
    exact h
  have : IsLocalization (Algebra.algebraMapSubmonoid (subalgebraInProof_156 v e t n) (computableGtSub_3 (subringInProof_59 n (v ∘ e))))
      (subalgebraInProof_155 v e t) := by
    change IsLocalization ((computableGtSub_3 (subringInProof_59 n (v ∘ e))).map (algebraMap (subringInProof_59 n (v ∘ e)) (subalgebraInProof_156 v e t n)))
      (subalgebraInProof_155 v e t)
    rw [submonoidMemMapEq]
    refine isLocalizationInProof (fun x y h => ?_) (isUnitZMod_4 _ (subalgebraMembership_32 v e t)) fun x => ?_
    · rw [algebraMapEqSubalgebra, algebraMapEqSubalgebra] at h
      have h' := congrArg Subtype.val h
      rw [subalgebraEqX, subalgebraEqX] at h'
      exact Subtype.ext h'
    obtain ⟨c, hc, m, hm, h⟩ := mulDistinct_15 v e t n x.2
    refine ⟨⟨c, hc⟩, m, hm, ?_⟩
    rw [algebraMapEqSubalgebra]
    apply Subtype.ext
    rw [subalgebraEqX]
    push_cast
    exact h
  have hloc : IsLocalizedModule (computableGtSub_3 (subringInProof_59 n (v ∘ e)))
      ((KaehlerDifferential.map (subringInProof_59 n (v ∘ e)) (subalgebraInProof_16 (v ∘ e)) (subalgebraInProof_156 v e t n)
        (subalgebraInProof_155 v e t)).restrictScalars (subringInProof_59 n (v ∘ e))) := inferInstance
  suffices h : ∀ x : Ω[subalgebraInProof_156 v e t n⁄subringInProof_59 n (v ∘ e)], x = 0 from
    ⟨⟨fun x y => (h x).trans (h y).symm⟩⟩
  intro x
  obtain ⟨c, hc⟩ := hloc.exists_of_eq (x₁ := x) (x₂ := 0)
    (@Subsingleton.elim _ Algebra.FormallyUnramified.subsingleton_kaehlerDifferential _ _)
  obtain ⟨_, m, hm, rfl⟩ := c
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
  have hz : m • x = 0 := by
    rw [smul_zero] at hc
    have hc' : (Int.castRingHom (subringInProof_59 n (v ∘ e)) m) • x = 0 := hc
    rwa [eq_intCast, Int.cast_smul_eq_zsmul] at hc'
  have hS : ((m : subalgebraInProof_156 v e t n)) ∈ nonZeroDivisors (subalgebraInProof_156 v e t n) := by
    refine mem_nonZeroDivisors_of_ne_zero fun h => hm0 ?_
    have := congrArg Subtype.val h
    push_cast at this
    exact_mod_cast this
  refine Module.Flat.isSMulRegular_of_nonZeroDivisors hS ?_
  change (m : subalgebraInProof_156 v e t n) • x = (m : subalgebraInProof_156 v e t n) • 0
  rw [smul_zero, Int.cast_smul_eq_zsmul]
  exact hz

end Rational


end Arithmetic.AbelianHeights.SizedThetaPresentations.LocalizationMapSubsingletonKaehlerTheory
