import P.NumberFieldAbc.FixedDegreeInequality.AevalIdentity
import P.NumberFieldAbc.FixedDegreeInequality.WittVectorIndex
import P.NumberFieldAbc.FixedDegreeInequality.MulLeMax

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.WittVectorMethod.Core (rowInProof)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

namespace ConstantCoeffApplyTeichmullerTheory

def elimInr_54 (p m : ℕ) {ι S : Type} [CommRing S] (r : S) : idealMvPowerSeries S fun _ : Option ι => m + 1 :=
  C r * elimInr_33 m none ^ p ^ m

lemma elimInrIdentity_9 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    ((δ : idealMvPowerSeries S fun _ : Option ι => m + 1) * C a * elimInr_33 m none) ^ p ^ m =
      elimInr_54 p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  have hpmImpl : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have integerInProof_21 : ((δ : idealMvPowerSeries S fun _ : Option ι => m + 1)) ^ p ^ m = δ := by
    rcases hδ with h | h <;> simp [h, zero_pow hpmImpl]
  rw [mul_pow, mul_pow, integerInProof_21, elimInr_54, map_mul, map_pow, map_natCast]

lemma elimInrIdentity_8 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) :
    (1 + (δ : idealMvPowerSeries S fun _ : Option ι => m + 1) * C a * elimInr_33 m none) ^ p ^ m =
      1 + elimInr_54 p m (ι := ι) ((δ : S) * a ^ p ^ m) := by
  rw [add_pow_char_pow, one_pow, elimInrIdentity_9 hδ]

lemma rangeIdentity_160 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (a : S) (n : ℕ) :
    (∑ i ∈ Finset.range n, (-((δ : idealMvPowerSeries S fun _ : Option ι => m + 1) * C a * elimInr_33 m
        none)) ^ i) ^ p ^ m =
      ∑ i ∈ Finset.range n, (-elimInr_54 p m (ι := ι) ((δ : S) * a ^ p ^ m)) ^ i := by
  rw [← iterateFrobenius_def (R := idealMvPowerSeries S fun _ : Option ι => m + 1) (p := p) (n := m), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_neg, iterateFrobenius_def, elimInrIdentity_9 hδ]

lemma coeffIdentity_191 {p : ℕ} [Fact p.Prime] {m δ : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    (hδ : δ = 0 ∨ δ = 1) (u u₁ : WittVector p S) (hu : u * u₁ = 1) (N : ℕ) :
    (wittVector_64 p m ι u δ).coeff 0 ^ (N * p ^ m) = C (u.coeff 0 ^ (N * p ^ m)) *
      (1 + elimInr_54 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ N := by
  have hCoeffIdentity_3 : u.coeff 0 * u₁.coeff 0 = 1 := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu
    simpa only [map_mul, map_one, WittVector.constantCoeff_apply] using this
  have h0 : (wittVector_64 p m ι u δ).coeff 0 = C (u.coeff 0) *
      (1 + (δ : idealMvPowerSeries S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * elimInr_33 m none) := by
    rw [← WittVector.constantCoeff_apply]
    simp only [wittVector_64, map_add, map_mul, map_natCast, WittVector.constantCoeff_apply,
      WittVector.map_coeff, aevalIdentityEqBottom]
    have : C (u.coeff 0) * C (u₁.coeff 0) = (1 : idealMvPowerSeries S fun _ : Option ι => m + 1) := by
      rw [← map_mul, hCoeffIdentity_3, map_one]
    linear_combination (-(δ : idealMvPowerSeries S fun _ : Option ι => m + 1) * elimInr_33 m none) * this
  rw [h0, mul_pow, map_pow]
  congr 1
  rw [mul_comm N, pow_mul, elimInrIdentity_8 hδ]

lemma coeffIdentity_151 {p : ℕ} [Fact p.Prime] {m δ n : ℕ} {ι S : Type} [CommRing S]
    (x : Pt p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (l : ι) :
    (wittVectorWittVector p m x u₁ e δ n l).coeff 0 = C ((x l).coeff 0) *
      ((1 + (δ : idealMvPowerSeries S fun _ : Option ι => m + 1) * C (u₁.coeff 0) * elimInr_33 m none) ^ (e l).toNat *
        (∑ i ∈ Finset.range n, (-((δ : idealMvPowerSeries S fun _ : Option ι => m + 1) * C (u₁.coeff 0) *
          elimInr_33 m none)) ^ i) ^ (-e l).toNat) * (1 + elimInr_33 m (some l)) := by
  rw [← WittVector.constantCoeff_apply]
  simp only [wittVectorWittVector, wittVector_24, map_mul, map_add, map_pow, map_sum, map_neg, map_one,
    map_natCast, WittVector.constantCoeff_apply, WittVector.map_coeff, aevalIdentityEqBottom]

lemma coeffIdentity_186 {p : ℕ} [Fact p.Prime] {m δ n D : ℕ} {ι S : Type} [CommRing S] [CharP S p]
    [Fintype ι] (hδ : δ = 0 ∨ δ = 1) (x : Pt p ι S) (u₁ : WittVector p S) (e : ι → ℤ) :
    (∏ l, (wittVectorWittVector p m x u₁ e δ n l).coeff 0) ^ (D * p ^ m) =
      C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
        (1 + elimInr_54 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ (D * ∑ l, (e l).toNat) *
        (∑ i ∈ Finset.range n, (-elimInr_54 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m)) ^ i) ^
          (D * ∑ l, (-e l).toNat) * ∏ l, (1 + elimInr_33 m (some l)) ^ (D * p ^ m) := by
  simp only [coeffIdentity_151, ← Finset.prod_pow]
  rw [← elimInrIdentity_8 hδ, ← rangeIdentity_160 hδ]
  simp only [← pow_mul, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, map_prod, map_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [mul_pow, ← pow_mul]
  ring

theorem idealQuotient_2 (hSub : PhaseSurjectiveSurjectivePhaseData) {p : ℕ} [Fact p.Prime] {m Γ θ D N ε δ : ℕ}
    {K S ι : Type} [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype ι] (hΓ : 2 * m + 2 ≤ Γ)
    (Q : MatrixCoeffCarrier K (m + 1) ι) (e : ι → ℤ) (R : idealMvPowerSeries K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : Pt p ι A) (u : WittVector p A)
        (t : ι → A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) →
          (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^ ε) →
      (∀ l, rowInProof (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l =>
            WittVector.teichmuller p (t l)) R)
    (x u' t : Pt p ι S) (u u₁ : WittVector p S) (hu : u * u₁ = 1)
    (hx : ∀ l, IsUnit ((x l).coeff 0)) (hu0 : IsUnit (u.coeff 0)) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hεδ : ε = 0 ∨ δ = 0)
    (hδ : δ = 0 ∨ δ = 1) :
    Ideal.Quotient.mk (idealInProof_21 p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (u.coeff 0 ^ (N * p ^ m)) *
          Polynomial.eval₂ (Int.castRingHom _)
              (elimInr_54 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m))
            ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
              (∑ i ∈ Finset.range ((θ + 1) * p ^ m + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l,
                  (e l).toNat)) *
          arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)) =
      Ideal.Quotient.mk (idealInProof_21 p m Γ (Option ι) S ((θ + 1) * p ^ m))
        (C (∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          elimInr_24 p m ((θ + 1) * p ^ m) δ D R u u' fun l => (t l).coeff 0) := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  set B := (θ + 1) * p ^ m with hB
  have key := idealIdentity_24 (B := B) (n := B + 1) hSub hΓ
      (Nat.lt_succ_self B) Q D N ε e R hR x u' t
    u u₁ δ hu hx hu0 ht hxu hεδ
  have hG : ev K _ (Sum.elim (fun o : Option ι => o.elim (wittVector_64 p m ι u δ) (wittVectorAevalIdentity_6 p m u'))
      fun l => WittVector.teichmuller p (coeffRange p m (B + 1) t l)) R =
      ev K _ (elimWittVector_3 p m B δ u u' fun l => (t l).coeff 0) R := by
    congr 1
  rw [coeffIdentity_191 hδ u u₁ hu N, coeffIdentity_186 hδ x u₁ e, hG] at key
  clear hR hx ht hxu hG
  set Z := elimInr_54 p m (ι := ι) ((δ : S) * u₁.coeff 0 ^ p ^ m) with hZImpl
  set g := ∑ i ∈ Finset.range (B + 1), (-Z) ^ i with hg
  set mk := Ideal.Quotient.mk (idealInProof_21 p m Γ (Option ι) S B) with hmkImpl
  have hpmImpl : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hZ0 : constantCoeff (-Z) = 0 := by
    rw [map_neg, hZImpl, elimInr_54, map_mul, map_pow, elimInr_33, constantCoeff_X, zero_pow hpmImpl, mul_zero,
      neg_zero]
  have hinv : mk (1 + Z) * mk g = 1 := by
    have h1 := mul_neg_geom_sum (-Z) (B + 1)
    rw [sub_neg_eq_add] at h1
    rw [← map_mul, hg, h1, map_sub, map_one, pow_succ, (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.mul_mem_right _ _ (powMemIdeal_3 hΓ hZ0 B)), sub_zero]
  have hw : (mk (1 + Z) * mk g) ^ (D * ∑ l, (e l).toNat + D * ∑ l, (-e l).toNat) = 1 := by
    rw [hinv, one_pow]
  have logHeightLeFinrank : Polynomial.eval₂ (Int.castRingHom _) Z
      ((1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
        (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat)) =
      (1 + Z) ^ (N + D * ∑ l, (-e l).toNat) * g ^ (D * ∑ l, (e l).toNat) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum, hg]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_X]
  rw [logHeightLeFinrank]
  unfold elimInr_24
  simp only [map_mul, map_pow] at key ⊢
  linear_combination (mk (1 + Z) ^ (D * ∑ l, (-e l).toNat) * mk g ^ (D * ∑ l, (e l).toNat)) * key +
    (mk (C (∏ l, (x l).coeff 0 ^ (D * p ^ m))) * mk (∏ l, (1 + elimInr_33 m (some l)) ^ (D * p ^ m)) *
      mk (ev K _ (elimWittVector_3 p m B δ u u' fun l => (t l).coeff 0) R)) * hw

theorem polynomialEval_3 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {m Γ θ : ℕ} {K S ι η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (hΓ : 1 ≤ Γ) (w : η → WittVector p S)
    (𝔅 : Submodule K S) (a b : ℝ) (s r : S) (F : Polynomial ℤ) (hF : F.coeff 0 = 1)
    (P : idealMvPowerSeries S fun _ : Option ι => m + 1) (J : ProjectiveVarietiesCondition fun _ : Option ι => m + 1)
    (hJImpl : index p m Γ J < (θ + 1) * p ^ m)
    (hlowImpl : ∀ I, index p m Γ I < θ * p ^ m → P.coeff I ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w a)
    (hsr : ∀ j ≤ θ, s * r ^ j ∈ submoduleInProof_17 p K (m + 1) w b) :
    (C s * Polynomial.eval₂ (Int.castRingHom _) (elimInr_54 p m (ι := ι) r) F * P).coeff J -
      s * P.coeff J ∈ 𝔅 * submoduleInProof_17 p K (m + 1) w (a + b) := by
  classical
  set v0 := elimInr_27 m (none : Option ι) with hv0Impl
  have hE : Polynomial.eval₂ (Int.castRingHom _) (elimInr_54 p m (ι := ι) r) F =
      ∑ j ∈ F.support, X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j) := by
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [elimInr_54, elimInr_33, eq_intCast, mul_pow, ← pow_mul, map_mul, map_pow,
        map_intCast, hv0Impl]
    ring
  have hsum : (C s * Polynomial.eval₂ (Int.castRingHom _) (elimInr_54 p m (ι := ι) r) F * P).coeff J =
      ∑ j ∈ F.support, (if Finsupp.single v0 (j * p ^ m) ≤ J then s * ((F.coeff j : S) * r ^ j) *
        P.coeff (J - Finsupp.single v0 (j * p ^ m)) else 0) := by
    rw [hE, Finset.mul_sum, Finset.sum_mul, coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show C s * (X v0 ^ (j * p ^ m) * C ((F.coeff j : S) * r ^ j)) * P =
      monomial (Finsupp.single v0 (j * p ^ m)) (s * ((F.coeff j : S) * r ^ j)) * P by
        rw [← C_mul_X_pow_eq_monomial]; simp only [map_mul]; ring, coeff_monomial_mul']
  obtain ⟨hmono, -, hmul, -⟩ := hSLImpl p K (m + 1) η S w
  have h0 : (0 : ℕ) ∈ F.support := by rw [Polynomial.mem_support_iff, hF]; exact one_ne_zero
  rw [hsum, ← Finset.add_sum_erase _ _ h0]
  simp only [zero_mul, zero_le, ite_true, hF, Int.cast_one, pow_zero, mul_one,
    Finsupp.single_zero, tsub_zero]
  rw [add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
  split_ifs with hle
  · set J' := J - Finsupp.single v0 (j * p ^ m) with hJ'
    have hJJ : J = J' + Finsupp.single v0 (j * p ^ m) :=
      (tsub_add_cancel_of_le hle).symm
    have hidx := indexIdentity_2 (p := p) (Γ := Γ) J' (j * p ^ m)
    rw [← hJJ] at hidx
    have hpmImpl : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    have h2 : j * p ^ m ≤ j * p ^ m * Γ := Nat.le_mul_of_pos_right _ hΓ
    have h5 : p ^ m ≤ j * p ^ m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hj0)
    have h3 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
    have hAlgebraMapIdentity_62 : j ≤ θ := by
      by_contra h
      rw [not_le] at h
      have h1 : (θ + 1) * p ^ m ≤ j * p ^ m := Nat.mul_le_mul_right _ h
      omega
    have hLowIdentity_3 : index p m Γ J' < θ * p ^ m := by omega
    have hcoefImpl := hlowImpl J' hLowIdentity_3
    have hSqrtEqSqrtNonneg_5 : s * ((F.coeff j : S) * r ^ j) ∈ submoduleInProof_17 p K (m + 1) w b := by
      have hF' := addMembership_4 hSLImpl (K := K) m w (F.coeff j)
      have := hmul _ _ _ _ hF' (hsr j hAlgebraMapIdentity_62)
      rw [zero_add] at this
      convert this using 1; ring
    have hpr : P.coeff J' * (s * ((F.coeff j : S) * r ^ j)) ∈
        𝔅 * submoduleInProof_17 p K (m + 1) w a * submoduleInProof_17 p K (m + 1) w b := Submodule.mul_mem_mul hcoefImpl hSqrtEqSqrtNonneg_5
    refine (mul_le_mul' le_rfl (Submodule.mul_le.mpr fun x hx y hy => hmul _ _ _ _ hx hy)) ?_
    rw [mul_comm (s * _), ← mul_assoc 𝔅]
    exact hpr
  · exact Submodule.zero_mem _

theorem elimInrMemSubmodule {p : ℕ} [Fact p.Prime] {m b δ D k θ : ℕ}
    {K S ι κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι]
    (hδ : δ = 0 ∨ δ = 1)
    (R : idealMvPowerSeries K fun _ : Option ι ⊕ ι => m + 1) (aevalCoeff_5 : R ∈ submoduleDep p (fun _ : Option ι ⊕ ι => m + 1) K 1 k)
    (u : WittVector p S) (u' t : Pt p ι S) (y : Option ι × κ → WittVector p S)
    (J : ProjectiveVarietiesCondition fun _ : Option ι => m + 1) (hJImpl : finsuppWeight_3 p J < (θ + 1) * p ^ m) :
    (elimInr_24 p m b δ D R u u' fun l => (t l).coeff 0).coeff J ∈
      submoduleInProof_17 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          (k + θ + 1 : ℕ) := by
  classical
  set evalEqZero_3 : (Option ι ⊕ ι) ⊕ Option ι × κ → WittVector p S :=
    Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with hfam
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) evalEqZero_3 with hφ
  set U := aevalIdentity_149 p m K ι κ with hU
  have hdegImpl := elimInrMemAdd (κ := κ) b δ D k θ hδ R aevalCoeff_5 J hJImpl
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × κ, ∀ j (hj : j < m + 1),
      φ (X (σ := elimInr fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) ⟨(v, j), hj⟩) =
        (evalEqZero_3 v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, rowInProof (m + 1) (WittVector.map (φ : _ →+* S) (U v)) (evalEqZero_3 v) := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [hU, aevalIdentity_149, aevalIdentity, WittVector.coeff_mk, dite_eq_left hj]
    exact hX v j hj
  have ht0Impl : (φ : _ →+* S) ∘ (fun l => (U (.inl (.inr l))).coeff 0) = fun l => (t l).coeff 0 :=
    funext fun l => by
      have := hE (.inl (.inr l)) 0 (Nat.succ_pos m)
      rw [WittVector.map_coeff] at this
      exact this
  have hW : MvPolynomial.map (φ : _ →+* S) (elimInr_24 p m b δ D R (U (.inl (.inl none)))
      (fun l => U (.inl (.inl (some l)))) (fun l => (U (.inl (.inr l))).coeff 0)) =
      elimInr_24 p m b δ D R u u' fun l => (t l).coeff 0 := by
    unfold elimInr_24
    rw [map_mul]
    congr 1
    · simp [map_prod, map_pow, map_add, map_one, elimInr_33, map_X]
    · have h1 := PrimeCharPCondition_12.aevalIdentity_11
          (MvPolynomial.mapAlgHom (σ := elimInr fun _ : Option ι => m + 1) φ)
        (elimWittVector_3 p m b δ (U (.inl (.inl none))) (fun l => U (.inl (.inl (some l))))
          (fun l => (U (.inl (.inr l))).coeff 0)) R
      have hmapImpl : (MvPolynomial.mapAlgHom (σ := elimInr fun _ : Option ι => m + 1) φ).toRingHom =
          MvPolynomial.map (φ : _ →+* S) := RingHom.ext fun P => by simp
      rw [hmapImpl, mvPolynomialEqWittVector_2, ht0Impl] at h1
      rw [MvPolynomial.mapAlgHom_apply] at h1
      rw [h1]
      exact wittVectorTruncateEq m b δ (hE _) (fun l => hE _) _ R
  rw [← hW, coeff_map]
  exact Submodule.mem_map_of_mem hdegImpl

end ConstantCoeffApplyTeichmullerTheory

end Arithmetic.FixedDegree
