import P.NumberFieldAbc.DenominatorBounds.EffectiveFormExplicitInequalities
import P.EffectiveVojtaInequality.DegreeOneTransfer.ADvdTotalDegree

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V
open Arithmetic.V.EffectiveForm (Bounded)

private theorem supportLeSum_3 {σ τ F : Type} [Field F]
    (ψ : σ → MvPolynomial τ F) {k : ℕ}
    (hψ : ∀ i, (ψ i).totalDegree ≤ k) (s : σ →₀ ℕ) :
    (∏ i ∈ s.support, ψ i ^ s i).totalDegree ≤ (s.sum fun _ e => e) * k := by
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hψ i))

private theorem aDvdPow {A : Type} [CommRing A] [IsDomain A]
    {d a : A} (hd : d ≠ 0) (h : IsUnit (algebraMap A (Localization.Away d) a)) :
    ∃ n : ℕ, a ∣ d ^ n := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.surj (Submonoid.powers d) (↑u⁻¹ : Localization.Away d)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨n, r, IsLocalization.injective (Localization.Away d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd) ?_⟩
  simp only at hrs
  rw [hn, map_mul, ← hrs, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

private theorem evalEqDerivation_6 {α β τ F T : Type} [Field F] [CommRing T]
    (p : MvPolynomial (α ⊕ β) ℤ) (ψ : α ⊕ β → MvPolynomial τ F) (k : MvPolynomial τ F →+* T) :
    k (eval₂ ((C : F →+* MvPolynomial τ F).comp (Int.castRingHom F)) ψ p) =
      derivationInProof_2 (fun a => k (ψ (.inl a))) (fun b => k (ψ (.inr b))) p := by
  rw [eval₂_comp_left, derivationInProof_2, coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    cases i <;> rfl

theorem derivationEqInl_2 {γ ι ω : Type} [Fintype ι] [Fintype ω] {g : ℕ}
    (den : MvPolynomial (Option γ ⊕ (Option ι ⊕ ω)) ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hden : Bounded g den)
    (hP : Bounded g P)
    (hx₀ : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Option ι ⊕ ω → R),
      IsUnit (derivationInProof_2 c' x den) → IsUnit (x (.inl none)))
    (hunit : ∀ (R : Type) [CommRing R] (c' : Option γ → R) (c : γ → R) (x : Option ι ⊕ ω → R) (t : ι → R),
      (∀ a, c' (some a) = c' none * c a) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      IsUnit (derivationInProof_2 c' x den) → IsUnit (derivationInProof_2 c t P))
    {F : Type} [Field F] (c' : Option γ → F) (c : γ → F) (hc : ∀ a, c' (some a) = c' none * c a) :
    ∃ (v w : MvPolynomial (Option ι ⊕ ω) F) (m : ℕ), v.totalDegree ≤ g ∧ w.totalDegree ≤ (g + 2) ^ 3 ∧
      m ≤ (g + 2) ^ 3 ∧ ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S) (e : S),
        derivationInProof_2 (fun o => algebraMap F S (c' o)) x den * e = 1 →
        x (.inl none) * (aeval x v * e) = 1 ∧
        derivationInProof_2 (fun a => algebraMap F S (c a)) (fun l => x (.inl (some l)) * (aeval x v * e)) P *
          (aeval x w * e ^ m) = 1 := by
  classical
  set mvPolynomialInProof_1062 : Option γ ⊕ (Option ι ⊕ ω) → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun o => C (c' o)) X with differentiableOnInProof_13
  set d : MvPolynomial (Option ι ⊕ ω) F :=
    eval₂ ((C : F →+* MvPolynomial (Option ι ⊕ ω) F).comp (Int.castRingHom F)) mvPolynomialInProof_1062 den with hSubEqD
  have hGetDEqAeval : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T),
      k d = derivationInProof_2 (fun o => k (C (c' o))) (fun i => k (X i)) den := fun T _ k =>
    evalEqDerivation_6 den mvPolynomialInProof_1062 k
  have hdSImpl : ∀ (S : Type) [Field S] [Algebra F S] (x : Option ι ⊕ ω → S),
      aeval x d = derivationInProof_2 (fun o => algebraMap F S (c' o)) x den := by
    intro S _ _ x
    rw [show aeval x d = (aeval x).toRingHom d from rfl, hGetDEqAeval]
    congr 1
    simp
  by_cases hd0Impl : d = 0
  · refine ⟨0, 0, 0, by simp, by simp, Nat.zero_le _, ?_⟩
    intro S _ _ x e h
    rw [← hdSImpl, hd0Impl, map_zero, zero_mul] at h
    exact absurd h zero_ne_one
  have hMinpolyEqNatDegree_2 : d.totalDegree ≤ g := by
    rw [hSubEqD, eval₂_eq]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [RingHom.comp_apply, totalDegree_C, zero_add]
    refine (supportLeSum_3 mvPolynomialInProof_1062 (k := 1) ?_ s).trans ?_
    · rintro (o | i) <;> simp [mvPolynomialInProof_1062, totalDegree_C, totalDegree_X]
    · rw [mul_one]
      exact (le_totalDegree hs).trans hden.1
  set R := Localization.Away d
  set k : MvPolynomial (Option ι ⊕ ω) F →+* R := algebraMap _ R with hk
  have factorialInProof_2 : IsUnit (k d) := IsLocalization.Away.algebraMap_isUnit d
  obtain ⟨ε, hε⟩ : ∃ ε, k d * ε = 1 := factorialInProof_2.exists_right_inv
  have hIsUnitIdentity_13 : IsUnit (k (X (.inl none))) :=
    hx₀ R (fun o => k (C (c' o))) (fun i => k (X i)) (by rw [← hGetDEqAeval]; exact factorialInProof_2)
  obtain ⟨n0, hn0Impl⟩ := aDvdPow hd0Impl hIsUnitIdentity_13
  have h1 := aDvdTotalDegree hd0Impl hn0Impl
  rw [totalDegree_X, pow_one] at h1
  obtain ⟨v, hvImpl⟩ := h1
  have hTotalDegreeIdentity_9 : v.totalDegree ≤ g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ hvImpl.symm) hd0Impl).trans hMinpolyEqNatDegree_2
  set isAlgClosedLift_4 : γ ⊕ ι → MvPolynomial (Option ι ⊕ ω) F :=
    Sum.elim (fun a => C (c a) * d) (fun l => X (.inl (some l)) * v) with hBallMembership_8
  set b : MvPolynomial (Option ι ⊕ ω) F := ∑ s ∈ P.support,
      C ((P.coeff s : ℤ) : F) * (∏ i ∈ s.support, isAlgClosedLift_4 i ^ s i) *
        d ^ (P.totalDegree - s.sum fun _ e => e)
    with hcposInProof_3
  have hMvPolynomial : ∀ (T : Type) [CommRing T] (k : MvPolynomial (Option ι ⊕ ω) F →+* T) (ε : T),
      k d * ε = 1 →
      k b = k d ^ P.totalDegree *
        derivationInProof_2 (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P := by
    intro T _ k ε hε
    have hψ : ∀ i, Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i =
        k (isAlgClosedLift_4 i) * ε := by
      rintro (a | l)
      · simp only [hBallMembership_8, Sum.elim_inl, map_mul]
        rw [mul_assoc, hε, mul_one]
      · rfl
    rw [derivationInProof_2, coe_eval₂Hom, eval₂_eq, Finset.mul_sum, hcposInProof_3, map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsdImpl : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have key : k d ^ P.totalDegree * ε ^ (s.sum fun _ e => e) =
        k d ^ (P.totalDegree - s.sum fun _ e => e) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsdImpl, pow_add, mul_assoc, ← mul_pow, hε, one_pow, mul_one]
    have hprodImpl : ∏ i ∈ s.support,
        Sum.elim (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) i ^ s i =
        (∏ i ∈ s.support, k (isAlgClosedLift_4 i) ^ s i) * ε ^ (s.sum fun _ e => e) := by
      simp only [hψ, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [hprodImpl]
    simp only [map_mul, map_prod, map_pow, eq_intCast, map_intCast]
    rw [← key]
    simp only [Finsupp.sum]
    ring
  have hTotalDegreeEqBy_8 : ∀ i, (isAlgClosedLift_4 i).totalDegree ≤ g + 1 := by
    rintro (a | l)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C]
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
  have hTotalDegreeEqBy_9 : b.totalDegree ≤ g * (g + 1) := by
    rw [hcposInProof_3]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    have hsdImpl : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
    have hdP : P.totalDegree ≤ g := hP.1
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_C _).le
      (supportLeSum_3 isAlgClosedLift_4 hTotalDegreeEqBy_8 s))) ((totalDegree_pow _ _).trans
        (Nat.mul_le_mul_left _ hMinpolyEqNatDegree_2))).trans ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hsdImpl
    rw [hr, Nat.add_sub_cancel_left]
    nlinarith
  have hAsIdealIff : IsUnit (derivationInProof_2 (fun a => k (C (c a))) (fun l => k (X (.inl (some l)) * v) * ε) P) := by
    refine hunit R (fun o => k (C (c' o))) (fun a => k (C (c a))) (fun i => k (X i)) _ ?_ ?_ ?_
    · intro a
      rw [hc, map_mul, map_mul]
    · intro l
      have hd2Impl : k d = k (X (.inl none)) * k v := by
        rw [← map_mul, ← hvImpl]
      have : k (X (.inl none)) * (k (X (.inl (some l)) * v) * ε) =
          k (X (.inl (some l))) * (k d * ε) := by
        rw [hd2Impl, map_mul]
        ring
      rw [this, hε, mul_one]
    · rw [← hGetDEqAeval]
      exact factorialInProof_2
  have hbu : IsUnit (k b) := by
    rw [hMvPolynomial R k ε hε]
    exact (factorialInProof_2.pow _).mul hAsIdealIff
  obtain ⟨N, hN⟩ := aDvdPow hd0Impl hbu
  obtain ⟨w₀, hw₀⟩ := aDvdTotalDegree hd0Impl hN
  have hTotalDegreeIdentity_10 : w₀.totalDegree ≤ b.totalDegree * g :=
    (totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ hw₀.symm) (pow_ne_zero _ hd0Impl)).trans
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hMinpolyEqNatDegree_2))
  have hdP : P.totalDegree ≤ g := hP.1
  refine ⟨v, w₀ * d ^ P.totalDegree, b.totalDegree, hTotalDegreeIdentity_9, ?_, ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ((add_le_add hTotalDegreeIdentity_10 ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ hMinpolyEqNatDegree_2))).trans ?_)
    have h1 := Nat.mul_le_mul_right g hTotalDegreeEqBy_9
    have h2 := Nat.mul_le_mul_right g hdP
    nlinarith
  · nlinarith
  · intro S _ _ x e hde
    have hd' : aeval x d * e = 1 := by
      rw [hdSImpl]
      exact hde
    have hInlEqAeval : x (.inl none) * aeval x v = aeval x d := by
      rw [hvImpl, map_mul, aeval_X]
    refine ⟨by rw [← mul_assoc, hInlEqAeval, hd'], ?_⟩
    have hb' := hMvPolynomial S (aeval x).toRingHom e hd'
    have hw : aeval x d ^ b.totalDegree = aeval x b * aeval x w₀ := by
      rw [← map_pow, hw₀, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, map_mul, aeval_X] at hb'
    rw [map_mul, map_pow]
    calc _ = aeval x b * aeval x w₀ * e ^ b.totalDegree := by
            rw [hb']
            simp only [mul_assoc]
            ring
      _ = 1 := by rw [← hw, ← mul_pow, hd', one_pow]

end Arithmetic.FixedDegree
