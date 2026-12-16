module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.IsFrobeniusAt
public import P.EllipticGaloisImages.TorsionQExpansions.ZModNeSubring
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical WithZero

@[instance_reducible]
private noncomputable def mulActionZMod (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    show ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    show ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma zModNeZero_4 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have hdetImpl : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdetImpl, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma mvPolynomialEqPolynomial_3 {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset (Equiv.Perm ι))
    (f : ι → ℍ → ℂ) (τ : ℍ) (a : ι) (g : Option ι → Polynomial ℂ) (hg0 : g none = Polynomial.X)
    (hg1 : ∀ b, g (some b) = if b = a then 1 else 0) :
    MvPolynomial.eval₂Hom Polynomial.C g (∏ e ∈ S, (MvPolynomial.X none -
      ∑ b, MvPolynomial.X (some b) * MvPolynomial.C (f (e b) τ))) =
    ∏ e ∈ S, (Polynomial.X - Polynomial.C (f (e a) τ)) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, hg0,
    hg1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma isIntegralInProof_14 {p : ℕ} [Fact p.Prime] {y : ℂ}
    (hy : y ∈ subringInProof_6 p) : IsIntegral ℤ y := by
  have hle : subringInProof_6 p ≤ (integralClosure ℤ ℂ).toSubring := by
    unfold subringInProof_6
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have hpowImpl : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    show IsIntegral ℤ _
    refine ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [hpowImpl]
  exact hle hy

private lemma valuationLeOne_37 (hT : KroneckerSymmetricSeparationData) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (w' : HeightOneSpectrum (𝓞 M)) (τ₀ : ℍ) (j₀ : M)
    (hMulLeAdd : ιM j₀ = modularFormDiscriminant τ₀) (hj₁ : w'.valuation M j₀ ≤ 1) {a : Fin 2 → ZMod p} (ha : a ≠ 0)
    (y : M) (hy : ιM y = corollariesInProof_2 0 p * periodPair_2 0 p a τ₀) : w'.valuation M y ≤ 1 := by
  set T := (w'.valuation M).integer
  have hValuationIdentity_12 : (w'.valuation M).Integers T := Valuation.integer.integers _
  have hinj : Function.Injective ιM := ιM.injective
  set R : Subring ℂ := T.map ιM
  set B : Subalgebra R ℂ := integralClosure R ℂ
  have hAB : ∀ z ∈ subringInProof_6 p, z ∈ B := fun z hz =>
    (isIntegralInProof_14 hz).tower_top
  have hjR : modularFormDiscriminant τ₀ ∈ R := hMulLeAdd ▸ ⟨j₀, hj₁, rfl⟩
  have hValuationEqBy_6 : modularFormDiscriminant τ₀ ∈ B := isIntegral_algebraMap (R := R) (x := ⟨modularFormDiscriminant τ₀, hjR⟩)
  let _ := mulActionZMod p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (corollariesInProof_2 0 p : ℂ) * periodPair_2 0 p b τ
  have hexpImpl : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ subringInProof_6 p) ∧ SummableExpCondition p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := hT.symmetricInProof_2 0 p b hb
      have h1 : Ξ b = fun τ => (corollariesInProof_2 0 p : ℂ) * periodPair_2 0 p b τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, zModNeZero_4 g hb, ↓reduceIte]
      rw [hT.symmetricInProof 0 p g b τ]
  obtain ⟨H, hH⟩ := hT.symmetric (subringInProof_6 p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos hexpImpl hinv
  let ψ : Polynomial (subringInProof_6 p) →+* B :=
    Polynomial.eval₂RingHom ((subringInProof_6 p).subtype.codRestrict B fun z => hAB z z.2)
      ⟨modularFormDiscriminant τ₀, hValuationEqBy_6⟩
  have hψ : (algebraMap B ℂ).comp ψ =
      Polynomial.eval₂RingHom (subringInProof_6 p).subtype (modularFormDiscriminant τ₀) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
      rfl
    · simp [ψ]
  let gBImpl : Option (Fin 2 → ZMod p) → Polynomial B :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let maxInProof_7 : Option (Fin 2 → ZMod p) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial B := MvPolynomial.eval₂Hom Polynomial.C gBImpl (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option (Fin 2 → ZMod p)) B,
      (MvPolynomial.eval₂Hom Polynomial.C gBImpl Hc).map (algebraMap B ℂ) =
        MvPolynomial.eval₂Hom Polynomial.C maxInProof_7 (MvPolynomial.map (algebraMap B ℂ) Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [gBImpl, maxInProof_7]
      | some b => by_cases h : b = a <;> simp [gBImpl, maxInProof_7, h]
  have hQ := congrArg (MvPolynomial.eval₂Hom Polynomial.C maxInProof_7) (hH τ₀)
  rw [← hψ, ← MvPolynomial.map_map, ← key,
    mvPolynomialEqPolynomial_3 _ _ _ a maxInProof_7 rfl fun b => rfl] at hQ
  have hmonImpl : (Q.map (algebraMap B ℂ)).Monic := by
    rw [← hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have isMaximalInProof_12 : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective hmonImpl
  have oneLeExpExp : (Q.map (algebraMap B ℂ)).eval (Ξ a τ₀) = 0 := by
    rw [← hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    refine Finset.mem_filter.2 ⟨?_, 1, fun b => one_smul _ b⟩
    convert Finset.mem_univ (Equiv.refl (Fin 2 → ZMod p))
  have hBBound_8 : IsIntegral B (Ξ a τ₀) := ⟨Q, isMaximalInProof_12, by rw [← Polynomial.eval_map]; exact oneLeExpExp⟩
  obtain ⟨P, hSubringGtMvPolynomial, hP⟩ : IsIntegral R (Ξ a τ₀) := isIntegral_trans _ hBBound_8
  let eT : T ≃+* R := T.equivMapOfInjective ιM hinj
  have hReduceIteIdentity : ιM y = Ξ a τ₀ := by simp only [hy, Ξ, ha, ↓reduceIte]
  have hint : IsIntegral T y := by
    refine ⟨P.map (eT.symm : R →+* T), hSubringGtMvPolynomial.map _, hinj ?_⟩
    rw [Polynomial.hom_eval₂, map_zero, hReduceIteIdentity, Polynomial.eval₂_map, ← hP]
    congr 1
    ext x
    change ιM ((eT.symm x : T) : M) = (x : ℂ)
    rw [← Subring.coe_equivMapOfInjective_apply T ιM hinj, RingEquiv.apply_symm_apply]
  exact hValuationIdentity_12.mem_of_integral hint

private lemma valuationEqOne_93 {M : Type} [Field M] [NumberField M] {p : ℕ}
    {w' : HeightOneSpectrum (𝓞 M)} (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) {n : ℕ}
    (hn : n ∣ 6 * p) : w'.valuation M (n : M) = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [← map_natCast (algebraMap (𝓞 M) M), HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  exact hw' (by rw [hk, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ h)

private lemma xEqOne_2 {x : ℤᵐ⁰} (h : x ^ 12 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx (by norm_num)).ne
  · exact hx
  · exact absurd h (one_lt_pow' hx (by norm_num)).ne'

theorem valuationEqOne_30 (hT : KroneckerSymmetricSeparationData) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (w' : HeightOneSpectrum (𝓞 M))
    (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) (τ₀ : ℍ) (j₀ : M) (hMulLeAdd : ιM j₀ = modularFormDiscriminant τ₀)
    (hValuationIdentity_14 : w'.valuation M j₀ = 1) (valuationInProof_100 : w'.valuation M (j₀ - 1728) = 1)
    (Ξ : (Fin 2 → ZMod p) → M) (powerSeriesCoeff_13 : ∀ v, v ≠ 0 → ιM (Ξ v) = corollariesInProof_2 0 p * periodPair_2 0 p v τ₀)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    w'.valuation M (Ξ a - Ξ b) = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hinj : Function.Injective ιM := ιM.injective
  have hEquivIdentity_7 : w'.valuation M ((12 * p : ℕ) : M) = 1 := by
    rw [show 12 * p = 2 * (6 * p) by ring, Nat.cast_mul, map_mul,
      valuationEqOne_93 hw' (Dvd.dvd.mul_right (by norm_num) p),
      valuationEqOne_93 hw' dvd_rfl, one_mul]
  have hvp : w'.valuation M (p : M) = 1 := valuationEqOne_93 hw' (dvd_mul_left p 6)
  have hj0 : j₀ ≠ 0 := fun h => by simp [h] at hValuationIdentity_14
  have hj1 : j₀ - 1728 ≠ 0 := fun h => by simp [h] at valuationInProof_100
  set c₄ := periodPair_6 τ₀ with periodPair_45
  set c₆ := periodPair_8 τ₀ with periodPair_43
  set Δ := periodPair_5 τ₀ with periodPair_44
  have hJImpl : c₄ ^ 3 / Δ = ιM j₀ := by rw [hMulLeAdd, ← hT.periodPair_7 τ₀]; rfl
  have hMapNeZeroDistinct : ιM j₀ ≠ 0 := (map_ne_zero ιM).2 hj0
  have hΔ : Δ ≠ 0 := fun h => hMapNeZeroDistinct (by rw [← hJImpl, h, div_zero])
  have hc₄ : c₄ ≠ 0 := fun h => hMapNeZeroDistinct (by rw [← hJImpl, h]; simp)
  have hrel : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2 := by
    rw [periodPair_44, periodPair_5]; ring
  have hJ' : c₆ ^ 2 / Δ = ιM (j₀ - 1728) := by
    rw [map_sub, ← hJImpl, map_ofNat, eq_comm, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination -hrel
  have hValueNeZero_19 : c₆ ≠ 0 := fun h =>
    (map_ne_zero ιM).2 hj1 (by rw [← hJ', h]; simp)
  set D : M := ((12 * p : ℕ) : M) ^ 12 * j₀ ^ 4 * (j₀ - 1728) ^ 6 with discrInProof_5
  have rationalInProof_3 : w'.valuation M D = 1 := by
    simp only [discrInProof_5, map_mul, map_pow, hEquivIdentity_7, hValuationIdentity_14, valuationInProof_100, one_pow, one_mul]
  have hD0 : D ≠ 0 := fun h => by simp [h] at rationalInProof_3
  let U : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → M := fun x => (Ξ x.1 - Ξ x.2) ^ 12 / D
  have hZMod_10 : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      ιM (U x) = periodPair_9 p x.1 x.2 τ₀ := by
    intro x h₁ h₂
    have hPowIdentity_184 : ιM D = ((12 * p : ℕ) : ℂ) ^ 12 * (c₄ ^ 3 / Δ) ^ 4 * (c₆ ^ 2 / Δ) ^ 6 := by
      rw [hJImpl, hJ', discrInProof_5]; simp only [map_mul, map_pow, map_natCast]
    have h12 : ((12 * p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    simp only [U, map_div₀, map_pow, map_sub, powerSeriesCoeff_13 _ h₁, powerSeriesCoeff_13 _ h₂, hPowIdentity_184]
    simp only [corollariesInProof_2, periodPair_2, periodPair_9, Fin.val_zero, zero_add, pow_one]
    rw [← periodPair_45, ← periodPair_43, ← periodPair_44]
    field_simp
  have hValuationIdentity_47 : ∀ v, v ≠ 0 → w'.valuation M (Ξ v) ≤ 1 := fun v hvImpl =>
    valuationLeOne_37 hT ιM p w' τ₀ j₀ hMulLeAdd hValuationIdentity_14.le hvImpl (Ξ v) (powerSeriesCoeff_13 v hvImpl)
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w'.valuation M (U x) ≤ 1 := by
    intro x h₁ h₂
    simp only [U, map_div₀, map_pow, rationalInProof_3, div_one]
    refine pow_le_one' ((w'.valuation M).map_sub _ _ |>.trans (max_le (hValuationIdentity_47 _ h₁) (hValuationIdentity_47 _ h₂))) _
  obtain ⟨s, k, m, c, y, hasImpl, hk, hs, -, hy, hcyImpl, hprodImpl⟩ :=
    zModNeSubring hT.symmetric hT.prodEqCard p a b ha hb hab hab'
  set u : M := (∏ x ∈ s, (p : M) ^ 24 * U x) ^ k with hu
  have hSymmetric : ιM u = c := by
    rw [← hprodImpl τ₀, hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (hZMod_10 x (hs x hx).1 (hs x hx).2.1)
  have hc0 : c ≠ 0 := by
    intro h
    have hp' : ((p : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp0)
    exact hp' (by rw [← hcyImpl, h, zero_mul])
  have hu0 : u ≠ 0 := fun h => hc0 (by rw [← hSymmetric, h, map_zero])
  set y' : M := (p : M) ^ m / u with symmetricInProof_11
  have hSymmetric_2 : ιM y' = y := by
    rw [symmetricInProof_11, map_div₀, map_pow, map_natCast, hSymmetric, ← hcyImpl]
    field_simp
  have hIsIntegralEqNonnegativeGt : IsIntegral ℤ y' :=
    (isIntegral_algHom_iff ιM.toIntAlgHom hinj).1 (hSymmetric_2 ▸ isIntegralInProof_14 hy)
  have hHyIdentity_2 : w'.valuation M y' ≤ 1 := w'.valuation_le_one (⟨y', hIsIntegralEqNonnegativeGt⟩ : 𝓞 M)
  have huy : u * y' = (p : M) ^ m := by rw [symmetricInProof_11, mul_div_cancel₀ _ hu0]
  have hgeImpl : 1 ≤ w'.valuation M u := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w'.valuation M) huy
    rw [map_mul, map_pow (w'.valuation M) (p : M) m, hvp, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt hHyIdentity_2).ne h
  have hvu : w'.valuation M u = (∏ x ∈ s, w'.valuation M (U x)) ^ k := by
    rw [hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, hvp, one_pow, one_mul]
  have hValuationIdentity_41 : w'.valuation M (U (a, b)) = 1 := by
    refine le_antisymm (hint (a, b) ha hb) (not_lt.1 fun hlt => ?_)
    have hlt' : ∏ x ∈ s, w'.valuation M (U x) < 1 := by
      rw [← Finset.mul_prod_erase s _ hasImpl]
      refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
      have hxs := hs x (Finset.mem_of_mem_erase hx)
      exact hint x hxs.1 hxs.2.1
    have h := pow_lt_one₀ zero_le hlt' hk.ne'
    rw [← hvu] at h
    exact absurd hgeImpl (not_le.2 h)
  have hpowImpl : (Ξ a - Ξ b) ^ 12 = U (a, b) * D := by
    simp only [U]
    rw [div_mul_cancel₀ _ hD0]
  have h12 : w'.valuation M (Ξ a - Ξ b) ^ 12 = 1 := by
    rw [← map_pow, hpowImpl, map_mul, hValuationIdentity_41, rationalInProof_3, one_mul]
  exact xEqOne_2 h12

end Corollaries
