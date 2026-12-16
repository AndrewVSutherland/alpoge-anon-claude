module
public import P.EllipticGaloisImages.QExpansionPrinciple.ZModPeriodPairCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
import P.EllipticGaloisImages.TateParameters.AlgebraMapXRep
import P.EllipticGaloisImages.QExpansionPrinciple.HeightOneSpectrumMembership
import P.EllipticGaloisImages.TateParameters.JInvIdentity
import P.EllipticGaloisImages.QExpansionPrinciple.UpperHalfPlaneIdentity
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Linear

variable {ι : Type} [Fintype ι]

private noncomputable def mvPolynomialInProof_335 {R : Type} [CommRing R] (E : Finset (Equiv.Perm ι))
    (y : ι → R) : MvPolynomial (Option ι) R :=
  ∏ e ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a)))

private lemma mvPolynomialIdentity_113 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map f (mvPolynomialInProof_335 E y) = mvPolynomialInProof_335 E (f ∘ y) := by
  simp [mvPolynomialInProof_335, map_prod, map_sub, map_sum, map_mul]

private lemma mvPolynomialIdentity_102 {K S A : Type} [CommRing K] [CommRing S] [CommRing A]
    (f : K →+* S) (hf : Function.Injective f) (φ : A →+* K) (j : K) {E : Finset (Equiv.Perm ι)}
    (H : MvPolynomial (Option ι) (Polynomial A)) {y : ι → K}
    (h : mvPolynomialInProof_335 E (f ∘ y) = MvPolynomial.map (Polynomial.eval₂RingHom (f.comp φ) (f j)) H) :
    mvPolynomialInProof_335 E y = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H := by
  apply MvPolynomial.map_injective f hf
  have e : f.comp (Polynomial.eval₂RingHom φ j) = Polynomial.eval₂RingHom (f.comp φ) (f j) :=
    Polynomial.ringHom_ext (fun c => by simp) (by simp)
  rw [mvPolynomialIdentity_113, MvPolynomial.map_map, e, h]

private lemma isIntegralInProof_39 {R K A : Type} [CommRing R] [Field K] [Algebra R K]
    [CommRing A] (hR : Function.Injective (algebraMap R K)) (φ : A →+* R) (j : R)
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) (H : MvPolynomial (Option ι) (Polynomial A))
    {y : ι → K}
    (h : mvPolynomialInProof_335 E y = MvPolynomial.map ((algebraMap R K).comp (Polynomial.eval₂RingHom φ j)) H)
    (a : ι) : IsIntegral R (y a) := by
  let matrixGeneralLinearGroup_2 : Option ι → Polynomial R := fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let dotProductInProof : Option ι → Polynomial K := fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C matrixGeneralLinearGroup_2 (MvPolynomial.map (Polynomial.eval₂RingHom φ j) H)
  have key : (Polynomial.mapRingHom (algebraMap R K)).comp (MvPolynomial.eval₂Hom Polynomial.C matrixGeneralLinearGroup_2) =
      (MvPolynomial.eval₂Hom Polynomial.C dotProductInProof).comp (MvPolynomial.map (algebraMap R K)) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp) (fun o => ?_)
    cases o with
    | none => simp [matrixGeneralLinearGroup_2, dotProductInProof]
    | some b => by_cases hb : b = a <;> simp [matrixGeneralLinearGroup_2, dotProductInProof, hb]
  have hQ : Q.map (algebraMap R K) = ∏ e ∈ E, (Polynomial.X - Polynomial.C (y (e a))) := by
    have := congrArg (fun f => f (MvPolynomial.map (Polynomial.eval₂RingHom φ j) H)) key
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom] at this
    rw [this, MvPolynomial.map_map, ← h]
    simp [mvPolynomialInProof_335, map_prod, dotProductInProof, ite_mul, Finset.sum_ite_eq']
  have hmonImpl : (Q.map (algebraMap R K)).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  refine ⟨Q, Polynomial.monic_of_injective hR hmonImpl, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hQ, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hE (by simp)

end Linear

private def idealInteger {K : Type} [Field K] (v : Valuation K ℝ≥0) : Ideal v.integer where
  carrier := {x | v (x : K) < 1}
  add_mem' {x y} hx hy := by
    change v ((x : K) + y) < 1
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' c x hx := by
    change v ((c : K) * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (show v (c : K) ≤ 1 from c.2)) hx

private lemma idealIntegerIsPrime {K : Type} [Field K] (v : Valuation K ℝ≥0) :
    (idealInteger v).IsPrime where
  ne_top' h := by
    have h1 : (1 : v.integer) ∈ idealInteger v := h ▸ Submodule.mem_top
    change v ((1 : v.integer) : K) < 1 at h1
    simp at h1
  mem_or_mem' {x y} hxy := by
    by_contra hn
    rcases not_or.1 hn with ⟨hx, hy⟩
    change ¬ v (x : K) < 1 at hx
    change ¬ v (y : K) < 1 at hy
    change v ((x : K) * y) < 1 at hxy
    have hx1 : v (x : K) ≤ 1 := x.2
    have hy1 : v (y : K) ≤ 1 := y.2
    rw [map_mul, le_antisymm hx1 (not_lt.1 hx), le_antisymm hy1 (not_lt.1 hy), one_mul] at hxy
    exact lt_irrefl _ hxy

private lemma subBound_27 {ι : Type} [Fintype ι] {K A : Type} [Field K]
    [CommRing A] (v : Valuation K ℝ≥0) (φ : A →+* K) (hφ : ∀ c, v (φ c) ≤ 1)
    {E : Finset (Equiv.Perm ι)} (hE : 1 ∈ E) (H : MvPolynomial (Option ι) (Polynomial A))
    {j₁ j₀ : K} (hj₁ : v j₁ ≤ 1) (hMulLeAdd : v j₀ ≤ 1) (hj : v (j₁ - j₀) < 1) {y₁ y₀ : ι → K}
    (h₁ : mvPolynomialInProof_335 E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φ j₁) H)
    (h₀ : mvPolynomialInProof_335 E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φ j₀) H) :
    ∃ e ∈ E, ∀ a, v (y₀ (e a)) ≤ 1 ∧ v (y₁ a - y₀ (e a)) < 1 := by
  let O := v.integer
  let powerSeriesCoeff_15 : A →+* O := φ.codRestrict O hφ
  have hPowerSeriesIdentity_5 : ∀ c, (powerSeriesCoeff_15 c : K) = φ c := fun c => rfl
  have hψ : ∀ (j : K) (hj : v j ≤ 1),
      O.subtype.comp (Polynomial.eval₂RingHom powerSeriesCoeff_15 ⟨j, hj⟩) = Polynomial.eval₂RingHom φ j :=
    fun j hj => Polynomial.ringHom_ext (fun c => by simp [hPowerSeriesIdentity_5]) (by simp)
  have hint : ∀ (j : K) (hj : v j ≤ 1) (y : ι → K),
      mvPolynomialInProof_335 E y = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H → ∀ a, v (y a) ≤ 1 := by
    intro j hj y h a
    have hI := isIntegralInProof_39 (R := O) Subtype.val_injective powerSeriesCoeff_15 ⟨j, hj⟩ hE H (y := y)
      (by rw [h, show (algebraMap O K).comp (Polynomial.eval₂RingHom powerSeriesCoeff_15 ⟨j, hj⟩) =
        Polynomial.eval₂RingHom φ j from hψ j hj]) a
    exact (Valuation.integer.integers v).mem_of_integral hI
  have hi₁ := hint j₁ hj₁ y₁ h₁
  have hi₀ := hint j₀ hMulLeAdd y₀ h₀
  let Y₁ : ι → O := fun a => ⟨y₁ a, hi₁ a⟩
  let Y₀ : ι → O := fun a => ⟨y₀ a, hi₀ a⟩
  have hO : ∀ (j : K) (hj : v j ≤ 1) (Y : ι → O),
      mvPolynomialInProof_335 E (O.subtype ∘ Y) = MvPolynomial.map (Polynomial.eval₂RingHom φ j) H →
        mvPolynomialInProof_335 E Y = MvPolynomial.map (Polynomial.eval₂RingHom powerSeriesCoeff_15 ⟨j, hj⟩) H :=
    fun j hj Y h => mvPolynomialIdentity_102 O.subtype Subtype.val_injective powerSeriesCoeff_15 ⟨j, hj⟩ H (by
      have e : Polynomial.eval₂RingHom (O.subtype.comp powerSeriesCoeff_15) (O.subtype ⟨j, hj⟩) =
          Polynomial.eval₂RingHom φ j :=
        Polynomial.ringHom_ext (fun c => by simp [hPowerSeriesIdentity_5]) (by simp)
      rw [e]
      exact h)
  have g₁ := hO j₁ hj₁ Y₁ h₁
  have g₀ := hO j₀ hMulLeAdd Y₀ h₀
  have := idealIntegerIsPrime v
  let red := Ideal.Quotient.mk (idealInteger v)
  have hred : red.comp (Polynomial.eval₂RingHom powerSeriesCoeff_15 ⟨j₁, hj₁⟩) =
      red.comp (Polynomial.eval₂RingHom powerSeriesCoeff_15 ⟨j₀, hMulLeAdd⟩) := by
    refine Polynomial.ringHom_ext (fun c => by simp) ?_
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact Ideal.Quotient.eq.2 hj
  let σ : Option ι → MvPolynomial ι (O ⧸ idealInteger v) :=
    fun o => o.elim (∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y₁ a))) MvPolynomial.X
  let subringInProof_10 := MvPolynomial.eval₂Hom (MvPolynomial.C.comp red) σ
  have hVolumeBound : ∀ Y : ι → O, subringInProof_10 (mvPolynomialInProof_335 E Y) = ∏ e ∈ E,
      (∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y₁ a)) -
        ∑ a, MvPolynomial.X a * MvPolynomial.C (red (Y (e a)))) := by
    intro Y
    simp [subringInProof_10, σ, mvPolynomialInProof_335, map_prod]
  have hz₁ : subringInProof_10 (mvPolynomialInProof_335 E Y₁) = 0 := by
    rw [hVolumeBound]
    exact Finset.prod_eq_zero hE (by simp)
  have hz₀ : subringInProof_10 (mvPolynomialInProof_335 E Y₀) = 0 := by
    rw [← hz₁, g₁, g₀]
    simp only [subringInProof_10, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, RingHom.comp_assoc, hred]
  rw [hVolumeBound, Finset.prod_eq_zero_iff] at hz₀
  obtain ⟨e, he, hz⟩ := hz₀
  refine ⟨e, he, fun a => ⟨hi₀ _, ?_⟩⟩
  have hc := congrArg (MvPolynomial.eval fun b => if b = a then (1 : O ⧸ idealInteger v) else 0) hz
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero, sub_eq_zero] at hc
  exact Ideal.Quotient.eq.1 hc

section Helpers

@[instance_reducible]
private noncomputable def mulActionZMod (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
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

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma valuationIdentity_29 {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : AsIdealComapCondition w v) (x : F) :
    w.valuation L (algebraMap F L x) = v.valuation F x ^ v.asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  exact (HeightOneSpectrum.valuation_liesOver L v w x).symm

private lemma vAddIffValuation_2 {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ vAdd v x ↔ v.valuation F x ≤ 1 := by
  unfold vAdd
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma valuationLeOne_3 {v : HeightOneSpectrum (𝓞 F)} (n : ℕ) :
    v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma valuationEqOne_35 {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (hValuationEqOne_2 : vAdd v (6 * p : F) = 0) : v.valuation F (12 * p : F) = 1 := by
  have h6Impl : v.valuation F (6 * p : F) = 1 := by
    have hNeInProof : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold vAdd at hValuationEqOne_2
    rw [← WithZero.exp_log hNeInProof, neg_eq_zero.1 hValuationEqOne_2, WithZero.exp_zero]
  have h2 : v.valuation F (2 : F) ≤ 1 := by exact_mod_cast valuationLeOne_3 (v := v) 2
  have h3 : v.valuation F (3 * p : F) ≤ 1 := by
    exact_mod_cast valuationLeOne_3 (v := v) (3 * p)
  have h2' : v.valuation F (2 : F) = 1 := by
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h3
    rw [← map_mul, show (2 : F) * (3 * p) = 6 * p by ring, h6Impl] at this
    exact lt_irrefl _ this
  rw [show (12 * p : F) = 2 * (6 * p) by ring, map_mul, h2', h6Impl, one_mul]

private lemma vAddPos {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : v.valuation F x < 1) : 0 < vAdd v x := by
  have hNeInProof : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold vAdd
  rw [neg_pos, WithZero.log_lt_iff_lt_exp hNeInProof, WithZero.exp_zero]
  exact h

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem existsOutPrime
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (extInProof_6 : PrimeZModCondition_4) (hBallMembership_2 : PrimeZModCondition_3)
    (withTopInProof_4 : SubringMulActionCondition) (withTopInProof_7 : CorollariesCondition) (hJImpl : PeriodPairCondition) (hQ1Impl : IdealHasSumCondition_2)
    (hAddLeS : IdealEquivCondition)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : NumberFieldMvPolynomialCondition F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : AsIdealComapCondition w v) (hValuationEqOne_2 : vAdd v (6 * p : F) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) (hjc : v.valuation F (jInv W - c) < 1)
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0)
    (fIdentity : VAddCondition ι w K hK v') (fieldRangeInProof_5 : ZModPeriodPairCondition K p c) :
    ∃ g : SL(2, ℤ), ZModPeriodPairCondition_2 ι w p (corollariesInProof_7 c) P.τ (upperHalfPlane c) g K v' := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hCIdentityIdentity : modularFormDiscriminant (upperHalfPlane c) = c := by
    rcases hc with rfl | rfl
    · have e : upperHalfPlane 0 = UpperHalfPlane.ρ := UpperHalfPlane.ext (Complex.ext
        (by simp [upperHalfPlane, UpperHalfPlane.ρ]) (by simp [upperHalfPlane, UpperHalfPlane.ρ]))
      rw [e, upperHalfPlaneEqZero, Nat.cast_zero]
    · have e : upperHalfPlane 1728 = UpperHalfPlane.I := by simp [upperHalfPlane]
      rw [e, upperHalfPlaneIdentity, Nat.cast_ofNat]
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have hValueNeZero_15 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have hGermIdentity : modularFormDiscriminant P.τ = ι (algebraMap F L (jInv W)) := by
    rw [jInvIdentity hJImpl _ hValueNeZero_15 Λ hΛ P.τ hτ]
    simp [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  set k := corollariesInProof_7 c with hk
  set τ₀ := upperHalfPlane c with isSymmInProof_32
  set m : ℕ := corollariesInProof_2 k p with hm
  have hm0 : (m : ℂ) ≠ 0 := by simp [m, corollariesInProof_2, hp0]
  have algebraMapInProof_161 : ∀ x : L, w.valuation L x ≤ 1 → v' ⟨ι x, hK x⟩ ≤ 1 := by
    intro x hx
    by_cases h0 : x = 0
    · have e : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [h0])
      rw [e, map_zero]
      exact zero_le_one
    · rw [fIdentity x h0]
      exact zpow_le_one_of_nonpos₀ one_le_two (neg_nonpos.2 ((vAddIffValuation_2 x).2 hx))
  have hMinpolyIdentity : v' (m : K) = 1 := by
    have hLogLeL : w.valuation L (m : L) = 1 := by
      have h : (m : L) = algebraMap F L ((12 * p : F) ^ (k.val + 1)) := by
        simp only [m, corollariesInProof_2, map_pow, map_mul, map_natCast, map_ofNat, Nat.cast_pow,
          Nat.cast_mul, Nat.cast_ofNat]
      rw [h, valuationIdentity_29 hwv, map_pow, valuationEqOne_35 hp0 hValuationEqOne_2, one_pow, one_pow]
    have e : (m : K) = ⟨ι (m : L), hK _⟩ := Subtype.ext (by simp)
    have hSubNePolynomial : (m : L) ≠ 0 := by
      intro h
      rw [h, map_zero] at hLogLeL
      exact zero_ne_one hLogLeL
    rw [e, fIdentity _ hSubNePolynomial]
    simp [vAdd, hLogLeL]
  let := mulActionZMod p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (m : ℂ) * periodPair_2 k p b τ with powerSeriesCoeff_13
  have hexpImpl : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ subringInProof_6 p) ∧ SummableExpCondition p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := withTopInProof_5 k p b hb
      have h1 : Ξ b = fun τ => (m : ℂ) * periodPair_2 k p b τ := funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, zModNeZero_4 g hb, ↓reduceIte]
      rw [withTopInProof_6 k p g b τ]
  obtain ⟨H, hH⟩ := withTopInProof_4 (subringInProof_6 p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos hexpImpl hinv
  obtain ⟨E, naturalInProof_39, hE1, hHImpl⟩ : ∃ E : Finset (Equiv.Perm (Fin 2 → ZMod p)),
      (∀ e ∈ E, ∃ g : SL(2, ℤ), ∀ b, g • b = e b) ∧ 1 ∈ E ∧ ∀ τ : ℍ,
        mvPolynomialInProof_335 E (fun b => Ξ b τ) =
          MvPolynomial.map (Polynomial.eval₂RingHom (subringInProof_6 p).subtype (modularFormDiscriminant τ)) H := by
    refine ⟨_, ?_, ?_, hH⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · exact Finset.mem_filter.2 ⟨by convert Finset.mem_univ _, 1, fun b => one_smul _ b⟩
  set R₀ : Subring ℂ := ((w.valuation L).integer).map ι with hR₀
  have supportCoeff_37 : subringInProof_6 p ≤ R₀ := by
    rw [subringInProof_6, Subring.closure_le, Set.singleton_subset_iff]
    have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
    have hpowImpl : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hpowImpl
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    have hValuationIdentity_12 : (w.valuation L).Integers (w.valuation L).integer := Valuation.integer.integers _
    have hTBound_6 : IsIntegral (w.valuation L).integer ζ := ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 hp0, by simp [hζ.pow_eq_one]⟩
    exact Subring.pow_mem _ (hValuationIdentity_12.mem_of_integral hTBound_6) i
  have hRK : ∀ z ∈ R₀, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨hK x, algebraMapInProof_161 x hx⟩
  let φK : subringInProof_6 p →+* K :=
    (subringInProof_6 p).subtype.codRestrict K fun a => (hRK _ (supportCoeff_37 a.2)).1
  have hOneIdentity_17 : ∀ a, v' (φK a) ≤ 1 := fun a => (hRK _ (supportCoeff_37 a.2)).2
  have hSubtypeEqSubring : K.subtype.comp φK = (subringInProof_6 p).subtype := RingHom.ext fun _ => rfl
  let j₁ : K := ⟨ι (algebraMap F L (jInv W)), hK _⟩
  let j₀ : K := ⟨ι (c : L), hK _⟩
  have hOneBound_32 : v.valuation F (jInv W) ≤ 1 := by
    have e : jInv W = (jInv W - c) + c := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le hjc.le (valuationLeOne_3 c))
  have hj₁ : v' j₁ ≤ 1 := algebraMapInProof_161 _ (by rw [valuationIdentity_29 hwv]; exact pow_le_one' hOneBound_32 _)
  have hMulLeAdd : v' j₀ ≤ 1 := algebraMapInProof_161 _ (by
    have h := valuationLeOne_3 (v := v) c
    have e : ((c : ℕ) : L) = algebraMap F L (c : F) := by simp
    rw [e, valuationIdentity_29 hwv]
    exact pow_le_one' h _)
  have hjd : v' (j₁ - j₀) < 1 := by
    have e : j₁ - j₀ = ⟨ι (algebraMap F L (jInv W - c)), hK _⟩ := Subtype.ext (by simp [j₁, j₀])
    rw [e]
    by_cases hz : jInv W - (c : F) = 0
    · have e0 : (⟨ι (algebraMap F L (jInv W - c)), hK _⟩ : K) = 0 := Subtype.ext (by simp [hz])
      rw [e0, map_zero]
      exact zero_lt_one
    · rw [fIdentity _ ((map_ne_zero _).2 hz)]
      refine zpow_lt_one_of_neg₀ one_lt_two (neg_neg_of_pos ?_)
      rw [vAddIdentity hwv]
      have he : 0 < asIdealRamificationIdx (F := F) w := by
        unfold asIdealRamificationIdx
        exact Ideal.ramificationIdx_pos _ _
      exact mul_pos (by exact_mod_cast he) (vAddPos hz hjc)
  have hCoordMemMaxContactIdeal : ∀ b, Ξ b P.τ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · have e : Ξ b P.τ = ι ((m : L) * algebraMapXRep P.e k b) := by
        simp [Ξ, hb, periodPairIdentity hΔ P k hb]
      rw [e]
      exact hK _
  have isIrreducibleOfMemIntersection : ∀ b, Ξ b τ₀ ∈ K := by
    intro b
    by_cases hb : b = 0
    · simp only [Ξ, hb, ↓reduceIte]
      exact K.zero_mem
    · simp only [Ξ, hb, ↓reduceIte]
      have h := (fieldRangeInProof_5 1 k b b).1
      rw [one_smul] at h
      exact K.mul_mem (natCast_mem K m) h
  let y₁ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b P.τ, hCoordMemMaxContactIdeal b⟩
  let y₀ : (Fin 2 → ZMod p) → K := fun b => ⟨Ξ b τ₀, isIrreducibleOfMemIntersection b⟩
  have h₁ : mvPolynomialInProof_335 E y₁ = MvPolynomial.map (Polynomial.eval₂RingHom φK j₁) H :=
    mvPolynomialIdentity_102 K.subtype Subtype.val_injective φK j₁ H (by
      rw [hSubtypeEqSubring, show K.subtype j₁ = modularFormDiscriminant P.τ from hGermIdentity.symm]
      exact hHImpl P.τ)
  have h₀ : mvPolynomialInProof_335 E y₀ = MvPolynomial.map (Polynomial.eval₂RingHom φK j₀) H :=
    mvPolynomialIdentity_102 K.subtype Subtype.val_injective φK j₀ H (by
      rw [hSubtypeEqSubring, show K.subtype j₀ = modularFormDiscriminant τ₀ by simp [j₀, hCIdentityIdentity]]
      exact hHImpl τ₀)
  obtain ⟨e, heE, he⟩ := subBound_27 v' φK hOneIdentity_17 hE1 H hj₁ hMulLeAdd hjd h₁ h₀
  obtain ⟨g, hg⟩ := naturalInProof_39 e heE
  refine ⟨g⁻¹, fun a ha => ?_⟩
  have hga : e a ≠ 0 := by
    rw [← hg a]
    exact zModNeZero_4 g ha
  have hPowEqMatrix : periodPair_2 k p a (g⁻¹ • τ₀) = periodPair_2 k p (e a) τ₀ := by
    rw [← hg a]
    have h := withTopInProof_6 k p g⁻¹ (g • a) τ₀
    rwa [show ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • a) = a from inv_smul_smul g a] at h
  have hPeriodPairEqBy : periodPair_2 k p a P.τ ∈ K := by
    rw [← periodPairIdentity hΔ P k ha]
    exact hK _
  have hPeriodPairIdentity_7 : periodPair_2 k p a (g⁻¹ • τ₀) ∈ K := (fieldRangeInProof_5 g⁻¹ k a a).1
  have hMulIdentity_46 : ∀ z : K, v' ((m : K)⁻¹ * z) = v' z := fun z => by
    rw [map_mul, map_inv₀, hMinpolyIdentity, inv_one, one_mul]
  have e₁ : (⟨_, hPeriodPairEqBy⟩ : K) = (m : K)⁻¹ * y₁ a :=
    Subtype.ext (by simp [y₁, Ξ, ha, hm0])
  have e₂ : (⟨_, hPeriodPairIdentity_7⟩ : K) = (m : K)⁻¹ * y₀ (e a) :=
    Subtype.ext (by
      change periodPair_2 k p a (g⁻¹ • τ₀) = _
      rw [hPowEqMatrix]
      simp [y₀, Ξ, hga, hm0])
  refine ⟨hPeriodPairEqBy, hPeriodPairIdentity_7, ?_, ?_⟩
  · rw [e₂, hMulIdentity_46]
    exact (he a).1
  · rw [e₁, e₂, ← mul_sub, hMulIdentity_46]
    exact (he a).2

end Corollaries
