module
public import P.EffectiveFunctionFields.BirationalPresentations.BirationalData
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

public section
noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl.HgsDvdAlgebraMapIntNormSelfTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V.EffectiveForm
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

theorem powLeMul (hH : Arithmetic.V.DegreeOneTransfer.NumberFieldMaxCondition) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F) : ∀ n : ℕ, varLocalHeight (x ^ n) ≤ n * varLocalHeight x
  | 0 => by
    have h := ((hH F).2 1 1).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one, intLogHeight, abs_one, max_self, Real.log_one] at h
    simp [h]
  | n + 1 => by
    rw [pow_succ]
    have h := ((hH F).2 (x ^ n) x).1
    have ih := powLeMul hH x n
    push_cast
    linarith

theorem isUnitWittVector_5 {p : ℕ} [Fact p.Prime] {m : ℤ} (hp : ¬ (p : ℤ) ∣ m) :
    IsUnit ((m : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p)) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  change WittVector.constantCoeff _ ≠ 0
  rw [map_intCast]
  exact (CharP.intCast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p _).not.mpr hp

theorem isUnitInProof_49 {F : Type} [Field F] [NumberField F] {d p : ℕ}
    [Fact p.Prime] (s : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (hs : ∀ y, ∏ i, s i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p))) (y : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ y) (i : Fin d) : IsUnit (s i y) := by
  have hu := isUnitWittVector_5 hp
  rw [← hs] at hu
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun j => s j y) (Finset.mem_univ i)) hu

theorem coeffNeZero_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {w : WittVector p K} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

theorem aevalIdentity_102 {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x : ι → R) (P : MvPolynomial ι ℤ) : aeval (fun l => f (x l)) P = f (aeval x P) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem coeffIdentity_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} (x : Pt p ι K)
    (v : ι) : ev K (fun _ : ι => 2) x (grpOver p _ K (X v)) = (x v).coeff 0 ^ p := by
  simp only [grpOver, ev, aevalIdentity, aeval_X, map_pow, WittVector.coeff_mk]
  erw [eval_X]
  simp

theorem evalEqZero_86 {ι κ F : Type} [Field F] [NumberField F] (ρ : κ → MvPolynomial ι ℤ)
    (E : MvPolynomial ι ℤ) (u : ι) (a e : ℕ) (x : ι → 𝓞 F) (subringInProof_18 M : 𝓞 F)
    (hρ : ∀ i, aeval x (ρ i) = 0) (hM : M = aeval x E * subringInProof_18) (q : κ ⊕ Fin 2) :
    eval (Sum.elim x ![subringInProof_18, M, x u ^ a * M ^ e]) (map (Int.castRingHom (𝓞 F)) (mvPolynomialInProof_153 ρ E u a e q))
      = 0 := by
  rw [eval_map]
  rcases q with i | j
  · simpa [mvPolynomialInProof_153, eval₂_rename, aeval_def, algebraMap_int_eq] using hρ i
  · fin_cases j
    · simp [mvPolynomialInProof_153, eval₂_rename, aeval_def, algebraMap_int_eq, hM, mul_comm]
    · simp [mvPolynomialInProof_153]

theorem boundedDegreeMvPolynomial_51 {ι κ : Type} {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ}
    {c g : ℕ} (hρ : ∀ i, Bounded c (ρ i)) (hE : Bounded g E) (u : ι) (a e : ℕ) (q : κ ⊕ Fin 2) :
    Bounded (c + g + a + e + 2) (mvPolynomialInProof_153 ρ E u a e q) := by
  have L := boundedDegree_2 (ι ⊕ Fin 3) (ι ⊕ Fin 3)
  have hX : ∀ v : ι ⊕ Fin 3, Bounded 1 (X v : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    (L 0 0 0 0).2.2.1
  have mono : ∀ {b b' : ℕ} {P : MvPolynomial (ι ⊕ Fin 3) ℤ}, b ≤ b' → Bounded b P → Bounded b' P :=
    fun h hP => (L _ _ _ 0).1 h hP
  have sub : ∀ {b : ℕ} {P Q : MvPolynomial (ι ⊕ Fin 3) ℤ}, Bounded b P → Bounded b Q →
      Bounded (b + 1) (P - Q) := fun hP hQ => by
    rw [sub_eq_add_neg]
    exact (L _ 0 _ _).2.2.2.2.2.1 hP ((L _ 0 _ 0).2.2.2.2.1 hQ)
  have mul : ∀ {b b' : ℕ} {P Q : MvPolynomial (ι ⊕ Fin 3) ℤ}, Bounded b P → Bounded b' Q →
      Bounded (b + b') (P * Q) := fun hP hQ => (L _ _ _ _).2.2.2.2.2.2.1 hP hQ
  have hAevalIdentity_4 : ∀ {b : ℕ} {P : MvPolynomial ι ℤ}, Bounded b P →
      Bounded b (rename Sum.inl P : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    fun hP => (boundedDegree_2 ι (ι ⊕ Fin 3) _ 0 _ 0).2.2.2.2.2.2.2.2.2.1 hP Sum.inl
  have hpowImpl : ∀ (v : ι ⊕ Fin 3) (n : ℕ), Bounded n (X v ^ n : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    fun v n => by simpa using (L 1 0 (X v) 0).2.2.2.2.2.2.2.1 (hX v) n
  rcases q with i | j
  · exact mono (by omega) (hAevalIdentity_4 (hρ i))
  · fin_cases j
    · exact mono (by omega) (sub (mono (by omega) (hX (.inr 1))) (mul (hX (.inr 0)) (hAevalIdentity_4 hE)))
    · exact mono (by omega) (sub (b := a + e + 1) (mono (by omega) (hX (.inr 2)))
        (mono (by omega) (mul (hpowImpl (.inl u) a) (hpowImpl (.inr 1) e))))

theorem normEqSubring (hH : Arithmetic.V.DegreeOneTransfer.NumberFieldMaxCondition) {F : Type} [Field F] [NumberField F]
    {y : 𝓞 F} (hy : y ≠ 0) {L : ℝ} (hL : varLocalHeight y ≤ L) :
    ∃ subringInProof_18 : 𝓞 F, ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = y * subringInProof_18 ∧ Algebra.norm ℤ y ≠ 0 ∧
      varLocalHeight ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = intLogHeight (Algebra.norm ℤ y) ∧
      intLogHeight (Algebra.norm ℤ y) ≤ finrank ℚ F * L ∧ varLocalHeight subringInProof_18 ≤ 2 * finrank ℚ F * L := by
  obtain ⟨subringInProof_18, hSubringMemDep⟩ : y ∣ ((Algebra.norm ℤ y : ℤ) : 𝓞 F) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) y
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hlh : varLocalHeight ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = intLogHeight (Algebra.norm ℤ y) :=
    ((hH F).2 0 0).2.2.2.2.2.2.2.2.2 _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hy0 : 0 ≤ varLocalHeight y := ((hH F).2 y y).2.2.2.1
  have hN : intLogHeight (Algebra.norm ℤ y) ≤ finrank ℚ F * L :=
    ((hH F).2 y 0).2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hL hd)
  have hSubringIdentity_12 := ((hH F).2 subringInProof_18 y).2.2.2.2.1 hy
  rw [mul_comm, ← hSubringMemDep, hlh] at hSubringIdentity_12
  refine ⟨subringInProof_18, hSubringMemDep, Algebra.norm_ne_zero_iff.mpr hy, hlh, hN, ?_⟩
  have h1 : ((finrank ℚ F : ℝ) - 1) * varLocalHeight y ≤ finrank ℚ F * L := by
    nlinarith [mul_le_mul_of_nonneg_left hL hd]
  linarith

end Arithmetic.CurveReduction.EffectiveFormImpl.HgsDvdAlgebraMapIntNormSelfTheory
