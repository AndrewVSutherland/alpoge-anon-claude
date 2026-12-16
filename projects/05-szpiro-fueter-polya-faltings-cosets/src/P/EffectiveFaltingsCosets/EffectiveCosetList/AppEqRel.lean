module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.HaveIIsDomain

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

variable {E Ω ι : Type} [Field E] [Field Ω] [Algebra E Ω]

theorem powerSeriesEqMvPolynomial (W : ι → Ω) (x : ι → E) (hWx : MvPolynomialAevalCondition_3 E W x) :
    ∃ (A : Subalgebra E Ω) (φ : A →ₐ[E] E) (hW : ∀ i, W i ∈ A), (∀ i, φ ⟨W i, hW i⟩ = x i) ∧
      (∀ a : A, φ a ≠ 0 → IsUnit a) ∧
      ∀ a : A, ∃ t s : MvPolynomial ι E, aeval x s ≠ 0 ∧ (a : Ω) * aeval W s = aeval W t ∧
        φ a * aeval x s = aeval x t := by
  classical
  let mvPolynomialMonomial : MvPolynomial ι E →ₐ[E] E := aeval x
  let wittVector_22 : MvPolynomial ι E →ₐ[E] Ω := aeval W
  let P : Ideal (MvPolynomial ι E) := RingHom.ker mvPolynomialMonomial.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have hxu : ∀ s : P.primeCompl, IsUnit (mvPolynomialMonomial s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 h)
  have hIsUnitEqBy : ∀ s : P.primeCompl, IsUnit (wittVector_22 s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 (hWx _ h))
  let Lp := Localization.AtPrime P
  let liftInProof : Lp →ₐ[E] Ω := IsLocalization.liftAlgHom hIsUnitEqBy
  let lx : Lp →ₐ[E] E := IsLocalization.liftAlgHom hxu
  have hMvPolynomialPrimeCompl : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : Ω),
      liftInProof (IsLocalization.mk' Lp t s) = v ↔ wittVector_22 t = wittVector_22 s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  have hLogLeLx : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : E),
      lx (IsLocalization.mk' Lp t s) = v ↔ mvPolynomialMonomial t = mvPolynomialMonomial s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  let A : Subalgebra E Ω := liftInProof.range
  let rr : Lp →+* A := (liftInProof.rangeRestrict : Lp →+* A)
  have hrrImpl : Function.Surjective rr := liftInProof.rangeRestrict_surjective
  let hEqInProof_70 : Lp →+* E := lx
  have hkerImpl : RingHom.ker rr ≤ RingHom.ker hEqInProof_70 := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have h0 : liftInProof (IsLocalization.mk' Lp t s) = 0 := congrArg Subtype.val hz
    rw [hMvPolynomialPrimeCompl, mul_zero] at h0
    exact (hLogLeLx t s 0).2 (by rw [mul_zero]; exact hWx _ h0)
  let finiteIndexInProof_29 : A →+* E := rr.liftOfSurjective hrrImpl ⟨hEqInProof_70, hkerImpl⟩
  have hRangeMembership : ∀ z, finiteIndexInProof_29 (rr z) = lx z := fun z => rr.liftOfSurjective_comp_apply hrrImpl ⟨hEqInProof_70, hkerImpl⟩ z
  have hembImpl : ∀ p, (rr (algebraMap _ Lp p) : Ω) = wittVector_22 p := fun p => IsLocalization.lift_eq _ _
  have hAlgebraMapEqIsLocalization_3 : ∀ p, finiteIndexInProof_29 (rr (algebraMap _ Lp p)) = mvPolynomialMonomial p := fun p => (hRangeMembership _).trans (IsLocalization.lift_eq _ _)
  have hcomm : ∀ e : E, finiteIndexInProof_29 (algebraMap E A e) = e := fun e => by
    have h : algebraMap E A e = rr (algebraMap _ Lp (C e)) := Subtype.ext (by rw [hembImpl]; simp [wittVector_22])
    rw [h, hAlgebraMapEqIsLocalization_3]
    simp [mvPolynomialMonomial]
  obtain ⟨φ, hφ⟩ : ∃ φ : A →ₐ[E] E, ∀ z, φ z = finiteIndexInProof_29 z := ⟨{ toRingHom := finiteIndexInProof_29, commutes' := hcomm }, fun _ => rfl⟩
  have hW : ∀ i, W i ∈ A := fun i => by rw [← show (rr (algebraMap _ Lp (X i)) : Ω) = W i by rw [hembImpl]; simp [wittVector_22]]; exact (rr _).2
  refine ⟨A, φ, hW, fun i => ?_, fun a ha => ?_, fun a => ?_⟩
  · have e : (⟨W i, hW i⟩ : A) = rr (algebraMap _ Lp (X i)) := Subtype.ext (by rw [hembImpl]; simp [wittVector_22])
    rw [hφ, e, hAlgebraMapEqIsLocalization_3]
    simp [mvPolynomialMonomial]
  · obtain ⟨y, rfl⟩ := hrrImpl a
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    rw [hφ, hRangeMembership] at ha
    have ht : t ∈ P.primeCompl := fun ht =>
      ha ((hLogLeLx t s 0).2 (by rw [mul_zero]; exact RingHom.mem_ker.1 ht))
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff Lp P t s).2 ht).map rr
  · obtain ⟨y, rfl⟩ := hrrImpl a
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    refine ⟨t, s, s.2 ∘ fun h => RingHom.mem_ker.2 h, ?_, ?_⟩
    · have h := (hMvPolynomialPrimeCompl t s (liftInProof (IsLocalization.mk' Lp t s))).1 rfl
      rw [mul_comm] at h
      exact h.symm
    · rw [hφ, hRangeMembership]
      have h := (hLogLeLx t s (lx (IsLocalization.mk' Lp t s))).1 rfl
      rw [mul_comm] at h
      exact h.symm

theorem valueNeZero_335 [CharZero E] {e : ℕ} {T : Finset ι} {W : ι → Ω} {x : ι → E} (h : CharZeroIntermediateFieldCondition e W T x)
    (hind : AlgebraicIndependent E fun t : T => W t) {A : Subalgebra E Ω} (φ : A →ₐ[E] E)
    (hloc : ∀ a : A, ∃ t s : MvPolynomial ι E, aeval x s ≠ 0 ∧ (a : Ω) * aeval W s = aeval W t ∧
      φ a * aeval x s = aeval x t) (a : A) (hsize : AlgOfSize e (fun t : T => W t) (a : Ω)) (h0 : (a : Ω) ≠ 0) :
    φ a ≠ 0 := by
  obtain ⟨t, s, hs, hW, hx⟩ := hloc a
  have ht := h.mvPolynomialNeZero hind t s hs hW hsize h0
  intro hφ
  rw [hφ, zero_mul] at hx
  exact ht hx.symm

theorem appEqRel [IsAlgClosed E] {ν : Type} (A : Subalgebra E Ω) (φ : A →ₐ[E] E)
    (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a) (η : ν → Ω) (R : ν → Polynomial A)
    (hR : ∀ l, (R l).eval₂ (algebraMap A Ω) (η l) = 0) (hlead : ∀ l, φ (R l).leadingCoeff ≠ 0) :
    ∃ (A' : Subalgebra E Ω) (hA : A ≤ A') (φ' : A' →ₐ[E] E) (_ : ∀ l, η l ∈ A'),
      ∀ a : A, φ' ⟨a, hA a.2⟩ = φ a := by
  classical
  have hint : ∀ l, IsIntegral A (η l) := by
    intro l
    obtain ⟨u, hu⟩ := hunit _ (hlead l)
    refine ⟨Polynomial.C (↑u⁻¹ : A) * R l,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu, Units.inv_mul]), ?_⟩
    rw [Polynomial.eval₂_mul, hR l, mul_zero]
  let S' : Subalgebra A Ω := Algebra.adjoin A (Set.range η)
  have hS' : ∀ y : S', IsIntegral A (y : Ω) := fun y =>
    (mem_integralClosure_iff A Ω).1 (Algebra.adjoin_le (Set.range_subset_iff.2 fun l =>
      (mem_integralClosure_iff A Ω).2 (hint l)) y.2)
  obtain ⟨ψ, hψ, -⟩ := Corollaries.LogCotangent.IsDomainFiniteTypeCondition_2.castSuccEqLast (R := A) (S := S') (F := Ω) (L := E)
    (fun _ _ h => Subtype.ext h) S'.val 1 one_ne_zero (fun y => ⟨0, by simpa using hS' y⟩) φ.toRingHom
    (by simp)
  let A' : Subalgebra E Ω := S'.restrictScalars E
  have hA : A ≤ A' := fun a ha => (Subalgebra.mem_restrictScalars E).2 (S'.algebraMap_mem ⟨a, ha⟩)
  let f : A' →+* S' := RingHom.codRestrict (A'.val : A' →+* Ω) S' fun z => (Subalgebra.mem_restrictScalars E).1 z.2
  have hfaImpl : ∀ a : A, f ⟨a, hA a.2⟩ = algebraMap A S' a := fun a => Subtype.ext rfl
  have hAnalyticAtEqContDiffAtImplicit : ∀ a : A, ψ (algebraMap A S' a) = φ a := fun a => RingHom.congr_fun hψ a
  let φ' : A' →ₐ[E] E :=
    { toRingHom := ψ.comp f
      commutes' := fun e => by
        have h : f (algebraMap E A' e) = algebraMap A S' (algebraMap E A e) := Subtype.ext rfl
        change ψ (f _) = e
        rw [h, hAnalyticAtEqContDiffAtImplicit, φ.commutes]
        rfl }
  refine ⟨A', hA, φ', fun l => (Subalgebra.mem_restrictScalars E).2 (Algebra.subset_adjoin ⟨l, rfl⟩), fun a => ?_⟩
  change ψ (f _) = φ a
  rw [hfaImpl, hAnalyticAtEqContDiffAtImplicit]

end Corollaries.LogCotangent.GCondition_2
