module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.SqrtCondition2
public import P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem wittVectorEqZero_10 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {n : ℕ}
    (z : ι → ℤ) (ρ : MvPolynomial ι ℤ) (hρ : eval z ρ = 0) {i : ℕ} (hi : i < n) :
    ev K (fun _ : ι => n) (wittVector_2 p K z) ((aeval (aevalIdentity p (fun _ : ι => n) K) ρ).coeff i) = 0 := by
  set φ : idealMvPowerSeries K (fun _ : ι => n) →+* K := (ev K (fun _ : ι => n) (wittVector_2 p K z)).toRingHom with hφ
  set T : WittVector p (idealMvPowerSeries K fun _ : ι => n) →+* TruncatedWittVector p n K :=
    (WittVector.truncate (p := p) n).comp (WittVector.map φ) with hT
  have huni : ∀ l, T (aevalIdentity p (fun _ : ι => n) K l) = WittVector.truncate (p := p) n (wittVector_2 p K z l) := by
    intro l
    apply TruncatedWittVector.ext
    intro j
    simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, aevalIdentity,
      WittVector.coeff_mk, dif_pos j.isLt, hφ, ev]
    exact aeval_X _ _
  have key : T (aeval (aevalIdentity p (fun _ : ι => n) K) ρ) = 0 := by
    rw [ArithmeticAllDegreesFormCondition.mvPolynomialIdentity_7, funext huni, ← ArithmeticAllDegreesFormCondition.mvPolynomialIdentity_7, ArithmeticAllDegreesFormCondition.aevalEqEval_6, hρ, Int.cast_zero,
      map_zero]
  have hc := congrArg (TruncatedWittVector.coeff (⟨i, hi⟩ : Fin n)) key
  simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, hφ,
    AlgHom.coe_toRingHom, TruncatedWittVector.coeff_zero] at hc
  exact hc

theorem aevalEqZero_178 {p : ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S] {ι : Type}
    {dep : ι → ℕ} {A : Type} [CommRing A] [Algebra K A] (φ : A →ₐ[K] S) (f : elimInr dep → A) (hf : ∀ v, φ (f v) = 0)
    (Q : idealMvPowerSeries K dep) (hQ : Q ∈ submoduleDep_3 p dep K 1 1) : φ (aeval f Q) = 0 := by
  have h0 : Q.coeff 0 = 0 := by
    by_contra h
    have hmem : (0 : ProjectiveVarietiesCondition dep) ∈ (Q.support : Set (ProjectiveVarietiesCondition dep)) := by simpa [MvPolynomial.mem_support_iff] using h
    have := ((mem_restrictSupport_iff K).1 hQ) hmem
    simp only [Set.mem_setOf_eq, asIdealEqP, map_zero] at this
    exact absurd this (by norm_num)
  rw [comp_aeval_apply, show (fun v => φ (f v)) = 0 from funext hf, aeval_zero]
  exact (congrArg (algebraMap K S) h0).trans (map_zero _)

theorem subfieldWittVector_2 : PrimeMvPolynomialCondition_49 := by
  intro p _ n k R F z P _ hz hP
  set φ := ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticRothCarrier R => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) with hφ
  have h0 : submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F) ≤ LinearMap.ker φ.toLinearMap := by
    rintro _ ⟨Q, hQ, rfl⟩
    rw [LinearMap.mem_ker]
    exact aevalEqZero_178 φ _
      (fun v => wittVectorEqZero_10 z _ (hz v.1.1) v.2) Q (Submodule.mem_inf.1 hQ).1
  have hle : submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F) *
      submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k ≤ LinearMap.ker φ.toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    have ha' := h0 ha
    rw [LinearMap.mem_ker] at ha' ⊢
    simp only [AlgHom.toLinearMap_apply] at ha' ⊢
    rw [map_mul, ha', zero_mul]
  have := hle hP
  rwa [LinearMap.mem_ker] at this

end Arithmetic.Roth
