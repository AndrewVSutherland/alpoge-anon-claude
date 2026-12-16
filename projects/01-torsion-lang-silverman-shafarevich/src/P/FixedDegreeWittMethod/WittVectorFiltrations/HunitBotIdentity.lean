import P.FixedDegreeWittMethod.WittVectorFiltrations.ArithmeticFixedDegreeCondition3

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector maximalIdealIdentity)

private lemma botIdentity_33 (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : Pt p κ (MatrixCoeffCarrier K n ι)) (zeroLeCardDistinct : (k : ℝ) < t) :
    maximalIdealIdentity p K n t k r = ⊥ := by
  have h : (submoduleDep_3 p (fun _ : κ => n) K 1 t ⊓ submoduleDep p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [submoduleDep_3, mem_restrictSupport_iff] at h₁
    rw [submoduleDep, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ asIdealEqP p 1 a := h₁ ha
    have e₂ : asIdealEqP p 1 a ≤ k := h₂ ha
    linarith
  rw [maximalIdealIdentity, h, Submodule.map_bot]

private lemma aevalIdentityEqCoeff_5 (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => m + 1) K) P).coeff 0) =
      (mvPolynomialWittVector p K x P).coeff 0 := by
  let f : MatrixCoeffCarrier K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (mvPolynomialWittVector p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, mvPolynomialWittVector, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, mvPolynomialWittVector, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, aevalIdentity, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h

theorem hunitBotIdentity : PrimeCharPCondition_73 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x zeroLeCardDistinct hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [botIdentity_33 p (m + 1) _ (by exact_mod_cast zeroLeCardDistinct), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have hJImpl : (mvPolynomialWittVector p K (aevalIdentity p (fun _ : σ ⊕ ν => m + 1) K) (matrixDependent ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := aevalIdentityEqCoeff_5 p m x (matrixDependent ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ hJImpl)

end Arithmetic.FixedDegree
