import P.AbcPolynomialMethod.WittCoordinatePolynomials.AddSubgroupLeRfl
import P.AbcPolynomialMethod.GrowthSteps.SizedFibreCondition

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.WittTaylorExpansion
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace ModelIdealCondition_3
open FiltrationWeightTheory

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B)

theorem isPointGt {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 c T Θ v) :
    WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜
        (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, mvPolynomialInProof_13
      (fun g => f (c g)) (fun i => f (T i)) P = f (mvPolynomialInProof_13 c T P) := fun P => by
    rw [mvPolynomialInProof_13, mvPolynomialInProof_13, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, evalMvPolynomial
      (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (evalMvPolynomial c T Θ a) :=
      fun a => by
    rw [evalMvPolynomial, evalMvPolynomial, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem wittVectorGt {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : AevalCondition_3 I c) : AevalCondition_3 I
        fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem depEqMvPolynomial {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : idealMvPowerSeries K dep) :
    ev K dep (aevalIdentity p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (aevalIdentity p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, DepWittVectorTheory.aevalIdentityEqZero (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem depIdentity_5 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : Pt p ι S)
    (Q : idealMvPowerSeries K dep) : ev K dep (Pt.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (subfieldIdentity (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def idealInProof_13 : Ideal (idealMvPowerSeries S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ asIdealEqP p 1 J})

abbrev IdealCarrier : Type := idealMvPowerSeries S (fun _ : Fin s => n) ⧸ idealInProof_13 p S s n t

def idealCarrier : Pt p (Fin s) (IdealCarrier p S s n t) := Pt.map (Ideal.Quotient.mk _) (aevalIdentity p _ S)

def wittVectorIdealCarrier : WittVector p S →+* WittVector p (IdealCarrier p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem idealCarrierEqIdeal {K : Type} [CommRing K] [Algebra K S] (Q : idealMvPowerSeries K fun _ : Fin s => n) :
    ev K _ (idealCarrier p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← depEqMvPolynomial p]
  exact (subfieldIdentity (Ideal.Quotient.mkₐ K (idealInProof_13 p S s n t)) (aevalIdentity p _ S) Q).symm

omit [Fact p.Prime] in
theorem idealEqAlgebraMap (x : S) : Ideal.Quotient.mk (idealInProof_13 p S s n t) (C x) =
    algebraMap S (IdealCarrier p S s n t) x := rfl

theorem coeffIdentity_18 {P P' : idealMvPowerSeries S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (idealInProof_13 p S s n t) P = Ideal.Quotient.mk _ P')
    {J : ProjectiveVarietiesCondition fun _ : Fin s => n}
    (hJImpl : asIdealEqP p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, idealInProof_13, mem_ideal_span_monomial_image] at h
  by_contra hNeInProof
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 hNeInProof)
  have : asIdealEqP p 1 J' ≤ asIdealEqP p 1 J := by
    rw [← add_tsub_cancel_of_le hle, mLeAdd]
    exact le_add_of_nonneg_right (degreeNonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ asIdealEqP p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type}
    [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : AbcToolkit.icc_4 Φ B s)

def wittVectorEval_2 {A : Type} [CommRing A] [Algebra K A]
    (ρ : Pt p Φ (idealMvPowerSeries (idealMvPowerSeries K fun _ : Φ => n) fun _ : Fin s => n))
    (w : Pt p Φ A) (ε : Pt p (Fin s) A) : Pt p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : elimInr (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)

end Main

end ModelIdealCondition_3

end ExplicitBounds.NumberFieldAbc.WittTaylorExpansion
