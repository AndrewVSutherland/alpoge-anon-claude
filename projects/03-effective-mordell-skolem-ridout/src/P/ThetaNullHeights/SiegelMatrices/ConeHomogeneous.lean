module
public import P.ThetaNullHeights.GradedReductionModels.ConeCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

structure Cone.ConeIdealMvPolynomialData (𝒞 : Cone) where
  I : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)
  le : 𝒞.I ≤ I
  submoduleIdentity : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent 𝒞.expBound m G ∈ I
  Δ : 𝒞.A → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  homogeneous : ∀ α, ∃ m, (Δ α).IsWeightedHomogeneous 𝒞.expBound m
  dvd : ∀ α, 𝒞.Δ α ∣ Δ α
  span : ∀ α, ∀ G ∈ I, Δ α * G ∈ Ideal.span (Set.range (𝒞.eqn α))

def Cone.ConeIdealMvPolynomialData.coneImpl {𝒞 : Cone} (E : 𝒞.ConeIdealMvPolynomialData) : Cone :=
  { 𝒞 with
    I := E.I
    submoduleIdentity := E.submoduleIdentity
    integral := fun y => (𝒞.integral y).imp fun _ h => ⟨h.1, E.le h.2⟩
    etaleCoordinatesElimMem := fun α i => E.le (𝒞.etaleCoordinatesElimMem α i)
    Δ := E.Δ
    hIsWeightedHomogeneousGt_2 := E.homogeneous
    hMatrixDivisibility := fun α => (𝒞.hMatrixDivisibility α).trans (E.dvd α)
    span := E.span }

def Cone.leRflSubmoduleIdentity (𝒞 : Cone) (N : ℤ) : 𝒞.ConeIdealMvPolynomialData where
  I := 𝒞.I
  le := le_rfl
  submoduleIdentity := 𝒞.submoduleIdentity
  Δ α := C N * 𝒞.Δ α
  homogeneous α := (𝒞.hIsWeightedHomogeneousGt_2 α).imp fun _ h => h.C_mul N
  dvd _ := dvd_mul_left _ _
  span α G hG := by
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (𝒞.span α G hG)

namespace ExplicitInequalitiesImpl

theorem isUnitWittVector_4 {p : ℕ} [Fact p.Prime] (k S : Type) [Field k] [CharP k p]
    [CommRing S] [Algebra k S] {N : ℕ} (hN : ¬ p ∣ N) : IsUnit (N : WittVector p S) := by
  have h : IsUnit (N : WittVector p k) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_natCast]
    exact mt (CharP.cast_eq_zero_iff k p N).mp hN
  simpa using h.map (WittVector.map (algebraMap k S))

theorem aevalEqZero_62 {p : ℕ} [Fact p.Prime] (k : Type) {S σ : Type} [Field k]
    [CharP k p] [CommRing S] [Algebra k S] {N n : ℕ} (hN : ¬ p ∣ N)
    {J : Ideal (MvPolynomial σ ℤ)} {y : Pt p σ S} (hy : ∀ G ∈ J, aeval y G = 0)
    {G : MvPolynomial σ ℤ} (hG : (N : MvPolynomial σ ℤ) ^ n * G ∈ J) : aeval y G = 0 := by
  have h := hy _ hG
  rw [map_mul, map_pow, map_natCast] at h
  exact ((isUnitWittVector_4 k S hN).pow n).mul_right_eq_zero.mp h

theorem coneInProof_34 {𝒞 : Cone} (E : 𝒞.ConeIdealMvPolynomialData) {c : ℕ}
    (h : 𝒞.PolynomialMvPolynomialCondition_15 c) : E.coneImpl.PolynomialMvPolynomialCondition_15 c := by
  obtain ⟨q, hq, hsum⟩ := h
  exact ⟨q, fun y hy => ⟨(hq y hy).1, E.le (hq y hy).2⟩, hsum⟩

theorem maxGt_7 {𝒞 : Cone} (E : 𝒞.ConeIdealMvPolynomialData) {N : ℕ} (hN : 0 < N)
    (hsatImpl : ∀ G ∈ E.I, ∃ n : ℕ, (N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ^ n * G ∈ 𝒞.I)
    (hΔ : ∀ α, ∃ n : ℕ, E.Δ α ∣ ((N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) * 𝒞.Δ α) ^ n) {g e b : ℕ}
    {p₀ : ℕ → ℕ} (h : E.coneImpl.PrimeSubfieldCondition_5 g e b p₀) :
    𝒞.PrimeSubfieldCondition_5 g e b fun d => max (p₀ d) N := by
  intro d p _ hp x hx
  have coprimeCard : ¬ p ∣ N := fun hdvd =>
    absurd (Nat.le_of_dvd hN hdvd) ((le_max_right _ _).trans_lt hp).not_ge
  have hnInProof : ∀ (S : Type) [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]
      (y : Pt p (𝒞.θ ⊕ 𝒞.η) S), 𝒞.IsPointInProof y → E.coneImpl.IsPointInProof y := by
    intro S _ _ y ⟨hI, α, hα⟩
    refine ⟨fun G hG => (hsatImpl G hG).elim fun _ hn =>
      aevalEqZero_62 (ResidueGeometry.PrimeFieldClosure p) coprimeCard hI hn, α, ?_⟩
    obtain ⟨n, hn⟩ := hΔ α
    have hdvd := map_dvd WittVector.constantCoeff (map_dvd (aeval y) hn)
    rw [map_pow, map_mul, map_natCast, map_pow, map_mul] at hdvd
    exact isUnit_of_dvd_unit hdvd
      ((((isUnitWittVector_4 (ResidueGeometry.PrimeFieldClosure p) S coprimeCard).map _).mul hα).pow n)
  obtain ⟨P, hdegImpl, hNeInProof, hPowEqMatrix⟩ := h d p ((le_max_left _ _).trans_lt hp) x
    fun j => hnInProof _ _ (hx j)
  exact ⟨P, hdegImpl, hNeInProof, fun S _ _ y hy => hPowEqMatrix S y (hnInProof S y hy)⟩

end ExplicitInequalitiesImpl

end Arithmetic.AbelianHeights
