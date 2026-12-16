module
public import P.FixedDegreeWittMethod.LocalValuationBounds.NatDegree
public import P.FixedDegreeWittMethod.LocalValuationBounds.LeMulSelfOne
public import P.FixedDegreeWittMethod.LocalValuationBounds.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.Loc.EpFinsetProdTheory
open Polynomial
open EpFinsetProdTheory_2 (univEqRange_2 divXEqOne_2 coeffIdentity_209 derivativeEqUniv
  univNeZero coeffNeZero_12 natDegreeEqCard_7)

section mulRightInProof_10
variable {B : Type} [CommRing B]

open Classical in
def monicTrace (m a : B[X]) : B := if hm : m.Monic then (matrixAdjoinRoot hm a).trace else 0

open Classical in
def monicCharpoly_2 (m a : B[X]) : B[X] := if hm : m.Monic then (matrixAdjoinRoot hm a).charpoly else 0

theorem monicTraceEqEval {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R] (χ : B →+* R)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (monicTrace m a) = ∑ i, a.eval₂ χ (ρ i) ∧ (monicCharpoly_2 m a).map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  rw [monicTrace, monicCharpoly_2, dif_pos hm, dif_pos hm]
  exact traceEqEval hm a χ ρ hρ hm'

theorem isCoprimeInProof_7 {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] (χ : B →+* R)
    (h : IsUnit (χ ((monicCharpoly_2 m a).coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  rw [monicCharpoly_2, dif_pos hm] at h
  exact isCoprimeInProof_12 a (mDvdCharpoly hm a) χ h

theorem monicTraceMonicCharpoly (Φ : AddSubgroupMonoEqZeroOfNegEqZeroOf B) {m a : B[X]} (hm : m.Monic) {b : ℕ} (h₁ : Φ.starRingEndEqPadicAlgCl.F b m) (h₂ : Φ.starRingEndEqPadicAlgCl.F b a) :
    Φ.F (AddSubgroupMonoEqZeroOfNegEqZeroOf.leMulSelf b) (monicTrace m a) ∧ Φ.starRingEndEqPadicAlgCl.F (AddSubgroupMonoEqZeroOfNegEqZeroOf.leMulSelf b) (monicCharpoly_2 m a) := by
  rw [monicTrace, monicCharpoly_2, dif_pos hm, dif_pos hm]
  exact ⟨Φ.traceMembership hm h₁ h₂, Φ.charpolyInProof_2 hm h₁ h₂⟩

end mulRightInProof_10

section SpacePtsConditionCondition
variable {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : MvPolynomialSubringCondition B η ζ)

def monicCharpoly (i : ζ) : B[X] := monicCharpoly_2 (𝒞.idealMvPolynomial i) (𝒞.θ i)

def derivativeMonicCharpoly (i : ζ) : B[X] := (derivative (monicCharpoly 𝒞 i)).comp (𝒞.θ i)

variable (k₂ : ℕ)

def monicCharpolyDerivative : B :=
  𝒞.D * 𝒞.vp * 𝒞.β * (monicCharpoly_2 𝒞.W (derivative 𝒞.W)).coeff 0 *
    (∏ i, (monicCharpoly_2 (𝒞.idealMvPolynomial i) (derivative (𝒞.idealMvPolynomial i))).coeff 0) *
    (∏ i, (monicCharpoly_2 (𝒞.idealMvPolynomial i) (derivativeMonicCharpoly 𝒞 i)).coeff 0) *
    (∏ i, (monicCharpoly_2 (𝒞.idealMvPolynomial i) (𝒞.e' i)).coeff 0) * monicTrace 𝒞.W (𝒞.e ^ k₂)

theorem monicCharpolyDivisibility :
    𝒞.D ∣ monicCharpolyDerivative 𝒞 k₂ ∧ 𝒞.vp ∣ monicCharpolyDerivative 𝒞 k₂ ∧ 𝒞.β ∣ monicCharpolyDerivative 𝒞 k₂ ∧
      (monicCharpoly_2 𝒞.W (derivative 𝒞.W)).coeff 0 ∣ monicCharpolyDerivative 𝒞 k₂ ∧
      (∀ i, (monicCharpoly_2 (𝒞.idealMvPolynomial i) (derivative (𝒞.idealMvPolynomial i))).coeff 0 ∣ monicCharpolyDerivative 𝒞 k₂) ∧
      (∀ i, (monicCharpoly_2 (𝒞.idealMvPolynomial i) (derivativeMonicCharpoly 𝒞 i)).coeff 0 ∣ monicCharpolyDerivative 𝒞 k₂) ∧
      (∀ i, (monicCharpoly_2 (𝒞.idealMvPolynomial i) (𝒞.e' i)).coeff 0 ∣ monicCharpolyDerivative 𝒞 k₂) ∧
      monicTrace 𝒞.W (𝒞.e ^ k₂) ∣ monicCharpolyDerivative 𝒞 k₂ := by
  unfold monicCharpolyDerivative
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, dvd_mul_left _ _⟩
  · exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _).mul_right _
  · exact (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _
  · exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _

variable {𝒞 k₂} in
theorem isUnitSeparable (hW : 𝒞.W.Monic) (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) {R : Type} [CommRing R] (χ : B →+* R)
    (hu : IsUnit (χ (monicCharpolyDerivative 𝒞 k₂))) :
    IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.idealMvPolynomial i).map χ).Separable := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -⟩ := monicCharpolyDivisibility 𝒞 k₂
  have hd : ∀ x, x ∣ monicCharpolyDerivative 𝒞 k₂ → IsUnit (χ x) := fun x hx => isUnit_of_dvd_unit (map_dvd χ hx) hu
  refine ⟨hd _ h1, hd _ h2, ?_, fun i => ?_⟩
  · rw [separable_def, derivative_map]
    exact isCoprimeInProof_7 hW _ χ (hd _ h4)
  · rw [separable_def, derivative_map]
    exact isCoprimeInProof_7 (mulRightInProof i) _ χ (hd _ (h5 i))

variable {𝒞 k₂} in
theorem valueNeZero_272 (hW : 𝒞.W.Monic) (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) {R : Type} [CommRing R] [IsDomain R]
    {χ : B →+* R} {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : 𝒞.InjInjectivePadicValNatData χ A E) (hg : S.GeneralPositionImpl k₂) : χ (monicCharpolyDerivative 𝒞 k₂) ≠ 0 := by
  classical
  obtain ⟨explicitBounds_11, inrLeValuation, hExistsCongrBound, toNNRealAlgebraMap, ge, hExplicitBounds⟩ := hg
  have h4 : χ ((monicCharpoly_2 𝒞.W (derivative 𝒞.W)).coeff 0) ≠ 0 :=
    coeffNeZero_12 χ (monicTraceEqEval hW _ χ S.inj.1 S.oneLtLog.1).2 fun a => by
      rw [derivativeEqUniv χ S.oneLtLog.1 a]
      exact univNeZero S.inj.1 a
  have h5 : ∀ i, χ ((monicCharpoly_2 (𝒞.idealMvPolynomial i) (derivative (𝒞.idealMvPolynomial i))).coeff 0) ≠ 0 := fun i =>
    coeffNeZero_12 χ (monicTraceEqEval (mulRightInProof i) _ χ (S.inj.2 i) (S.oneLtLog.2 i)).2 fun σ => by
      rw [derivativeEqUniv χ (S.oneLtLog.2 i) σ]
      exact univNeZero (S.inj.2 i) σ
  have h6Impl : ∀ i, χ ((monicCharpoly_2 (𝒞.idealMvPolynomial i) (derivativeMonicCharpoly 𝒞 i)).coeff 0) ≠ 0 := fun i =>
    coeffNeZero_12 χ (monicTraceEqEval (mulRightInProof i) _ χ (S.inj.2 i) (S.oneLtLog.2 i)).2 fun σ => by
      have hd := derivativeEqUniv χ (monicTraceEqEval (mulRightInProof i) (𝒞.θ i) χ (S.inj.2 i) (S.oneLtLog.2 i)).2 σ
      rw [derivativeMonicCharpoly, eval₂_comp]
      exact hd ▸ univNeZero (toNNRealAlgebraMap i) σ
  have h7 : ∀ i, χ ((monicCharpoly_2 (𝒞.idealMvPolynomial i) (𝒞.e' i)).coeff 0) ≠ 0 := fun i =>
    coeffNeZero_12 χ (monicTraceEqEval (mulRightInProof i) _ χ (S.inj.2 i) (S.oneLtLog.2 i)).2 (ge i)
  have h8Impl : χ (monicTrace 𝒞.W (𝒞.e ^ k₂)) ≠ 0 := by
    rw [(monicTraceEqEval hW _ χ S.inj.1 S.oneLtLog.1).1]
    simpa only [eval₂_pow] using hExplicitBounds
  simp only [monicCharpolyDerivative, map_mul, map_prod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero explicitBounds_11 inrLeValuation) hExistsCongrBound) h4)
    (Finset.prod_ne_zero_iff.2 fun i _ => h5 i)) (Finset.prod_ne_zero_iff.2 fun i _ => h6Impl i))
    (Finset.prod_ne_zero_iff.2 fun i _ => h7 i)) h8Impl

abbrev LocalizationAwayCarrier_5 : Type := Localization.Away (monicCharpolyDerivative 𝒞 k₂)

def inverseAlgebraMap_2 (x : B) : LocalizationAwayCarrier_5 𝒞 k₂ := Ring.inverse (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂) x)

def monicCharpolyCoeff (m a : B[X]) : (LocalizationAwayCarrier_5 𝒞 k₂)[X] :=
  C (-inverseAlgebraMap_2 𝒞 k₂ ((monicCharpoly_2 m a).coeff 0)) *
    (divX ((monicCharpoly_2 m a).map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂)))).comp (a.map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂)))

variable (k₁ : ℕ)

def algebraMapElim (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) : (LocalizationAwayCarrier_5 𝒞 k₂)[X] :=
  𝒞.e.map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂)) *
    j.elim
      ![1, C (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂) 𝒞.vp),
        C (inverseAlgebraMap_2 𝒞 k₂ 𝒞.β * inverseAlgebraMap_2 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * inverseAlgebraMap_2 𝒞 k₂ 𝒞.D) *
          𝒞.be.map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂))]
      (Sum.elim (fun l => C (inverseAlgebraMap_2 𝒞 k₂ 𝒞.D) * (𝒞.y l).map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂))) fun v =>
        ![((𝒞.θ v.2).comp (𝒞.polynomialMvPolynomial v.2)).map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂)),
          C (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂) 𝒞.vp) *
            (monicCharpolyCoeff 𝒞 k₂ (𝒞.idealMvPolynomial v.2) (derivativeMonicCharpoly 𝒞 v.2)).comp
              ((𝒞.polynomialMvPolynomial v.2).map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂))),
          C (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂) 𝒞.vp) *
            ((monicCharpolyCoeff 𝒞 k₂ (𝒞.idealMvPolynomial v.2) (𝒞.e' v.2)).comp ((𝒞.polynomialMvPolynomial v.2).map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂))) *
              (monicCharpolyCoeff 𝒞 k₂ (𝒞.idealMvPolynomial v.2) (derivativeMonicCharpoly 𝒞 v.2)).comp
                ((𝒞.polynomialMvPolynomial v.2).map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂))))] v.1)

def matrixInProof_683 {R : Type} [CommRing R] {χ : B →+* R} (φ : LocalizationAwayCarrier_5 𝒞 k₂ →+* R) {A : Type} {E : ζ → Type}
    [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) : MatrixInProof R η ζ A E where
  s := S.s
  polynomialMvPolynomial i σ := (𝒞.θ i).eval₂ χ (S.ρ i σ)
  ep' i σ := (𝒞.e' i).eval₂ χ (S.ρ i σ)
  z i σ := φ (inverseAlgebraMap_2 𝒞 k₂ 𝒞.D) * (𝒞.zzImpl i).eval₂ χ (S.ρ i σ)
  epImpl a := 𝒞.e.eval₂ χ (S.Θ a)
  be a := φ (inverseAlgebraMap_2 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  aLePow a := φ (inverseAlgebraMap_2 𝒞 k₂ 𝒞.β * inverseAlgebraMap_2 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * inverseAlgebraMap_2 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  y j a := φ (inverseAlgebraMap_2 𝒞 k₂ 𝒞.D) * (𝒞.y j).eval₂ χ (S.Θ a)
  ia i a := χ 𝒞.vp * (monicCharpolyCoeff 𝒞 k₂ (𝒞.idealMvPolynomial i) (derivativeMonicCharpoly 𝒞 i)).eval₂ φ (S.ρ i (S.s i a))
  ib i a := χ 𝒞.vp * ((monicCharpolyCoeff 𝒞 k₂ (𝒞.idealMvPolynomial i) (𝒞.e' i)).eval₂ φ (S.ρ i (S.s i a)) *
    (monicCharpolyCoeff 𝒞 k₂ (𝒞.idealMvPolynomial i) (derivativeMonicCharpoly 𝒞 i)).eval₂ φ (S.ρ i (S.s i a)))
  vp := χ 𝒞.vp
  β := χ 𝒞.β
  normedFieldEqNorm := χ 𝒞.vp * φ (inverseAlgebraMap_2 𝒞 k₂ (monicTrace 𝒞.W (𝒞.e ^ k₂)))

abbrev ArithmeticSubmoduleMatrixCarrier_3 (η ζ : Type) (d e : ℕ) : Type :=
  Unit ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) × Fin (e + 2)) ⊕
    ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) → Fin e)

def rangeMonicCharpoly (i : ζ) (u : LocalizationAwayCarrier_5 𝒞 k₂) (a : B[X]) (k : ℕ) : LocalizationAwayCarrier_5 𝒞 k₂ :=
  ∑ j ∈ Finset.range ((monicCharpoly 𝒞 i).natDegree + 1),
    if k < j then algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂) ((monicCharpoly 𝒞 i).coeff j) *
      (u * algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂) (monicTrace (𝒞.idealMvPolynomial i) (a * 𝒞.θ i ^ (j - 1 - k)))) else 0

def natDegreeInProof_15 : ArithmeticSubmoduleMatrixCarrier_3 η ζ (∑ i, (𝒞.idealMvPolynomial i).natDegree) 𝒞.W.natDegree → LocalizationAwayCarrier_5 𝒞 k₂ :=
  Sum.elim (fun _ => algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂) 𝒞.vp * inverseAlgebraMap_2 𝒞 k₂ (monicTrace 𝒞.W (𝒞.e ^ k₂))) <|
  Sum.elim (fun x => algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂) ((monicCharpoly 𝒞 x.1).coeff x.2)) <|
  Sum.elim (fun x => rangeMonicCharpoly 𝒞 k₂ x.1 1 (𝒞.e' x.1) x.2) <|
  Sum.elim (fun x => rangeMonicCharpoly 𝒞 k₂ x.1 (inverseAlgebraMap_2 𝒞 k₂ 𝒞.D) (𝒞.e' x.1 * 𝒞.zzImpl x.1) x.2) <|
  Sum.elim (fun x => (monicCharpoly_2 (𝒞.W.map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂))) (algebraMapElim 𝒞 k₂ k₁ x.1)).coeff x.2)
    fun μ => monicTrace (𝒞.W.map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂))) (∏ j, algebraMapElim 𝒞 k₂ k₁ j ^ (μ j : ℕ))

section Point
variable {𝒞 k₂} {R : Type} [CommRing R] [IsDomain R] {χ : B →+* R} {φ : LocalizationAwayCarrier_5 𝒞 k₂ →+* R}
  (hφ : φ.comp (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂)) = χ)
include hφ

theorem algebraMapIdentity_273 (x : B) : φ (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂) x) = χ x := by
  rw [← hφ, RingHom.comp_apply]

theorem mulEqOne_78 {x : B} (hx : x ∣ monicCharpolyDerivative 𝒞 k₂) : φ (inverseAlgebraMap_2 𝒞 k₂ x) * χ x = 1 := by
  have hu : IsUnit (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂) x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit _)
  rw [← algebraMapIdentity_273 hφ, ← map_mul, inverseAlgebraMap_2, Ring.inverse_mul_cancel _ hu, map_one]

theorem evalEqOne_6 {m : B[X]} (hm : m.Monic) (a : B[X]) (hd : (monicCharpoly_2 m a).coeff 0 ∣ monicCharpolyDerivative 𝒞 k₂)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) (σ : ι) :
    (monicCharpolyCoeff 𝒞 k₂ m a).eval₂ φ (ρ σ) * a.eval₂ χ (ρ σ) = 1 := by
  have hx : IsUnit (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂) ((monicCharpoly_2 m a).coeff 0)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  have hz : eval₂ χ (a.eval₂ χ (ρ σ)) (monicCharpoly_2 m a) = 0 := by
    rw [← eval_map, (monicTraceEqEval hm a χ hρ hm').2, eval_prod]
    exact Finset.prod_eq_zero (f := fun τ => eval (a.eval₂ χ (ρ σ)) (X - C (a.eval₂ χ (ρ τ))))
      (Finset.mem_univ σ) (by simp)
  have key := divXEqOne_2 φ ((monicCharpoly_2 m a).map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂)))
    (a.map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂))) (u := inverseAlgebraMap_2 𝒞 k₂ ((monicCharpoly_2 m a).coeff 0))
    (by rw [coeff_map, inverseAlgebraMap_2, Ring.inverse_mul_cancel _ hx]) (x := ρ σ)
    (by rw [eval₂_map, eval₂_map, hφ, hz])
  rw [eval₂_map, hφ] at key
  exact key


theorem matrixInProof_622 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) :
    S.SignIdentityWittVectorCondition (matrixInProof_683 𝒞 k₂ k₁ φ S) := by
  have hD := mulEqOne_78 hφ (monicCharpolyDivisibility 𝒞 k₂).1
  refine ⟨rfl, rfl, rfl, fun i σ => ⟨rfl, rfl, ?_⟩, fun a => ⟨rfl, ?_, fun j => ?_⟩⟩ <;>
    simp only [matrixInProof_683] <;> rw [← mul_assoc, mul_comm (χ 𝒞.D), hD, one_mul]

theorem matrixEqEval_6 (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) (i : ζ) (σ : E i) :
    (matrixInProof_683 𝒞 k₂ k₁ φ S).g' i σ = (derivativeMonicCharpoly 𝒞 i).eval₂ χ (S.ρ i σ) := by
  have hd := derivativeEqUniv χ (monicTraceEqEval (mulRightInProof i) (𝒞.θ i) χ (S.inj.2 i) (S.oneLtLog.2 i)).2 σ
  rw [derivativeMonicCharpoly, eval₂_comp]
  exact hd.symm

theorem matrixInProof_604 (hW : 𝒞.W.Monic) (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) : (matrixInProof_683 𝒞 k₂ k₁ φ S).SubringLamCondition k₁ k₂ := by
  obtain ⟨hD, hvImpl, hβ, -, -, hθ, he, htrImpl⟩ := monicCharpolyDivisibility 𝒞 k₂
  have hD' := mulEqOne_78 hφ hD
  have hv' := mulEqOne_78 hφ hvImpl
  have hβ' := mulEqOne_78 hφ hβ
  have ringKrullDimInProof := mulEqOne_78 hφ htrImpl
  have zMod_270 : (φ (inverseAlgebraMap_2 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1) = 1 := by rw [hv', one_pow]
  have k1Impl : ∀ {w u y : R}, u * y = 1 → w * u * y = w := fun h => by rw [mul_assoc, h, mul_one]
  have k2Impl : ∀ {w u v x y : R}, u * x = 1 → v * y = 1 → w * (u * v) * (x * y) = w := fun {w u v x y} h1 h2 => by
    linear_combination (w * v * y) * h1 + w * h2
  refine ⟨fun i a => ⟨?_, ?_⟩, fun a => ?_, ?_⟩
  · rw [matrixEqEval_6 k₁ hφ mulRightInProof]
    exact k1Impl (evalEqOne_6 hφ (mulRightInProof i) _ (hθ i) (S.inj.2 i) (S.oneLtLog.2 i) (S.s i a))
  · rw [matrixEqEval_6 k₁ hφ mulRightInProof]
    exact k2Impl (evalEqOne_6 hφ (mulRightInProof i) _ (he i) (S.inj.2 i) (S.oneLtLog.2 i) (S.s i a))
      (evalEqOne_6 hφ (mulRightInProof i) _ (hθ i) (S.inj.2 i) (S.oneLtLog.2 i) (S.s i a))
  · simp only [matrixInProof_683, map_mul, map_pow]
    linear_combination (φ (inverseAlgebraMap_2 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a) *
      (φ (inverseAlgebraMap_2 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1)) * hβ' + (φ (inverseAlgebraMap_2 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)) * zMod_270
  · have hs : ∑ a, (matrixInProof_683 𝒞 k₂ k₁ φ S).epImpl a ^ k₂ = χ (monicTrace 𝒞.W (𝒞.e ^ k₂)) := by
      rw [(monicTraceEqEval hW _ χ S.inj.1 S.oneLtLog.1).1]
      simp only [matrixInProof_683, eval₂_pow]
    rw [hs]
    exact k1Impl ringKrullDimInProof

theorem matrixEqEval_3 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E)
    (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    (matrixInProof_683 𝒞 k₂ k₁ φ S).matrixInProof_43 j a = (algebraMapElim 𝒞 k₂ k₁ j).eval₂ φ (S.Θ a) := by
  have h' := algebraMapIdentity_273 hφ
  rcases j with f | l | ⟨f, i⟩
  · fin_cases f <;>
      simp [MatrixInProof.matrixInProof_43, algebraMapElim, matrixInProof_683, eval₂_map, eval₂_mul, eval₂_pow, eval₂_C, hφ, h', -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring
  · simp [MatrixInProof.matrixInProof_43, algebraMapElim, matrixInProof_683, eval₂_map, hφ, h']
  · fin_cases f <;> simp [MatrixInProof.matrixInProof_43, algebraMapElim, matrixInProof_683, eval₂_map, eval₂_comp, hφ, h', S.polynomialMvPolynomial]

theorem algebraMapEqMatrix_2 (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) (i : ζ) (k : ℕ) :
    φ (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂) ((monicCharpoly 𝒞 i).coeff k)) =
      (∏ σ, (X - C ((matrixInProof_683 𝒞 k₂ k₁ φ S).polynomialMvPolynomial i σ))).coeff k := by
  rw [algebraMapIdentity_273 hφ, ← coeff_map]
  exact congrArg (coeff · k) (monicTraceEqEval (mulRightInProof i) (𝒞.θ i) χ (S.inj.2 i) (S.oneLtLog.2 i)).2

theorem matrixIdentity_624 (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) (i : ζ) (u : LocalizationAwayCarrier_5 𝒞 k₂) (a : B[X])
    (b : E i → R) (hb : ∀ σ, b σ = φ u * a.eval₂ χ (S.ρ i σ)) (k : ℕ) :
    φ (rangeMonicCharpoly 𝒞 k₂ i u a k) = ((matrixInProof_683 𝒞 k₂ k₁ φ S).zeroLocusNeEval i b).coeff k := by
  have h' := algebraMapIdentity_273 hφ
  have hG : (monicCharpoly 𝒞 i).map χ = ∏ τ, (X - C ((matrixInProof_683 𝒞 k₂ k₁ φ S).polynomialMvPolynomial i τ)) :=
    (monicTraceEqEval (mulRightInProof i) (𝒞.θ i) χ (S.inj.2 i) (S.oneLtLog.2 i)).2
  have hn : (∏ τ, (X - C ((matrixInProof_683 𝒞 k₂ k₁ φ S).polynomialMvPolynomial i τ))).natDegree <
      (monicCharpoly 𝒞 i).natDegree + 1 := by
    rw [← hG]
    exact Nat.lt_succ_of_le natDegree_map_le
  rw [MatrixInProof.zeroLocusNeEval, univEqRange_2 _ _ hn, rangeMonicCharpoly, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte, map_mul, h', ← hG, coeff_map, Finset.mul_sum, hb,
      (monicTraceEqEval (mulRightInProof i) (a * 𝒞.θ i ^ (j - 1 - k)) χ (S.inj.2 i) (S.oneLtLog.2 i)).1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [matrixInProof_683, eval₂_mul, eval₂_pow]
    ring
  · simp only [h, ↓reduceIte, map_zero]

theorem algebraMapEqProd {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) :
    (𝒞.W.map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂))).map φ = ∏ a, (X - C (S.Θ a)) := by
  rw [map_map, hφ, S.oneLtLog.1]

theorem monicCharpolyEqMatrix (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.InjInjectivePadicValNatData χ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (k : ℕ) :
    φ ((monicCharpoly_2 (𝒞.W.map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂))) (algebraMapElim 𝒞 k₂ k₁ j)).coeff k) =
      (∏ a, (X - C ((matrixInProof_683 𝒞 k₂ k₁ φ S).matrixInProof_43 j a))).coeff k := by
  rw [← coeff_map, (monicTraceEqEval (hW.map _) (algebraMapElim 𝒞 k₂ k₁ j) φ S.inj.1 (algebraMapEqProd hφ S)).2]
  simp only [matrixEqEval_3 k₁ hφ S]

theorem monicTraceEqMatrix (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.InjInjectivePadicValNatData χ A E) (μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ) :
    φ (monicTrace (𝒞.W.map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂))) (∏ j, algebraMapElim 𝒞 k₂ k₁ j ^ μ j)) =
      ∑ a, ∏ j, (matrixInProof_683 𝒞 k₂ k₁ φ S).matrixInProof_43 j a ^ μ j := by
  rw [(monicTraceEqEval (hW.map _) _ φ S.inj.1 (algebraMapEqProd hφ S)).1]
  simp only [eval₂_finset_prod, eval₂_pow, matrixEqEval_3 k₁ hφ S]

theorem rangeEqMatrix (hW : 𝒞.W.Monic) (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) :
    Set.range (fun x => φ (natDegreeInProof_15 𝒞 k₂ k₁ x)) = (matrixInProof_683 𝒞 k₂ k₁ φ S).formsImpl := by
  have isAdicCompleteIdeal_2 : Fintype.card A = 𝒞.W.natDegree := by
    rw [← hW.natDegree_map χ, S.oneLtLog.1, natDegreeEqCard_7, Finset.card_univ]
  have subalgebraMatrixOfReal : ∀ i, Fintype.card (E i) ≤ ∑ i, (𝒞.idealMvPolynomial i).natDegree := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (𝒞.idealMvPolynomial i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [← (mulRightInProof i).natDegree_map χ, S.oneLtLog.2 i, natDegreeEqCard_7, Finset.card_univ]
  have matrixIdentityToLieHom : ∀ i b, ((matrixInProof_683 𝒞 k₂ k₁ φ S).zeroLocusNeEval i b).natDegree ≤ ∑ i, (𝒞.idealMvPolynomial i).natDegree := fun i b =>
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans
      ((natDegreeEqCard_7 _ _).trans_le ((Finset.card_le_univ _).trans (subalgebraMatrixOfReal i)))
  have h0 : φ (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂) 𝒞.vp * inverseAlgebraMap_2 𝒞 k₂ (monicTrace 𝒞.W (𝒞.e ^ k₂))) =
      (matrixInProof_683 𝒞 k₂ k₁ φ S).normedFieldEqNorm := by
    rw [map_mul, algebraMapIdentity_273 hφ]
    rfl
  have h1 := algebraMapEqMatrix_2 k₁ hφ mulRightInProof S
  have h2 := fun i => matrixIdentity_624 k₁ hφ mulRightInProof S i 1 (𝒞.e' i) ((matrixInProof_683 𝒞 k₂ k₁ φ S).ep' i) fun σ => by
    rw [map_one, one_mul]
    rfl
  have h3 := fun i => matrixIdentity_624 k₁ hφ mulRightInProof S i (inverseAlgebraMap_2 𝒞 k₂ 𝒞.D) (𝒞.e' i * 𝒞.zzImpl i)
    ((matrixInProof_683 𝒞 k₂ k₁ φ S).ep' i * (matrixInProof_683 𝒞 k₂ k₁ φ S).z i) fun σ => by
      rw [eval₂_mul, mul_left_comm]
      rfl
  have h4 := monicCharpolyEqMatrix k₁ hφ hW S
  have h5 := monicTraceEqMatrix k₁ hφ hW S
  have lt : ∀ k d : ℕ, min k (d + 1) < d + 2 := fun k d => by omega
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨j, k⟩ | μ, rfl⟩
    · exact .inl h0
    · exact .inr (.inl ⟨i, k, .inl (h1 i k)⟩)
    · exact .inr (.inl ⟨i, k, .inr (.inl (h2 i k))⟩)
    · exact .inr (.inl ⟨i, k, .inr (.inr (h3 i k))⟩)
    · exact .inr (.inr (.inl ⟨j, k, h4 j k⟩))
    · exact .inr (.inr (.inr ⟨fun j => μ j, fun j => (μ j).2.trans_eq isAdicCompleteIdeal_2.symm, h5 _⟩))
  · rintro _ (rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, hμ, rfl⟩)
    · exact ⟨.inl (), h0⟩
    · exact ⟨.inr (.inl (i, ⟨_, lt k _⟩)),
        (h1 i _).trans (coeffIdentity_209 ((natDegreeEqCard_7 _ _).trans_le (subalgebraMatrixOfReal i)) k).symm⟩
    · exact ⟨.inr (.inr (.inl (i, ⟨_, lt k _⟩))), (h2 i _).trans (coeffIdentity_209 (matrixIdentityToLieHom i _) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inl (i, ⟨_, lt k _⟩)))), (h3 i _).trans (coeffIdentity_209 (matrixIdentityToLieHom i _) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl (j, ⟨_, lt k _⟩))))),
        (h4 j _).trans (coeffIdentity_209 ((natDegreeEqCard_7 _ _).trans_le isAdicCompleteIdeal_2.le) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr fun j => ⟨μ j, (hμ j).trans_eq isAdicCompleteIdeal_2⟩)))), h5 μ⟩

end Point

def elimMonicCharpoly : Fin 5 ⊕ Fin 3 × ζ → B :=
  Sum.elim ![𝒞.D, 𝒞.vp, 𝒞.β, (monicCharpoly_2 𝒞.W (derivative 𝒞.W)).coeff 0, monicTrace 𝒞.W (𝒞.e ^ k₂)] fun v =>
    (monicCharpoly_2 (𝒞.idealMvPolynomial v.2) (![derivative (𝒞.idealMvPolynomial v.2), derivativeMonicCharpoly 𝒞 v.2, 𝒞.e' v.2] v.1)).coeff 0

omit [Fintype η] in
theorem prodIdentity_170 : monicCharpolyDerivative 𝒞 k₂ = ∏ i, elimMonicCharpoly 𝒞 k₂ i := by
  simp only [monicCharpolyDerivative, elimMonicCharpoly, Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

end SpacePtsConditionCondition

open AddSubgroupMonoEqZeroOfNegEqZeroOf

def arithmeticSubmoduleMatrix_47 (G : ℕ) : ℕ :=
  leMulSelf G + 1 + (leMulSelf G + 1) * G + (leMulSelf G + 1) + (G + G + leMulSelf G * G) + G * G + G + 1
def sizeSum_9 (G : ℕ) : ℕ := leMulSelf (arithmeticSubmoduleMatrix_47 G) * leMulSelf (arithmeticSubmoduleMatrix_47 G) + leMulSelf (arithmeticSubmoduleMatrix_47 G) + G
def sizeSum_7 (G : ℕ) : ℕ := (5 + 3 * G) * sizeSum_9 G
def sizeSum_2 (G : ℕ) : ℕ := 1 + (leMulSelf (arithmeticSubmoduleMatrix_47 G) + leMulSelf (arithmeticSubmoduleMatrix_47 G) * arithmeticSubmoduleMatrix_47 G + leMulSelf (arithmeticSubmoduleMatrix_47 G))
def sizeSum_3 (G : ℕ) : ℕ := G + (2 * (sizeSum_2 G + sizeSum_2 G * G + sizeSum_2 G) + G * G + 2 * G + 3)
def sizeSum_6 (G : ℕ) : ℕ := (3 + 4 * G) * (G * sizeSum_3 G) + sizeSum_3 G + G
def sizeSum_5 (G : ℕ) : ℕ :=
  leMulSelf (sizeSum_6 G) * leMulSelf (sizeSum_6 G) + leMulSelf (sizeSum_6 G) + (sizeSum_9 G + (1 + sizeSum_9 G) + leMulSelf G) + G + 1
def sizeSum (G : ℕ) : ℕ :=
  sizeSum_5 G * (sizeSum_7 G + 1) + sizeSum_7 G + sizeSum_5 G + 3 * (G * (G * G + 2)) + (3 + 4 * G) * (G + 2) + (G + 1) ^ (3 + 4 * G) + 1

theorem existsSizeSumNatDegree {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (Φ : AddSubgroupMonoEqZeroOfNegEqZeroOf B) (𝒞 : MvPolynomialSubringCondition B η ζ) {k₁ k₂ G : ℕ}
    (hW : 𝒞.W.Monic) (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) (hG : k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G)
    (sD : Φ.F G 𝒞.D) (mulRightInProof_5 : Φ.F G 𝒞.vp) (sβ : Φ.F G 𝒞.β) (toSubringMembership : Φ.starRingEndEqPadicAlgCl.F G 𝒞.W) (mulRightInProof_6 : Φ.starRingEndEqPadicAlgCl.F G 𝒞.be)
    (starIdentity_2 : Φ.starRingEndEqPadicAlgCl.F G 𝒞.e) (subIsSymm : ∀ j, Φ.starRingEndEqPadicAlgCl.F G (𝒞.y j)) (mulRightInProof_8 : ∀ i, Φ.starRingEndEqPadicAlgCl.F G (𝒞.polynomialMvPolynomial i)) (mulRightInProof_7 : ∀ i, Φ.starRingEndEqPadicAlgCl.F G (𝒞.idealMvPolynomial i))
    (mulRightInProof_3 : ∀ i, Φ.starRingEndEqPadicAlgCl.F G (𝒞.zzImpl i)) (mulRightInProof_2 : ∀ i, Φ.starRingEndEqPadicAlgCl.F G (𝒞.θ i)) (mulRightInProof_4 : ∀ i, Φ.starRingEndEqPadicAlgCl.F G (𝒞.e' i)) :
    ∃ hD : Φ.F (sizeSum_7 G) (monicCharpolyDerivative 𝒞 k₂), ∀ x, (Φ.localizationAwayMap hD).F (sizeSum_5 G) (natDegreeInProof_15 𝒞 k₂ k₁ x) := by
  classical
  have up : ∀ {q a}, Φ.starRingEndEqPadicAlgCl.F a q → a ≤ arithmeticSubmoduleMatrix_47 G → Φ.starRingEndEqPadicAlgCl.F (arithmeticSubmoduleMatrix_47 G) q := Φ.starRingEndEqPadicAlgCl.mono
  have subgroupZMod : G + 1 ≤ arithmeticSubmoduleMatrix_47 G := by unfold arithmeticSubmoduleMatrix_47; omega
  have sym : ∀ {m a}, m.Monic → Φ.starRingEndEqPadicAlgCl.F G m → Φ.starRingEndEqPadicAlgCl.F (arithmeticSubmoduleMatrix_47 G) a → Φ.F (sizeSum_9 G) (monicTrace m a) ∧
      Φ.starRingEndEqPadicAlgCl.F (leMulSelf (arithmeticSubmoduleMatrix_47 G)) (monicCharpoly_2 m a) ∧ ∀ k, Φ.F (sizeSum_9 G) ((monicCharpoly_2 m a).coeff k) := fun hm h₁ h₂ =>
    have := monicTraceMonicCharpoly Φ hm (up h₁ (by omega)) h₂
    ⟨Φ.mono this.1 (by unfold sizeSum_9; omega), this.2, fun k => Φ.mono (this.2.2 k) (by unfold sizeSum_9; omega)⟩
  have cp : ∀ i, Φ.starRingEndEqPadicAlgCl.F (leMulSelf G) (monicCharpoly 𝒞 i) := fun i => (monicTraceMonicCharpoly Φ (mulRightInProof i) (mulRightInProof_7 i) (mulRightInProof_2 i)).2
  have hMonicCharpolyIdentity : ∀ i k, Φ.F (sizeSum_9 G) ((monicCharpoly 𝒞 i).coeff k) := fun i =>
    (sym (mulRightInProof i) (mulRightInProof_7 i) (up (mulRightInProof_2 i) (by omega))).2.2
  have aevalLeMul : ∀ i, Φ.starRingEndEqPadicAlgCl.F (arithmeticSubmoduleMatrix_47 G) (derivativeMonicCharpoly 𝒞 i) := fun i =>
    up (Φ.evalEqSumRange (Φ.derivativeInProof_10 (cp i)) (mulRightInProof_2 i)) (by unfold arithmeticSubmoduleMatrix_47; omega)
  have submoduleInProof_65 : G ≤ sizeSum_9 G := Nat.le_add_left _ _
  have fac : ∀ i, Φ.F (sizeSum_9 G) (elimMonicCharpoly 𝒞 k₂ i) := by
    rintro (i | ⟨j, i⟩)
    · fin_cases i
      exacts [Φ.mono sD submoduleInProof_65, Φ.mono mulRightInProof_5 submoduleInProof_65, Φ.mono sβ submoduleInProof_65, (sym hW toSubringMembership (up (Φ.derivativeInProof_10 toSubringMembership) subgroupZMod)).2.2 0,
        (sym hW toSubringMembership (up (Φ.starRingEndEqPadicAlgCl.pow starIdentity_2 (by omega : k₂ ≤ G)) (by unfold arithmeticSubmoduleMatrix_47; omega))).1]
    · fin_cases j
      exacts [(sym (mulRightInProof i) (mulRightInProof_7 i) (up (Φ.derivativeInProof_10 (mulRightInProof_7 i)) subgroupZMod)).2.2 0, (sym (mulRightInProof i) (mulRightInProof_7 i) (aevalLeMul i)).2.2 0,
        (sym (mulRightInProof i) (mulRightInProof_7 i) (up (mulRightInProof_4 i) (by omega))).2.2 0]
  have card : Fintype.card (Fin 5 ⊕ Fin 3 × ζ) ≤ 5 + 3 * G := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hD : Φ.F (sizeSum_7 G) (monicCharpolyDerivative 𝒞 k₂) := prodIdentity_170 𝒞 k₂ ▸ Φ.inlMemInr _ _ card fun i _ => fac i
  refine ⟨hD, ?_⟩
  have inv : ∀ i, (Φ.localizationAwayMap hD).F 1 (inverseAlgebraMap_2 𝒞 k₂ (elimMonicCharpoly 𝒞 k₂ i)) := fun i =>
    Φ.inverseAlgebraMap hD ((prodIdentity_170 𝒞 k₂).trans (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm)
      (Φ.inlMemInr _ _ ((Finset.card_le_univ _).trans card) fun j _ => fac j)
  have mp := fun {a q} => Φ.algebraMapInProof_49 (a := a) (q := q) hD
  have matrixInProof_8 := fun {a x} => Φ.algebraMapInProof_60 (a := a) (x := x) hD
  generalize Φ.localizationAwayMap hD = Ψ at inv mp matrixInProof_8 ⊢
  have relIndexNeZero : ∀ i {a}, Φ.starRingEndEqPadicAlgCl.F (arithmeticSubmoduleMatrix_47 G) a → Ψ.F 1 (inverseAlgebraMap_2 𝒞 k₂ ((monicCharpoly_2 (𝒞.idealMvPolynomial i) a).coeff 0)) →
      Ψ.starRingEndEqPadicAlgCl.F (sizeSum_2 G + sizeSum_2 G * G + sizeSum_2 G)
        ((monicCharpolyCoeff 𝒞 k₂ (𝒞.idealMvPolynomial i) a).comp ((𝒞.polynomialMvPolynomial i).map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂)))) := fun i _ ha hi =>
    Ψ.evalEqSumRange (Ψ.starRingEndEqPadicAlgCl.mul (Ψ.coeffCExactsMono (Ψ.neg hi))
      (Ψ.evalEqSumRange (Ψ.divXInProof_2 (mp (sym (mulRightInProof i) (mulRightInProof_7 i) ha).2.1)) (mp ha))) (mp (mulRightInProof_8 i))
  have matrixInProof_43 : ∀ j, Ψ.starRingEndEqPadicAlgCl.F (sizeSum_3 G) (algebraMapElim 𝒞 k₂ k₁ j) := fun j => by
    refine Ψ.starRingEndEqPadicAlgCl.mul (mp starIdentity_2) ?_
    rcases j with j | l | ⟨j, i⟩
    · fin_cases j
      · exact Ψ.starRingEndEqPadicAlgCl.one' _
      · exact Ψ.starRingEndEqPadicAlgCl.mono (Ψ.coeffCExactsMono (matrixInProof_8 mulRightInProof_5)) (by omega)
      · exact Ψ.starRingEndEqPadicAlgCl.mono (Ψ.starRingEndEqPadicAlgCl.mul (Ψ.coeffCExactsMono (Ψ.mul (Ψ.mul (inv (.inl 2)) (Ψ.pow (inv (.inl 1)) le_rfl)) (inv (.inl 0))))
          (mp mulRightInProof_6)) (by omega)
    · exact Ψ.starRingEndEqPadicAlgCl.mono (Ψ.starRingEndEqPadicAlgCl.mul (Ψ.coeffCExactsMono (inv (.inl 0))) (mp (subIsSymm l))) (by omega)
    · fin_cases j
      · exact Ψ.starRingEndEqPadicAlgCl.mono (mp (Φ.evalEqSumRange (mulRightInProof_2 i) (mulRightInProof_8 i))) (by omega)
      · exact Ψ.starRingEndEqPadicAlgCl.mono (Ψ.starRingEndEqPadicAlgCl.mul (Ψ.coeffCExactsMono (matrixInProof_8 mulRightInProof_5)) (relIndexNeZero i (aevalLeMul i) (inv (.inr (1, i))))) (by omega)
      · exact Ψ.starRingEndEqPadicAlgCl.mono (Ψ.starRingEndEqPadicAlgCl.mul (Ψ.coeffCExactsMono (matrixInProof_8 mulRightInProof_5)) (Ψ.starRingEndEqPadicAlgCl.mul (relIndexNeZero i (up (mulRightInProof_4 i) (by omega)) (inv (.inr (2, i))))
          (relIndexNeZero i (aevalLeMul i) (inv (.inr (1, i)))))) (by omega)
  have zeroLocusNeEval : ∀ i {u a} k, Ψ.F 1 u → Φ.starRingEndEqPadicAlgCl.F (G + G) a → Ψ.F (sizeSum_5 G) (rangeMonicCharpoly 𝒞 k₂ i u a k) := fun i u a k hu ha => by
    refine Ψ.mono (Ψ.infinitePlaceLeLogHeight (a := sizeSum_9 G + (1 + sizeSum_9 G)) (c := leMulSelf G) _ _
      ((Finset.card_range _).trans_le (Nat.succ_le_succ (cp i).1)) fun j hj => ?_) (by unfold sizeSum_5; omega)
    have hj' : j - 1 - k ≤ leMulSelf G := by
      have := (cp i).1
      have := Finset.mem_range.1 hj
      omega
    split_ifs
    · exact Ψ.mul (matrixInProof_8 (hMonicCharpolyIdentity i j)) (Ψ.mul hu (matrixInProof_8 (sym (mulRightInProof i) (mulRightInProof_7 i)
        (up (Φ.starRingEndEqPadicAlgCl.mul ha (Φ.starRingEndEqPadicAlgCl.pow (mulRightInProof_2 i) hj')) (by unfold arithmeticSubmoduleMatrix_47; omega))).1))
    · exact Ψ.aevalIff _
  have maxInProof_2 : Ψ.starRingEndEqPadicAlgCl.F (sizeSum_6 G) (𝒞.W.map (algebraMap B (LocalizationAwayCarrier_5 𝒞 k₂))) := Ψ.starRingEndEqPadicAlgCl.mono (mp toSubringMembership) (Nat.le_add_left _ _)
  rintro (_ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨j, k⟩ | μ)
  · exact Ψ.mono (Ψ.mul (matrixInProof_8 mulRightInProof_5) (inv (.inl 4))) (by unfold sizeSum_5; omega)
  · exact Ψ.mono (matrixInProof_8 (hMonicCharpolyIdentity i k)) (by unfold sizeSum_5; omega)
  · exact zeroLocusNeEval i k (Ψ.one' 1) (Φ.starRingEndEqPadicAlgCl.mono (mulRightInProof_4 i) (Nat.le_add_left _ _))
  · exact zeroLocusNeEval i k (inv (.inl 0)) (Φ.starRingEndEqPadicAlgCl.mul (mulRightInProof_4 i) (mulRightInProof_3 i))
  · exact Ψ.mono ((monicTraceMonicCharpoly Ψ (hW.map _) maxInProof_2 (Ψ.starRingEndEqPadicAlgCl.mono (matrixInProof_43 j) (by unfold sizeSum_6; omega))).2.2 k) (by unfold sizeSum_5; omega)
  · refine Ψ.mono (monicTraceMonicCharpoly Ψ (hW.map _) maxInProof_2 (Ψ.starRingEndEqPadicAlgCl.mono (Ψ.starRingEndEqPadicAlgCl.inlMemInr (c := 3 + 4 * G) _ _ ?_ fun j _ =>
      Ψ.starRingEndEqPadicAlgCl.pow (matrixInProof_43 j) ((μ j).2.le.trans toSubringMembership.1)) (by unfold sizeSum_6; omega))).1 (by unfold sizeSum_5; omega)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega

theorem submoduleInl_2 : MvPolynomialMonicCondition sizeSum := by
  classical
  rintro ι η ζ _ _ 𝒞 k₁ k₂ G hW mulRightInProof hG ⟨⟨s1, s2, s3Impl⟩, ⟨s4Impl, cardGt, synthInstanceCheckSynthOrder⟩, valuationSubringMembership, hLamIdentity_5⟩
  obtain ⟨hD, hb⟩ := existsSizeSumNatDegree (mvPolynomialInProof_307 ι) 𝒞 hW mulRightInProof hG s1 s2 s3Impl (mvPolynomialInProof_496 s4Impl) (mvPolynomialInProof_496 cardGt) (mvPolynomialInProof_496 synthInstanceCheckSynthOrder)
    (fun j => mvPolynomialInProof_496 (valuationSubringMembership j)) (fun i => mvPolynomialInProof_496 (hLamIdentity_5 i).1) (fun i => mvPolynomialInProof_496 (hLamIdentity_5 i).2.1)
    (fun i => mvPolynomialInProof_496 (hLamIdentity_5 i).2.2.1) (fun i => mvPolynomialInProof_496 (hLamIdentity_5 i).2.2.2.1) fun i => mvPolynomialInProof_496 (hLamIdentity_5 i).2.2.2.2
  choose b hs hb using hb
  let ε := (Fintype.equivFin (ArithmeticSubmoduleMatrixCarrier_3 η ζ (∑ i, (𝒞.idealMvPolynomial i).natDegree) 𝒞.W.natDegree)).symm
  refine ⟨monicCharpolyDerivative 𝒞 k₂, _, sizeSum_5 G, b ∘ ε, fun R _ _ χ => ⟨isUnitSeparable hW mulRightInProof χ, fun A E _ _ _ S =>
    ⟨valueNeZero_272 hW mulRightInProof S, fun hu => ?_⟩⟩, ?_, by unfold sizeSum; omega,
    (mvPolynomialInProof_307 ι).mono hD (by unfold sizeSum; omega), fun a => (mvPolynomialInProof_307 ι).mono (hs _) (by unfold sizeSum; omega)⟩
  · have hφ := IsLocalization.Away.lift_comp (S := LocalizationAwayCarrier_5 𝒞 k₂) (monicCharpolyDerivative 𝒞 k₂) hu
    refine ⟨_, (fun x => IsLocalization.Away.lift (monicCharpolyDerivative 𝒞 k₂) hu (natDegreeInProof_15 𝒞 k₂ k₁ x)) ∘ ε, matrixInProof_622 k₁ hφ S,
      matrixInProof_604 k₁ hφ hW mulRightInProof S, fun a => ?_, (ε.surjective.range_comp _).trans (rangeEqMatrix k₁ hφ hW mulRightInProof S)⟩
    rw [Function.comp_apply, Function.comp_apply, ← algebraMapIdentity_273 hφ (b (ε a)), ← hb, map_mul,
      algebraMapIdentity_273 hφ, map_pow]
  · have d1 : ∑ i, (𝒞.idealMvPolynomial i).natDegree ≤ G * G :=
      (Finset.sum_le_card_nsmul _ _ G fun i _ => (hLamIdentity_5 i).2.1.1).trans (Nat.mul_le_mul_right G (by rw [Finset.card_univ]; omega))
    have c1 : Fintype.card (Fin 3 ⊕ η ⊕ Fin 3 × ζ) ≤ 3 + 4 * G := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      omega
    have h1 := Nat.mul_le_mul (by omega : Fintype.card ζ ≤ G) (Nat.add_le_add_right d1 2)
    have h2 := Nat.mul_le_mul c1 (Nat.add_le_add_right s4Impl.1 2)
    have h3 := (Nat.pow_le_pow_left (s4Impl.1.trans G.le_succ) _).trans (Nat.pow_le_pow_right G.succ_pos c1)
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_unit, sizeSum]
    rw [Nat.succ_eq_add_one] at h3
    omega

end Arithmetic.WittVectorMethod.Loc.EpFinsetProdTheory
