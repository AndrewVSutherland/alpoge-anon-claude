module
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticSubmoduleMatrixCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.Loc.EpFinsetProdTheory_2
open Polynomial

section Lagrange
variable {R : Type*} [CommRing R]

def rangeCoeff_27 (n : ℕ) (G : R[X]) (c : R) : R[X] :=
  ∑ j ∈ Finset.range n, C (G.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C c ^ (j - 1 - i)

theorem rangeCoeffEqEval_4 {n : ℕ} {G : R[X]} (hn : G.natDegree < n) (c : R) :
    (X - C c) * rangeCoeff_27 n G c = G - C (G.eval c) := by
  have h1 := G.as_sum_range' n hn
  have h2 := eval_eq_sum_range' hn c
  unfold rangeCoeff_27
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range n, (X - C c) * (C (G.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C c ^ (j - 1 - i))
      = ∑ j ∈ Finset.range n, (monomial j (G.coeff j) - C (G.coeff j * c ^ j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have := geom_sum₂_mul (X : R[X]) (C c) j
        rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
        linear_combination C (G.coeff j) * this
    _ = G - C (G.eval c) := by
        rw [Finset.sum_sub_distrib, ← h1, h2, map_sum]

theorem rangeCoeffEqRange_3 (n : ℕ) (G : R[X]) (c : R) (k : ℕ) :
    (rangeCoeff_27 n G c).coeff k = ∑ j ∈ Finset.range n, if k < j then G.coeff j * c ^ (j - 1 - k) else 0 := by
  unfold rangeCoeff_27
  rw [finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ i, (X ^ i * C c ^ (j - 1 - i) : R[X]).coeff k = if k = i then c ^ (j - 1 - i) else 0 := by
    intro i
    rw [← C_pow, mul_comm, coeff_C_mul_X_pow]
  rw [coeff_C_mul, finset_sum_coeff]
  simp only [h, Finset.sum_ite_eq, Finset.mem_range, mul_ite, mul_zero]

theorem univEqRangeCoeff [IsDomain R] {E : Type*} [Fintype E] [DecidableEq E] (c : E → R)
    (σ : E) {n : ℕ} (hn : (∏ τ, (X - C (c τ))).natDegree < n) :
    ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ)) = rangeCoeff_27 n (∏ τ, (X - C (c τ))) (c σ) := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (c σ))
  rw [Finset.mul_prod_erase _ (fun τ => X - C (c τ)) (Finset.mem_univ σ), rangeCoeffEqEval_4 hn, eval_prod,
    Finset.prod_eq_zero (f := fun τ => eval (c σ) (X - C (c τ))) (Finset.mem_univ σ) (by simp), C_0, sub_zero]

theorem univEqRange_2 [IsDomain R] {E : Type*} [Fintype E] [DecidableEq E] (c a : E → R) {n : ℕ}
    (hn : (∏ τ, (X - C (c τ))).natDegree < n) (k : ℕ) :
    (∑ σ, C (a σ) * ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ))).coeff k =
      ∑ j ∈ Finset.range n,
        if k < j then (∏ τ, (X - C (c τ))).coeff j * ∑ σ, a σ * c σ ^ (j - 1 - k) else 0 := by
  have hq : ∀ σ, ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ)) = rangeCoeff_27 n (∏ τ, (X - C (c τ))) (c σ) :=
    fun σ => univEqRangeCoeff c σ hn
  simp only [finset_sum_coeff, coeff_C_mul, hq, rangeCoeffEqRange_3, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte]
    exact Finset.sum_congr rfl fun σ _ => by ring
  · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]

theorem derivativeEqUniv_2 {E : Type*} [Fintype E] [DecidableEq E] (c : E → R) (σ : E) :
    (derivative (∏ τ, (X - C (c τ)))).eval (c σ) = ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) := by
  rw [← Finset.mul_prod_erase _ (fun τ => X - C (c τ)) (Finset.mem_univ σ), derivative_mul]
  simp [eval_prod]

theorem divXEqOne_2 {S : Type*} [CommRing S] (φ : R →+* S) (g a : R[X]) {u : R}
    (hu : u * g.coeff 0 = 1) {x : S} (hx : g.eval₂ φ (a.eval₂ φ x) = 0) :
    (C (-u) * (divX g).comp a).eval₂ φ x * a.eval₂ φ x = 1 := by
  have h := congrArg (eval₂ φ (a.eval₂ φ x)) (divX_mul_X_add g)
  rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, hx] at h
  have hu' : φ u * φ (g.coeff 0) = 1 := by rw [← map_mul, hu, map_one]
  rw [eval₂_mul, eval₂_C, eval₂_comp, map_neg]
  linear_combination (-φ u) * h + hu'

theorem coeffIdentity_209 {P : R[X]} {d : ℕ} (h : P.natDegree ≤ d) (k : ℕ) :
    P.coeff k = P.coeff (min k (d + 1)) := by
  rcases le_or_gt k (d + 1) with hk | hk
  · rw [min_eq_left hk]
  · rw [min_eq_right hk.le, coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

end Lagrange

theorem derivativeEqUniv {B S E : Type*} [CommRing B] [CommRing S] [Fintype E] [DecidableEq E]
    (χ : B →+* S) {G : B[X]} {c : E → S} (hG : G.map χ = ∏ τ, (X - C (c τ))) (σ : E) :
    (derivative G).eval₂ χ (c σ) = ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) := by
  rw [← eval_map, ← derivative_map, hG, derivativeEqUniv_2]

theorem univNeZero {S E : Type*} [CommRing S] [IsDomain S] [Fintype E] [DecidableEq E] {c : E → S}
    (hc : Function.Injective c) (σ : E) : ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hτ => sub_ne_zero.2 (hc.ne (Finset.ne_of_mem_erase hτ).symm)

theorem coeffNeZero_12 {B S ι : Type*} [CommRing B] [CommRing S] [IsDomain S] [Fintype ι] (χ : B →+* S)
    {g : B[X]} {r : ι → S} (hg : g.map χ = ∏ i, (X - C (r i))) (hr : ∀ i, r i ≠ 0) : χ (g.coeff 0) ≠ 0 := by
  rw [← coeff_map, hg, coeff_zero_eq_eval_zero, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hr i

section mulRightInProof_10
variable (hS : MonicNatDegreeCondition_8) {B : Type} [CommRing B]

open Classical in
def monicTrace (m a : B[X]) : B := if hm : m.Monic then (hS B m a hm).choose else 0

open Classical in
def monicCharpoly_2 (m a : B[X]) : B[X] := if hm : m.Monic then (hS B m a hm).choose_spec.choose else 0

theorem monicTraceEqEval {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R] (χ : B →+* R)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (monicTrace hS m a) = ∑ i, a.eval₂ χ (ρ i) ∧ (monicCharpoly_2 hS m a).map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  unfold monicTrace monicCharpoly_2
  rw [dif_pos hm, dif_pos hm]
  exact (hS B m a hm).choose_spec.choose_spec.2.1 R χ ι ρ hρ hm'

theorem isCoprimeInProof_7 {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] (χ : B →+* R)
    (h : IsUnit (χ ((monicCharpoly_2 hS m a).coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  unfold monicCharpoly_2 at h
  rw [dif_pos hm] at h
  exact (hS B m a hm).choose_spec.choose_spec.2.2 R χ h

end mulRightInProof_10

section SpacePtsConditionCondition
variable (hS : MonicNatDegreeCondition_8) {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : MvPolynomialSubringCondition B η ζ)

def monicCharpoly (i : ζ) : B[X] := monicCharpoly_2 hS (𝒞.idealMvPolynomial i) (𝒞.θ i)

def derivativeMonicCharpoly (i : ζ) : B[X] := (derivative (monicCharpoly hS 𝒞 i)).comp (𝒞.θ i)

variable (k₂ : ℕ)

def monicCharpolyDerivative : B :=
  𝒞.D * 𝒞.vp * 𝒞.β * (monicCharpoly_2 hS 𝒞.W (derivative 𝒞.W)).coeff 0 *
    (∏ i, (monicCharpoly_2 hS (𝒞.idealMvPolynomial i) (derivative (𝒞.idealMvPolynomial i))).coeff 0) *
    (∏ i, (monicCharpoly_2 hS (𝒞.idealMvPolynomial i) (derivativeMonicCharpoly hS 𝒞 i)).coeff 0) *
    (∏ i, (monicCharpoly_2 hS (𝒞.idealMvPolynomial i) (𝒞.e' i)).coeff 0) * monicTrace hS 𝒞.W (𝒞.e ^ k₂)

theorem monicCharpolyDivisibility :
    𝒞.D ∣ monicCharpolyDerivative hS 𝒞 k₂ ∧ 𝒞.vp ∣ monicCharpolyDerivative hS 𝒞 k₂ ∧ 𝒞.β ∣ monicCharpolyDerivative hS 𝒞 k₂ ∧
      (monicCharpoly_2 hS 𝒞.W (derivative 𝒞.W)).coeff 0 ∣ monicCharpolyDerivative hS 𝒞 k₂ ∧
      (∀ i, (monicCharpoly_2 hS (𝒞.idealMvPolynomial i) (derivative (𝒞.idealMvPolynomial i))).coeff 0 ∣ monicCharpolyDerivative hS 𝒞 k₂) ∧
      (∀ i, (monicCharpoly_2 hS (𝒞.idealMvPolynomial i) (derivativeMonicCharpoly hS 𝒞 i)).coeff 0 ∣ monicCharpolyDerivative hS 𝒞 k₂) ∧
      (∀ i, (monicCharpoly_2 hS (𝒞.idealMvPolynomial i) (𝒞.e' i)).coeff 0 ∣ monicCharpolyDerivative hS 𝒞 k₂) ∧
      monicTrace hS 𝒞.W (𝒞.e ^ k₂) ∣ monicCharpolyDerivative hS 𝒞 k₂ := by
  unfold monicCharpolyDerivative
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, dvd_mul_left _ _⟩
  · exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _).mul_right _
  · exact (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _
  · exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _

variable {hS 𝒞 k₂} in
theorem isUnitSeparable (hW : 𝒞.W.Monic) (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) {R : Type} [CommRing R] (χ : B →+* R)
    (hu : IsUnit (χ (monicCharpolyDerivative hS 𝒞 k₂))) :
    IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.idealMvPolynomial i).map χ).Separable := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -⟩ := monicCharpolyDivisibility hS 𝒞 k₂
  have hd : ∀ x, x ∣ monicCharpolyDerivative hS 𝒞 k₂ → IsUnit (χ x) := fun x hx => isUnit_of_dvd_unit (map_dvd χ hx) hu
  refine ⟨hd _ h1, hd _ h2, ?_, fun i => ?_⟩
  · rw [separable_def, derivative_map]
    exact isCoprimeInProof_7 hS hW _ χ (hd _ h4)
  · rw [separable_def, derivative_map]
    exact isCoprimeInProof_7 hS (mulRightInProof i) _ χ (hd _ (h5 i))

variable {hS 𝒞 k₂} in
theorem valueNeZero_272 (hW : 𝒞.W.Monic) (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) {R : Type} [CommRing R] [IsDomain R]
    {χ : B →+* R} {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : 𝒞.InjInjectivePadicValNatData χ A E) (hg : S.GeneralPositionImpl k₂) : χ (monicCharpolyDerivative hS 𝒞 k₂) ≠ 0 := by
  classical
  obtain ⟨explicitBounds_11, inrLeValuation, hExistsCongrBound, toNNRealAlgebraMap, ge, hExplicitBounds⟩ := hg
  have h4 : χ ((monicCharpoly_2 hS 𝒞.W (derivative 𝒞.W)).coeff 0) ≠ 0 :=
    coeffNeZero_12 χ (monicTraceEqEval hS hW _ χ S.inj.1 S.oneLtLog.1).2 fun a => by
      rw [derivativeEqUniv χ S.oneLtLog.1 a]
      exact univNeZero S.inj.1 a
  have h5 : ∀ i, χ ((monicCharpoly_2 hS (𝒞.idealMvPolynomial i) (derivative (𝒞.idealMvPolynomial i))).coeff 0) ≠ 0 := fun i =>
    coeffNeZero_12 χ (monicTraceEqEval hS (mulRightInProof i) _ χ (S.inj.2 i) (S.oneLtLog.2 i)).2 fun σ => by
      rw [derivativeEqUniv χ (S.oneLtLog.2 i) σ]
      exact univNeZero (S.inj.2 i) σ
  have h6Impl : ∀ i, χ ((monicCharpoly_2 hS (𝒞.idealMvPolynomial i) (derivativeMonicCharpoly hS 𝒞 i)).coeff 0) ≠ 0 := fun i =>
    coeffNeZero_12 χ (monicTraceEqEval hS (mulRightInProof i) _ χ (S.inj.2 i) (S.oneLtLog.2 i)).2 fun σ => by
      have hd := derivativeEqUniv χ (monicTraceEqEval hS (mulRightInProof i) (𝒞.θ i) χ (S.inj.2 i) (S.oneLtLog.2 i)).2 σ
      rw [derivativeMonicCharpoly, eval₂_comp]
      exact hd ▸ univNeZero (toNNRealAlgebraMap i) σ
  have h7 : ∀ i, χ ((monicCharpoly_2 hS (𝒞.idealMvPolynomial i) (𝒞.e' i)).coeff 0) ≠ 0 := fun i =>
    coeffNeZero_12 χ (monicTraceEqEval hS (mulRightInProof i) _ χ (S.inj.2 i) (S.oneLtLog.2 i)).2 (ge i)
  have h8Impl : χ (monicTrace hS 𝒞.W (𝒞.e ^ k₂)) ≠ 0 := by
    rw [(monicTraceEqEval hS hW _ χ S.inj.1 S.oneLtLog.1).1]
    simpa only [eval₂_pow] using hExplicitBounds
  simp only [monicCharpolyDerivative, map_mul, map_prod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero explicitBounds_11 inrLeValuation) hExistsCongrBound) h4)
    (Finset.prod_ne_zero_iff.2 fun i _ => h5 i)) (Finset.prod_ne_zero_iff.2 fun i _ => h6Impl i))
    (Finset.prod_ne_zero_iff.2 fun i _ => h7 i)) h8Impl

abbrev LocalizationAwayCarrier_5 : Type := Localization.Away (monicCharpolyDerivative hS 𝒞 k₂)

def inverseAlgebraMap_2 (x : B) : LocalizationAwayCarrier_5 hS 𝒞 k₂ := Ring.inverse (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂) x)

def monicCharpolyCoeff (m a : B[X]) : (LocalizationAwayCarrier_5 hS 𝒞 k₂)[X] :=
  C (-inverseAlgebraMap_2 hS 𝒞 k₂ ((monicCharpoly_2 hS m a).coeff 0)) *
    (divX ((monicCharpoly_2 hS m a).map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂)))).comp (a.map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂)))

variable (k₁ : ℕ)

def algebraMapElim (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) : (LocalizationAwayCarrier_5 hS 𝒞 k₂)[X] :=
  𝒞.e.map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂)) *
    j.elim
      ![1, C (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂) 𝒞.vp),
        C (inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.β * inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.D) *
          𝒞.be.map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂))]
      (Sum.elim (fun l => C (inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.D) * (𝒞.y l).map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂))) fun v =>
        ![((𝒞.θ v.2).comp (𝒞.polynomialMvPolynomial v.2)).map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂)),
          C (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂) 𝒞.vp) *
            (monicCharpolyCoeff hS 𝒞 k₂ (𝒞.idealMvPolynomial v.2) (derivativeMonicCharpoly hS 𝒞 v.2)).comp
              ((𝒞.polynomialMvPolynomial v.2).map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂))),
          C (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂) 𝒞.vp) *
            ((monicCharpolyCoeff hS 𝒞 k₂ (𝒞.idealMvPolynomial v.2) (𝒞.e' v.2)).comp ((𝒞.polynomialMvPolynomial v.2).map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂))) *
              (monicCharpolyCoeff hS 𝒞 k₂ (𝒞.idealMvPolynomial v.2) (derivativeMonicCharpoly hS 𝒞 v.2)).comp
                ((𝒞.polynomialMvPolynomial v.2).map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂))))] v.1)

def matrixInProof_683 {R : Type} [CommRing R] {χ : B →+* R} (φ : LocalizationAwayCarrier_5 hS 𝒞 k₂ →+* R) {A : Type} {E : ζ → Type}
    [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) : MatrixInProof R η ζ A E where
  s := S.s
  polynomialMvPolynomial i σ := (𝒞.θ i).eval₂ χ (S.ρ i σ)
  ep' i σ := (𝒞.e' i).eval₂ χ (S.ρ i σ)
  z i σ := φ (inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.D) * (𝒞.zzImpl i).eval₂ χ (S.ρ i σ)
  epImpl a := 𝒞.e.eval₂ χ (S.Θ a)
  be a := φ (inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  aLePow a := φ (inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.β * inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  y j a := φ (inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.D) * (𝒞.y j).eval₂ χ (S.Θ a)
  ia i a := χ 𝒞.vp * (monicCharpolyCoeff hS 𝒞 k₂ (𝒞.idealMvPolynomial i) (derivativeMonicCharpoly hS 𝒞 i)).eval₂ φ (S.ρ i (S.s i a))
  ib i a := χ 𝒞.vp * ((monicCharpolyCoeff hS 𝒞 k₂ (𝒞.idealMvPolynomial i) (𝒞.e' i)).eval₂ φ (S.ρ i (S.s i a)) *
    (monicCharpolyCoeff hS 𝒞 k₂ (𝒞.idealMvPolynomial i) (derivativeMonicCharpoly hS 𝒞 i)).eval₂ φ (S.ρ i (S.s i a)))
  vp := χ 𝒞.vp
  β := χ 𝒞.β
  normedFieldEqNorm := χ 𝒞.vp * φ (inverseAlgebraMap_2 hS 𝒞 k₂ (monicTrace hS 𝒞.W (𝒞.e ^ k₂)))

abbrev ArithmeticSubmoduleMatrixCarrier_3 (η ζ : Type) (d e : ℕ) : Type :=
  Unit ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) × Fin (e + 2)) ⊕
    ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) → Fin e)

def rangeMonicCharpoly (i : ζ) (u : LocalizationAwayCarrier_5 hS 𝒞 k₂) (a : B[X]) (k : ℕ) : LocalizationAwayCarrier_5 hS 𝒞 k₂ :=
  ∑ j ∈ Finset.range ((monicCharpoly hS 𝒞 i).natDegree + 1),
    if k < j then algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂) ((monicCharpoly hS 𝒞 i).coeff j) *
      (u * algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂) (monicTrace hS (𝒞.idealMvPolynomial i) (a * 𝒞.θ i ^ (j - 1 - k)))) else 0

def natDegreeInProof_15 : ArithmeticSubmoduleMatrixCarrier_3 η ζ (∑ i, (𝒞.idealMvPolynomial i).natDegree) 𝒞.W.natDegree → LocalizationAwayCarrier_5 hS 𝒞 k₂ :=
  Sum.elim (fun _ => algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂) 𝒞.vp * inverseAlgebraMap_2 hS 𝒞 k₂ (monicTrace hS 𝒞.W (𝒞.e ^ k₂))) <|
  Sum.elim (fun x => algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂) ((monicCharpoly hS 𝒞 x.1).coeff x.2)) <|
  Sum.elim (fun x => rangeMonicCharpoly hS 𝒞 k₂ x.1 1 (𝒞.e' x.1) x.2) <|
  Sum.elim (fun x => rangeMonicCharpoly hS 𝒞 k₂ x.1 (inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.D) (𝒞.e' x.1 * 𝒞.zzImpl x.1) x.2) <|
  Sum.elim (fun x => (monicCharpoly_2 hS (𝒞.W.map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂))) (algebraMapElim hS 𝒞 k₂ k₁ x.1)).coeff x.2)
    fun μ => monicTrace hS (𝒞.W.map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂))) (∏ j, algebraMapElim hS 𝒞 k₂ k₁ j ^ (μ j : ℕ))

section Point
variable {hS 𝒞 k₂} {R : Type} [CommRing R] [IsDomain R] {χ : B →+* R} {φ : LocalizationAwayCarrier_5 hS 𝒞 k₂ →+* R}
  (hφ : φ.comp (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂)) = χ)
include hφ

theorem algebraMapIdentity_273 (x : B) : φ (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂) x) = χ x := by
  rw [← hφ, RingHom.comp_apply]

theorem mulEqOne_78 {x : B} (hx : x ∣ monicCharpolyDerivative hS 𝒞 k₂) : φ (inverseAlgebraMap_2 hS 𝒞 k₂ x) * χ x = 1 := by
  have hu : IsUnit (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂) x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit _)
  rw [← algebraMapIdentity_273 hφ, ← map_mul, inverseAlgebraMap_2, Ring.inverse_mul_cancel _ hu, map_one]

theorem evalEqOne_6 {m : B[X]} (hm : m.Monic) (a : B[X]) (hd : (monicCharpoly_2 hS m a).coeff 0 ∣ monicCharpolyDerivative hS 𝒞 k₂)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) (σ : ι) :
    (monicCharpolyCoeff hS 𝒞 k₂ m a).eval₂ φ (ρ σ) * a.eval₂ χ (ρ σ) = 1 := by
  have hx : IsUnit (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂) ((monicCharpoly_2 hS m a).coeff 0)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  have hz : eval₂ χ (a.eval₂ χ (ρ σ)) (monicCharpoly_2 hS m a) = 0 := by
    rw [← eval_map, (monicTraceEqEval hS hm a χ hρ hm').2, eval_prod]
    exact Finset.prod_eq_zero (f := fun τ => eval (a.eval₂ χ (ρ σ)) (X - C (a.eval₂ χ (ρ τ))))
      (Finset.mem_univ σ) (by simp)
  have key := divXEqOne_2 φ ((monicCharpoly_2 hS m a).map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂)))
    (a.map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂))) (u := inverseAlgebraMap_2 hS 𝒞 k₂ ((monicCharpoly_2 hS m a).coeff 0))
    (by rw [coeff_map, inverseAlgebraMap_2, Ring.inverse_mul_cancel _ hx]) (x := ρ σ)
    (by rw [eval₂_map, eval₂_map, hφ, hz])
  rw [eval₂_map, hφ] at key
  exact key


theorem matrixInProof_622 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) :
    S.SignIdentityWittVectorCondition (matrixInProof_683 hS 𝒞 k₂ k₁ φ S) := by
  have hD := mulEqOne_78 hφ (monicCharpolyDivisibility hS 𝒞 k₂).1
  refine ⟨rfl, rfl, rfl, fun i σ => ⟨rfl, rfl, ?_⟩, fun a => ⟨rfl, ?_, fun j => ?_⟩⟩ <;>
    simp only [matrixInProof_683] <;> rw [← mul_assoc, mul_comm (χ 𝒞.D), hD, one_mul]

theorem matrixEqEval_6 (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) (i : ζ) (σ : E i) :
    (matrixInProof_683 hS 𝒞 k₂ k₁ φ S).g' i σ = (derivativeMonicCharpoly hS 𝒞 i).eval₂ χ (S.ρ i σ) := by
  have hd := derivativeEqUniv χ (monicTraceEqEval hS (mulRightInProof i) (𝒞.θ i) χ (S.inj.2 i) (S.oneLtLog.2 i)).2 σ
  rw [derivativeMonicCharpoly, eval₂_comp]
  exact hd.symm

theorem matrixInProof_604 (hW : 𝒞.W.Monic) (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) : (matrixInProof_683 hS 𝒞 k₂ k₁ φ S).SubringLamCondition k₁ k₂ := by
  obtain ⟨hD, hvImpl, hβ, -, -, hθ, he, htrImpl⟩ := monicCharpolyDivisibility hS 𝒞 k₂
  have hD' := mulEqOne_78 hφ hD
  have hv' := mulEqOne_78 hφ hvImpl
  have hβ' := mulEqOne_78 hφ hβ
  have ringKrullDimInProof := mulEqOne_78 hφ htrImpl
  have zMod_270 : (φ (inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1) = 1 := by rw [hv', one_pow]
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
    linear_combination (φ (inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a) *
      (φ (inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1)) * hβ' + (φ (inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)) * zMod_270
  · have hs : ∑ a, (matrixInProof_683 hS 𝒞 k₂ k₁ φ S).epImpl a ^ k₂ = χ (monicTrace hS 𝒞.W (𝒞.e ^ k₂)) := by
      rw [(monicTraceEqEval hS hW _ χ S.inj.1 S.oneLtLog.1).1]
      simp only [matrixInProof_683, eval₂_pow]
    rw [hs]
    exact k1Impl ringKrullDimInProof

theorem matrixEqEval_3 {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E)
    (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    (matrixInProof_683 hS 𝒞 k₂ k₁ φ S).matrixInProof_43 j a = (algebraMapElim hS 𝒞 k₂ k₁ j).eval₂ φ (S.Θ a) := by
  have h' := algebraMapIdentity_273 hφ
  rcases j with f | l | ⟨f, i⟩
  · fin_cases f <;>
      simp [MatrixInProof.matrixInProof_43, algebraMapElim, matrixInProof_683, eval₂_map, eval₂_mul, eval₂_pow, eval₂_C, hφ, h', -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring
  · simp [MatrixInProof.matrixInProof_43, algebraMapElim, matrixInProof_683, eval₂_map, hφ, h']
  · fin_cases f <;> simp [MatrixInProof.matrixInProof_43, algebraMapElim, matrixInProof_683, eval₂_map, eval₂_comp, hφ, h', S.polynomialMvPolynomial]

theorem algebraMapEqMatrix_2 (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) (i : ζ) (k : ℕ) :
    φ (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂) ((monicCharpoly hS 𝒞 i).coeff k)) =
      (∏ σ, (X - C ((matrixInProof_683 hS 𝒞 k₂ k₁ φ S).polynomialMvPolynomial i σ))).coeff k := by
  rw [algebraMapIdentity_273 hφ, ← coeff_map]
  exact congrArg (coeff · k) (monicTraceEqEval hS (mulRightInProof i) (𝒞.θ i) χ (S.inj.2 i) (S.oneLtLog.2 i)).2

theorem matrixIdentity_624 (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) (i : ζ) (u : LocalizationAwayCarrier_5 hS 𝒞 k₂) (a : B[X])
    (b : E i → R) (hb : ∀ σ, b σ = φ u * a.eval₂ χ (S.ρ i σ)) (k : ℕ) :
    φ (rangeMonicCharpoly hS 𝒞 k₂ i u a k) = ((matrixInProof_683 hS 𝒞 k₂ k₁ φ S).zeroLocusNeEval i b).coeff k := by
  have h' := algebraMapIdentity_273 hφ
  have hG : (monicCharpoly hS 𝒞 i).map χ = ∏ τ, (X - C ((matrixInProof_683 hS 𝒞 k₂ k₁ φ S).polynomialMvPolynomial i τ)) :=
    (monicTraceEqEval hS (mulRightInProof i) (𝒞.θ i) χ (S.inj.2 i) (S.oneLtLog.2 i)).2
  have hn : (∏ τ, (X - C ((matrixInProof_683 hS 𝒞 k₂ k₁ φ S).polynomialMvPolynomial i τ))).natDegree <
      (monicCharpoly hS 𝒞 i).natDegree + 1 := by
    rw [← hG]
    exact Nat.lt_succ_of_le natDegree_map_le
  rw [MatrixInProof.zeroLocusNeEval, univEqRange_2 _ _ hn, rangeMonicCharpoly, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte, map_mul, h', ← hG, coeff_map, Finset.mul_sum, hb,
      (monicTraceEqEval hS (mulRightInProof i) (a * 𝒞.θ i ^ (j - 1 - k)) χ (S.inj.2 i) (S.oneLtLog.2 i)).1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [matrixInProof_683, eval₂_mul, eval₂_pow]
    ring
  · simp only [h, ↓reduceIte, map_zero]

theorem algebraMapEqProd {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) :
    (𝒞.W.map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂))).map φ = ∏ a, (X - C (S.Θ a)) := by
  rw [map_map, hφ, S.oneLtLog.1]

theorem monicCharpolyEqMatrix (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.InjInjectivePadicValNatData χ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (k : ℕ) :
    φ ((monicCharpoly_2 hS (𝒞.W.map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂))) (algebraMapElim hS 𝒞 k₂ k₁ j)).coeff k) =
      (∏ a, (X - C ((matrixInProof_683 hS 𝒞 k₂ k₁ φ S).matrixInProof_43 j a))).coeff k := by
  rw [← coeff_map, (monicTraceEqEval hS (hW.map _) (algebraMapElim hS 𝒞 k₂ k₁ j) φ S.inj.1 (algebraMapEqProd hφ S)).2]
  simp only [matrixEqEval_3 k₁ hφ S]

theorem monicTraceEqMatrix (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.InjInjectivePadicValNatData χ A E) (μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ) :
    φ (monicTrace hS (𝒞.W.map (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂))) (∏ j, algebraMapElim hS 𝒞 k₂ k₁ j ^ μ j)) =
      ∑ a, ∏ j, (matrixInProof_683 hS 𝒞 k₂ k₁ φ S).matrixInProof_43 j a ^ μ j := by
  rw [(monicTraceEqEval hS (hW.map _) _ φ S.inj.1 (algebraMapEqProd hφ S)).1]
  simp only [eval₂_finset_prod, eval₂_pow, matrixEqEval_3 k₁ hφ S]

omit hφ in
theorem natDegreeEqCard_7 {ι : Type} (t : Finset ι) (c : ι → R) : (∏ i ∈ t, (X - C (c i))).natDegree = t.card := by
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

theorem rangeEqMatrix (hW : 𝒞.W.Monic) (mulRightInProof : ∀ i, (𝒞.idealMvPolynomial i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.InjInjectivePadicValNatData χ A E) :
    Set.range (fun x => φ (natDegreeInProof_15 hS 𝒞 k₂ k₁ x)) = (matrixInProof_683 hS 𝒞 k₂ k₁ φ S).formsImpl := by
  have isAdicCompleteIdeal_2 : Fintype.card A = 𝒞.W.natDegree := by
    rw [← hW.natDegree_map χ, S.oneLtLog.1, natDegreeEqCard_7, Finset.card_univ]
  have subalgebraMatrixOfReal : ∀ i, Fintype.card (E i) ≤ ∑ i, (𝒞.idealMvPolynomial i).natDegree := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (𝒞.idealMvPolynomial i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [← (mulRightInProof i).natDegree_map χ, S.oneLtLog.2 i, natDegreeEqCard_7, Finset.card_univ]
  have matrixIdentityToLieHom : ∀ i b, ((matrixInProof_683 hS 𝒞 k₂ k₁ φ S).zeroLocusNeEval i b).natDegree ≤ ∑ i, (𝒞.idealMvPolynomial i).natDegree := fun i b =>
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans
      ((natDegreeEqCard_7 _ _).trans_le ((Finset.card_le_univ _).trans (subalgebraMatrixOfReal i)))
  have h0 : φ (algebraMap B (LocalizationAwayCarrier_5 hS 𝒞 k₂) 𝒞.vp * inverseAlgebraMap_2 hS 𝒞 k₂ (monicTrace hS 𝒞.W (𝒞.e ^ k₂))) =
      (matrixInProof_683 hS 𝒞 k₂ k₁ φ S).normedFieldEqNorm := by
    rw [map_mul, algebraMapIdentity_273 hφ]
    rfl
  have h1 := algebraMapEqMatrix_2 k₁ hφ mulRightInProof S
  have h2 := fun i => matrixIdentity_624 k₁ hφ mulRightInProof S i 1 (𝒞.e' i) ((matrixInProof_683 hS 𝒞 k₂ k₁ φ S).ep' i) fun σ => by
    rw [map_one, one_mul]
    rfl
  have h3 := fun i => matrixIdentity_624 k₁ hφ mulRightInProof S i (inverseAlgebraMap_2 hS 𝒞 k₂ 𝒞.D) (𝒞.e' i * 𝒞.zzImpl i)
    ((matrixInProof_683 hS 𝒞 k₂ k₁ φ S).ep' i * (matrixInProof_683 hS 𝒞 k₂ k₁ φ S).z i) fun σ => by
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
end SpacePtsConditionCondition
end Arithmetic.WittVectorMethod.Loc.EpFinsetProdTheory_2

namespace Arithmetic.WittVectorMethod.Loc
open EpFinsetProdTheory_2

theorem isLocalizationExistInteger : MonicConditionCondition_2 := by
  classical
  intro hS B η ζ _ _ _ 𝒞 k₁ k₂ hW mulRightInProof
  obtain ⟨⟨_, N, rfl⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (monicCharpolyDerivative hS 𝒞 k₂))
    (natDegreeInProof_15 hS 𝒞 k₂ k₁)
  choose b hb using hb
  let ε := (Fintype.equivFin (ArithmeticSubmoduleMatrixCarrier_3 η ζ (∑ i, (𝒞.idealMvPolynomial i).natDegree) 𝒞.W.natDegree)).symm
  refine ⟨monicCharpolyDerivative hS 𝒞 k₂, _, N, b ∘ ε, fun R _ _ χ => ⟨isUnitSeparable hW mulRightInProof χ, fun A E _ _ _ S =>
    ⟨valueNeZero_272 hW mulRightInProof S, fun hu => ?_⟩⟩⟩
  have hφ := IsLocalization.Away.lift_comp (S := LocalizationAwayCarrier_5 hS 𝒞 k₂) (monicCharpolyDerivative hS 𝒞 k₂) hu
  refine ⟨_, (fun x => IsLocalization.Away.lift (monicCharpolyDerivative hS 𝒞 k₂) hu (natDegreeInProof_15 hS 𝒞 k₂ k₁ x)) ∘ ε, matrixInProof_622 k₁ hφ S,
    matrixInProof_604 k₁ hφ hW mulRightInProof S, fun a => ?_, (ε.surjective.range_comp _).trans (rangeEqMatrix k₁ hφ hW mulRightInProof S)⟩
  rw [Function.comp_apply, Function.comp_apply, ← algebraMapIdentity_273 hφ (b (ε a)), hb, Algebra.smul_def, map_mul,
    algebraMapIdentity_273 hφ, map_pow]

end Arithmetic.WittVectorMethod.Loc
