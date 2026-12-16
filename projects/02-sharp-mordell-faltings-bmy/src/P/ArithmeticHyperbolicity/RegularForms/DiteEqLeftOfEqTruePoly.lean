import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace stalkClosedPointToInProof

open MvPolynomial Arithmetic.V.SchemeSetting

section Poly

variable {L A σ : Type} [Field L] [Field A] [Algebra L A]

theorem aevalEqDegree (c : A) (x : σ → A) (d : σ →₀ ℕ) (a : L) :
    aeval (c • x) (monomial d a) = c ^ d.degree * aeval x (monomial d a) := by
  simp only [aeval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul]
  have h : (d.prod fun _ k => c ^ k) = c ^ d.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [h]; ring

theorem aevalEqAlgebraMap_2 {G : MvPolynomial σ L} {e : ℕ} (hG : G.IsHomogeneous e)
    (c : A) (x : σ → A) : aeval (c • x) G = c ^ e * aeval x G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aevalEqDegree, Finsupp.degree_apply, ← hG.degree_eq_sum_deg_support hd]

def hom (b : σ) (e : ℕ) (P : MvPolynomial σ L) : MvPolynomial σ L :=
  ∑ d ∈ P.support, monomial (d + Finsupp.single b (e - d.degree)) (P.coeff d)

theorem degreeLeTotalDegree {P : MvPolynomial σ L} {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    d.degree ≤ P.totalDegree := le_totalDegree hd

theorem isHomogeneousInProof_33 (b : σ) {e : ℕ} {P : MvPolynomial σ L} (h : P.totalDegree ≤ e) :
    (hom b e P).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun d hd => isHomogeneous_monomial _ (by
    rw [map_add, Finsupp.degree_single]
    have := degreeLeTotalDegree hd
    omega)

theorem aevalIdentity_98 (b : σ) {e : ℕ} {P : MvPolynomial σ L} (h : P.totalDegree ≤ e) (x : σ → A)
    (hb : x b ≠ 0) : aeval x (hom b e P) = x b ^ e * aeval ((x b)⁻¹ • x) P := by
  conv_rhs => rw [P.as_sum]
  simp only [hom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aevalEqDegree]
  obtain ⟨k, hk⟩ : ∃ k, e = d.degree + k := ⟨e - d.degree, by have := degreeLeTotalDegree hd; omega⟩
  subst hk
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

end Poly

section EtaleCoordinates

variable {L K : Type} [Field L] [Field K] [Algebra L K] (X : Model L K) (b : Fin (X.M + 1))
  (u : Fin (X.M + 1) → L)

def SupportMonomialCondition_2 : Prop := ∀ P Q : MvPolynomial (Fin (X.M + 1)) L,
  aeval (fun a => X.x a / X.x b) P = aeval (fun a => X.x a / X.x b) Q → aeval u P = aeval u Q

theorem chartIffMvPolynomial {a : K} :
    a ∈ X.chartImpl b ↔ ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a := by
  rw [Model.chartImpl, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]

def mvPolynomialAeval_71 (a : K) : L := by
  classical
  exact if h : ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a then
    aeval u h.choose else 0

variable {X b u}

theorem aevalIdentity_729 (hWLeD : SupportMonomialCondition_2 X b u) {P : MvPolynomial (Fin (X.M + 1)) L} {a : K}
    (hP : aeval (fun i => X.x i / X.x b) P = a) : mvPolynomialAeval_71 X b u a = aeval u P := by
  have h : ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval (fun i => X.x i / X.x b) P = a := ⟨P, hP⟩
  rw [mvPolynomialAeval_71, dite_eq_left_of_eq_true (eq_true h)]
  exact hWLeD _ _ (h.choose_spec.trans hP.symm)

variable (X b u) in
def existsMatrixTrace (hWLeD : SupportMonomialCondition_2 X b u) : X.chartImpl b →ₐ[L] L where
  toFun s := mvPolynomialAeval_71 X b u s
  map_one' := by simpa using aevalIdentity_729 hWLeD (P := 1) (a := 1) (by simp)
  map_mul' s t := by
    obtain ⟨P, hP⟩ := (chartIffMvPolynomial X b).1 s.2
    obtain ⟨Q, hQ⟩ := (chartIffMvPolynomial X b).1 t.2
    rw [Subalgebra.coe_mul, aevalIdentity_729 hWLeD (P := P * Q) (by rw [map_mul, hP, hQ]), aevalIdentity_729 hWLeD hP,
      aevalIdentity_729 hWLeD hQ, map_mul]
  map_zero' := by simpa using aevalIdentity_729 hWLeD (P := 0) (a := 0) (by simp)
  map_add' s t := by
    obtain ⟨P, hP⟩ := (chartIffMvPolynomial X b).1 s.2
    obtain ⟨Q, hQ⟩ := (chartIffMvPolynomial X b).1 t.2
    rw [Subalgebra.coe_add, aevalIdentity_729 hWLeD (P := P + Q) (by rw [map_add, hP, hQ]), aevalIdentity_729 hWLeD hP,
      aevalIdentity_729 hWLeD hQ, map_add]
  commutes' c := by
    rw [Subalgebra.coe_algebraMap, aevalIdentity_729 hWLeD (P := C c) (by rw [aeval_C])]
    simp

variable (X b u) in
def isPrimeIffEval (hWLeD : SupportMonomialCondition_2 X b u) : PrimeSpectrum (X.chartImpl b) :=
  ⟨RingHom.ker (existsMatrixTrace X b u hWLeD), RingHom.ker_isPrime _⟩

theorem asIdealIsMaximal_2 (hWLeD : SupportMonomialCondition_2 X b u) : (isPrimeIffEval X b u hWLeD).asIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (existsMatrixTrace X b u hWLeD) fun c =>
    ⟨algebraMap L _ c, (existsMatrixTrace X b u hWLeD).commutes c⟩

theorem localRingIffMvPolynomial (hWLeD : SupportMonomialCondition_2 X b u) {r : K} : r ∈ X.localRingImpl b (isPrimeIffEval X b u hWLeD) ↔
    ∃ P S : MvPolynomial (Fin (X.M + 1)) L, aeval u S ≠ 0 ∧
      aeval (fun i => X.x i / X.x b) S * r = aeval (fun i => X.x i / X.x b) P := by
  constructor
  · rintro ⟨s, hs, hsr⟩
    obtain ⟨S, hS⟩ := (chartIffMvPolynomial X b).1 s.2
    obtain ⟨P, hP⟩ := (chartIffMvPolynomial X b).1 hsr
    refine ⟨P, S, fun h0 => hs ?_, by rw [hS, hP]⟩
    change mvPolynomialAeval_71 X b u s = 0
    rw [aevalIdentity_729 hWLeD hS, h0]
  · rintro ⟨P, S, hS, h⟩
    refine ⟨⟨_, (chartIffMvPolynomial X b).2 ⟨S, rfl⟩⟩, fun h0 => hS ?_, ?_⟩
    · have h1 : mvPolynomialAeval_71 X b u (aeval (fun i => X.x i / X.x b) S) = 0 := h0
      rwa [aevalIdentity_729 hWLeD rfl] at h1
    · change aeval (fun i => X.x i / X.x b) S * r ∈ X.chartImpl b
      exact h ▸ (chartIffMvPolynomial X b).2 ⟨P, rfl⟩

variable (X b u) in
def polynomialEval (r : K) : L := by
  classical
  exact if h : ∃ submoduleInProof_10 : MvPolynomial (Fin (X.M + 1)) L × MvPolynomial (Fin (X.M + 1)) L,
      aeval u submoduleInProof_10.2 ≠ 0 ∧
        aeval (fun i => X.x i / X.x b) submoduleInProof_10.2 * r = aeval (fun i => X.x i / X.x b) submoduleInProof_10.1
    then aeval u h.choose.1 / aeval u h.choose.2 else 0

theorem polynomialEvalEqAeval (hWLeD : SupportMonomialCondition_2 X b u) {r : K} {P S : MvPolynomial (Fin (X.M + 1)) L}
    (hS : aeval u S ≠ 0)
    (h : aeval (fun i => X.x i / X.x b) S * r = aeval (fun i => X.x i / X.x b) P) :
    polynomialEval X b u r = aeval u P / aeval u S := by
  have h' : ∃ submoduleInProof_10 : MvPolynomial (Fin (X.M + 1)) L × MvPolynomial (Fin (X.M + 1)) L,
      aeval u submoduleInProof_10.2 ≠ 0 ∧
        aeval (fun i => X.x i / X.x b) submoduleInProof_10.2 * r = aeval (fun i => X.x i / X.x b) submoduleInProof_10.1 :=
    ⟨(P, S), hS, h⟩
  rw [polynomialEval, dite_eq_left_of_eq_true (eq_true h')]
  obtain ⟨hS', h2⟩ := h'.choose_spec
  have key := hWLeD (h'.choose.2 * P) (S * h'.choose.1) (by
    simp only [map_mul]; rw [← h, ← h2]; ring)
  simp only [map_mul] at key
  rw [div_eq_div_iff hS' hS]
  linear_combination -key

variable (X b u) in
def ev (hWLeD : SupportMonomialCondition_2 X b u) : detLog (isPrimeIffEval X b u hWLeD) →ₐ[L] L where
  toFun r := polynomialEval X b u r
  map_one' := by
    rw [OneMemClass.coe_one, polynomialEvalEqAeval hWLeD (P := 1) (S := 1) (by simp) (by simp)]
    simp
  map_mul' r t := by
    obtain ⟨P, S, hS, h⟩ := (localRingIffMvPolynomial hWLeD).1 r.2
    obtain ⟨Q, T, hT, h'⟩ := (localRingIffMvPolynomial hWLeD).1 t.2
    rw [MulMemClass.coe_mul, polynomialEvalEqAeval hWLeD hS h, polynomialEvalEqAeval hWLeD hT h',
      polynomialEvalEqAeval hWLeD (P := P * Q) (S := S * T) (by rw [map_mul]; exact mul_ne_zero hS hT)
        (by simp only [map_mul]
            linear_combination (aeval (fun i => X.x i / X.x b) T * (t : K)) * h +
          aeval (fun i => X.x i / X.x b) P * h')]
    rw [map_mul, map_mul, div_mul_div_comm]
  map_zero' := by
    rw [ZeroMemClass.coe_zero, polynomialEvalEqAeval hWLeD (P := 0) (S := 1) (by simp) (by simp)]
    simp
  map_add' r t := by
    obtain ⟨P, S, hS, h⟩ := (localRingIffMvPolynomial hWLeD).1 r.2
    obtain ⟨Q, T, hT, h'⟩ := (localRingIffMvPolynomial hWLeD).1 t.2
    rw [AddMemClass.coe_add, polynomialEvalEqAeval hWLeD hS h, polynomialEvalEqAeval hWLeD hT h',
      polynomialEvalEqAeval hWLeD (P := T * P + S * Q) (S := S * T) (by rw [map_mul]; exact mul_ne_zero hS hT)
        (by simp only [map_mul, map_add]; linear_combination aeval (fun i => X.x i / X.x b) T * h +
          aeval (fun i => X.x i / X.x b) S * h')]
    simp only [map_mul, map_add]
    field_simp
  commutes' c := by
    change polynomialEval X b u (algebraMap L K c) = c
    rw [polynomialEvalEqAeval hWLeD (P := C c) (S := 1) (by simp) (by simp)]
    simp

end EtaleCoordinates

theorem rangeEqIdeal : FilterConditionCondition_2 := by
  intro cp L K _ _ _ X y b hy hb
  have hWLeD : SupportMonomialCondition_2 X b (fun a => y a / y b) := fun P Q h =>
    sub_eq_zero.1 (by simpa [map_sub] using cp L K X y b (P - Q) hy hb (by simp [map_sub, h]))
  have hx : (fun a => X.x a / X.x b) = (X.x b)⁻¹ • X.x := by
    funext a; simp [div_eq_inv_mul]
  have hyyImpl : (fun a => y a / y b) = (y b)⁻¹ • y := by
    funext a; simp [div_eq_inv_mul]
  have hxb := X.x_ne b
  refine ⟨isPrimeIffEval X b _ hWLeD, ev X b _ hWLeD, asIdealIsMaximal_2 hWLeD, fun r v => ⟨?_, ?_⟩⟩
  · rintro ⟨G, H, e, hG, hH, polynomialEval_20, hr, hvImpl⟩
    have hAevalIdentity_97 : aeval (fun a => y a / y b) H ≠ 0 := by
      rw [hyyImpl, aevalEqAlgebraMap_2 hH]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) polynomialEval_20
    have hAevalIdentity_5 : aeval X.x H ≠ 0 := by
      intro h0
      apply hAevalIdentity_97
      have := hWLeD H 0 (by rw [hx, aevalEqAlgebraMap_2 hH, h0, mul_zero, map_zero])
      simpa using this
    have hrel : aeval (fun a => X.x a / X.x b) H * r = aeval (fun a => X.x a / X.x b) G := by
      rw [hx, aevalEqAlgebraMap_2 hH, aevalEqAlgebraMap_2 hG, hr]
      field_simp
    refine ⟨(localRingIffMvPolynomial hWLeD).2 ⟨G, H, hAevalIdentity_97, hrel⟩, ?_⟩
    change polynomialEval X b _ r = v
    rw [polynomialEvalEqAeval hWLeD hAevalIdentity_97 hrel, hvImpl, hyyImpl, aevalEqAlgebraMap_2 hH,
      aevalEqAlgebraMap_2 hG]
    have : (y b)⁻¹ ^ e ≠ 0 := pow_ne_zero _ (inv_ne_zero hb)
    field_simp
  · rintro ⟨h, logHeightLeFinrank⟩
    obtain ⟨P, S, hS, hrel⟩ := (localRingIffMvPolynomial hWLeD).1 h
    have hMvPolynomialIdentity_3 : polynomialEval X b _ r = v := logHeightLeFinrank
    rw [polynomialEvalEqAeval hWLeD hS hrel] at hMvPolynomialIdentity_3
    set e := max P.totalDegree S.totalDegree
    have hPe : P.totalDegree ≤ e := le_max_left _ _
    have hSe : S.totalDegree ≤ e := le_max_right _ _
    have hSLeStep : aeval (fun a => X.x a / X.x b) S ≠ 0 := by
      intro h0
      apply hS
      have := hWLeD S 0 (by rw [h0, map_zero])
      simpa using this
    refine ⟨hom b e P, hom b e S, e, isHomogeneousInProof_33 b hPe, isHomogeneousInProof_33 b hSe, ?_, ?_, ?_⟩
    · rw [aevalIdentity_98 b hSe y hb, ← hyyImpl]
      exact mul_ne_zero (pow_ne_zero _ hb) hS
    · rw [aevalIdentity_98 b hPe X.x hxb, aevalIdentity_98 b hSe X.x hxb, ← hx, ← hrel]
      field_simp
    · rw [aevalIdentity_98 b hPe y hb, aevalIdentity_98 b hSe y hb, ← hyyImpl, ← hMvPolynomialIdentity_3]
      field_simp

end stalkClosedPointToInProof

theorem stalkClosedPointToInProof : FilterConditionCondition_2 :=
  stalkClosedPointToInProof.rangeEqIdeal

end Arithmetic.RegularForms
