import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic

noncomputable section

open Set Topology Polynomial

namespace Arithmetic.MilnorWood.CoversAndRothBounds

open Arithmetic.Hyperbolic (Space UniformlyEncardCondition AlgebraMapPolynomialCondition subalgebraMetric derivationInProof_2 polynomialMvPolynomial_8)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

private def polynomialMvPolynomial_11 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  eval₂RingHom (MvPolynomial.aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

private lemma subalgebraMetricEqAeval (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    subalgebraMetric ξ t S = polynomialMvPolynomial_11 ξ t S := rfl

private lemma polynomialEqAeval_5 (ξ : Fin n → K) (t : K) (c : MvPolynomial (Fin n) k) :
    polynomialMvPolynomial_11 ξ t (C c) = MvPolynomial.aeval ξ c := by
  simp [polynomialMvPolynomial_11]

variable [Algebra k ℂ]

private def polynomialMvPolynomial_46 (p : Space n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  eval₂RingHom (MvPolynomial.aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

private lemma mvPolynomialIdentity_596 (p : Space n × ℂ) (c : MvPolynomial (Fin n) k) :
    polynomialMvPolynomial_46 p (C c) = MvPolynomial.eval p.1 (MvPolynomial.map (algebraMap k ℂ) c) := by
  simp [polynomialMvPolynomial_46, MvPolynomial.eval_map, MvPolynomial.aeval_def]

private lemma derivationIdentity_83 (S : Polynomial (MvPolynomial (Fin n) k)) (p : Space n × ℂ) :
    derivationInProof_2 (polynomialMvPolynomial_8 S) p = polynomialMvPolynomial_46 p S := by
  simp only [derivationInProof_2, polynomialMvPolynomial_8, polynomialMvPolynomial_46, coe_eval₂RingHom, eval₂_map]
  refine congrArg (fun f => eval₂ f p.2 S) (RingHom.ext fun c => ?_)
  simp [MvPolynomial.eval_map, MvPolynomial.aeval_def]

private lemma derivationGt_2 (T : Polynomial (MvPolynomial (Fin n) ℂ)) : Continuous (derivationInProof_2 T) := by
  unfold derivationInProof_2
  simp only [eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma continuousGt_42 (S : Polynomial (MvPolynomial (Fin n) k)) :
    Continuous fun p : Space n × ℂ => polynomialMvPolynomial_46 p S := by
  exact (derivationGt_2 (polynomialMvPolynomial_8 S)).congr fun p => derivationIdentity_83 S p

section Points

variable {R : Subalgebra k K}

private def MvPolynomialAevalCondition.isInducingInProof (φ : MvPolynomialAevalCondition R) : R →ₐ[k] ℂ := φ

private lemma MvPolynomialAevalCondition.pointEq (φ : MvPolynomialAevalCondition R) {s : K} (h : s ∈ R) : φ.val s = φ.isInducingInProof ⟨s, h⟩ := by
  simp only [MvPolynomialAevalCondition.val, h, ↓reduceDIte]
  rfl

private lemma MvPolynomialAevalCondition.valueEqZero_148 (φ : MvPolynomialAevalCondition R) {s : K} (h : s ∉ R) : φ.val s = 0 := by
  simp only [MvPolynomialAevalCondition.val, h, ↓reduceDIte]

private lemma MvPolynomialAevalCondition.addNePadicValRat (φ : MvPolynomialAevalCondition R) {s s' : K} (hs : s ∈ R) (hs' : s' ∈ R) :
    φ.val (s + s') = φ.val s + φ.val s' := by
  rw [φ.pointEq hs, φ.pointEq hs', φ.pointEq (add_mem hs hs'), ← map_add]
  rfl

private lemma MvPolynomialAevalCondition.algebraMapInProof_2 (φ : MvPolynomialAevalCondition R) {s s' : K} (hs : s ∈ R) (hs' : s' ∈ R) :
    φ.val (s * s') = φ.val s * φ.val s' := by
  rw [φ.pointEq hs, φ.pointEq hs', φ.pointEq (mul_mem hs hs'), ← map_mul]
  rfl

private lemma MvPolynomialAevalCondition.valuationEqUnder (φ : MvPolynomialAevalCondition R) {s : K} (hs : s ∈ R) (m : ℕ) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [φ.pointEq hs, φ.pointEq (pow_mem hs m), ← map_pow]
  rfl

private lemma MvPolynomialAevalCondition.algebraMapIdentity_79 (φ : MvPolynomialAevalCondition R) (c : k) : φ.val (algebraMap k K c) = algebraMap k ℂ c := by
  rw [φ.pointEq (R.algebraMap_mem c), ← φ.isInducingInProof.commutes c]
  rfl

private lemma MvPolynomialAevalCondition.valuationEqOne (φ : MvPolynomialAevalCondition R) : φ.val (1 : K) = 1 := by
  simpa using φ.algebraMapIdentity_79 1

private lemma MvPolynomialAevalCondition.valueEqZero_2 (φ : MvPolynomialAevalCondition R) : φ.val (0 : K) = 0 := by
  simpa using φ.algebraMapIdentity_79 0

omit [Algebra k ℂ] in
private lemma aevalMemAdjoin {ξ : Fin n → K} (hξ : ∀ i, ξ i ∈ R) (c : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ξ c ∈ R := by
  have h : MvPolynomial.aeval ξ c ∈ Algebra.adjoin k (range ξ) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨c, rfl⟩
  exact Algebra.adjoin_le (range_subset_iff.2 hξ) h

private lemma MvPolynomialAevalCondition.mvPolynomialIdentity_3 (φ : MvPolynomialAevalCondition R) {ξ : Fin n → K} (hξ : ∀ i, ξ i ∈ R) (c : MvPolynomial (Fin n) k) :
    φ.val (MvPolynomial.aeval ξ c) = MvPolynomial.aeval (φ.inlIdentity ξ) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using φ.algebraMapIdentity_79 a
  | add p q hp hq => rw [map_add, φ.addNePadicValRat (aevalMemAdjoin hξ p) (aevalMemAdjoin hξ q), hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, φ.algebraMapInProof_2 (aevalMemAdjoin hξ p) (aevalMemAdjoin hξ _), hp, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X]
    rfl

omit [Algebra k ℂ] in
private lemma rMembership_19 {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : polynomialMvPolynomial_11 ξ t S ∈ R := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a =>
    simp only [polynomialMvPolynomial_11, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact mul_mem (aevalMemAdjoin hξ a) (pow_mem ht m)

private lemma MvPolynomialAevalCondition.inlIdentityIdentity_20 (φ : MvPolynomialAevalCondition R) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : φ.val (polynomialMvPolynomial_11 ξ t S) = polynomialMvPolynomial_46 (φ.inlIdentity ξ, φ.val t) S := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, φ.addNePadicValRat (rMembership_19 hξ ht p) (rMembership_19 hξ ht q), hp, hq, map_add]
  | monomial m a =>
    simp only [polynomialMvPolynomial_11, polynomialMvPolynomial_46, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [φ.algebraMapInProof_2 (aevalMemAdjoin hξ a) (pow_mem ht m), φ.valuationEqUnder ht, φ.mvPolynomialIdentity_3 hξ]

end Points

section Cover

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k}

omit [Algebra k ℂ] in
private lemma subalgebraMembership_33 (i : Fin n) : ξ i ∈ subalgebraInProof_43 ξ t Δ :=
  Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self i)))

omit [Algebra k ℂ] in
private lemma tMemSubalgebra : t ∈ subalgebraInProof_43 ξ t Δ := Algebra.subset_adjoin (mem_insert _ _)

omit [Algebra k ℂ] in
private lemma mvPolynomialMemSubalgebra_3 : (MvPolynomial.aeval ξ Δ)⁻¹ ∈ subalgebraInProof_43 ξ t Δ :=
  Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))

variable {Z : UniformlyEncardCondition n}

private lemma mvPolynomialNeZero (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) : MvPolynomial.aeval ξ Δ ≠ 0 := by
  obtain ⟨hdisc, ⟨P, hP, -, hkerImpl⟩, -⟩ := hZImpl
  intro h0
  have hdvd : P ∣ C Δ := (hkerImpl _).1 (by rw [subalgebraMetricEqAeval, polynomialEqAeval_5, h0])
  have h1 : Z.eqn ∣ C Z.metricStrictBound := by
    rw [hP, hdisc, ← Polynomial.map_C]
    exact Polynomial.map_dvd _ hdvd
  have h2 := Polynomial.natDegree_le_of_dvd h1 (Polynomial.C_ne_zero.2 Z.powNeZero_2)
  rw [Polynomial.natDegree_C] at h2
  exact absurd Z.degree_pos (by omega)

private lemma mvPolynomialIdentity_472 (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) {s : K} (hs : s ∈ subalgebraInProof_43 ξ t Δ) :
    ∃ r : ℕ × Polynomial (MvPolynomial (Fin n) k), polynomialMvPolynomial_11 ξ t r.2 = MvPolynomial.aeval ξ Δ ^ r.1 * s := by
  have hδ := mvPolynomialNeZero hZImpl
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨(0, X), by simp [polynomialMvPolynomial_11]⟩
    · exact ⟨(1, 1), by simp [hδ]⟩
    · exact ⟨(0, C (MvPolynomial.X i)), by simp [polynomialMvPolynomial_11]⟩
  | algebraMap c => exact ⟨(0, C (MvPolynomial.C c)), by simp [polynomialMvPolynomial_11]⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨e, S⟩, hS⟩ := hx
    obtain ⟨⟨e', S'⟩, hS'⟩ := hy
    refine ⟨(e + e', C Δ ^ e' * S + C Δ ^ e * S'), ?_⟩
    simp only [map_add, map_mul, map_pow, polynomialEqAeval_5] at hS hS' ⊢
    rw [hS, hS']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨⟨e, S⟩, hS⟩ := hx
    obtain ⟨⟨e', S'⟩, hS'⟩ := hy
    refine ⟨(e + e', S * S'), ?_⟩
    simp only [map_mul] at hS hS' ⊢
    rw [hS, hS']
    ring

private lemma polynomialEqMvPolynomial_17 (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) {s : K} (hs : s ∈ subalgebraInProof_43 ξ t Δ) :
    ∀ᶠ e : ℕ in Filter.atTop, ∃ S : Polynomial (MvPolynomial (Fin n) k),
      subalgebraMetric ξ t S = MvPolynomial.aeval ξ Δ ^ e * s := by
  obtain ⟨⟨e₀, S⟩, hS⟩ := mvPolynomialIdentity_472 hZImpl hs
  refine Filter.eventually_atTop.2 ⟨e₀, fun e he => ⟨C Δ ^ (e - e₀) * S, ?_⟩⟩
  rw [subalgebraMetricEqAeval, map_mul, map_pow, polynomialEqAeval_5, hS, ← mul_assoc, ← pow_add, Nat.sub_add_cancel he]

end Cover

section Lift

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : UniformlyEncardCondition n}

open Classical in
private def aevalMatrixDependent (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) (q : Space n × ℂ) (s : K) : ℂ :=
  if h : s ∈ subalgebraInProof_43 ξ t Δ then
    polynomialMvPolynomial_46 q (Classical.choose (mvPolynomialIdentity_472 hZImpl h)).2 / polynomialMvPolynomial_46 q (C Δ) ^ (Classical.choose (mvPolynomialIdentity_472 hZImpl h)).1
  else 0

omit [Algebra k ℂ] in
private lemma powEqZero_65 {s : K} {e e' : ℕ} {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (h : polynomialMvPolynomial_11 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s) (h' : polynomialMvPolynomial_11 ξ t S' = MvPolynomial.aeval ξ Δ ^ e' * s) :
    polynomialMvPolynomial_11 ξ t (S * C Δ ^ e' - S' * C Δ ^ e) = 0 := by
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, polynomialEqAeval_5, h, h']
  ring

private lemma powIdentity_1158 (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) {q : Space n × ℂ}
    (hkerImpl : ∀ S : Polynomial (MvPolynomial (Fin n) k), polynomialMvPolynomial_11 ξ t S = 0 → polynomialMvPolynomial_46 q S = 0) (hd : polynomialMvPolynomial_46 q (C Δ) ≠ 0) {s : K}
    (hs : s ∈ subalgebraInProof_43 ξ t Δ) {e : ℕ} {S : Polynomial (MvPolynomial (Fin n) k)}
    (h : polynomialMvPolynomial_11 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s) :
    aevalMatrixDependent hZImpl q s = polynomialMvPolynomial_46 q S / polynomialMvPolynomial_46 q (C Δ) ^ e := by
  have hc := Classical.choose_spec (mvPolynomialIdentity_472 hZImpl hs)
  simp only [aevalMatrixDependent, hs, ↓reduceDIte]
  rw [div_eq_div_iff (pow_ne_zero _ hd) (pow_ne_zero _ hd), ← sub_eq_zero]
  have := hkerImpl _ (powEqZero_65 hc h)
  rwa [map_sub, map_mul, map_mul, map_pow, map_pow] at this

private def pointFractionRing (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) (q : Space n × ℂ)
    (hkerImpl : ∀ S : Polynomial (MvPolynomial (Fin n) k), polynomialMvPolynomial_11 ξ t S = 0 → polynomialMvPolynomial_46 q S = 0) (hd : polynomialMvPolynomial_46 q (C Δ) ≠ 0) :
    subalgebraInProof_43 ξ t Δ →ₐ[k] ℂ where
  toFun r := aevalMatrixDependent hZImpl q r
  map_one' := by
    rw [powIdentity_1158 hZImpl hkerImpl hd (1 : subalgebraInProof_43 ξ t Δ).2 (e := 0) (S := 1) (by simp)]
    simp
  map_mul' r r' := by
    obtain ⟨⟨e, S⟩, h⟩ := mvPolynomialIdentity_472 hZImpl r.2
    obtain ⟨⟨e', S'⟩, h'⟩ := mvPolynomialIdentity_472 hZImpl r'.2
    rw [powIdentity_1158 hZImpl hkerImpl hd r.2 h, powIdentity_1158 hZImpl hkerImpl hd r'.2 h',
      powIdentity_1158 hZImpl hkerImpl hd (r * r').2 (e := e + e') (S := S * S')
        (by simp only [map_mul, Subalgebra.coe_mul, h, h']; ring)]
    rw [map_mul, pow_add, mul_div_mul_comm]
  map_zero' := by
    rw [powIdentity_1158 hZImpl hkerImpl hd (0 : subalgebraInProof_43 ξ t Δ).2 (e := 0) (S := 0) (by simp)]
    simp
  map_add' r r' := by
    obtain ⟨⟨e, S⟩, h⟩ := mvPolynomialIdentity_472 hZImpl r.2
    obtain ⟨⟨e', S'⟩, h'⟩ := mvPolynomialIdentity_472 hZImpl r'.2
    rw [powIdentity_1158 hZImpl hkerImpl hd r.2 h, powIdentity_1158 hZImpl hkerImpl hd r'.2 h',
      powIdentity_1158 hZImpl hkerImpl hd (r + r').2 (e := e + e') (S := C Δ ^ e' * S + C Δ ^ e * S')
        (by simp only [map_add, map_mul, map_pow, polynomialEqAeval_5, Subalgebra.coe_add, h, h']; ring)]
    rw [map_add, map_mul, map_mul, map_pow, map_pow]
    field_simp
    ring
  commutes' c := by
    rw [powIdentity_1158 hZImpl hkerImpl hd (algebraMap k (subalgebraInProof_43 ξ t Δ) c).2 (e := 0) (S := C (MvPolynomial.C c))
      (by simp [polynomialMvPolynomial_11])]
    simp [polynomialMvPolynomial_46]

end Lift

section Embedding

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : UniformlyEncardCondition n}

private lemma MvPolynomialAevalCondition.inlIdentityIdentity_19 (φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ)) (S : Polynomial (MvPolynomial (Fin n) k)) :
    φ.val (polynomialMvPolynomial_11 ξ t S) = polynomialMvPolynomial_46 (φ.inlIdentity ξ, φ.val t) S :=
  φ.inlIdentityIdentity_20 subalgebraMembership_33 tMemSubalgebra S

private lemma MvPolynomialAevalCondition.mvPolynomialEqInlIdentity (φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ)) :
    φ.val (MvPolynomial.aeval ξ Δ) = polynomialMvPolynomial_46 (φ.inlIdentity ξ, φ.val t) (C Δ) := by
  rw [← φ.inlIdentityIdentity_19, polynomialEqAeval_5]

private lemma MvPolynomialAevalCondition.inlIdentityNeZero_2 (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) (φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ)) :
    polynomialMvPolynomial_46 (φ.inlIdentity ξ, φ.val t) (C Δ) ≠ 0 := by
  have hm : MvPolynomial.aeval ξ Δ ∈ subalgebraInProof_43 ξ t Δ := aevalMemAdjoin subalgebraMembership_33 Δ
  have h := φ.algebraMapInProof_2 hm mvPolynomialMemSubalgebra_3
  rw [mul_inv_cancel₀ (mvPolynomialNeZero hZImpl), φ.valuationEqOne, φ.mvPolynomialEqInlIdentity] at h
  exact left_ne_zero_of_mul_eq_one h.symm

private lemma MvPolynomialAevalCondition.inlIdentityEqZero_2 (φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ)) {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : polynomialMvPolynomial_11 ξ t S = 0) : polynomialMvPolynomial_46 (φ.inlIdentity ξ, φ.val t) S = 0 := by
  rw [← φ.inlIdentityIdentity_19, hS, φ.valueEqZero_2]

private lemma MvPolynomialAevalCondition.inlIdentityIdentity_14 (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) (φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ)) (s : K) :
    φ.val s = aevalMatrixDependent hZImpl (φ.inlIdentity ξ, φ.val t) s := by
  by_cases hs : s ∈ subalgebraInProof_43 ξ t Δ
  · obtain ⟨⟨e, S⟩, h⟩ := mvPolynomialIdentity_472 hZImpl hs
    have hd := φ.inlIdentityNeZero_2 hZImpl
    rw [powIdentity_1158 hZImpl (fun _ => φ.inlIdentityEqZero_2) hd hs h, eq_div_iff (pow_ne_zero _ hd)]
    have h' := congrArg φ.val h
    rw [φ.inlIdentityIdentity_19, φ.algebraMapInProof_2 (pow_mem (aevalMemAdjoin subalgebraMembership_33 Δ) _) hs,
      φ.valuationEqUnder (aevalMemAdjoin subalgebraMembership_33 Δ), φ.mvPolynomialEqInlIdentity] at h'
    rw [h', mul_comm]
  · simp [aevalMatrixDependent, hs, φ.valueEqZero_148 hs]

private lemma isEmbeddingGtInlIdentity (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) :
    IsEmbedding fun φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ) => (φ.inlIdentity ξ, φ.val t) := by
  let D : Set (Space n × ℂ) := {q | polynomialMvPolynomial_46 q (C Δ) ≠ 0}
  let F : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ) → D := fun φ => ⟨(φ.inlIdentity ξ, φ.val t), φ.inlIdentityNeZero_2 hZImpl⟩
  let H : D → K → ℂ := fun q s => aevalMatrixDependent hZImpl q.1 s
  have hG : (fun φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ) => fun s => φ.val s) = H ∘ F :=
    funext fun φ => funext fun s => φ.inlIdentityIdentity_14 hZImpl s
  have hind : IsInducing fun φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ) => fun s => φ.val s := ⟨rfl⟩
  have hF : Continuous F := Continuous.subtype_mk
    ((continuous_pi fun i => (continuous_apply (ξ i)).comp hind.continuous).prodMk
      ((continuous_apply t).comp hind.continuous)) _
  have hH : Continuous H := continuous_pi fun s => by
    by_cases h : s ∈ subalgebraInProof_43 ξ t Δ
    · simp only [H, aevalMatrixDependent, h, ↓reduceDIte]
      exact ((continuousGt_42 _).comp continuous_subtype_val).div
        (((continuousGt_42 _).comp continuous_subtype_val).pow _) fun q => pow_ne_zero _ q.2
    · simp only [H, aevalMatrixDependent, h, ↓reduceDIte]
      exact continuous_const
  refine ⟨IsInducing.subtypeVal.comp (IsInducing.of_comp hF hH (hG ▸ hind)), fun φ φ' h => ?_⟩
  have hvImpl : ∀ s, φ.val s = φ'.val s := fun s => by
    have := congrFun (congrArg H (Subtype.ext h : F φ = F φ')) s
    rwa [← Function.comp_apply (f := H), ← hG, ← Function.comp_apply (f := H) (g := F), ← hG] at this
  exact AlgHom.ext fun r => by
    have := hvImpl r
    rwa [φ.pointEq r.2, φ'.pointEq r.2] at this

end Embedding

section Range

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : UniformlyEncardCondition n}

private lemma rangeEqPts (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) :
    range (fun φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ) => (φ.inlIdentity ξ, φ.val t)) = Z.pts := by
  obtain ⟨hdisc, ⟨P, hP, -, hkerImpl⟩, -⟩ := id hZImpl
  have hDLtQ : ∀ q : Space n × ℂ, MvPolynomial.eval q.1 Z.metricStrictBound = polynomialMvPolynomial_46 q (C Δ) := fun q => by
    rw [hdisc, mvPolynomialIdentity_596]
  ext q
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hP, derivationIdentity_83]
      exact φ.inlIdentityEqZero_2 ((hkerImpl P).2 dvd_rfl)
    · rw [hDLtQ]
      exact φ.inlIdentityNeZero_2 hZImpl
  · rintro ⟨h0, hd⟩
    rw [hDLtQ] at hd
    have hPolynomialMvPolynomial_9 : ∀ S : Polynomial (MvPolynomial (Fin n) k), polynomialMvPolynomial_11 ξ t S = 0 → polynomialMvPolynomial_46 q S = 0 :=
      fun S hS => by
        obtain ⟨Q, rfl⟩ := (hkerImpl S).1 hS
        rw [map_mul, ← derivationIdentity_83, ← hP, h0, zero_mul]
    let φ : MvPolynomialAevalCondition (subalgebraInProof_43 ξ t Δ) := pointFractionRing hZImpl q hPolynomialMvPolynomial_9 hd
    refine ⟨φ, Prod.ext (funext fun i => ?_) ?_⟩
    · change φ.val (ξ i) = q.1 i
      rw [φ.pointEq (subalgebraMembership_33 i)]
      change aevalMatrixDependent hZImpl q (ξ i) = q.1 i
      rw [powIdentity_1158 hZImpl hPolynomialMvPolynomial_9 hd (subalgebraMembership_33 i) (e := 0) (S := C (MvPolynomial.X i)) (by simp [polynomialMvPolynomial_11])]
      simp [polynomialMvPolynomial_46]
    · change φ.val t = q.2
      rw [φ.pointEq tMemSubalgebra]
      change aevalMatrixDependent hZImpl q t = q.2
      rw [powIdentity_1158 hZImpl hPolynomialMvPolynomial_9 hd tMemSubalgebra (e := 0) (S := X) (by simp [polynomialMvPolynomial_11])]
      simp [polynomialMvPolynomial_46]

end Range

theorem qualitativeNaturalAbc : SpacePtsCondition_3 := by
  intro k K _ _ _ _ n ξ t Δ Z hZImpl
  refine ⟨isEmbeddingGtInlIdentity hZImpl, rangeEqPts hZImpl, mvPolynomialNeZero hZImpl,
    fun S => ⟨rMembership_19 subalgebraMembership_33 tMemSubalgebra S, fun φ => ?_⟩,
    fun s hs => polynomialEqMvPolynomial_17 hZImpl hs⟩
  rw [derivationIdentity_83]
  exact φ.inlIdentityIdentity_19 S

end Arithmetic.MilnorWood.CoversAndRothBounds
