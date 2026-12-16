module
public import P.EffectiveHeightBounds.WittVectorHeights.Omega

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.HomogeneousBasisOfLinearTheory

open MvPolynomial Arithmetic.AbelianHeights Arithmetic.AbelianHeights.depthInProof

section mulInverseCancel

variable {ι K : Type} [Field K] (T : ι → Prop) [DecidablePred T]

def arithmeticAbelianHeights_299 (n : ι) (v : ι → K) : ι → K := fun i => if T i then v i / v n else v i

private theorem prodIdentity_137 (n : ι) (v : ι → K) (hvImpl : v n ≠ 0) (m : ι →₀ ℕ) :
    m.prod (fun i e => v i ^ e) =
      v n ^ sumInProof_6 T m * m.prod (fun i e => arithmeticAbelianHeights_299 T n v i ^ e) := by
  unfold sumInProof_6 Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold arithmeticAbelianHeights_299
  dsimp only
  split_ifs
  · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hvImpl)]
  · simp

theorem evalIdentity_325 (n : ι) (D : ℕ) (E : MvPolynomial ι ℤ) (v : ι → K)
    (hvImpl : v n ≠ 0) (hD : ∀ m ∈ E.support, sumInProof_6 T m ≤ D) :
    eval₂ (Int.castRingHom K) v (mvPolynomialInProof_294 T n D E) =
      v n ^ D * eval₂ (Int.castRingHom K) (arithmeticAbelianHeights_299 T n v) E := by
  unfold mvPolynomialInProof_294
  conv_rhs => rw [E.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), prodIdentity_137 T n v hvImpl m]
  have h := hD m hm
  conv_rhs => rw [← Nat.add_sub_cancel' h, pow_add]
  ring

theorem mvPolynomialEqSupport_15 (n : ι) (E : MvPolynomial ι ℤ) (v : ι → K) (hvImpl : v n ≠ 0) :
    eval₂ (Int.castRingHom K) v (mvPolynomialInProof_109 T n E) =
      v n ^ supportSup_5 T E * eval₂ (Int.castRingHom K) (arithmeticAbelianHeights_299 T n v) E :=
  evalIdentity_325 T n _ E v hvImpl fun _ hm => Finset.le_sup (f := sumInProof_6 T) hm

theorem existsSupport_4 (T' : ι → Prop) [DecidablePred T'] (n : ι) (D : ℕ)
    (E : MvPolynomial ι ℤ) (hn : ¬ T' n) (m : ι →₀ ℕ) (hm : m ∈ (mvPolynomialInProof_294 T n D E).support) :
    ∃ m₀ ∈ E.support, sumInProof_6 T' m = sumInProof_6 T' m₀ := by
  classical
  unfold mvPolynomialInProof_294 at hm
  obtain ⟨m₀, hm₀, hm'⟩ := Finset.mem_biUnion.1 (support_sum hm)
  refine ⟨m₀, hm₀, ?_⟩
  rw [Finset.mem_singleton.1 (support_monomial_subset hm')]
  unfold sumInProof_6
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun i a b => by split_ifs <;> simp),
    Finsupp.sum_single_index (by simp)]
  simp [hn]

end mulInverseCancel

section Values

variable {𝒞 : Cone} {d₀ d' : ℕ}

def denInProof_8 (ζ : depthInProof 𝒞 d₀ d' → ℤ) : depthInProof 𝒞 d₀ d' → ℚ := fun l =>
  if inlInr_7 true l then ζ l / ζ (den true)
  else if inlInr_7 false l then ζ l / ζ (den false)
  else if inrInl_4 l then ζ l / ζ inrInl_3 else ζ l

private theorem evalIdentity_194 {ι : Type} (ζ : ι → ℤ) (P : MvPolynomial ι ℤ) :
    ((eval ζ P : ℤ) : ℚ) = eval₂ (Int.castRingHom ℚ) (fun l => (ζ l : ℚ)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem denIdentity_20 (ζ : depthInProof 𝒞 d₀ d' → ℤ) :
    arithmeticAbelianHeights_299 inrInl_4 inrInl_3 (arithmeticAbelianHeights_299 (inlInr_7 false) (den false)
      (arithmeticAbelianHeights_299 (inlInr_7 true) (den true) fun l => (ζ l : ℚ))) = denInProof_8 ζ ∧
    arithmeticAbelianHeights_299 (inlInr_7 true) (den true) (arithmeticAbelianHeights_299 (inlInr_7 false) (den false)
      (arithmeticAbelianHeights_299 inrInl_4 inrInl_3 fun l => (ζ l : ℚ))) = denInProof_8 ζ := by
  constructor <;> funext l <;> rcases l with ⟨c, _ | _⟩ | (_ | _) | _ <;>
    (try cases c) <;> simp [arithmeticAbelianHeights_299, denInProof_8, inlInr_7, inrInl_4, den, inrInl_3]

theorem uNeEval (ζ : depthInProof 𝒞 d₀ d' → ℤ) (h₁ : ζ (den true) ≠ 0)
    (h₂ : ζ (den false) ≠ 0) (h₃ : ζ inrInl_3 ≠ 0) (E : mvPolynomialInProof_47 𝒞 d₀ d') :
    ∃ u : ℚ, u ≠ 0 ∧
      ((eval ζ (mvPolynomialInProof_59 E) : ℤ) : ℚ) = u * eval₂ (Int.castRingHom ℚ) (denInProof_8 ζ) E := by
  have e₁ : ((ζ (den true) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have e₂ : arithmeticAbelianHeights_299 (inlInr_7 true) (den true) (fun l => (ζ l : ℚ)) (den false) =
      ζ (den false) := by simp [arithmeticAbelianHeights_299, inlInr_7, den]
  have e₃ : arithmeticAbelianHeights_299 (inlInr_7 false) (den false)
      (arithmeticAbelianHeights_299 (inlInr_7 true) (den true) fun l => (ζ l : ℚ)) inrInl_3 = ζ inrInl_3 := by
    simp [arithmeticAbelianHeights_299, inlInr_7, inrInl_3]
  have e₂' : ((ζ (den false) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have hInrInlDistinct : ((ζ inrInl_3 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  unfold mvPolynomialInProof_59
  rw [evalIdentity_194, mvPolynomialEqSupport_15 _ _ _ _ ?h1, mvPolynomialEqSupport_15 _ _ _ _ ?h2,
    mvPolynomialEqSupport_15 _ _ _ _ ?h3, (denIdentity_20 ζ).1, e₂, e₃, ← mul_assoc, ← mul_assoc]
  · refine ⟨_, ?_, rfl⟩
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ e₁) (pow_ne_zero _ e₂')) (pow_ne_zero _ hInrInlDistinct)
  case h1 => exact e₁
  case h2 => rw [e₂]; exact e₂'
  case h3 => rw [e₃]; exact hInrInlDistinct

theorem evalEqDen (ζ : depthInProof 𝒞 d₀ d' → ℤ) (h₁ : ζ (den true) ≠ 0)
    (h₂ : ζ (den false) ≠ 0) (h₃ : ζ inrInl_3 ≠ 0) (E E' : mvPolynomialInProof_47 𝒞 d₀ d') :
    ((eval ζ (mvPolynomialInProof_337 E E') : ℤ) : ℚ) =
      (ζ (den true) : ℚ) ^ max (supportSup_5 (inlInr_7 true) E)
          (supportSup_5 (inlInr_7 true) E') *
        (ζ (den false) : ℚ) ^ max (supportSup_5 (inlInr_7 false) E)
          (supportSup_5 (inlInr_7 false) E') *
        (ζ inrInl_3 : ℚ) ^ max (supportSup_5 inrInl_4 E)
          (supportSup_5 inrInl_4 E') *
        eval₂ (Int.castRingHom ℚ) (denInProof_8 ζ) E := by
  have e₁ : ((ζ inrInl_3 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₃
  have e₂ : arithmeticAbelianHeights_299 inrInl_4 inrInl_3 (fun l => (ζ l : ℚ)) (den false) =
      ζ (den false) := by simp [arithmeticAbelianHeights_299, inrInl_4, den]
  have e₃ : arithmeticAbelianHeights_299 (inlInr_7 false) (den false)
      (arithmeticAbelianHeights_299 inrInl_4 inrInl_3 fun l => (ζ l : ℚ)) (den true) = ζ (den true) := by
    simp [arithmeticAbelianHeights_299, inlInr_7, inrInl_4, den]
  have e₂' : ((ζ (den false) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₂
  have e₁' : ((ζ (den true) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h₁
  have hnot : ¬ inrInl_4 (den false : depthInProof 𝒞 d₀ d') ∧
      ¬ inrInl_4 (den true : depthInProof 𝒞 d₀ d') ∧
      ¬ inlInr_7 false (den true : depthInProof 𝒞 d₀ d') := by
    simp [inrInl_4, inlInr_7, den]
  unfold mvPolynomialInProof_337
  rw [evalIdentity_194, evalIdentity_325 _ _ _ _ _ ?v1 ?d1, evalIdentity_325 _ _ _ _ _ ?v2 ?d2,
    evalIdentity_325 _ _ _ _ _ ?v3 ?d3, (denIdentity_20 ζ).2, e₂, e₃]
  · ring
  case v1 => exact e₁
  case v2 => rw [e₂]; exact e₂'
  case v3 => rw [e₃]; exact e₁'
  case d3 =>
    intro m hm
    exact le_max_of_le_left (Finset.le_sup (f := sumInProof_6 _) hm)
  case d2 =>
    intro m hm
    obtain ⟨m₀, hm₀, hd⟩ := existsSupport_4 _ _ _ _ _ hnot.2.2 m hm
    rw [hd]
    exact le_max_of_le_left (Finset.le_sup (f := sumInProof_6 _) hm₀)
  case d1 =>
    intro m hm
    obtain ⟨m₁, hm₁, hd₁⟩ := existsSupport_4 _ _ _ _ _ hnot.1 m hm
    obtain ⟨m₀, hm₀, hd₀⟩ := existsSupport_4 _ _ _ _ _ hnot.2.1 m₁ hm₁
    rw [hd₁, hd₀]
    exact le_max_of_le_left (Finset.le_sup (f := sumInProof_6 _) hm₀)

end Values

section Norms

open Polynomial

theorem coeffIdentity_175 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) (i : Fin d) :
    f (coeffInProof_2 c d h i) = coeffInProof_2 (c.map f) d (h.map f) i := by
  simp only [coeffInProof_2]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc]

theorem matrixDetIdentity {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {c : R[X]}
    (hc : c.Monic) (d : ℕ) (h : R[X]) :
    f (matrixDet_4 c d h) = matrixDet_4 (c.map f) d (h.map f) := by
  simp only [matrixDet_4]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [matrixInProof_175, coeffIdentity_175 f hc]

theorem coeffEqZero_31 {K L : Type*} [Field K] [Field L] [Algebra K L] {θ : L}
    (d : ℕ) (h : K[X]) (hh : aeval θ h = 0) (i : Fin d) : coeffInProof_2 (minpoly K θ) d h i = 0 := by
  simp only [coeffInProof_2]
  by_cases hi : IsIntegral K θ
  · rw [(Polynomial.modByMonic_eq_zero_iff_dvd (minpoly.monic hi)).2 (minpoly.dvd K θ hh)]
    simp
  · have h0 : h = 0 := by
      have := minpoly.dvd K θ hh
      rwa [minpoly.eq_zero hi, zero_dvd_iff] at this
    simp [h0]

private theorem reprEqMinpoly {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {θ : L} (b : Module.Basis (Fin (minpoly K θ).natDegree) K L)
    (hb : ∀ i, b i = θ ^ (i : ℕ)) (p : K[X]) (i : Fin (minpoly K θ).natDegree) :
    b.repr (aeval θ p) i = (p %ₘ minpoly K θ).coeff i := by
  have hi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hm := minpoly.monic hi
  rw [← aeval_modByMonic_eq_self_of_root (minpoly.aeval K θ)]
  have hdegImpl : (p %ₘ minpoly K θ).natDegree < (minpoly K θ).natDegree :=
    natDegree_modByMonic_lt p hm (minpoly.ne_one K θ)
  rw [aeval_eq_sum_range' hdegImpl, ← Fin.sum_univ_eq_sum_range
    (fun k => (p %ₘ minpoly K θ).coeff k • θ ^ k)]
  simp_rw [← hb]
  rw [b.repr_sum_self]

theorem matrixDetEqNorm {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {θ : L} (hθ : IntermediateField.adjoin K {θ} = ⊤) (h : K[X]) :
    matrixDet_4 (minpoly K θ) (Module.finrank K L) h = Algebra.norm K (aeval θ h) := by
  have hi : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  have hn : Module.finrank K L = (minpoly K θ).natDegree := by
    have := IntermediateField.adjoin.finrank hi
    rwa [hθ, IntermediateField.finrank_top'] at this
  let b : Module.Basis (Fin (minpoly K θ).natDegree) K L :=
    basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_pow θ) (by simp [hn])
  have hb : ∀ i, b i = θ ^ (i : ℕ) := fun i => by
    simp [b]
  rw [hn, Algebra.norm_eq_matrix_det b]
  simp only [matrixDet_4]
  congr 1
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hb, ← aeval_X_pow (R := K), ← map_mul,
    reprEqMinpoly b hb]
  simp [matrixInProof_175, coeffInProof_2, mul_comm]

end Norms

section Homogeneous

theorem aevalIdentity_218 {σ A : Type*} [CommRing A] (w : σ → ℕ) (s : A) (z : σ → A) {m : ℕ}
    (H : MvPolynomial σ ℤ) (hH : H.IsWeightedHomogeneous w m) :
    aeval (fun v => s ^ w v * z v) H = s ^ m * aeval z H := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hH (mem_support_iff.mp hd)
  have hp : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    simp only [mul_pow, ← pow_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  rw [hp, hw]
  ring

theorem aevalEqZero_74 {σ A : Type*} [CommRing A] (w : σ → ℕ) (s : A) (z : σ → A)
    (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (hz : ∀ G ∈ I, aeval z G = 0)
    (G : MvPolynomial σ ℤ) (hG : G ∈ I) : aeval (fun v => s ^ w v * z v) G = 0 := by
  have hfin := weightedHomogeneousComponent_finsupp (w := w) G
  rw [← sum_weightedHomogeneousComponent w G, finsum_eq_sum _ hfin, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [aevalIdentity_218 w s z _ (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

end Homogeneous

section Main

def towerConstants_3 {𝒞 : Cone} {d₀ d' : ℕ} (ζ : depthInProof 𝒞 d₀ d' → ℤ) : mvPolynomialInProof_47 𝒞 d₀ d' →+* ℚ :=
  eval₂Hom (Int.castRingHom ℚ) (denInProof_8 ζ)

def polynomialInProof_58 {𝒞 : Cone} {d₀ d' : ℕ} {L' : Type} [Field L'] [Algebra ℚ L']
    (ζ : depthInProof 𝒞 d₀ d' → ℤ) (θ : L') : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d') →+* L' :=
  (Polynomial.aeval θ).toRingHom.comp (Polynomial.mapRingHom (towerConstants_3 ζ))

variable {𝒞 : Cone} {d₀ d' : ℕ} {L L' : Type} [Field L] [Field L'] [Algebra ℚ L']
  [Algebra L L']

theorem polynomialIdentity_92 (ζ : depthInProof 𝒞 d₀ d' → ℤ) (θ : L')
    (h : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')) :
    polynomialInProof_58 ζ θ h = Polynomial.aeval θ (h.map (towerConstants_3 ζ)) := rfl

@[simp] theorem polynomialEqAlgebraMap_6 (ζ : depthInProof 𝒞 d₀ d' → ℤ) (θ : L') (p : mvPolynomialInProof_47 𝒞 d₀ d') :
    polynomialInProof_58 ζ θ (Polynomial.C p) = algebraMap ℚ L' (towerConstants_3 ζ p) := by
  simp [polynomialIdentity_92]

@[simp] theorem polynomialIdentity_75 (ζ : depthInProof 𝒞 d₀ d' → ℤ) (θ : L') :
    polynomialInProof_58 ζ θ (Polynomial.X) = θ := by
  simp [polynomialIdentity_92]

@[simp] theorem towerConstantsEqDen (ζ : depthInProof 𝒞 d₀ d' → ℤ) (l : depthInProof 𝒞 d₀ d') :
    towerConstants_3 ζ (X l) = denInProof_8 ζ l := by
  simp [towerConstants_3]

theorem denIdentity_8 (ζ : depthInProof 𝒞 d₀ d' → ℤ) {c : Bool} {l : depthInProof 𝒞 d₀ d'}
    (hl : inlInr_7 c l) : denInProof_8 ζ l = ζ l / ζ (den c) := by
  rcases l with ⟨c', _ | _⟩ | _ <;> simp only [inlInr_7] at hl
  subst hl
  cases c' <;> simp [denInProof_8, inlInr_7, den]

theorem denIdentity_13 (ζ : depthInProof 𝒞 d₀ d' → ℤ) {l : depthInProof 𝒞 d₀ d'}
    (hl : inrInl_4 l) : denInProof_8 ζ l = ζ l / ζ inrInl_3 := by
  rcases l with _ | (_ | _) | _ <;> simp [inrInl_4] at hl
  simp [denInProof_8, inlInr_7, inrInl_4]

@[simp] theorem denIdentity_6 (ζ : depthInProof 𝒞 d₀ d' → ℤ) (c : Bool) :
    denInProof_8 ζ (den c) = ζ (den c) := by
  simp [denInProof_8, inlInr_7, inrInl_4, den]

theorem polynomialIdentity_72 (ζ : depthInProof 𝒞 d₀ d' → ℤ) (θ α : L') (n : ℤ) (N : Fin d' → ℤ)
    (w : Fin d' → mvPolynomialInProof_47 𝒞 d₀ d') (hw : ∀ k, towerConstants_3 ζ (w k) = (N k : ℚ) / n)
    (hα : PadicValNatCondition θ n N α) : polynomialInProof_58 ζ θ (polynomialMvPolynomial_21 w) = α := by
  rw [hα, polynomialMvPolynomial_21]
  simp [map_sum, hw]

theorem polynomialEqAlgebraMap_3 (ζ : depthInProof 𝒞 d₀ d' → ℤ) (c : Bool) (θ' : L') (θ α : L) (n : ℤ)
    (N : Fin d₀ → ℤ) (w : Fin d₀ → mvPolynomialInProof_47 𝒞 d₀ d')
    (hprim : polynomialInProof_58 ζ θ' (polynomialMvPolynomial_15 c) = algebraMap L L' θ)
    (hw : ∀ k, towerConstants_3 ζ (w k) = (N k : ℚ) / n) (hα : PadicValNatCondition θ n N α) :
    polynomialInProof_58 ζ θ' (polynomialMvPolynomial_25 c w) = algebraMap L L' α := by
  rw [hα, polynomialMvPolynomial_25]
  simp [map_sum, hw, hprim]

theorem polynomialIdentity_98 (ζ : depthInProof 𝒞 d₀ d' → ℤ) (θ : L')
    (p q : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')) :
    polynomialInProof_58 ζ θ (p.comp q) = Polynomial.aeval (polynomialInProof_58 ζ θ q) (p.map (towerConstants_3 ζ)) := by
  simp [polynomialIdentity_92, Polynomial.map_comp, Polynomial.aeval_comp]

theorem polynomialEqAeval_9 (ζ : depthInProof 𝒞 d₀ d' → ℤ) (θ : L')
    (x : 𝒞.θ ⊕ 𝒞.η → Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    polynomialInProof_58 ζ θ (aeval x G) = aeval (fun v => polynomialInProof_58 ζ θ (x v)) G := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem towerConstantsEqMinpoly (ζ : depthInProof 𝒞 d₀ d' → ℤ) (c : Bool) (θ : L')
    (h : minpoly ℚ θ = polynomialInProof_10 d' (ζ (den c)) (fun k => ζ (inlInr_22 c k))) :
    (polynomialMvPolynomial_9 c).map (towerConstants_3 ζ) = minpoly ℚ θ := by
  rw [h, polynomialMvPolynomial_9, polynomialInProof_10]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, towerConstantsEqDen]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [denIdentity_8 ζ (c := c) (l := inlInr_22 c k) (by simp [inlInr_7, inlInr_22])]

theorem towerConstantsEqMinpoly_2 [Algebra ℚ L] (ζ : depthInProof 𝒞 d₀ d' → ℤ) (c : Bool) (θ : L)
    (h : minpoly ℚ θ = polynomialInProof_10 d₀ (ζ (den c)) (fun k => ζ (minpolyInl c k))) :
    (polynomialMvPolynomial_18 c).map (towerConstants_3 ζ) = minpoly ℚ θ := by
  rw [h, polynomialMvPolynomial_18, polynomialInProof_10]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, towerConstantsEqDen]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [denIdentity_8 ζ (c := c) (l := minpolyInl c k) (by simp [inlInr_7, minpolyInl])]

theorem monicPolynomial (c : Bool) : (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  rw [polynomialMvPolynomial_9]
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

end Main

end Arithmetic.AbelianHeights.HomogeneousBasisOfLinearTheory
