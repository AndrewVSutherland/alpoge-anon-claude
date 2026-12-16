module
public import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.CharZeroIsAlgClosedCondition_42.LocLocalTensorTensorData
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Fintype (card)

section Linear
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
  (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype σ] [DecidableEq σ] in
theorem valuationIdentityEqSum (l : σ ⊕ Fin r) :
    ∃ β : γ ⊕ Fin s → S, ∀ z, 𝒮.valuationIdentity_9 c t ϑ z l = ∑ m, z m * β m := by
  let e := fun (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) m =>
    evalDerivation c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv m b))
  let w := evalDerivation c t ϑ (Polynomial.derivative 𝒮.W)
  refine ⟨fun m => (e (𝒮.A l) m - evalDerivation c t ϑ (Polynomial.derivative (𝒮.A l)) * e 𝒮.W m / w) /
      evalDerivation c t ϑ (𝒮.A l) - (e 𝒮.B m - evalDerivation c t ϑ (Polynomial.derivative 𝒮.B) * e 𝒮.W m / w) /
      evalDerivation c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [FieldCharZeroCharZeroData.valuationIdentity_9, FieldCharZeroCharZeroData.valuationIdentity_5, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [e, w]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem valuationIdentityIdentity_103 (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ (Sum.elim z y) l - 𝒮.valuationIdentity_9 c t ϑ (Sum.elim z y') l =
      ∑ j, (y j - y' j) * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  obtain ⟨β, hβ⟩ := valuationIdentityEqSum 𝒮 c t ϑ l
  simp only [hβ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
  simp only [Pi.single_eq_same, one_mul]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem valuationIdentityIdentity_69 (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ (Sum.elim z y) l * 𝒮.adjugateEqPerm c t ϑ I -
        ∑ i, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim z y) (I i) * 𝒮.adjugateEqPerm c t ϑ (Function.update I i l) =
      𝒮.valuationIdentity_9 c t ϑ (Sum.elim z y') l * 𝒮.adjugateEqPerm c t ϑ I -
        ∑ i, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim z y') (I i) * 𝒮.adjugateEqPerm c t ϑ (Function.update I i l) := by
  classical
  set T : Fin s → σ ⊕ Fin r → S := fun j l => 𝒮.valuationIdentity_9 c t ϑ (Sum.elim 0 (Pi.single j 1)) l with hT
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => T j (I i) with hM
  have hMatrixGt : 𝒮.adjugateEqPerm c t ϑ I = M.det := rfl
  have hupd : ∀ i, 𝒮.adjugateEqPerm c t ϑ (Function.update I i l) = (M.updateCol i fun j => T j l).det := by
    intro i
    unfold FieldCharZeroCharZeroData.adjugateEqPerm
    congr 1
    ext j i'
    by_cases h : i' = i
    · subst h; simp [M, T]
    · simp [M, T, h, Function.update_apply]
  have hcrImpl : ∀ j, ∑ i, M j i * (M.updateCol i fun j => T j l).det = T j l * M.det := by
    intro j
    have := congr_fun (Matrix.mulVec_cramer M fun j => T j l) j
    simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_comm]
  have hd : ∀ l', 𝒮.valuationIdentity_9 c t ϑ (Sum.elim z y) l' =
      𝒮.valuationIdentity_9 c t ϑ (Sum.elim z y') l' + ∑ j, (y j - y' j) * T j l' := by
    intro l'
    rw [← valuationIdentityIdentity_103 𝒮 c t ϑ z y y' l']
    ring
  simp_rw [hupd, hMatrixGt, hd]
  have hsum : ∑ i, (∑ j, (y j - y' j) * T j (I i)) * (M.updateCol i fun j => T j l).det =
      ∑ j, (y j - y' j) * (T j l * M.det) := by
    simp_rw [← hcrImpl, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [M, Matrix.of_apply]
    ring
  simp_rw [add_mul, Finset.sum_add_distrib, hsum, Finset.sum_mul]
  simp_rw [mul_assoc]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem valuationIdentityIdentity_130 (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S)
    (hvImpl : ∀ j, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim z y) (I j) = 0) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ (Sum.elim z y) l * 𝒮.adjugateEqPerm c t ϑ I =
      𝒮.valuationIdentity_9 c t ϑ (Sum.elim z y') l * 𝒮.adjugateEqPerm c t ϑ I -
        ∑ i, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim z y') (I i) * 𝒮.adjugateEqPerm c t ϑ (Function.update I i l) := by
  rw [← valuationIdentityIdentity_69 𝒮 c t ϑ I z y y' l]
  simp [hvImpl]

end Linear

section IsUnitSmallCondition_4
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))
  (matrixInProof_23 : γ → k)

def subst (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  h.eval₂ (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (matrixInProof_23 g)) (fun i => X (some i)))) (X none)

def valuationIdentity_4 {S : Type} (t : Fin s → S) (ϑ : S) : Option (Fin s) → S := fun o => Option.elim o ϑ t

omit [Fintype γ] in
theorem evalDerivationEqAeval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation (algebraMap k S ∘ matrixInProof_23) t ϑ h = aeval (valuationIdentity_4 t ϑ) (subst matrixInProof_23 h) := by
  unfold evalDerivation valuationIdentity_4 subst
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n; simp [derivationInProof_2]
    · intro i; cases i <;> simp [derivationInProof_2]
  · simp

def mvPolynomialInProof_657 (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  ∑ m, C (ζ m) * subst matrixInProof_23 (h.sum fun n b => Polynomial.monomial n (pderiv m b))

def polynomialMvPolynomial_48 (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  mvPolynomialInProof_657 matrixInProof_23 ζ h * subst matrixInProof_23 (Polynomial.derivative 𝒮.W) - subst matrixInProof_23 (Polynomial.derivative h) * mvPolynomialInProof_657 matrixInProof_23 ζ 𝒮.W

theorem algebraMapEqAeval_37 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∑ m, (algebraMap k S ∘ ζ) m * evalDerivation (algebraMap k S ∘ matrixInProof_23) t ϑ
        (h.sum fun n b => Polynomial.monomial n (pderiv m b)) = aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_657 matrixInProof_23 ζ h) := by
  simp [mvPolynomialInProof_657, map_sum, evalDerivationEqAeval]

omit [Fintype σ] [DecidableEq σ] in
theorem valuationIdentityEqAeval_5 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : aeval (valuationIdentity_4 t ϑ) (subst matrixInProof_23 (Polynomial.derivative 𝒮.W)) ≠ 0) :
    𝒮.valuationIdentity_5 (algebraMap k S ∘ matrixInProof_23) t ϑ (algebraMap k S ∘ ζ) h *
        aeval (valuationIdentity_4 t ϑ) (subst matrixInProof_23 (Polynomial.derivative 𝒮.W)) = aeval (valuationIdentity_4 t ϑ) (polynomialMvPolynomial_48 𝒮 matrixInProof_23 ζ h) := by
  have e := algebraMapEqAeval_37 matrixInProof_23 t ϑ ζ
  simp only [FieldCharZeroCharZeroData.valuationIdentity_5, evalDerivationEqAeval] at *
  rw [e, e, polynomialMvPolynomial_48, map_sub, map_mul, map_mul]
  field_simp

def mvPolynomialInProof_356 : MvPolynomial (Option (Fin s)) k :=
  subst matrixInProof_23 (Polynomial.derivative 𝒮.W) * subst matrixInProof_23 𝒮.B * ∏ l, subst matrixInProof_23 (𝒮.A l)

def polynomialMvPolynomial_24 (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (polynomialMvPolynomial_48 𝒮 matrixInProof_23 ζ (𝒮.A l) * subst matrixInProof_23 𝒮.B - polynomialMvPolynomial_48 𝒮 matrixInProof_23 ζ 𝒮.B * subst matrixInProof_23 (𝒮.A l)) *
    ∏ l' ∈ Finset.univ.erase l, subst matrixInProof_23 (𝒮.A l')

theorem valuationIdentityEqAeval_3 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (hP : aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23) ≠ 0) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 (algebraMap k S ∘ matrixInProof_23) t ϑ (algebraMap k S ∘ ζ) l * aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23) =
      aeval (valuationIdentity_4 t ϑ) (polynomialMvPolynomial_24 𝒮 matrixInProof_23 ζ l) := by
  have hprodImpl := Finset.mul_prod_erase Finset.univ (fun l => aeval (valuationIdentity_4 t ϑ) (subst matrixInProof_23 (𝒮.A l)))
    (Finset.mem_univ l)
  simp only [mvPolynomialInProof_356, map_mul, map_prod] at hP
  rw [← hprodImpl] at hP
  have hw : aeval (valuationIdentity_4 t ϑ) (subst matrixInProof_23 (Polynomial.derivative 𝒮.W)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hb : aeval (valuationIdentity_4 t ϑ) (subst matrixInProof_23 𝒮.B) ≠ 0 := by
    intro h; apply hP; simp [h]
  have ha : aeval (valuationIdentity_4 t ϑ) (subst matrixInProof_23 (𝒮.A l)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hA := valuationIdentityEqAeval_5 𝒮 matrixInProof_23 t ϑ ζ (𝒮.A l) hw
  have hB := valuationIdentityEqAeval_5 𝒮 matrixInProof_23 t ϑ ζ 𝒮.B hw
  simp only [FieldCharZeroCharZeroData.valuationIdentity_9, mvPolynomialInProof_356, polynomialMvPolynomial_24, evalDerivationEqAeval, map_mul, map_sub, map_prod]
  rw [← hprodImpl, ← hA, ← hB]
  field_simp

def mvPolynomialInProof_359 (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (Matrix.of fun j i => polynomialMvPolynomial_24 𝒮 matrixInProof_23 (Sum.elim 0 (Pi.single j 1)) (I i)).det

theorem algebraMapEqAeval_9 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (hP : aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23) ≠ 0) (I : Fin s → σ ⊕ Fin r) :
    𝒮.adjugateEqPerm (algebraMap k S ∘ matrixInProof_23) t ϑ I * aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23) ^ s =
      aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I) := by
  have hz : ∀ j : Fin s, (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → S) =
      algebraMap k S ∘ (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → k) := by
    intro j; funext x
    cases x with
    | inl g => simp
    | inr i => by_cases h : i = j <;> simp [h]
  have hs : (aeval (valuationIdentity_4 t ϑ)) (mvPolynomialInProof_356 𝒮 matrixInProof_23) ^ s = (aeval (valuationIdentity_4 t ϑ)) (mvPolynomialInProof_356 𝒮 matrixInProof_23) ^ card (Fin s) := by
    rw [Fintype.card_fin]
  rw [FieldCharZeroCharZeroData.adjugateEqPerm, mvPolynomialInProof_359, AlgHom.map_det, mul_comm, hs, ← Matrix.det_smul]
  congr 1
  ext j i
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply]
  rw [hz j, mul_comm, valuationIdentityEqAeval_3 𝒮 matrixInProof_23 t ϑ _ hP]

def mvPolynomialInProof_352 (derivationMvPolynomial : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  polynomialMvPolynomial_24 𝒮 matrixInProof_23 (Sum.elim derivationMvPolynomial 0) l * mvPolynomialInProof_359 𝒮 matrixInProof_23 I -
    ∑ i, polynomialMvPolynomial_24 𝒮 matrixInProof_23 (Sum.elim derivationMvPolynomial 0) (I i) * mvPolynomialInProof_359 𝒮 matrixInProof_23 (Function.update I i l)

theorem valuationIdentityEqAeval_4 {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (derivationMvPolynomial : γ → k)
    (hP : aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23) ≠ 0) (I : Fin s → σ ⊕ Fin r) (y : Fin s → S)
    (hvImpl : ∀ j, 𝒮.valuationIdentity_9 (algebraMap k S ∘ matrixInProof_23) t ϑ (Sum.elim (algebraMap k S ∘ derivationMvPolynomial) y) (I j) = 0)
    (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 (algebraMap k S ∘ matrixInProof_23) t ϑ (Sum.elim (algebraMap k S ∘ derivationMvPolynomial) y) l *
        aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23 * mvPolynomialInProof_359 𝒮 matrixInProof_23 I) =
      aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_352 𝒮 matrixInProof_23 derivationMvPolynomial I l) := by
  have hw0 : (Sum.elim (algebraMap k S ∘ derivationMvPolynomial) 0 : γ ⊕ Fin s → S) = algebraMap k S ∘ Sum.elim derivationMvPolynomial 0 := by
    funext x; cases x <;> simp
  have hC := valuationIdentityIdentity_130 𝒮 (algebraMap k S ∘ matrixInProof_23) t ϑ I (algebraMap k S ∘ derivationMvPolynomial) y 0 hvImpl l
  rw [hw0] at hC
  have hm := algebraMapEqAeval_9 𝒮 matrixInProof_23 t ϑ hP
  have hn := valuationIdentityEqAeval_3 𝒮 matrixInProof_23 t ϑ (Sum.elim derivationMvPolynomial 0) hP
  have hsum : ∑ i, aeval (valuationIdentity_4 t ϑ) (polynomialMvPolynomial_24 𝒮 matrixInProof_23 (Sum.elim derivationMvPolynomial 0) (I i)) *
      aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 (Function.update I i l)) =
      (aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23) ^ s * aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23)) *
        ∑ i, 𝒮.valuationIdentity_9 (algebraMap k S ∘ matrixInProof_23) t ϑ (algebraMap k S ∘ Sum.elim derivationMvPolynomial 0) (I i) *
          𝒮.adjugateEqPerm (algebraMap k S ∘ matrixInProof_23) t ϑ (Function.update I i l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hn, ← hm]
    ring
  simp only [mvPolynomialInProof_352, map_mul, map_sub, map_sum]
  rw [hsum, ← hn, ← hm]
  linear_combination (aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23) ^ s * aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23)) * hC

end IsUnitSmallCondition_4

section Clear
variable {k R S ι : Type} [Field k] [CommRing R] [Algebra k R] [Field S] [Algebra k S]

def evalDistinct_2 (M : ℕ) (p : MvPolynomial ι k) (u : ι → R) (d : R) : R :=
  ∑ m ∈ p.support, algebraMap k R (p.coeff m) * m.prod (fun i e => u i ^ e) * d ^ (M - m.degree)

def domainGtForm (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (num : Option ι → R) (d : R) : R :=
  ∑ n ∈ Finset.range (N + 1), evalDistinct_2 M (Q.coeff n) (num ∘ some) d * num none ^ n * d ^ (N - n)

theorem evalDistinctIdentity_10 (φ : R →ₐ[k] S) (M : ℕ) (p : MvPolynomial ι k) (hp : p.totalDegree ≤ M) (u : ι → R) (d : R)
    (hd : φ d ≠ 0) : φ (evalDistinct_2 M p u d) = φ d ^ M * aeval (fun i => φ (u i) / φ d) p := by
  rw [evalDistinct_2, map_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdegImpl : m.degree ≤ M := (le_totalDegree hm).trans hp
  have hprodImpl : ∏ i ∈ m.support, (φ (u i) / φ d) ^ m i =
      (∏ i ∈ m.support, φ (u i) ^ m i) / φ d ^ m.degree := by
    simp_rw [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprodImpl, map_mul, map_mul, map_pow, AlgHom.commutes, Finsupp.prod, map_prod]
  simp_rw [map_pow]
  rw [← Nat.sub_add_cancel hdegImpl, pow_add, Nat.add_sub_cancel]
  field_simp

theorem numEqEval (φ : R →ₐ[k] S) (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (hN : Q.natDegree ≤ N)
    (hM : ∀ n, (Q.coeff n).totalDegree ≤ M) (num : Option ι → R) (d : R) (hd : φ d ≠ 0) :
    φ (domainGtForm Q N M num d) = φ d ^ (M + N) *
      Q.eval₂ (aeval fun i => φ (num (some i)) / φ d).toRingHom (φ (num none) / φ d) := by
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hN), domainGtForm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [map_mul, map_mul, map_pow, map_pow, evalDistinctIdentity_10 φ M _ (hM n) _ d hd]
  simp only [Function.comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← Nat.sub_add_cancel hn', pow_add (φ d) M, pow_add, Nat.add_sub_cancel, div_pow]
  field_simp

theorem coeffLeAdd_13 {p q : Polynomial (MvPolynomial ι k)} {a b : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (hq : ∀ n, (q.coeff n).totalDegree ≤ b) (n : ℕ) :
    ((p * q).coeff n).totalDegree ≤ a + b := by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (add_le_add (hp _) (hq _))

theorem coeffLeSum_2 {α : Type} (s : Finset α) (f : α → Polynomial (MvPolynomial ι k)) (b : α → ℕ)
    (hf : ∀ j ∈ s, ∀ n, ((f j).coeff n).totalDegree ≤ b j) (n : ℕ) :
    ((∏ j ∈ s, f j).coeff n).totalDegree ≤ ∑ j ∈ s, b j := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact coeffLeAdd_13 (hf j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hf j' (Finset.mem_insert_of_mem hj')) n

theorem polynomialLeA_4 {p : Polynomial (MvPolynomial ι k)} {a : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (m n : ℕ) : ((p * Polynomial.X ^ m).coeff n).totalDegree ≤ a := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs
  · exact hp _
  · simp

theorem polynomialEqN {Q : Polynomial (MvPolynomial ι k)} {N : ℕ} (hQ : Q.Monic) (hN : Q.natDegree ≤ N) :
    (Q * Polynomial.X ^ (N - Q.natDegree)).Monic ∧ (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
  refine ⟨hQ.mul (Polynomial.monic_X_pow _), ?_⟩
  rw [hQ.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow]
  omega

omit [Algebra k S] in
theorem evalEqCoeff_18 (f : MvPolynomial ι k →+* S) {Q : Polynomial (MvPolynomial ι k)} {N : ℕ}
    (hQ : Q.Monic) (hN : Q.natDegree = N) (x : S) :
    Q.eval₂ f x = x ^ N + ∑ j : Fin N, f (Q.coeff j) * x ^ (j : ℕ) := by
  rw [Polynomial.eval₂_eq_sum_range' f (n := N + 1) (by omega), Finset.sum_range_succ,
    Fin.sum_univ_eq_sum_range (fun j => f (Q.coeff j) * x ^ j)]
  have h1 : Q.coeff N = 1 := by rw [← hN]; exact hQ.coeff_natDegree
  rw [h1, map_one, one_mul, add_comm]
end Clear
end Arithmetic.Variants.Toolkit.ParameterDependence.CharZeroIsAlgClosedCondition_42.LocLocalTensorTensorData
