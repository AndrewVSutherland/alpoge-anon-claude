module
public import P.ArithmeticVariants.GrowthSteps.MonotoneConditionCondition
public import P.ArithmeticVariants.GrowthSteps.SumPolynomial
public import P.ArithmeticVariants.UniformEffectiveAlgebra.MvPolynomial2

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence
open MvPolynomial AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition
open Fintype (card)
open scoped Matrix

namespace MvPolynomialCharZeroCondition_2

theorem aevalIdentity_68 {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]
    (P : Matrix ι κ R) (Q : Matrix κ ι R) :
    (P * Q).det = ∑ J : ι → κ, (∏ i, P i (J i)) * (Q.submatrix J id).det := by
  simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr p (Equiv.refl κ)) _ _ fun J => ?_
  have h := (Equiv.prod_comp p (fun i => P i (J (p.symm i)))).symm
  simp only [Equiv.symm_apply_apply] at h
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, h]
  ring

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ} (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r))

def polynomialMvPolynomial_66 (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  f.sum fun n b => Polynomial.monomial n (pderiv k b)

omit [Fintype γ] in
theorem coeffEqPderiv_3 (k : γ ⊕ Fin s) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (n : ℕ) :
    (polynomialMvPolynomial_66 k f).coeff n = pderiv k (f.coeff n) := by
  simp only [polynomialMvPolynomial_66, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.1 hn, map_zero]

theorem boundedDegree_7 {τ : Type} {g g' : ℕ} {f : Polynomial (MvPolynomial τ ℤ)} (hg : g ≤ g')
    (hf : NatDegreeBoundedDegreeCondition g f) : NatDegreeBoundedDegreeCondition g' f :=
  ⟨hf.1.trans hg, fun k => boundedDegree hg (hf.2 k)⟩

omit [Fintype γ] in
theorem polynomialNatDegreeLeIffCoeffEq_3 {g : ℕ} {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : NatDegreeBoundedDegreeCondition g f)
    (k : γ ⊕ Fin s) : NatDegreeBoundedDegreeCondition (2 * g) (polynomialMvPolynomial_66 k f) := by
  refine ⟨?_, fun n => by rw [coeffEqPderiv_3]; exact boundedDegreeMvPolynomial_5 (hf.2 n) k⟩
  refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_).trans (hf.1.trans (by omega))
  rw [coeffEqPderiv_3, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem boundedDegree_21 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact boundedDegree_6 hP (boundedDegree_5 hQ)

def polynomialMvPolynomial_4 (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  Polynomial.derivative 𝒮.W * (polynomialMvPolynomial_66 k (𝒮.A l) * 𝒮.B - polynomialMvPolynomial_66 k 𝒮.B * 𝒮.A l) -
    polynomialMvPolynomial_66 k 𝒮.W * (Polynomial.derivative (𝒮.A l) * 𝒮.B - Polynomial.derivative 𝒮.B * 𝒮.A l)

def valuationEqSubring {S : Type} [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) : S :=
  evalDerivation c t ϑ (𝒮.A l) * evalDerivation c t ϑ 𝒮.B * evalDerivation c t ϑ (Polynomial.derivative 𝒮.W)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem conjNeZero {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.RegularImpl c t ϑ)
    (l : σ ⊕ Fin r) : valuationEqSubring 𝒮 c t ϑ l ≠ 0 := by
  obtain ⟨-, hW, hcoImpl⟩ := hreg
  have h := div_ne_zero_iff.1 (hcoImpl l)
  exact mul_ne_zero (mul_ne_zero h.1 h.2) hW

omit [Fintype σ] [DecidableEq σ] in
theorem valuationIdentityEqSum_2 {S : Type} [Field S] {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.RegularImpl c t ϑ)
    (w : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.valuationIdentity_9 c t ϑ w l = (∑ k, w k * evalDerivation c t ϑ (polynomialMvPolynomial_4 𝒮 k l)) / valuationEqSubring 𝒮 c t ϑ l := by
  obtain ⟨-, hW, hcoImpl⟩ := hreg
  obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (hcoImpl l)
  rw [CharZeroIsAlgClosedCondition_60.valuationIdentityEqElim, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [CharZeroIsAlgClosedCondition_60.sumPolynomialInProof_2, polynomialMvPolynomial_4, valuationEqSubring, evalDerivation, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
    polynomialMvPolynomial_66] at hA hB hW ⊢
  field_simp
  ring

def injectiveEqAlgebraMap {S : Type} [Field S] {n : ℕ} (c : γ → S) (t : Fin s → S) (ϑ : S) (z : Fin n → γ → S) :
    Matrix σ (Fin n ⊕ Fin s) S :=
  Matrix.of fun i => Sum.elim (fun b => ∑ k, z b k * evalDerivation c t ϑ (polynomialMvPolynomial_4 𝒮 (.inl k) (.inl i)))
    fun j => evalDerivation c t ϑ (polynomialMvPolynomial_4 𝒮 (.inr j) (.inl i))

omit [Fintype σ] [DecidableEq σ] in
theorem valuationIdentityEqElim_2 {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S}
    (hreg : 𝒮.RegularImpl c t ϑ) (z : Fin n → γ → S) (y' : Fin n → S) (y : Fin s → S) (i : σ) :
    𝒮.valuationIdentity_9 c t ϑ (Sum.elim (∑ b, y' b • z b) y) (.inl i) =
      (injectiveEqAlgebraMap 𝒮 c t ϑ z *ᵥ Sum.elim y' y) i / valuationEqSubring 𝒮 c t ϑ (.inl i) := by
  rw [valuationIdentityEqSum_2 𝒮 hreg]
  congr 1
  simp only [Matrix.mulVec, dotProduct, injectiveEqAlgebraMap, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem submoduleMembership_25 {S : Type} [Field S] {n : ℕ} {c : γ → S} {t : Fin s → S} {ϑ : S} (hreg : 𝒮.RegularImpl c t ϑ)
    (z : Fin n → γ → S) :
    𝒮.ValuationIdentityElimCondition c t ϑ z ↔ ∃ J : σ → Fin n ⊕ Fin s, ((injectiveEqAlgebraMap 𝒮 c t ϑ z).submatrix id J).det ≠ 0 := by
  have hD := conjNeZero 𝒮 hreg
  constructor
  · intro hspanImpl
    choose y y' hy using fun i' => hspanImpl (Pi.single i' 1)
    let R : Matrix (Fin n ⊕ Fin s) σ S := Matrix.of fun col i' => Sum.elim (y' i') (y i') col
    have naturalInProof_41 : injectiveEqAlgebraMap 𝒮 c t ϑ z * R = Matrix.diagonal fun i => valuationEqSubring 𝒮 c t ϑ (.inl i) := by
      ext i i'
      have h1 := hy i' i
      rw [valuationIdentityEqElim_2 𝒮 hreg, eq_div_iff (hD _)] at h1
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      change (injectiveEqAlgebraMap 𝒮 c t ϑ z *ᵥ Sum.elim (y' i') (y i')) i = _
      rw [← h1, Pi.single_apply]
      split_ifs <;> simp
    have hdetImpl : (injectiveEqAlgebraMap 𝒮 c t ϑ z * R).det ≠ 0 := by
      rw [naturalInProof_41, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hD _
    by_contra hallImpl
    push Not at hallImpl
    apply hdetImpl
    rw [← Matrix.det_transpose, Matrix.transpose_mul, aevalIdentity_68]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [← Matrix.transpose_submatrix, Matrix.det_transpose, hallImpl J, mul_zero]
  · rintro ⟨J, hJImpl⟩ v
    set P := (injectiveEqAlgebraMap 𝒮 c t ϑ z).submatrix id J
    set u := P⁻¹ *ᵥ fun i => v i * valuationEqSubring 𝒮 c t ϑ (.inl i)
    let x : Fin n ⊕ Fin s → S := fun col => ∑ i, if J i = col then u i else 0
    have hx : injectiveEqAlgebraMap 𝒮 c t ϑ z *ᵥ x = P *ᵥ u := by
      ext i
      simp only [Matrix.mulVec, dotProduct, x, P, Matrix.submatrix_apply, id, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i' _ => by rw [Finset.sum_ite_eq]; simp
    have hu : P *ᵥ u = fun i => v i * valuationEqSubring 𝒮 c t ϑ (.inl i) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hJImpl), Matrix.one_mulVec]
    refine ⟨x ∘ Sum.inr, x ∘ Sum.inl, fun i => ?_⟩
    rw [valuationIdentityEqElim_2 𝒮 hreg, Sum.elim_comp_inl_inr, hx, hu, mul_div_cancel_right₀ _ (hD _)]

def evalIdentity_2 (n : ℕ) (i : σ) : Fin n ⊕ Fin s → MvPolynomial (Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s)) ℤ :=
  Sum.elim (fun b => ∑ k : γ, X (some (.inl (.inr (b, k)))) *
      rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (polynomialMvPolynomial_4 𝒮 (.inl k) (.inl i))))
    fun j => rename (Option.map (Sum.map Sum.inl id)) ((optionEquivLeft ℤ _).symm (polynomialMvPolynomial_4 𝒮 (.inr j) (.inl i)))

def polynomialMvPolynomial_23 {n : ℕ} (J : σ → Fin n ⊕ Fin s) : Polynomial (MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ) :=
  optionEquivLeft ℤ _ (Matrix.of fun i j => evalIdentity_2 𝒮 n i (J j)).det

theorem elimEqSubmatrix {S : Type} [Field S] {n : ℕ} (c : γ → S) (z : Fin n → γ → S) (t : Fin s → S) (ϑ : S)
    (J : σ → Fin n ⊕ Fin s) :
    evalDerivation (Sum.elim c fun p => z p.1 p.2) t ϑ (polynomialMvPolynomial_23 𝒮 J) = ((injectiveEqAlgebraMap 𝒮 c t ϑ z).submatrix id J).det := by
  rw [polynomialMvPolynomial_23, UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.evalDerivationEqAeval_2, AlgHom.map_det]
  congr 1
  ext i j
  have hvImpl : (fun o : Option ((γ ⊕ (Fin n × γ)) ⊕ Fin s) => o.elim ϑ (Sum.elim (Sum.elim c fun p => z p.1 p.2) t)) ∘
      Option.map (Sum.map Sum.inl id) = fun o => o.elim ϑ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | k <;> rfl
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id]
  rcases J j with b | j' <;>
    simp [evalIdentity_2, injectiveEqAlgebraMap, aeval_rename, hvImpl, UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.aevalEqEvalDerivation]

theorem renameToRingHom_2 {τ τ' : Type} {g : ℕ} (e : τ → τ') {f : Polynomial (MvPolynomial τ ℤ)}
    (hf : NatDegreeBoundedDegreeCondition g f) : NatDegreeBoundedDegreeCondition g (f.map (rename e).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans hf.1, fun k => by
    rw [Polynomial.coeff_map]
    exact boundedDegreeRename (hf.2 k) e⟩

omit [Fintype σ] [DecidableEq σ] in
theorem boundedDegreeCard_15 {g : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.CardNatAbsCondition ρ g) (k : γ ⊕ Fin s)
    (l : σ ⊕ Fin r) : Bounded (12 * g + 5) ((optionEquivLeft ℤ _).symm (polynomialMvPolynomial_4 𝒮 k l)) := by
  obtain ⟨-, hW, hB, hA, -⟩ := hsize
  have hpiece : ∀ f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), NatDegreeBoundedDegreeCondition (2 * g) f →
      Bounded (4 * g + 1) ((optionEquivLeft ℤ _).symm f) := fun f hf =>
    boundedDegree (by omega) (UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.boundedDegreeOptionEquivLeft_3 hf)
  have distInProof_16 := hpiece _ (UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.polynomialDerivative hW)
  have hdA := hpiece _ (UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.polynomialDerivative (hA l))
  have hdB := hpiece _ (UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.polynomialDerivative hB)
  have hAddIdentity_12 := hpiece _ (polynomialNatDegreeLeIffCoeffEq_3 hW k)
  have hkA := hpiece _ (polynomialNatDegreeLeIffCoeffEq_3 (hA l) k)
  have hKLePow := hpiece _ (polynomialNatDegreeLeIffCoeffEq_3 hB k)
  have hA' := hpiece _ (boundedDegree_7 (by omega) (hA l))
  have hB' := hpiece _ (boundedDegree_7 (by omega) hB)
  rw [polynomialMvPolynomial_4]
  simp only [map_sub, map_mul]
  exact boundedDegree (by omega) (boundedDegree_21 (boundedDegree_3 distInProof_16 (boundedDegree_21 (boundedDegree_3 hkA hB') (boundedDegree_3 hKLePow hA')))
    (boundedDegree_3 hAddIdentity_12 (boundedDegree_21 (boundedDegree_3 hdA hB') (boundedDegree_3 hdB hA'))))

theorem cardInProof_64 {g n : ℕ} {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (hsize : 𝒮.CardNatAbsCondition ρ g)
    (J : σ → Fin n ⊕ Fin s) : NatDegreeBoundedDegreeCondition (card σ * (13 * g + 6 + card σ)) (polynomialMvPolynomial_23 𝒮 J) := by
  refine optionEquivLeftInProof (boundedDegreeCard _ fun i j => ?_)
  simp only [Matrix.of_apply]
  rcases J j with b | j'
  · refine boundedDegree ?_ (boundedDegreeMembership_2 Finset.univ _ fun k _ =>
      boundedDegree_3 (boundedDegreeMvPolynomial _) (boundedDegreeRename (boundedDegreeCard_15 𝒮 hsize _ _) _))
    have := hsize.1
    rw [Finset.card_univ]
    omega
  · exact boundedDegree (by omega) (boundedDegreeRename (boundedDegreeCard_15 𝒮 hsize _ _) _)

def specialiseImpl {n : ℕ} (z : Fin n → γ → ℤ) :
    MvPolynomial ((γ ⊕ (Fin n × γ)) ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ Fin s) ℤ :=
  eval₂Hom C (Sum.elim (Sum.elim (fun k => X (.inl k)) fun p => C (z p.1 p.2)) fun j => X (.inr j))

omit [Fintype γ] in
theorem derivationIdentity_121 {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) (c : γ → S) (t : Fin s → S) :
    (derivationInProof_2 c t).comp (specialiseImpl z) = derivationInProof_2 (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t := by
  refine MvPolynomial.ringHom_ext (fun m => by simp [specialiseImpl, derivationInProof_2]) fun i => ?_
  rcases i with (k | p) | j <;> simp [specialiseImpl, derivationInProof_2]
  exact map_intCast (eval₂Hom (Int.castRingHom S) (Sum.elim c t)) _

omit [Fintype γ] in
theorem elimIdentity_42 {S : Type} [CommRing S] {n : ℕ} (c : γ → S) (u : Fin n × γ → S) (t : Fin s → S) (Θ : S)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalDerivation (Sum.elim c u) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) = evalDerivation c t Θ W := by
  unfold evalDerivation
  rw [Polynomial.eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [derivationInProof_2]) fun i => ?_
  rcases i with k | j <;> simp [derivationInProof_2]

omit [Fintype γ] in
theorem elimGtRename {S : Type} [CommRing S] {n : ℕ} (z : Fin n → γ → ℤ) {c : γ → S} {t : Fin s → S} {Θ : S}
    {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hW : W.Monic) (hminImpl : MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition c t Θ W) :
    MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (Sum.elim c fun p : Fin n × γ => (z p.1 p.2 : S)) t Θ (W.map (rename (Sum.map Sum.inl id)).toRingHom) := by
  intro f hf oneLeExpExp k
  have hcomp := derivationIdentity_121 z c t
  have h1 := hminImpl (f.map (specialiseImpl z)) (Polynomial.degree_map_le.trans_lt (hf.trans_eq (hW.degree_map _)))
    (by rw [evalDerivation, Polynomial.eval₂_map, hcomp]; exact oneLeExpExp) k
  rwa [Polynomial.coeff_map, ← RingHom.comp_apply, hcomp] at h1

theorem algebraMapNeZero_14 {τ K E : Type} [Field K] [CharZero K] [Field E] [CharZero E] (c : τ → ℚ)
    {W : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)} (f : Polynomial (MvPolynomial (τ ⊕ Fin s) ℤ)) (hW : W.Monic)
    {T : Fin s → K} {Θ : K} (hT : AlgebraicIndependent ℚ T) (oneLeExpExp : evalDerivation (algebraMap ℚ K ∘ c) T Θ W = 0)
    (hminImpl : MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap ℚ K ∘ c) T Θ W) {t₀ : Fin s → E} {germInProof_16 : E}
    (monicInProof_36 : evalDerivation (algebraMap ℚ E ∘ c) t₀ germInProof_16 W = 0) (hf₀ : evalDerivation (algebraMap ℚ E ∘ c) t₀ germInProof_16 f ≠ 0) :
    evalDerivation (algebraMap ℚ K ∘ c) T Θ f ≠ 0 := by
  intro hf
  have hdivImpl := Polynomial.modByMonic_add_div f W
  have hR : evalDerivation (algebraMap ℚ K ∘ c) T Θ (f %ₘ W) = 0 := by
    have h1 := congrArg (evalDerivation (algebraMap ℚ K ∘ c) T Θ) hdivImpl
    simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h1 oneLeExpExp hf ⊢
    rw [oneLeExpExp, hf, zero_mul, add_zero] at h1
    exact h1
  have hsatImpl : AevalCondition_2 (MvPolynomialPolynomialRootClsData.evalEqZero_4 c) (algebraMap ℚ E ∘ c) := fun q hq => by
    have h0 : aeval c q = 0 := RingHom.mem_ker.1 hq
    have h1 := congrArg (algebraMap ℚ E) h0
    rw [map_zero] at h1
    rw [← h1, ← AlgHom.coe_toRingHom, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply]
    congr 1
    exact MvPolynomial.ringHom_ext (fun m => by simp) fun i => by simp
  have hcoefImpl : ∀ k, derivationInProof_2 (algebraMap ℚ E ∘ c) t₀ ((f %ₘ W).coeff k) = 0 := fun k =>
    UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.derivationEqZero c T hT _ t₀ hsatImpl
      (hminImpl _ (Polynomial.degree_modByMonic_lt f hW) hR k)
  have hRE : evalDerivation (algebraMap ℚ E ∘ c) t₀ germInProof_16 (f %ₘ W) = 0 := by
    unfold evalDerivation
    rw [Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_eq_zero fun k _ => by rw [hcoefImpl k, zero_mul]
  apply hf₀
  have h2 := congrArg (evalDerivation (algebraMap ℚ E ∘ c) t₀ germInProof_16) hdivImpl
  simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h2 monicInProof_36 hRE ⊢
  rw [← h2, hRE, monicInProof_36, zero_mul, add_zero]

theorem addBound_68 {a g n : ℕ} (hn : n ≤ a) : n * (13 * g + 6 + n) + (g + n * g) ≤ arithmeticInProof a g := by
  have hy : 2 ≤ a + g + 2 := by omega
  have h9Impl : (a + g + 2) ^ 9 ≤ arithmeticInProof a g := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h7 : 2 ^ 7 ≤ (a + g + 2) ^ 7 := Nat.pow_le_pow_left hy 7
  have hsplit : (a + g + 2) ^ 9 = (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := by ring
  have hsq : n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := by
    have := Nat.mul_le_mul_right g hn
    have := Nat.mul_le_mul_right (13 * g + 6 + n) hn
    nlinarith
  calc n * (13 * g + 6 + n) + (g + n * g) ≤ 2 ^ 7 * (a + g + 2) ^ 2 := hsq
    _ ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 2 := Nat.mul_le_mul_right _ h7
    _ ≤ arithmeticInProof a g := hsplit ▸ h9Impl

theorem powLeSize {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (g : ℕ) : G^[3] (G g) ≤ G^[6] g := by
  have hself : ∀ b, b ≤ G b := fun b => by
    have := UniformEffectiveAlgebra.DegreeDerivativeLtTotalDegreeLeOfTheory.powBoundInProof_50 hG b
    nlinarith
  calc G^[3] (G g) = G^[4] g := (Function.iterate_succ_apply G 3 g).symm
    _ ≤ G^[4] (G^[2] g) := (hG.1.iterate 4) ((hself g).trans (hself (G g)))
    _ = G^[6] g := (Function.iterate_add_apply G 4 2 g).symm

end MvPolynomialCharZeroCondition_2

open MvPolynomialCharZeroCondition_2 in
theorem hnormHcard : MonotoneConditionCondition_11 := by
  intro a G hG hnorm γ σ _ _ _ s r g 𝒮 ρ c t ϑ H K _ _ T Θ hcard hsize hH hc hreg hT oneLeExpExp hminImpl E _ _ z t₀ germInProof_16 h hz
    hspecInProof_2 hSubmoduleEqTop
  set countableAlgebraicNumbers : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with hBoundedDegreeIdentity_3
  have hmapImpl : ∀ (F : Type) [Field F] [CharZero F], algebraMap ℚ F ∘ countableAlgebraicNumbers =
      Sum.elim (algebraMap ℚ F ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : F) := by
    intro F _ _
    rw [hBoundedDegreeIdentity_3, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, hJImpl⟩ := (submoduleMembership_25 𝒮 hspecInProof_2 _).1 hSubmoduleEqTop
  have hE : evalDerivation (algebraMap ℚ E ∘ countableAlgebraicNumbers) t₀ germInProof_16 (polynomialMvPolynomial_23 𝒮 J) ≠ 0 := by
    rw [hmapImpl E]
    exact (elimEqSubmatrix 𝒮 _ (fun b k => (z b k : E)) t₀ germInProof_16 J).trans_ne hJImpl
  set W' := 𝒮.W.map (rename (Sum.map Sum.inl id : γ ⊕ Fin s → (γ ⊕ (Fin (card σ) × γ)) ⊕ Fin s)).toRingHom
  have hAlgebraMapNeNeEq : evalDerivation (algebraMap ℚ K ∘ countableAlgebraicNumbers) T Θ W' = 0 := by
    rw [hmapImpl K, elimIdentity_42]
    exact oneLeExpExp
  have hMinpolyIdentity_12 : MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition (algebraMap ℚ K ∘ countableAlgebraicNumbers) T Θ W' := by
    rw [hmapImpl K]
    exact elimGtRename z 𝒮.monic hminImpl
  have withTopInProof_5 : evalDerivation (algebraMap ℚ E ∘ countableAlgebraicNumbers) t₀ germInProof_16 W' = 0 := by
    rw [hmapImpl E, elimIdentity_42]
    exact hspecInProof_2.1
  have hK := algebraMapNeZero_14 countableAlgebraicNumbers (polynomialMvPolynomial_23 𝒮 J) (𝒮.monic.map _) hT hAlgebraMapNeNeEq hMinpolyIdentity_12 withTopInProof_5 hE
  have hcastInProof := addBound_68 (g := g) (show card σ ≤ a by omega)
  have hFInProof := hG.2 g
  have hγ := hsize.1
  have hCardEqBy_29 : card (γ ⊕ (Fin (card σ) × γ)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_left (card σ) hγ
    omega
  have hsizeInProof_2 : NatDegreeBoundedDegreeCondition (G g) W' := boundedDegree_7 (by nlinarith) (renameToRingHom_2 _ hsize.2.1)
  have hfb : NatDegreeBoundedDegreeCondition (G g) (polynomialMvPolynomial_23 𝒮 J) := boundedDegree_7 (by omega) (cardInProof_64 𝒮 hsize J)
  have hHImpl : 1 ≤ H + |h| := by linarith [abs_nonneg h]
  have hc' : ∀ k, ht (countableAlgebraicNumbers k) ≤ H + |h| := by
    rintro (k | p)
    · exact (hc k).trans (by linarith [abs_nonneg h])
    · exact (hz p.1 p.2).trans (by linarith [le_abs_self h])
  have hWLePow : evalDerivation countableAlgebraicNumbers t ϑ W' = 0 := by
    rw [hBoundedDegreeIdentity_3, elimIdentity_42]
    exact hreg.1
  rcases hnorm _ s (G g) W' (polynomialMvPolynomial_23 𝒮 J) countableAlgebraicNumbers (H + |h|) K T Θ t ϑ hCardEqBy_29 (𝒮.monic.map _) hsizeInProof_2 hfb hHImpl hc' hT hAlgebraMapNeNeEq
    hMinpolyIdentity_12 hK hWLePow with hrel | hNeInProof
  · left
    obtain ⟨P, hP, hdegImpl, hcoefImpl, logHeightLeFinrank⟩ := hrel
    have hitImpl := powLeSize hG g
    refine ⟨P, hP, hdegImpl.trans hitImpl, fun α => (hcoefImpl α).trans ?_, logHeightLeFinrank⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hitImpl) (by linarith)
  · right
    exact (submoduleMembership_25 𝒮 hreg _).2 ⟨J, (elimEqSubmatrix 𝒮 c (fun b k => (z b k : ℚ)) t ϑ J).symm.trans_ne hNeInProof⟩

end Arithmetic.Variants.Toolkit.ParameterDependence
