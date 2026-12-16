module

public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField

namespace ArithmeticDeductionCondition_15

def mLeLog (g f : BinaryPolynomialImpl) : BinaryPolynomialImpl := diagonalEqSubmoduleZMod g * derivative f - derivative g * diagonalEqSubmoduleZMod f

def aevalDistinct_3 (f A₀ A₁ : BinaryPolynomialImpl) : BinaryPolynomialImpl := A₀ * mLeLog A₁ f - A₁ * mLeLog A₀ f

abbrev mvPolynomialInProof_91 : ℚ[X] →+* E := (algebraMap BinaryPolynomialImpl E).comp C

theorem coeffEqDerivative_2 (G : BinaryPolynomialImpl) (n : ℕ) : (diagonalEqSubmoduleZMod G).coeff n = derivative (G.coeff n) := by
  classical
  simp only [diagonalEqSubmoduleZMod, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.mp h]

theorem derivativeIdentity (c : ℚ[X]) : diagonalEqSubmoduleZMod (C c) = C (derivative c) := by
  ext1 n
  rw [coeffEqDerivative_2, coeff_C, coeff_C]
  split_ifs <;> simp

theorem valueEqZero_815 {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K) (q : ℚ) :
    δ (q : K) = 0 := by
  have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (q : K) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have h2 := congrArg δ h1
  have hn : δ (q.num : K) = 0 := by simp
  have hd' : δ (q.den : K) = 0 := by simp
  rw [δ.leibniz, hn, hd', smul_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hd

def derivationInProof_51 {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K) : Derivation ℚ K K :=
  Derivation.mk'
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun q z => by
        simp only [Rat.smul_def, δ.leibniz, valueEqZero_815, RingHom.id_apply, smul_eq_mul, mul_zero,
          add_zero] }
    (fun a b => δ.leibniz a b)

theorem existsDerivation_24 {K : Type} [Field K] {alg : Algebra ℚ K} {m : Module ℚ K}
    (D : @Derivation ℚ K K _ _ _ alg _ m) : ∃ δ : Derivation ℤ K K, ∀ z, δ z = D z :=
  ⟨{  toFun := D
      map_add' := D.map_add
      map_smul' := fun n z => by simp
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }, fun _ => rfl⟩

theorem valueEqZero_498 {K : Type*} [Field K] [CharZero K] (δ : Derivation ℤ K K)
    {r : K} (hr : IsAlgebraic ℚ r) : δ r = 0 := by
  have hi := hr.isIntegral
  have hs : (minpoly ℚ r).Separable := (minpoly.irreducible hi).separable
  have h := (derivationInProof_51 δ).map_aeval (minpoly ℚ r) r
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ℚ r))

theorem transcendentalAevalAeval {K : Type} [Field K] [CharZero K] (δ : Derivation ℤ K K) (x ρ : K)
    (f A₀ A₁ : BinaryPolynomialImpl) (a : ℚ) (hf : aevalAeval x ρ f = a)
    (hchain : ∀ g : BinaryPolynomialImpl, δ (aevalAeval x ρ g) =
      aevalAeval x ρ (diagonalEqSubmoduleZMod g) + aevalAeval x ρ (derivative g) * δ ρ)
    (hW : aevalAeval x ρ (aevalDistinct_3 f A₀ A₁) ≠ 0) :
    Transcendental ℚ (aevalAeval x ρ A₁ / aevalAeval x ρ A₀) := by
  intro halg
  have h0 := valueEqZero_498 δ halg
  have hfd : aevalAeval x ρ (diagonalEqSubmoduleZMod f) + aevalAeval x ρ (derivative f) * δ ρ = 0 := by
    rw [← hchain, hf, valueEqZero_815]
  have hkeyImpl : aevalAeval x ρ A₀ * δ (aevalAeval x ρ A₁) -
      aevalAeval x ρ A₁ * δ (aevalAeval x ρ A₀) = 0 := by
    by_cases hvImpl : aevalAeval x ρ A₀ = 0
    · simp [hvImpl]
    · rw [δ.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (inv_ne_zero hvImpl))
  rw [hchain A₁, hchain A₀] at hkeyImpl
  apply hW
  simp only [aevalDistinct_3, mLeLog, map_mul, map_sub]
  linear_combination aevalAeval x ρ (derivative f) * hkeyImpl -
    (aevalAeval x ρ A₀ * aevalAeval x ρ (derivative A₁) -
      aevalAeval x ρ A₁ * aevalAeval x ρ (derivative A₀)) * hfd

theorem aevalEqAlgebraMap_46 {K : Type} [Field K] [CharZero K] [Algebra E K] (c : ℚ[X]) :
    aeval (algebraMap E K (ι (C X))) c = algebraMap E K (ι (C c)) := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    simp only [ι, map_add]
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [ι, map_mul, map_pow, aeval_X, aeval_C]
    congr 1
    exact (eq_ratCast ((algebraMap E K).comp ((algebraMap BinaryPolynomialImpl E).comp (C.comp C))) q).symm

theorem optionEquivLeftEqAeval {K : Type} [Field K] [CharZero K] [Algebra E K] (ρ : K) (g : BinaryPolynomialImpl) :
    aevalAeval (algebraMap E K (ι (C X))) ρ g = aeval ρ (g.map mvPolynomialInProof_91) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, aeval_C, aeval_X, aevalEqAlgebraMap_46]
    rfl

theorem differentialEqAevalAeval {K : Type} [Field K] [CharZero K] [Algebra E K] [Differential E] [Differential K]
    [DifferentialAlgebra E K]
    (hD : ∀ c : ℚ[X], Differential.deriv (ι (C c)) = ι (C (derivative c))) (ρ : K) (g : BinaryPolynomialImpl) :
    Differential.deriv (aevalAeval (algebraMap E K (ι (C X))) ρ g) =
      aevalAeval (algebraMap E K (ι (C X))) ρ (diagonalEqSubmoduleZMod g) +
        aevalAeval (algebraMap E K (ι (C X))) ρ (derivative g) * Differential.deriv ρ := by
  have hm : Differential.mapCoeffs (g.map mvPolynomialInProof_91) = (diagonalEqSubmoduleZMod g).map mvPolynomialInProof_91 := by
    ext1 n
    rw [Differential.coeff_mapCoeffs, coeff_map, coeff_map, coeffEqDerivative_2]
    exact hD _
  rw [optionEquivLeftEqAeval, optionEquivLeftEqAeval, optionEquivLeftEqAeval, Differential.deriv_aeval_eq, hm, derivative_map]

theorem aevalDistinctNeZero (f : BinaryPolynomialImpl) (A : Fin 2 → BinaryPolynomialImpl) (hd : 1 ≤ f.natDegree)
    (hA : LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i))) (D : Derivation ℚ E E)
    (hCastSuccIdentity : ∀ g, D (ι g) * ι (derivative f) = ι (diagonalEqSubmoduleZMod g * derivative f - derivative g * diagonalEqSubmoduleZMod f))
    (hValueEqZero_19 : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯) : aevalDistinct_3 f (A 0) (A 1) ≠ 0 := by
  intro hW
  have hy : derivative f ≠ 0 := fun h => by
    have := derivative_eq_zero.mp h
    omega
  have hfy : ι (derivative f) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).mpr hy
  have h0 : ι (A 0) ≠ 0 := hA.ne_zero 0
  have h' : (ι (A 0) * D (ι (A 1)) - ι (A 1) * D (ι (A 0))) * ι (derivative f) = 0 := by
    have h := congrArg ι hW
    have h1 := hCastSuccIdentity (A 0)
    have h2 := hCastSuccIdentity (A 1)
    simp only [aevalDistinct_3, mLeLog, ι, map_mul, map_sub, map_zero] at h h1 h2 ⊢
    linear_combination algebraMap BinaryPolynomialImpl E (A 0) * h2 - algebraMap BinaryPolynomialImpl E (A 1) * h1 + h
  have hvImpl := (mul_eq_zero.mp h').resolve_right hfy
  have hD : D (ι (A 1) / ι (A 0)) = 0 := by
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, hvImpl, mul_zero]
  have hk := (hValueEqZero_19 _).mp hD
  have := Fintype.linearIndependent_iff.mp hA ![⟨_, hk⟩, -1] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul]
    rw [IntermediateField.smul_def]
    simp [div_mul_cancel₀ _ h0])
  simpa using this 1

theorem primesDivisibility (f Q : BinaryPolynomialImpl) (hQ : Q ≠ 0) :
    {a : ℚ | ∃ p : E[X], Irreducible p ∧ p ∣ (f - C (C a)).map mvPolynomialInProof_91 ∧
      p ∣ Q.map mvPolynomialInProof_91}.Finite := by
  classical
  have hinj : Function.Injective mvPolynomialInProof_91 := (IsFractionRing.injective BinaryPolynomialImpl E).comp C_injective
  have hQ' : Q.map mvPolynomialInProof_91 ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hQ
  refine (((UniqueFactorizationMonoid.factors (Q.map mvPolynomialInProof_91)).toFinset.finite_toSet.biUnion
    (t := fun q => {a : ℚ | q ∣ (f - C (C a)).map mvPolynomialInProof_91}) fun q hq => ?_)).subset ?_
  · refine Set.Subsingleton.finite fun a ha b hb => ?_
    by_contra hab
    have hirr : Irreducible q :=
      UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp hq)
    have hc : mvPolynomialInProof_91 (C (b - a)) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (C_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hab)))
    have hdvd : q ∣ C (mvPolynomialInProof_91 (C (b - a))) := by
      have := dvd_sub ha hb
      convert this using 1
      simp only [Polynomial.map_sub, Polynomial.map_C, map_sub]
      ring
    exact hirr.not_isUnit (isUnit_of_dvd_unit hdvd (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)))
  · rintro a ⟨p, hp, hpa, hpQ⟩
    obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hQ' hp hpQ
    exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hq) (hpq.symm.dvd.trans hpa)

theorem aevalAevalIdentity_42 {K : Type} [Field K] [CharZero K] (x ρ : K) (g A : BinaryPolynomialImpl)
    (h : aevalAeval x ρ g = 0) : aevalAeval x ρ (A %ₘ g) = aevalAeval x ρ A := by
  conv_rhs => rw [← modByMonic_add_div A g]
  rw [map_add, map_mul, h, zero_mul, add_zero]

end ArithmeticDeductionCondition_15

open ArithmeticDeductionCondition_15 in
theorem hcomapEqHSpec : ArithmeticDeductionCondition_15 := by
  intro hcomapEq hcomapEqHSpec_2 _ hSpec f A hm hd hc hA gam_3
  obtain ⟨D, -, hCastSuccIdentity, hValueEqZero_19⟩ := hcomapEq f hd hc
  have hW := aevalDistinctNeZero f A hd hA D hCastSuccIdentity hValueEqZero_19
  refine ((hcomapEqHSpec_2 f).union ((hSpec f (A 0) hm hd (gam_3 0)).union ((hSpec f (A 1) hm hd (gam_3 1)).union
    (primesDivisibility f _ hW)))).subset ?_
  intro a ha
  by_contra hn
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_and] at hn
  obtain ⟨hs, h0, h1, hp⟩ := hn
  apply ha
  have hgm : (f - C (C a)).Monic :=
    hm.sub_of_left ((degree_C_le).trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hgd : 0 < ((f - C (C a)).map mvPolynomialInProof_91).natDegree := by
    rw [hgm.natDegree_map, natDegree_sub_C]
    omega
  obtain ⟨p, hpmImpl, hpi, hpd⟩ := exists_monic_irreducible_factor _ (not_isUnit_of_natDegree_pos _ hgd)
  have : Fact (Irreducible p) := ⟨hpi⟩
  have : Fact p.Monic := ⟨hpmImpl⟩
  obtain ⟨δ, hδ⟩ := existsDerivation_24 D
  let : Differential E := ⟨δ⟩
  have : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap (algebraMap E _).injective
  have hD : ∀ c : ℚ[X], Differential.deriv (ι (C c)) = ι (C (derivative c)) := by
    intro c
    change δ (ι (C c)) = _
    rw [hδ]
    have hy : derivative f ≠ 0 := fun h => by
      have := derivative_eq_zero.mp h
      omega
    have hfy : ι (derivative f) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).mpr hy
    have h := hCastSuccIdentity (C c)
    rw [derivativeIdentity, derivative_C, zero_mul, sub_zero] at h
    simp only [ι, map_mul] at h hfy ⊢
    exact mul_right_cancel₀ hfy h
  have oneLeExpExp : ∀ g : BinaryPolynomialImpl, aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p) g =
      AdjoinRoot.mk p (g.map mvPolynomialInProof_91) := fun g => by rw [optionEquivLeftEqAeval, AdjoinRoot.aeval_eq]
  have hg0 : aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p)
      (f - C (C a)) = 0 := by
    rw [oneLeExpExp, AdjoinRoot.mk_eq_zero]
    exact hpd
  have hfaImpl : aevalAeval (algebraMap E (AdjoinRoot p) (ι (C X))) (AdjoinRoot.root p) f = a := by
    rw [map_sub, sub_eq_zero, aevalAeval_C, aeval_C] at hg0
    rw [hg0]
    exact eq_ratCast _ a
  refine ⟨hs, _, _, h0, h1, AdjoinRoot p, inferInstance, inferInstance,
    algebraMap E (AdjoinRoot p) (ι (C X)), AdjoinRoot.root p, hfaImpl, ?_⟩
  rw [aevalAevalIdentity_42 _ _ _ _ hg0, aevalAevalIdentity_42 _ _ _ _ hg0]
  refine transcendentalAevalAeval Differential.deriv _ _ f (A 0) (A 1) a hfaImpl (differentialEqAevalAeval hD _) ?_
  rw [oneLeExpExp, Ne, AdjoinRoot.mk_eq_zero]
  exact hp p hpi hpd

end Arithmetic.Deduction.RationalValues
