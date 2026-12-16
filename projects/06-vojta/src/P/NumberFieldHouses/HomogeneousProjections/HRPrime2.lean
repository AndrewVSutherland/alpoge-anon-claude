import P.NumberFieldHouses.HomogeneousProjections.IsAlgClosedPrimeCondition2

noncomputable section
namespace Arithmetic.IntegralPoints
open Arithmetic.D hiding MonicMonicDegDerivativeData subringInProof_5 k1Impl arithmeticInProof_3 PrimeCharPCondition_25 IsAlgClosedPrimeCondition_4 IsAlgClosedPrimeCondition IsAlgClosedPrimeCondition_3 IsAlgClosedPrimeCondition_2 IsAlgClosedPrimeCondition_5
open Polynomial

section Derivation
variable {K : Type} [Field K]

private theorem coeffEqDerivative (u : K[X][X]) (n : ℕ) : (vandermondeGtDet u).coeff n = derivative (u.coeff n) := by
  unfold vandermondeGtDet
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem addIdentity_97 (u v : K[X][X]) : vandermondeGtDet (u + v) = vandermondeGtDet u + vandermondeGtDet v := by
  ext1 n; simp only [coeffEqDerivative, coeff_add, derivative_add]

private theorem coeffNegDerivativeNegEq (u : K[X][X]) : vandermondeGtDet (-u) = -vandermondeGtDet u := by
  ext1 n; simp only [coeffEqDerivative, coeff_neg, derivative_neg]

private theorem mulEqAdd_14 (u v : K[X][X]) : vandermondeGtDet (u * v) = vandermondeGtDet u * v + u * vandermondeGtDet v := by
  ext1 n
  simp only [coeffEqDerivative, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem derivativeIdentity_2 (f : K[X]) : vandermondeGtDet (C f) = C (derivative f) := by
  ext1 n; rw [coeffEqDerivative, coeff_C, coeff_C]; split_ifs <;> simp

private theorem addIdentity_215 (G u v : K[X][X]) : finrankStrictBound G (u + v) = finrankStrictBound G u + finrankStrictBound G v := by
  simp only [finrankStrictBound, addIdentity_97, derivative_add]; ring

private theorem mulEqSubmatrix_2 (G u v : K[X][X]) : finrankStrictBound G (u - v) = finrankStrictBound G u - finrankStrictBound G v := by
  simp only [finrankStrictBound, sub_eq_add_neg, addIdentity_97, coeffNegDerivativeNegEq, derivative_add, derivative_neg]; ring

private theorem valueEqZero_765 (G : K[X][X]) : finrankStrictBound G 0 = 0 := by
  have h := addIdentity_215 G 0 0
  rw [add_zero] at h
  linear_combination -h

private theorem sumIdentity_331 (G : K[X][X]) (s : Finset ℕ) (f : ℕ → K[X][X]) :
    finrankStrictBound G (∑ i ∈ s, f i) = ∑ i ∈ s, finrankStrictBound G (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, valueEqZero_765]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, addIdentity_215, ih]

private theorem mulEqAdd_22 (G u v : K[X][X]) : finrankStrictBound G (u * v) = finrankStrictBound G u * v + u * finrankStrictBound G v := by
  simp only [finrankStrictBound, mulEqAdd_14, derivative_mul]; ring

private theorem valueEqZero_290 (G : K[X][X]) : finrankStrictBound G G = 0 := by
  simp only [finrankStrictBound]; ring

private theorem derivativeIdentity_15 (G : K[X][X]) (f : K[X]) : finrankStrictBound G (C f) = derivative G * C (derivative f) := by
  simp only [finrankStrictBound, derivativeIdentity_2, derivative_C, mul_zero, sub_zero]

private theorem powIdentity_107 (G u : K[X][X]) (k : ℕ) :
    finrankStrictBound G (u ^ (k + 1)) = ((k + 1 : ℕ) : K[X][X]) * u ^ k * finrankStrictBound G u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mulEqAdd_22, ih]; push_cast; ring

private theorem powEqZero_8 (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : finrankStrictBound G (u ^ p) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have h0 : ((k + 1 : ℕ) : K[X][X]) = 0 := by rw [← hk]; exact CharP.cast_eq_zero _ p
  rw [hk, powIdentity_107, h0, zero_mul, zero_mul]

private theorem gDivisibility_4 (G w : K[X][X]) (h : G ∣ w) : G ∣ finrankStrictBound G w := by
  obtain ⟨v, rfl⟩ := h
  rw [mulEqAdd_22, valueEqZero_290, zero_mul, zero_add]
  exact dvd_mul_right G _

private theorem powEqDerivative (p : ℕ) [Fact p.Prime] [CharP K p] (G : K[X][X]) (f : K[X]) (i : ℕ) :
    finrankStrictBound G (C f * X ^ (p * i)) = derivative G * C (derivative f) * X ^ (p * i) := by
  rw [mulEqAdd_22, derivativeIdentity_15, show (X : K[X][X]) ^ (p * i) = (X ^ i) ^ p from pow_mul' _ _ _, powEqZero_8 p]
  ring

end Derivation

private theorem derivativeNePow {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (m : K[X]) (hm : m ≠ 0) (f : K[X]) : derivative f ≠ X ^ (p - 1) * m ^ p := by
  intro h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h1 := congrArg (fun q => q.coeff (p * m.natDegree + (p - 1))) h
  rw [coeff_derivative, mul_comm (X ^ (p - 1)), coeff_mul_X_pow, coeff_pow_mul_natDegree] at h1
  have hc : ((p * m.natDegree + (p - 1) : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_succ]
    refine (CharP.cast_eq_zero_iff K p _).2 ⟨m.natDegree + 1, ?_⟩
    zify [hp1]; ring
  rw [hc, mul_zero] at h1
  exact pow_ne_zero p (leadingCoeff_ne_zero.2 hm) h1.symm

private theorem mulDistinct_14 {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (N : ℕ)
    (G : K[X][X]) (hmonImpl : G.Monic) (hdegImpl : G.natDegree = N) (hirr : Irreducible G) (hN : 0 < N)
    (hg : derivative G ≠ 0) :
    (∀ u : K[X][X], ∃ h : K[X], h ≠ 0 ∧ ∃ f : ℕ → K[X],
      G ∣ C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) ∧
    (∀ f : ℕ → K[X], G ∣ ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i) → ∀ i < N, f i = 0) ∧
    (∀ R' : K[X][X], ¬ G ∣ R' → ∃ S : K[X][X], ∃ n : K[X], n ≠ 0 ∧ G ∣ R' * S - C n) := by
  classical
  let F := FractionRing K[X]
  have : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective K[X] F) p
  have : ExpChar F p := ExpChar.prime (Fact.out : p.Prime)
  let φ : K[X] →+* F := algebraMap K[X] F
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] F
  let SubringMvPolynomialCondition : F[X] := G.map φ
  have hMonicIdentity_3 : SubringMvPolynomialCondition.Monic := hmonImpl.map φ
  have hNatDegreeEqNatDegreeMap : SubringMvPolynomialCondition.natDegree = N := by rw [hmonImpl.natDegree_map]; exact hdegImpl
  have hIrreducibleEqIrreducibleIff : Irreducible SubringMvPolynomialCondition := (hmonImpl.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  have : Fact (Irreducible SubringMvPolynomialCondition) := ⟨hIrreducibleEqIrreducibleIff⟩
  have hNeZeroDistinct_7 : SubringMvPolynomialCondition ≠ 0 := hMonicIdentity_3.ne_zero
  let L := AdjoinRoot SubringMvPolynomialCondition
  let ι : K[X][X] →+* L := (AdjoinRoot.mk SubringMvPolynomialCondition).comp (mapRingHom φ)
  have hι : ∀ w, ι w = 0 ↔ G ∣ w := by
    intro w
    change AdjoinRoot.mk SubringMvPolynomialCondition (w.map φ) = 0 ↔ _
    rw [AdjoinRoot.mk_eq_zero]
    exact map_dvd_map φ hφ hmonImpl
  have hAlgebraMapDistinct_7 : ∀ h : K[X], ι (C h) = algebraMap F L (φ h) := by
    intro h
    change AdjoinRoot.mk SubringMvPolynomialCondition ((C h).map φ) = _
    rw [map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  have hMvPolynomialEqPointSubmodule : ι X = AdjoinRoot.root SubringMvPolynomialCondition := by
    change AdjoinRoot.mk SubringMvPolynomialCondition ((X : K[X][X]).map φ) = _
    rw [map_X, AdjoinRoot.mk_X]
  have hderImpl : derivative SubringMvPolynomialCondition ≠ 0 := by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hφ).2 hg
  have hsep : SubringMvPolynomialCondition.Separable := (separable_iff_derivative_ne_zero hIrreducibleEqIrreducibleIff).2 hderImpl
  let s : L := AdjoinRoot.root SubringMvPolynomialCondition
  have hminImpl : minpoly F s = SubringMvPolynomialCondition :=
    (minpoly.eq_of_irreducible_of_monic hIrreducibleEqIrreducibleIff (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) hMonicIdentity_3).symm
  have hIsSeparableEqUnfold : IsSeparable F s := by unfold IsSeparable; rw [hminImpl]; exact hsep
  have htop : IntermediateField.adjoin F {s ^ p} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F L hIsSeparableEqUnfold p]
    exact IntermediateField.adjoin_root_eq_top SubringMvPolynomialCondition
  let pb := AdjoinRoot.powerBasis hNeZeroDistinct_7
  have : FiniteDimensional F L := pb.finite
  have hfin : Module.finrank F L = N := by rw [pb.finrank, AdjoinRoot.powerBasis_dim, hNatDegreeEqNatDegreeMap]
  have hIsIntegralIdentity_16 : IsIntegral F (s ^ p) := IsIntegral.of_finite F _
  have hMinpolyIdentity_5 : (minpoly F (s ^ p)).natDegree = N := by
    rw [← IntermediateField.adjoin.finrank hIsIntegralIdentity_16, htop, IntermediateField.finrank_top', hfin]
  have hli : LinearIndependent F (fun i : Fin N => (s ^ p) ^ (i : ℕ)) := by
    have := linearIndependent_pow (K := F) (s ^ p)
    rw [hMinpolyIdentity_5] at this; exact this
  have hcard : Fintype.card (Fin N) = Module.finrank F L := by rw [Fintype.card_fin, hfin]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = (s ^ p) ^ (i : ℕ) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have hRangeIdentity_16 : ∀ f : ℕ → K[X], ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) =
      ∑ i : Fin N, φ (f i) • (s ^ p) ^ (i : ℕ) := by
    intro f
    rw [map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, map_pow, hAlgebraMapDistinct_7, hMvPolynomialEqPointSubmodule, Algebra.smul_def, pow_mul]
  have hspanImpl : ∀ y : L, ∃ b : K[X], b ≠ 0 ∧ ∃ f : ℕ → K[X],
      algebraMap F L (φ b) * y = ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
    intro y
    obtain ⟨⟨b, hb⟩, hint⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) (fun i : Fin N => B.repr y i)
    choose f hf using hint
    refine ⟨b, nonZeroDivisors.ne_zero hb, fun i => if h : i < N then f ⟨i, h⟩ else 0, ?_⟩
    rw [hRangeIdentity_16]
    conv_lhs => rw [← B.sum_repr y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [hf i, hB]
    simp only [Algebra.smul_def, map_mul, φ]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro u
    obtain ⟨b, hb, f, hf⟩ := hspanImpl (ι u)
    refine ⟨b, hb, f, (hι _).1 ?_⟩
    rw [map_sub, map_mul, hAlgebraMapDistinct_7, hf, sub_self]
  · intro f hf i hi
    rw [← hι, hRangeIdentity_16] at hf
    have := Fintype.linearIndependent_iff.1 hli _ hf ⟨i, hi⟩
    exact hφ (this.trans (map_zero φ).symm)
  · intro R' hR'
    have hNeInProof : ι R' ≠ 0 := fun h => hR' ((hι _).1 h)
    obtain ⟨b, hb, f, hf⟩ := hspanImpl (ι R')⁻¹
    refine ⟨∑ i ∈ Finset.range N, C (f i) * X ^ (p * i), b, hb, (hι _).1 ?_⟩
    rw [map_sub, map_mul, hAlgebraMapDistinct_7, ← hf, mul_left_comm, mul_inv_cancel₀ hNeInProof, mul_one, sub_self]

theorem hRPrime : IsAlgClosedPrimeCondition_4 := by
  intro K _ _ p _ _ a N G b c Δ hA hp R R' hR' hdivImpl
  have hpp : p.Prime := Fact.out
  have inlInr : 0 < N := by have := hA.N2; omega
  have hNLeP : N < p := by
    have h1 := hA.a1
    have h2 : N ≤ 30 * a * N ^ 2 := by
      calc N = 1 * 1 * N := by ring
        _ ≤ 30 * a * (N * N) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h1) (Nat.le_mul_of_pos_left N inlInr)
        _ = 30 * a * N ^ 2 := by ring
    omega
  have hg : derivative G ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff (N - 1)) h0
    simp only [coeff_derivative, coeff_zero] at h1
    have hN1 : N - 1 + 1 = N := by omega
    have hc : ((N - 1 : ℕ) : K[X]) + 1 = (N : K[X]) := by rw [← Nat.cast_succ]; exact congrArg Nat.cast hN1
    rw [hN1, hc, ← hA.deg, hA.monic.coeff_natDegree, one_mul, hA.deg] at h1
    have hdvd : p ∣ N := (CharP.cast_eq_zero_iff K[X] p N).1 h1
    exact absurd (Nat.le_of_dvd inlInr hdvd) (by omega)
  have hFInProof : ¬ G ∣ derivative G := by
    intro h
    have := natDegree_le_of_dvd h hg
    have := natDegree_derivative_lt (p := G) (by rw [hA.deg]; omega)
    omega
  have inlInProof_58 : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hA.vanishingIdealEqIdeal
  obtain ⟨hspanImpl, hind, hinv⟩ := mulDistinct_14 p N G hA.monic hA.deg hA.vanishingIdealEqIdeal inlInr hg
  obtain ⟨S, n, hn, hSn⟩ := hinv R' hR'
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
  have hk1Impl : p - 1 = k + 1 := by omega
  have hcast : ((k + 1 : ℕ) : K[X][X]) + 1 = 0 := by
    have h0 : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
    rw [hk] at h0; push_cast at h0 ⊢; linear_combination h0
  set u := R * R' ^ (p - 1) * S ^ p with hu
  have hdu : finrankStrictBound G u = S ^ p * R' ^ k * (R' * finrankStrictBound G R - R * finrankStrictBound G R') := by
    rw [hu, hk1Impl, mulEqAdd_22, powEqZero_8 p, mulEqAdd_22, powIdentity_107]
    linear_combination (R * R' ^ k * finrankStrictBound G R' * S ^ p) * hcast
  have key1Impl : G ∣ finrankStrictBound G u - derivative G * evalEqSuccAbove p * C n ^ p := by
    have e : finrankStrictBound G u - derivative G * evalEqSuccAbove p * C n ^ p =
        S ^ p * R' ^ k * (R' * finrankStrictBound G R - R * finrankStrictBound G R' - derivative G * evalEqSuccAbove p * R' ^ 2) +
          derivative G * evalEqSuccAbove p * ((R' * S) ^ p - C n ^ p) := by
      have hAevalEqPow : R' ^ p = R' ^ k * R' ^ 2 := by rw [hk, pow_add]
      rw [hdu, mul_pow, hAevalEqPow]; ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hdivImpl _)
      (dvd_mul_of_dvd_right (dvd_trans hSn (sub_dvd_pow_sub_pow _ _ p)) _)
  obtain ⟨h, hh, f, hf⟩ := hspanImpl u
  let f' : ℕ → K[X] := fun i => h ^ (p - 1) * f i
  have key2Impl : G ∣ C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) := by
    have e : C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) =
        C (h ^ (p - 1)) * (C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
      have h1 : C (h ^ (p - 1)) * (C h * u) = C (h ^ p) * u := by
        rw [← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hpp.pos]
      rw [mul_sub, Finset.mul_sum, h1]
      refine congrArg (C (h ^ p) * u - ·) (Finset.sum_congr rfl (fun i _ => ?_))
      simp only [f', map_mul]; ring
    rw [e]; exact dvd_mul_of_dvd_right hf _
  have hDistGtToNNReal_2 : G ∣ C (h ^ p) * finrankStrictBound G u -
      ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) := by
    have hAddIdentity_11 : finrankStrictBound G (C (h ^ p)) = 0 := by rw [map_pow]; exact powEqZero_8 p G _
    have := gDivisibility_4 G _ key2Impl
    rwa [mulEqSubmatrix_2, mulEqAdd_22, sumIdentity_331, hAddIdentity_11, zero_mul, zero_add,
      Finset.sum_congr rfl (fun i _ => powEqDerivative p G (f' i) i)] at this
  have hEqOnSubscheme : G ∣ derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
      C (h ^ p * X ^ (p - 1) * n ^ p)) := by
    have e : derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p)) =
        C (h ^ p) * (finrankStrictBound G u - derivative G * evalEqSuccAbove p * C n ^ p) -
          (C (h ^ p) * finrankStrictBound G u - ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i)) := by
      have hs : ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) =
          derivative G * ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [hs]; simp only [evalEqSuccAbove, map_mul, map_pow]; ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right key1Impl _) hDistGtToNNReal_2
  have isUnitNatDegreeEqZeroOfIsUnit := (inlInProof_58.dvd_or_dvd hEqOnSubscheme).resolve_left hFInProof
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let e : ℕ → K[X] := fun i => if i = 0 then derivative (f' 0) - h ^ p * X ^ (p - 1) * n ^ p
    else derivative (f' i)
  have he : ∑ i ∈ Finset.range N, C (e i) * X ^ (p * i) =
      ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) - C (h ^ p * X ^ (p - 1) * n ^ p) := by
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [e, ↓reduceIte, Nat.add_one_ne_zero, mul_zero, pow_zero, mul_one, map_sub]
    ring
  have h0 := hind e (he ▸ isUnitNatDegreeEqZeroOfIsUnit) 0 inlInr
  simp only [e, ↓reduceIte] at h0
  have h0Impl : derivative (f' 0) = X ^ (p - 1) * (h * n) ^ p := by
    rw [mul_pow]; linear_combination h0
  exact derivativeNePow p (h * n) (mul_ne_zero hh hn) (f' 0) h0Impl

end Arithmetic.IntegralPoints
