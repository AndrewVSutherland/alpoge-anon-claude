import P.AbcPolynomialMethod.CurveEquationsModP.IsAlgClosedPrimeCondition

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial

section Derivation
variable {K : Type} [Field K]

private theorem coeffEqDerivative_5 (u : K[X][X]) (n : ℕ) :
    (sumMonomial u).coeff n = derivative (u.coeff n) := by
  rw [sumMonomial, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem mulEqAdd_45 (u v : K[X][X]) : sumMonomial (u * v) = sumMonomial u * v + u * sumMonomial v := by
  ext1 n
  simp only [coeffEqDerivative_5, coeff_add, coeff_mul, derivative_sum, derivative_mul,
    Finset.sum_add_distrib]

private theorem derivativeIdentity_12 (f : K[X]) : sumMonomial (C f) = C (derivative f) := by
  ext1 n
  rw [coeffEqDerivative_5, coeff_C, coeff_C]
  split_ifs <;> simp

private def addMonoidHomMk_15 (G : K[X][X]) : K[X][X] →+ K[X][X] :=
  AddMonoidHom.mk' (derivativeSumMonomial G) fun u v => by
    have : sumMonomial (u + v) = sumMonomial u + sumMonomial v := by
      ext1 n; simp only [coeffEqDerivative_5, coeff_add, derivative_add]
    simp only [derivativeSumMonomial, this, derivative_add]
    ring

private theorem mulEqAdd_69 (G u v : K[X][X]) :
    derivativeSumMonomial G (u * v) = derivativeSumMonomial G u * v + u * derivativeSumMonomial G v := by
  simp only [derivativeSumMonomial, mulEqAdd_45, derivative_mul]
  ring

private theorem valueEqZero_646 (G : K[X][X]) : derivativeSumMonomial G G = 0 := by
  rw [derivativeSumMonomial]
  ring

private theorem derivativeIdentity_64 (G : K[X][X]) (f : K[X]) :
    derivativeSumMonomial G (C f) = derivative G * C (derivative f) := by
  simp only [derivativeSumMonomial, derivativeIdentity_12, derivative_C, mul_zero, sub_zero]

private theorem powIdentity_482 (G u : K[X][X]) (k : ℕ) :
    derivativeSumMonomial G (u ^ (k + 1)) = ((k + 1 : ℕ) : K[X][X]) * u ^ k * derivativeSumMonomial G u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mulEqAdd_69, ih]; push_cast; ring

private theorem powEqZero_14 (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) :
    derivativeSumMonomial G (u ^ p) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 :=
    ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  rw [hk, powIdentity_482, ← hk, CharP.cast_eq_zero, zero_mul, zero_mul]

private theorem gDivisibility_5 {G w : K[X][X]} (h : G ∣ w) :
    G ∣ derivativeSumMonomial G w := by
  obtain ⟨v, rfl⟩ := h
  rw [mulEqAdd_69, valueEqZero_646, zero_mul, zero_add]
  exact dvd_mul_right G _

private theorem powEqDerivative_2 (p : ℕ) [Fact p.Prime] [CharP K p] (G : K[X][X])
    (f : K[X]) (i : ℕ) :
    derivativeSumMonomial G (C f * X ^ (p * i)) = derivative G * C (derivative f) * X ^ (p * i) := by
  rw [mulEqAdd_69, derivativeIdentity_64, pow_mul', powEqZero_14 p]
  ring

end Derivation

private theorem derivativeNePow {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {m : K[X]} (hm : m ≠ 0) (f : K[X]) : derivative f ≠ X ^ (p - 1) * m ^ p := by
  intro h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h1 := congrArg (coeff · (p * m.natDegree + (p - 1))) h
  rw [coeff_derivative, mul_comm (X ^ (p - 1)), coeff_mul_X_pow, coeff_pow_mul_natDegree] at h1
  have hc : ((p * m.natDegree + (p - 1) : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_succ, CharP.cast_eq_zero_iff K p]
    exact ⟨m.natDegree + 1, by zify [hp1]; ring⟩
  rw [hc, mul_zero] at h1
  exact pow_ne_zero p (leadingCoeff_ne_zero.2 hm) h1.symm

private theorem mulDistinct_19 {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] {N : ℕ} {G : K[X][X]} (hmonImpl : G.Monic) (hdegImpl : G.natDegree = N)
    (hirr : Irreducible G) (hN : 0 < N) (hg : derivative G ≠ 0) :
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
  have hIrreducibleEqIrreducibleIff : Irreducible SubringMvPolynomialCondition := (hmonImpl.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  have : Fact (Irreducible SubringMvPolynomialCondition) := ⟨hIrreducibleEqIrreducibleIff⟩
  let L := AdjoinRoot SubringMvPolynomialCondition
  let ι : K[X][X] →+* L := (AdjoinRoot.mk SubringMvPolynomialCondition).comp (mapRingHom φ)
  have hι : ∀ w, ι w = 0 ↔ G ∣ w := fun w => by
    change AdjoinRoot.mk SubringMvPolynomialCondition (w.map φ) = 0 ↔ _
    rw [AdjoinRoot.mk_eq_zero]
    exact map_dvd_map φ hφ hmonImpl
  have hAlgebraMapDistinct_7 : ∀ h : K[X], ι (C h) = algebraMap F L (φ h) := fun h => by
    change AdjoinRoot.mk SubringMvPolynomialCondition ((C h).map φ) = _
    rw [map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  let s : L := AdjoinRoot.root SubringMvPolynomialCondition
  have hsep : SubringMvPolynomialCondition.Separable := (separable_iff_derivative_ne_zero hIrreducibleEqIrreducibleIff).2 <| by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hφ).2 hg
  have hminImpl : minpoly F s = SubringMvPolynomialCondition :=
    (minpoly.eq_of_irreducible_of_monic hIrreducibleEqIrreducibleIff (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
      hMonicIdentity_3).symm
  have htop : IntermediateField.adjoin F {s ^ p} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F L
      (by rw [IsSeparable, hminImpl]; exact hsep) p]
    exact IntermediateField.adjoin_root_eq_top SubringMvPolynomialCondition
  let pb := AdjoinRoot.powerBasis hMonicIdentity_3.ne_zero
  have : FiniteDimensional F L := pb.finite
  have hfin : Module.finrank F L = N := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hmonImpl.natDegree_map, hdegImpl]
  have hMinpolyIdentity_5 : (minpoly F (s ^ p)).natDegree = N := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F _), htop,
      IntermediateField.finrank_top', hfin]
  have hli : LinearIndependent F (fun i : Fin N => (s ^ p) ^ (i : ℕ)) :=
    hMinpolyIdentity_5 ▸ linearIndependent_pow (s ^ p)
  have hcard : Fintype.card (Fin N) = Module.finrank F L := by rw [Fintype.card_fin, hfin]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = (s ^ p) ^ (i : ℕ) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have hRangeIdentity_16 : ∀ f : ℕ → K[X], ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) =
      ∑ i : Fin N, φ (f i) • (s ^ p) ^ (i : ℕ) := fun f => by
    rw [map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hMvPolynomialEqPointSubmodule : ι X = s := by
      change AdjoinRoot.mk SubringMvPolynomialCondition ((X : K[X][X]).map φ) = _
      rw [map_X, AdjoinRoot.mk_X]
    rw [map_mul, map_pow, hAlgebraMapDistinct_7, hMvPolynomialEqPointSubmodule, Algebra.smul_def, pow_mul]
  have hspanImpl : ∀ y : L, ∃ b : K[X], b ≠ 0 ∧ ∃ f : ℕ → K[X],
      algebraMap F L (φ b) * y = ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
    intro y
    obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors K[X]) fun i : Fin N => B.repr y i
    choose f hf using hint
    refine ⟨b, nonZeroDivisors.ne_zero hb, fun i => if h : i < N then f ⟨i, h⟩ else 0, ?_⟩
    rw [hRangeIdentity_16]
    conv_lhs => rw [← B.sum_repr y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [hf i, hB]
    simp only [Algebra.smul_def, map_mul, φ]
    ring
  refine ⟨fun u => ?_, fun f hf i hi => ?_, fun R' hR' => ?_⟩
  · obtain ⟨b, hb, f, hf⟩ := hspanImpl (ι u)
    exact ⟨b, hb, f, (hι _).1 (by rw [map_sub, map_mul, hAlgebraMapDistinct_7, hf, sub_self])⟩
  · rw [← hι, hRangeIdentity_16] at hf
    exact hφ ((Fintype.linearIndependent_iff.1 hli _ hf ⟨i, hi⟩).trans (map_zero φ).symm)
  · have hNeInProof : ι R' ≠ 0 := fun h => hR' ((hι _).1 h)
    obtain ⟨b, hb, f, hf⟩ := hspanImpl (ι R')⁻¹
    refine ⟨∑ i ∈ Finset.range N, C (f i) * X ^ (p * i), b, hb, (hι _).1 ?_⟩
    rw [map_sub, map_mul, hAlgebraMapDistinct_7, ← hf, mul_left_comm, mul_inv_cancel₀ hNeInProof, mul_one, sub_self]

theorem derivativeDivisibility {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ}
    {G b c : K[X][X]} {Δ : K[X]} (hA : OneLeTwoLeMonicAdjoinRootData p a N G b c Δ) (hp : 12 * a * N ^ 2
      < p) {R R' : K[X][X]} (hR' : ¬ G ∣ R') :
    ¬ G ∣ R' * derivativeSumMonomial G R - R * derivativeSumMonomial G R' - derivative G * explicitBoundsCurves_10 p
      * R' ^ 2 := by
  intro hdivImpl
  have hpp : p.Prime := Fact.out
  have inlInr : 0 < N := by have := hA.two_le; omega
  have hNLeP : N < p := by
    have : N ≤ 12 * a * N ^ 2 := by
      calc N = 1 * 1 * N := by ring
        _ ≤ 12 * a * (N * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hA.one_le) (Nat.le_mul_of_pos_left N inlInr)
        _ = 12 * a * N ^ 2 := by ring
    omega
  have hg : derivative G ≠ 0 := by
    intro h0
    have h1 := congrArg (coeff · (N - 1)) h0
    have hN1 : N - 1 + 1 = N := by omega
    simp only [coeff_derivative, coeff_zero, hN1] at h1
    rw [← Nat.cast_add_one, hN1, ← hA.natDegree_eq, hA.monic.coeff_natDegree, one_mul,
      hA.natDegree_eq, CharP.cast_eq_zero_iff K[X] p] at h1
    exact absurd (Nat.le_of_dvd inlInr h1) (by omega)
  have hFInProof : ¬ G ∣ derivative G := fun h => by
    have := natDegree_le_of_dvd h hg
    have := natDegree_derivative_lt (p := G) (by rw [hA.natDegree_eq]; omega)
    omega
  have inlInProof_58 : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hA.irreducible
  obtain ⟨hspanImpl, hind, hinv⟩ :=
    mulDistinct_19 p hA.monic hA.natDegree_eq hA.irreducible inlInr hg
  obtain ⟨S, n, hn, hSn⟩ := hinv R' hR'
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
  have hcast : ((k + 1 : ℕ) : K[X][X]) + 1 = 0 := by
    have h0 : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
    rw [hk] at h0; push_cast at h0 ⊢; linear_combination h0
  set u := R * R' ^ (p - 1) * S ^ p with hu
  have hdu : derivativeSumMonomial G u =
      S ^ p * R' ^ k * (R' * derivativeSumMonomial G R - R * derivativeSumMonomial G R') := by
    rw [hu, show p - 1 = k + 1 by omega, mulEqAdd_69, powEqZero_14 p,
      mulEqAdd_69, powIdentity_482]
    linear_combination (R * R' ^ k * derivativeSumMonomial G R' * S ^ p) * hcast
  have key1Impl : G ∣ derivativeSumMonomial G u - derivative G * explicitBoundsCurves_10 p * C n ^ p := by
    have e : derivativeSumMonomial G u - derivative G * explicitBoundsCurves_10 p * C n ^ p =
        S ^ p * R' ^ k * (R' * derivativeSumMonomial G R - R * derivativeSumMonomial G R' -
          derivative G * explicitBoundsCurves_10 p * R' ^ 2) +
          derivative G * explicitBoundsCurves_10 p * ((R' * S) ^ p - C n ^ p) := by
      rw [hdu, mul_pow, show R' ^ p = R' ^ k * R' ^ 2 by rw [hk, pow_add]]
      ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hdivImpl _)
      (dvd_mul_of_dvd_right (hSn.trans (sub_dvd_pow_sub_pow _ _ p)) _)
  obtain ⟨h, hh, f, hf⟩ := hspanImpl u
  let f' : ℕ → K[X] := fun i => h ^ (p - 1) * f i
  have key2Impl : G ∣ C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) := by
    have e : C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) =
        C (h ^ (p - 1)) * (C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
      have h1 : C (h ^ (p - 1)) * (C h * u) = C (h ^ p) * u := by
        rw [← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hpp.pos]
      rw [mul_sub, Finset.mul_sum, h1]
      refine congrArg (C (h ^ p) * u - ·) (Finset.sum_congr rfl fun i _ => ?_)
      simp only [f', map_mul]; ring
    rw [e]; exact dvd_mul_of_dvd_right hf _
  have hDistGtToNNReal_2 : G ∣ C (h ^ p) * derivativeSumMonomial G u -
      ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) := by
    have hAddIdentity_11 : derivativeSumMonomial G (C (h ^ p)) = 0 := by
      rw [map_pow]; exact powEqZero_14 p G _
    have := gDivisibility_5 key2Impl
    have hsum := map_sum (addMonoidHomMk_15 G) (fun i => C (f' i) * X ^ (p * i))
      (Finset.range N)
    have hsub := map_sub (addMonoidHomMk_15 G) (C (h ^ p) * u)
      (∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i))
    simp only [addMonoidHomMk_15, AddMonoidHom.mk'_apply] at hsum hsub
    rwa [hsub, mulEqAdd_69, hsum, hAddIdentity_11, zero_mul, zero_add,
      Finset.sum_congr rfl fun i _ => powEqDerivative_2 p G (f' i) i] at this
  have hEqOnSubscheme : G ∣ derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
      C (h ^ p * X ^ (p - 1) * n ^ p)) := by
    have e : derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p)) =
        C (h ^ p) * (derivativeSumMonomial G u - derivative G * explicitBoundsCurves_10 p * C n ^ p) -
          (C (h ^ p) * derivativeSumMonomial G u -
            ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i)) := by
      have hs : ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) =
          derivative G * ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [hs]
      simp only [explicitBoundsCurves_10, map_mul, map_pow]
      ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right key1Impl _) hDistGtToNNReal_2
  have isUnitNatDegreeEqZeroOfIsUnit := (inlInProof_58.dvd_or_dvd hEqOnSubscheme).resolve_left hFInProof
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let e : ℕ → K[X] := fun i =>
    if i = 0 then derivative (f' 0) - h ^ p * X ^ (p - 1) * n ^ p else derivative (f' i)
  have he : ∑ i ∈ Finset.range N, C (e i) * X ^ (p * i) =
      ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p) := by
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [e, ↓reduceIte, Nat.add_one_ne_zero, mul_zero, pow_zero, mul_one, map_sub]
    ring
  have h0 := hind e (he ▸ isUnitNatDegreeEqZeroOfIsUnit) 0 inlInr
  simp only [e, ↓reduceIte] at h0
  exact derivativeNePow p (mul_ne_zero hh hn) (f' 0)
    (by rw [mul_pow]; linear_combination h0)

end ExplicitBounds.CurvesImpl
