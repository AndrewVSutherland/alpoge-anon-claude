module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}

private theorem isWeightedHomogeneous_14 {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h

private theorem isWeightedHomogeneous_13 {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd

private theorem sumMemIsWeightedHomogeneous {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k)
    {n : ℕ} (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))
private theorem isWeightedHomogeneous_19 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) :
    (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))
private theorem isWeightedHomogeneous_18 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))
private theorem isWeightedHomogeneous_21 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)
private theorem isWeightedHomogeneous_17 {k' : Type*} [CommRing k'] (f : k →+* k')
    {φ : MvPolynomial (Fin 2) k} {n : ℕ} (h : φ.IsWeightedHomogeneous w n) :
    (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])
private theorem pderivIsWeightedHomogeneous_2 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
private theorem expandIsWeightedHomogeneous (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine sumMemIsWeightedHomogeneous _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]

end Weights
private theorem finsuppEqAdd_4 (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic.Roth.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, Arithmetic.Roth.wt]
private theorem isWeightedHomogeneous_10 (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (mvPolynomialInProof_232 p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    isWeightedHomogeneous_19 (expandIsWeightedHomogeneous p h) (by simpa using h.pow p)
  unfold mvPolynomialInProof_232
  exact sumMemIsWeightedHomogeneous _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))
private theorem isWeightedHomogeneousArithmetic (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (mvPolynomialInProof_15 a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (Arithmetic.Roth.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (Arithmetic.Roth.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [Arithmetic.Roth.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (Arithmetic.Roth.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (Arithmetic.Roth.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [Arithmetic.Roth.wt]
  rw [mvPolynomialInProof_15]
  exact isWeightedHomogeneous_19 h1 h2
private theorem addIdentity_726 (p a b : ℕ) (hb : 0 < b) :
    p • b + p * (a * b) = p • ((b - 1) • a) + p * (a + b) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [smul_eq_mul, Nat.add_sub_cancel]
  ring
private theorem addIdentity_1062 {a b m0 m1 n0 n1 : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (e : m0 * a + m1 * b = n0 * a + n1 * b) :
    m0 % b = n0 % b ∧ m1 + a * (m0 / b) = n1 + a * (n0 / b) := by
  have hmodImpl : m0 % b = n0 % b := by
    have h1 : a * m0 % b = a * n0 % b := by
      have : (m0 * a + m1 * b) % b = (n0 * a + n1 * b) % b := by rw [e]
      rwa [mul_comm m0, mul_comm n0, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at this
    exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hab) h1
  refine ⟨hmodImpl, Nat.eq_of_mul_eq_mul_left hb ?_⟩
  have h1 := Nat.mod_add_div m0 b
  have h2 := Nat.mod_add_div n0 b
  rw [← h1, ← h2, hmodImpl] at e
  nlinarith [e]
private theorem mvPolynomialIdentity_169 {R : Type*} [CommSemiring R] (m : Fin 2 →₀ ℕ) (c : R) :
    monomial m c = C c * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]
private theorem powDvdF_2 {K : Type*} [Field K] {a b N : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (z : Fin 2 → K) (h0 : z 0 ≠ 0) (h1 : z 1 ≠ 0) {f : MvPolynomial (Fin 2) K}
    (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) N) (hz : eval z f = 0) :
    C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a ∣ f := by
  set lam : K := z 0 ^ b / z 1 ^ a with hlam
  have hza : z 1 ^ a ≠ 0 := pow_ne_zero _ h1
  have hl : C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a =
      C (z 1 ^ a) * (X 0 ^ b - C lam * X 1 ^ a : MvPolynomial (Fin 2) K) := by
    rw [mul_sub, ← mul_assoc, ← C_mul, hlam, mul_div_cancel₀ _ hza]
  rw [hl, (IsUnit.map C (Ne.isUnit hza)).mul_left_dvd]
  set h' : MvPolynomial (Fin 2) K := X 0 ^ b - C lam * X 1 ^ a with hh'
  by_cases rEqZero : f = 0
  · rw [rEqZero]; exact dvd_zero _
  obtain ⟨m₀, hm₀⟩ : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => rEqZero (support_eq_empty.1 h)
  let T : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) K := fun m =>
    C (f.coeff m * lam ^ (m 0 / b)) * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b)))
  have hw : ∀ m ∈ f.support, m 0 * a + m 1 * b = m₀ 0 * a + m₀ 1 * b := fun m hm => by
    rw [← finsuppEqAdd_4, ← finsuppEqAdd_4, hf (mem_support_iff.1 hm), hf (mem_support_iff.1 hm₀)]
  have hstepImpl : ∀ m ∈ f.support, h' ∣ monomial m (f.coeff m) - T m := by
    intro m hm
    obtain ⟨e1, e2⟩ := addIdentity_1062 hb hab (hw m hm)
    have e : (X 0 ^ m 0 : MvPolynomial (Fin 2) K) = X 0 ^ (m 0 % b) * (X 0 ^ b) ^ (m 0 / b) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have key : monomial m (f.coeff m) - T m = C (f.coeff m) * X 0 ^ (m 0 % b) * X 1 ^ m 1 *
        ((X 0 ^ b) ^ (m 0 / b) - (C lam * X 1 ^ a) ^ (m 0 / b)) := by
      simp only [T, ← e1, ← e2]
      rw [mvPolynomialIdentity_169, e, map_mul, map_pow]
      ring
    rw [key]
    exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _
  set κ : K := ∑ m ∈ f.support, f.coeff m * lam ^ (m 0 / b)
  have hsum : h' ∣ f - C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) := by
    have hT : C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) = ∑ m ∈ f.support, T m := by
      simp only [T, κ, map_sum, Finset.sum_mul]
    rw [show f - C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) =
        ∑ m ∈ f.support, (monomial m (f.coeff m) - T m) by
      rw [hT, Finset.sum_sub_distrib, support_sum_monomial_coeff]]
    exact Finset.dvd_sum hstepImpl
  have houseInProof_9 : eval z h' = 0 := by
    simp only [hh', map_sub, map_mul, map_pow, eval_X, eval_C, hlam, div_mul_cancel₀ _ hza, sub_self]
  obtain ⟨t, ht⟩ := hsum
  have logHeightLeFinrank := congrArg (eval z) ht
  simp only [map_sub, map_mul, map_pow, hz, houseInProof_9, zero_mul, zero_sub, neg_eq_zero, eval_C, eval_X] at logHeightLeFinrank
  have hκ : κ = 0 := by
    rcases mul_eq_zero.1 logHeightLeFinrank with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 h0
      · exact absurd (pow_eq_zero_iff'.1 h).1 h1
  rw [hκ, C_0, zero_mul, sub_zero] at ht
  exact ⟨t, ht⟩
private theorem hDvdY {K : Type*} [Field K] {h y : MvPolynomial (Fin 2) K}
    (hX : ¬ X 0 ∣ h) : ∀ e : ℕ, h ∣ X 0 ^ e * y → h ∣ y
  | 0, hd => by simpa using hd
  | e + 1, ⟨t, ht⟩ => by
    have hp : Prime (X 0 : MvPolynomial (Fin 2) K) := by
      have hq := Polynomial.prime_X (R := MvPolynomial (Fin 1) K)
      rw [← finSuccEquiv_X_zero (R := K) (n := 1)] at hq
      exact (MulEquiv.prime_iff (finSuccEquiv K 1).toMulEquiv).mp hq
    have hRangeNotMem : X 0 ∣ h * t := ⟨X 0 ^ e * y, by rw [← ht]; ring⟩
    obtain ⟨t', rfl⟩ := (hp.dvd_or_dvd hRangeNotMem).resolve_left hX
    refine hDvdY hX e ⟨t', mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination ht

private theorem natDegreeEqRange {R : Type*} [CommRing R] [IsDomain R] (u v : R) (hu : u ≠ 0)
    (F : Polynomial R) (n : ℕ) (c : ℕ → R)
    (hF : F = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j) :
    u ^ F.natDegree * c 0 =
      ∑ k ∈ Finset.range (F.natDegree + 1), F.coeff k * (-v) ^ k * u ^ (F.natDegree - k) := by
  have hφ : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R (FractionRing R)
  set φ := algebraMap R (FractionRing R)
  have hu' : φ u ≠ 0 := (map_ne_zero_iff _ hφ).2 hu
  set t : FractionRing R := -(φ v) / φ u with htdef
  have ht : t * φ u = -(φ v) := div_mul_cancel₀ _ hu'
  have hom : Polynomial.eval₂ φ t (Polynomial.C u * Polynomial.X + Polynomial.C v) = 0 := by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [mul_comm, ht]; ring
  have h1 : Polynomial.eval₂ φ t F = φ (c 0) := by
    rw [hF, Polynomial.eval₂_finsetSum, Finset.sum_range_succ']
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow, hom]
  have h2 : Polynomial.eval₂ φ t F = ∑ k ∈ Finset.range (F.natDegree + 1), φ (F.coeff k) * t ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  apply hφ
  rw [map_mul, map_pow, ← h1, h2, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ F.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hpowImpl : φ u ^ F.natDegree = φ u ^ (F.natDegree - k) * φ u ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  simp only [map_mul, map_pow, map_neg]
  rw [hpowImpl, ← ht]
  ring

section isWeightedHomogeneous_56
variable {p : ℕ} [Fact p.Prime]

private theorem sumMemRange_24 {a b E N isUnitInProof : ℕ} {u v : intermediateFieldFrame p} {Q : submoduleBinaryPolynomial p} (hQ : CoeffIsWeightedHomogeneousCondition p a b E Q)
    (hu : u.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) isUnitInProof)
    (hvImpl : v.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (isUnitInProof + p * (a + b))) :
    (∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k)).IsWeightedHomogeneous
      (Arithmetic.Roth.wt a b) (E + N * isUnitInProof) := by
  refine sumMemIsWeightedHomogeneous _ _ fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  by_cases hE : p * (a + b) * k ≤ E
  swap
  · exact isWeightedHomogeneous_13 (by rw [(hQ k).2 (not_le.mp hE)]; simp) _
  refine isWeightedHomogeneous_14
    (((hQ k).1.mul ((isWeightedHomogeneous_18 hvImpl).pow k)).mul (hu.pow (N - k))) ?_
  simp only [smul_eq_mul]
  have h1 : k * isUnitInProof ≤ N * isUnitInProof := Nat.mul_le_mul_right isUnitInProof hkN
  zify [hE, hkN, h1]
  ring
private theorem isWeightedHomogeneousPderiv {w : Fin 2 → ℕ} (n : ℕ) :
    ∀ {φ : intermediateFieldFrame p} {e : ℕ}, φ.IsWeightedHomogeneous w e →
      ∃ e', ((⇑(pderiv 0 : Derivation (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p) (intermediateFieldFrame p)))^[n] φ).IsWeightedHomogeneous w e' := by
  induction n with
  | zero => exact fun h => ⟨_, h⟩
  | succ n ih =>
    intro φ e h
    rw [Function.iterate_succ_apply]
    exact ih (pderivIsWeightedHomogeneous_2 h 0)
private theorem hDvdPderiv (h : intermediateFieldFrame p) : ∀ (m : ℕ) (F : intermediateFieldFrame p),
    h ∣ (⇑(pderiv 0 : Derivation (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p) (intermediateFieldFrame p)))^[m] (h ^ m * F) -
      (m.factorial : intermediateFieldFrame p) * pderiv 0 h ^ m * F
  | 0, F => by simp
  | m + 1, F => by
    have key : pderiv 0 (h ^ (m + 1) * F) =
        h ^ m * (((m + 1 : ℕ) : intermediateFieldFrame p) * pderiv 0 h * F + h * pderiv 0 F) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      ring
    rw [Function.iterate_succ_apply, key]
    have ih := hDvdPderiv h m (((m + 1 : ℕ) : intermediateFieldFrame p) * pderiv 0 h * F + h * pderiv 0 F)
    have e : (⇑(pderiv 0 : Derivation (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p) (intermediateFieldFrame p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : intermediateFieldFrame p) * pderiv 0 h * F + h * pderiv 0 F)) -
        ((m + 1).factorial : intermediateFieldFrame p) * pderiv 0 h ^ (m + 1) * F =
        ((⇑(pderiv 0 : Derivation (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p) (intermediateFieldFrame p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : intermediateFieldFrame p) * pderiv 0 h * F + h * pderiv 0 F)) -
          (m.factorial : intermediateFieldFrame p) * pderiv 0 h ^ m * (((m + 1 : ℕ) : intermediateFieldFrame p) * pderiv 0 h * F + h * pderiv 0 F)) +
        h * ((m.factorial : intermediateFieldFrame p) * pderiv 0 h ^ m * pderiv 0 F) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [e]
    exact dvd_add ih (dvd_mul_right _ _)

private theorem polynomialIdentity_87 (b : ℕ) (f : intermediateFieldFrame p) : sumPolynomialInProof p b (Polynomial.C f) = Polynomial.C (pderiv 0 f) := by
  rw [sumPolynomialInProof, Polynomial.sum_C_index (by simp), Polynomial.derivative_C, mul_zero, sub_zero,
    Polynomial.monomial_zero_left]
private theorem polynomialIdentity_138 (b n : ℕ) (f : intermediateFieldFrame p) :
    (sumPolynomialInProof p b)^[n] (Polynomial.C f) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p) (intermediateFieldFrame p)))^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, polynomialIdentity_87, ih]
private theorem powIdentity_953 (isWeightedHomogeneous_35 : PrimeNatDegreeCondition) (b n : ℕ) (f g : submoduleBinaryPolynomial p) :
    (sumPolynomialInProof p b)^[n] (f + g) = (sumPolynomialInProof p b)^[n] f + (sumPolynomialInProof p b)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      (isWeightedHomogeneous_35 p 0 b 0 f g).2.2.2, ih]
private theorem polynomialIdentity_169 (isWeightedHomogeneous_35 : PrimeNatDegreeCondition) (b m : ℕ) (h r : intermediateFieldFrame p) (om : submoduleBinaryPolynomial p)
    (hom : sumPolynomialInProof p b om = Polynomial.C (h ^ (p - 1) * r)) (hm : m + 1 ≤ p) (f : submoduleBinaryPolynomial p)
    (hf : ∃ A B : submoduleBinaryPolynomial p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) :
    ∃ A B : submoduleBinaryPolynomial p, sumPolynomialInProof p b f = Polynomial.C (h ^ m) * A + om * B := by
  obtain ⟨A, B, rfl⟩ := hf
  have hmul : ∀ f g : submoduleBinaryPolynomial p, sumPolynomialInProof p b (f * g) = sumPolynomialInProof p b f * g + f * sumPolynomialInProof p b g :=
    fun f g => (isWeightedHomogeneous_35 p 0 b 0 f g).2.2.1
  have haddImpl : ∀ f g : submoduleBinaryPolynomial p, sumPolynomialInProof p b (f + g) = sumPolynomialInProof p b f + sumPolynomialInProof p b g :=
    fun f g => (isWeightedHomogeneous_35 p 0 b 0 f g).2.2.2
  obtain ⟨t, ht⟩ : ∃ t, p - 1 = m + t := ⟨p - 1 - m, by omega⟩
  refine ⟨Polynomial.C (((m + 1 : ℕ) : intermediateFieldFrame p) * pderiv 0 h) * A + Polynomial.C h * sumPolynomialInProof p b A +
      Polynomial.C (h ^ t * r) * B, sumPolynomialInProof p b B, ?_⟩
  rw [haddImpl, hmul, hmul, polynomialIdentity_87, hom, ht, Derivation.leibniz_pow]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_mul, map_pow, map_natCast, pow_add]
  ring
private theorem polynomialIdentity_208 (isWeightedHomogeneous_35 : PrimeNatDegreeCondition) (b : ℕ) (h r : intermediateFieldFrame p) (om : submoduleBinaryPolynomial p)
    (hom : sumPolynomialInProof p b om = Polynomial.C (h ^ (p - 1) * r)) (n : ℕ) :
    ∀ (m : ℕ), m + n ≤ p → ∀ f : submoduleBinaryPolynomial p, (∃ A B : submoduleBinaryPolynomial p, f = Polynomial.C (h ^ (m + n)) * A + om * B) →
      ∃ A B : submoduleBinaryPolynomial p, (sumPolynomialInProof p b)^[n] f = Polynomial.C (h ^ m) * A + om * B := by
  induction n with
  | zero => exact fun m _ f hf => hf
  | succ n ih =>
    intro m hmn f hf
    rw [Function.iterate_succ_apply]
    refine ih m (by omega) _ (polynomialIdentity_169 isWeightedHomogeneous_35 b (m + n) h r om hom (by omega) f ?_)
    rwa [show m + n + 1 = m + (n + 1) by omega]
private theorem valueEqZero_844 (ε : submoduleBinaryPolynomial p →+* intermediateFieldAlgebraicClosure p) (z : Fin 2 → intermediateFieldAlgebraicClosure p) (h : intermediateFieldFrame p) (om : submoduleBinaryPolynomial p)
    (polynomialInProof_120 : ∀ f, ε (Polynomial.C f) = eval z f) (hh : eval z h = 0) (hom : ε om = 0) (m : ℕ) (f : submoduleBinaryPolynomial p)
    (hf : ∃ A B : submoduleBinaryPolynomial p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) : ε f = 0 := by
  obtain ⟨A, B, rfl⟩ := hf
  rw [map_add, map_mul, map_mul, polynomialInProof_120, hom, map_pow, hh]
  simp
private theorem polynomialEqEval_23 (isWeightedHomogeneous_35 : PrimeNatDegreeCondition) (b : ℕ) (ε : submoduleBinaryPolynomial p →+* intermediateFieldAlgebraicClosure p) (z : Fin 2 → intermediateFieldAlgebraicClosure p)
    (polynomialInProof_120 : ∀ f, ε (Polynomial.C f) = eval z f) :
    ∀ (m : ℕ) (c : intermediateFieldFrame p) (Q : submoduleBinaryPolynomial p), (∀ j < m, ε ((sumPolynomialInProof p b)^[j] Q) = 0) →
      ε ((sumPolynomialInProof p b)^[m] (Polynomial.C c * Q)) = eval z c * ε ((sumPolynomialInProof p b)^[m] Q)
  | 0, c, Q, _ => by simp [polynomialInProof_120]
  | m + 1, c, Q, hQ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, (isWeightedHomogeneous_35 p 0 b 0 _ _).2.2.1, polynomialIdentity_87,
      powIdentity_953 isWeightedHomogeneous_35, map_add,
      polynomialEqEval_23 isWeightedHomogeneous_35 b ε z polynomialInProof_120 m _ Q (fun j hj => hQ j (by omega)),
      polynomialEqEval_23 isWeightedHomogeneous_35 b ε z polynomialInProof_120 m c (sumPolynomialInProof p b Q)
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact hQ (j + 1) (by omega)),
      hQ m (by omega), mul_zero, zero_add]

private theorem aevalEqEval_3 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (g : Fin 2 → A)
    (Ψ : MvPolynomial (Fin 2) ℤ) : f (aeval g Ψ) = aeval (fun i => f (g i)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
private theorem evalEqAeval_33 {B : Type*} [CommRing B] (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ((eval x Ψ : ℤ) : B) = aeval (fun i => (x i : B)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
private theorem wittVectorEqEval_8 (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) (j : ℕ) (hj : j < 2) :
    ev (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent (wittVector_2 p (intermediateFieldAlgebraicClosure p) x) ((wittVectorSubfield_4 p Ψ).coeff j) =
      ((eval x Ψ : ℤ) : WittVector p (intermediateFieldAlgebraicClosure p)).coeff j := by
  have h1 : ev (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent (wittVector_2 p (intermediateFieldAlgebraicClosure p) x) ((wittVectorSubfield_4 p Ψ).coeff j) =
      (WittVector.map (ev (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent (wittVector_2 p (intermediateFieldAlgebraicClosure p) x) : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent →+* intermediateFieldAlgebraicClosure p) (wittVectorSubfield_4 p Ψ)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  have h2 : WittVector.truncate 2
      (WittVector.map (ev (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent (wittVector_2 p (intermediateFieldAlgebraicClosure p) x) : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent →+* intermediateFieldAlgebraicClosure p) (wittVectorSubfield_4 p Ψ)) =
      WittVector.truncate 2 ((eval x Ψ : ℤ) : WittVector p (intermediateFieldAlgebraicClosure p)) := by
    rw [wittVectorSubfield_4, aevalEqEval_3, evalEqAeval_33, aevalEqEval_3, aevalEqEval_3]
    congr 2
    funext i
    exact wittVectorIdentity_2 (K := intermediateFieldAlgebraicClosure p) (dep := notAlgebraicIndependent) (wittVector_2 p (intermediateFieldAlgebraicClosure p) x) i
  rw [h1, ← WittVector.coeff_truncate _ (⟨j, hj⟩ : Fin 2), h2, WittVector.coeff_truncate]

end isWeightedHomogeneous_56

theorem charPCharPOfInjectiveAlgebraMap_5 (isWeightedHomogeneous_42 : PrimeEvalIdentityCondition) (isWeightedHomogeneous_43 : PrimeMvPolynomialCondition_26) (isWeightedHomogeneous_37 : PrimeMvPolynomialCondition_7) (isWeightedHomogeneous_35 : PrimeNatDegreeCondition) (isWeightedHomogeneous_40 : PrimeMvPolynomialCondition_22)
    (primeCondition_29 : PrimeCondition_21) : PrimeCoprimeCondition_6 := by
  intro p _ a b E i x Q ha hb hab hMulEqLtOfLeOfLt hx hQ hip hind hnot
  have : CharP (intermediateFieldAlgebraicClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (intermediateFieldAlgebraicClosure p)).injective p
  have hp : p.Prime := Fact.out
  have hValueEqZero_18 : (b : intermediateFieldAlgebraicClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (intermediateFieldAlgebraicClosure p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have hToNNRealEqBy_5 : ((x 0 : ℤ) : intermediateFieldAlgebraicClosure p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (intermediateFieldAlgebraicClosure p) p]
    exact fun h => hx (h.mul_right (x 1))
  have hIsWeightedHomogeneous : ((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (intermediateFieldAlgebraicClosure p) p]
    exact fun h => hx (h.mul_left (x 0))
  have hMvPolynomialIdentity_71 : castRingHomInProof p (mvPolynomialInProof_15 a b x) =
      C (((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : intermediateFieldAlgebraicClosure p) ^ b) * X 1 ^ a := by
    simp [castRingHomInProof, mvPolynomialInProof_15]
  have hpd : pderiv 0 (castRingHomInProof p (mvPolynomialInProof_15 a b x)) = C ((b : intermediateFieldAlgebraicClosure p) * ((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ^ a) * X 0 ^ (b - 1) := by
    rw [hMvPolynomialIdentity_71, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : intermediateFieldAlgebraicClosure p) * ((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ^ a ≠ 0 := mul_ne_zero hValueEqZero_18 (pow_ne_zero _ hIsWeightedHomogeneous)
  have hX : ¬ (X 0 : intermediateFieldFrame p) ∣ castRingHomInProof p (mvPolynomialInProof_15 a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → intermediateFieldAlgebraicClosure p)) he
    rw [hMvPolynomialIdentity_71] at h
    simp [zero_pow hb.ne', hToNNRealEqBy_5] at h
  obtain ⟨z, hz⟩ : ∃ z : Fin 2 → intermediateFieldAlgebraicClosure p, z = fun j => ((x j : ℤ) : intermediateFieldAlgebraicClosure p) := ⟨_, rfl⟩
  have hMvPolynomialEqPow : castRingHomInProof p (mvPolynomialInProof_15 a b x) = C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a := by
    rw [hMvPolynomialIdentity_71, hz]
  obtain ⟨ε, hε⟩ : ∃ ε : submoduleBinaryPolynomial p →+* intermediateFieldAlgebraicClosure p, ∀ f, evalIdentity_38 p a b x f = ε f :=
    ⟨(ev (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent (wittVector_2 p (intermediateFieldAlgebraicClosure p) x) : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent →+* intermediateFieldAlgebraicClosure p).comp (supIdentity p a b), fun _ => rfl⟩
  have polynomialInProof_120 : ∀ f, ε (Polynomial.C f) = eval z f := fun f => by
    rw [← hε, hz]; exact isWeightedHomogeneous_42 p a b x f
  have houseInProof_9 : eval z (castRingHomInProof p (mvPolynomialInProof_15 a b x)) = 0 := by
    rw [hMvPolynomialEqPow]; simp only [map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have hNormStrictBound := isWeightedHomogeneousArithmetic a b x
  have hEvalIdentity_59 : eval x (mvPolynomialInProof_15 a b x) = 0 := by
    simp only [mvPolynomialInProof_15, map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have hMvPolynomialIdentity_92 : ε (polynomialPderiv p b (mvPolynomialInProof_15 a b x)) = 0 := by
    rw [← hε]
    show ev (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent (wittVector_2 p (intermediateFieldAlgebraicClosure p) x) (supIdentity p a b (polynomialPderiv p b (mvPolynomialInProof_15 a b x))) = 0
    rw [(isWeightedHomogeneous_43 p a b (a * b) (mvPolynomialInProof_15 a b x) hNormStrictBound).1]
    simp only [map_sub, map_mul, map_pow]
    rw [wittVectorEqEval_8 x _ 1 (by norm_num), wittVectorEqEval_8 x _ 0 (by norm_num), hEvalIdentity_59]
    simp [hp.ne_zero]
  have hMvPolynomialEqPolynomial_2 : sumPolynomialInProof p b (polynomialPderiv p b (mvPolynomialInProof_15 a b x)) = Polynomial.C (castRingHomInProof p (mvPolynomialInProof_15 a b x) ^ (p - 1) *
      -(C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * pderiv 0 (castRingHomInProof p (mvPolynomialInProof_15 a b x)))) := by
    rw [(isWeightedHomogeneous_40 p a b 0 (mvPolynomialInProof_15 a b x)).1, ← map_neg]
    congr 1
    ring
  obtain ⟨s, w, n, c, hs, hrel, hdivImpl, heq⟩ := hind
  obtain ⟨g, hg⟩ := hdivImpl 0
  have hg' : c 0 = castRingHomInProof p (mvPolynomialInProof_15 a b x) ^ i * g := by simpa using hg
  have hsplit : Polynomial.C s * Q = Polynomial.C (castRingHomInProof p (mvPolynomialInProof_15 a b x) ^ i * g) +
      polynomialPderiv p b (mvPolynomialInProof_15 a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * polynomialPderiv p b (mvPolynomialInProof_15 a b x) ^ j := by
    rw [heq, Finset.sum_range_succ', hg', Finset.mul_sum, add_comm, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
  have heightLeFinrank : eval z s ≠ 0 := by
    intro h0
    have hdvd : castRingHomInProof p (mvPolynomialInProof_15 a b x) ∣ s := by
      rw [hMvPolynomialEqPow]
      exact powDvdF_2 hb hab z (by rw [hz]; exact hToNNRealEqBy_5) (by rw [hz]; exact hIsWeightedHomogeneous) hs h0
    have hu := (hrel hdvd dvd_rfl).map (eval z)
    rw [houseInProof_9] at hu
    exact not_isUnit_zero hu
  have hvan : ∀ m < i, ε ((sumPolynomialInProof p b)^[m] (Polynomial.C s * Q)) = 0 := by
    intro m hm
    obtain ⟨A, B', hAB⟩ := polynomialIdentity_208 isWeightedHomogeneous_35 b (castRingHomInProof p (mvPolynomialInProof_15 a b x)) _ _ hMvPolynomialEqPolynomial_2 m (i - m)
      (by omega) (Polynomial.C s * Q)
      ⟨Polynomial.C g, _, by rw [hsplit, show i - m + m = i by omega, map_mul]⟩
    refine valueEqZero_844 ε z _ _ polynomialInProof_120 houseInProof_9 hMvPolynomialIdentity_92 (i - m - 1) _ ⟨A, B', ?_⟩
    rw [hAB, show i - m - 1 + 1 = i - m by omega]
  have hlowImpl : ∀ m < i, ε ((sumPolynomialInProof p b)^[m] Q) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m hHdiff =>
      intro hm
      have h1 := polynomialEqEval_23 isWeightedHomogeneous_35 b ε z polynomialInProof_120 m s Q (fun j hj => hHdiff j hj (by omega))
      rw [hvan m hm] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left heightLeFinrank
  have hvalImpl : ε ((sumPolynomialInProof p b)^[i] (Polynomial.C s * Q)) =
      eval z ((i.factorial : intermediateFieldFrame p) * pderiv 0 (castRingHomInProof p (mvPolynomialInProof_15 a b x)) ^ i * g) := by
    rw [hsplit, powIdentity_953 isWeightedHomogeneous_35, map_add, polynomialIdentity_138, polynomialInProof_120]
    have hB0 : ε ((sumPolynomialInProof p b)^[i] (polynomialPderiv p b (mvPolynomialInProof_15 a b x) *
        ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * polynomialPderiv p b (mvPolynomialInProof_15 a b x) ^ j)) = 0 := by
      obtain ⟨A, B', hAB⟩ := polynomialIdentity_208 isWeightedHomogeneous_35 b (castRingHomInProof p (mvPolynomialInProof_15 a b x)) _ _ hMvPolynomialEqPolynomial_2 i
        (p - i - 1 + 1) (by omega)
        (polynomialPderiv p b (mvPolynomialInProof_15 a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * polynomialPderiv p b (mvPolynomialInProof_15 a b x) ^ j)
        ⟨0, _, by rw [mul_zero, zero_add]⟩
      exact valueEqZero_844 ε z _ _ polynomialInProof_120 houseInProof_9 hMvPolynomialIdentity_92 _ _ ⟨A, B', hAB⟩
    rw [hB0, add_zero]
    obtain ⟨t, ht⟩ := hDvdPderiv (castRingHomInProof p (mvPolynomialInProof_15 a b x)) i g
    rw [eq_add_of_sub_eq ht, map_add, map_mul, houseInProof_9, zero_mul, zero_add]
  have htop := polynomialEqEval_23 isWeightedHomogeneous_35 b ε z polynomialInProof_120 i s Q hlowImpl
  rw [hε]
  intro h0
  rw [h0, mul_zero, hvalImpl] at htop
  obtain ⟨u, hu⟩ : ∃ u : intermediateFieldFrame p, u = pderiv 0 (castRingHomInProof p (mvPolynomialInProof_15 a b x)) ^ p := ⟨_, rfl⟩
  obtain ⟨v, hvImpl⟩ : ∃ v : intermediateFieldFrame p, v = C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * castRingHomMvPolynomial p (mvPolynomialInProof_15 a b x) := ⟨_, rfl⟩
  have hMvPolynomialEqPolynomial_3 : polynomialPderiv p b (mvPolynomialInProof_15 a b x) = Polynomial.C u * Polynomial.X + Polynomial.C v := by
    rw [hu, hvImpl]; rfl
  have hu0 : u ≠ 0 := by
    rw [hu, hpd]
    exact pow_ne_zero _ (mul_ne_zero (fun h0 => hc (C_eq_zero.1 h0)) (pow_ne_zero _ (X_ne_zero _)))
  have huw : u.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (p • ((b - 1) • Arithmetic.Roth.wt a b 0)) := by
    rw [hu, hpd]
    exact (isWeightedHomogeneous_21
      ((isWeightedHomogeneous_X (intermediateFieldAlgebraicClosure p) (Arithmetic.Roth.wt a b) 0).pow (b - 1)) _).pow p
  have hvw : v.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) (p • ((b - 1) • Arithmetic.Roth.wt a b 0) + p * (a + b)) := by
    rw [hvImpl]
    refine isWeightedHomogeneous_14 ((isWeightedHomogeneous_21
      ((isWeightedHomogeneous_X (intermediateFieldAlgebraicClosure p) (Arithmetic.Roth.wt a b) 1).pow p) _).mul
      (isWeightedHomogeneous_17 _ (isWeightedHomogeneous_10 p hNormStrictBound))) ?_
    exact addIdentity_726 p a b hb
  obtain ⟨N, hN⟩ : ∃ N, N = (Polynomial.C s * Q).natDegree := ⟨_, rfl⟩
  have hexpImpl := natDegreeEqRange u v hu0 (Polynomial.C s * Q) n c (by rw [heq, hMvPolynomialEqPolynomial_3])
  rw [← hN] at hexpImpl
  have hG : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
      castRingHomInProof p (mvPolynomialInProof_15 a b x) ^ i * (u ^ N * g) := by
    have e1 : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
        ∑ k ∈ Finset.range (N + 1), (Polynomial.C s * Q).coeff k * (-v) ^ k * u ^ (N - k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_C_mul]; ring
    rw [e1, ← hexpImpl, hg']
    ring
  have submoduleInProof_679 := hs.mul (sumMemRange_24 (N := N) hQ huw hvw)
  rw [hG] at submoduleInProof_679
  obtain ⟨e', hContinuousIdentity⟩ := isWeightedHomogeneousPderiv i submoduleInProof_679
  obtain ⟨t, ht⟩ := hDvdPderiv (castRingHomInProof p (mvPolynomialInProof_15 a b x)) i (u ^ N * g)
  have hFMemDep : eval z ((⇑(pderiv 0 : Derivation (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p) (intermediateFieldFrame p)))^[i]
      (castRingHomInProof p (mvPolynomialInProof_15 a b x) ^ i * (u ^ N * g))) = 0 := by
    rw [eq_add_of_sub_eq ht, map_add, map_mul, houseInProof_9, zero_mul, zero_add,
      show (i.factorial : intermediateFieldFrame p) * pderiv 0 (castRingHomInProof p (mvPolynomialInProof_15 a b x)) ^ i * (u ^ N * g) =
        (i.factorial : intermediateFieldFrame p) * pderiv 0 (castRingHomInProof p (mvPolynomialInProof_15 a b x)) ^ i * g * u ^ N by ring,
      map_mul, htop, zero_mul]
  have hF : castRingHomInProof p (mvPolynomialInProof_15 a b x) ∣ (⇑(pderiv 0 : Derivation (intermediateFieldAlgebraicClosure p) (intermediateFieldFrame p) (intermediateFieldFrame p)))^[i]
      (castRingHomInProof p (mvPolynomialInProof_15 a b x) ^ i * (u ^ N * g)) := by
    rw [hMvPolynomialEqPow]
    rw [hMvPolynomialEqPow] at hFMemDep hContinuousIdentity
    exact powDvdF_2 hb hab z (by rw [hz]; exact hToNNRealEqBy_5) (by rw [hz]; exact hIsWeightedHomogeneous) hContinuousIdentity hFMemDep
  have hmainImpl : castRingHomInProof p (mvPolynomialInProof_15 a b x) ∣ (i.factorial : intermediateFieldFrame p) * pderiv 0 (castRingHomInProof p (mvPolynomialInProof_15 a b x)) ^ i * (u ^ N * g) := by
    have := dvd_sub hF ⟨t, ht⟩
    rwa [sub_sub_cancel] at this
  have hshapeImpl : (i.factorial : intermediateFieldFrame p) * pderiv 0 (castRingHomInProof p (mvPolynomialInProof_15 a b x)) ^ i * (u ^ N * g) =
      X 0 ^ ((b - 1) * (i + p * N)) *
        (C ((i.factorial : intermediateFieldAlgebraicClosure p) * ((b : intermediateFieldAlgebraicClosure p) * ((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ^ a) ^ (i + p * N)) * g) := by
    obtain ⟨k, hk⟩ : ∃ k, k = i + p * N := ⟨_, rfl⟩
    have e1 : pderiv 0 (castRingHomInProof p (mvPolynomialInProof_15 a b x)) ^ i * u ^ N =
        (C ((b : intermediateFieldAlgebraicClosure p) * ((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ^ a) * X 0 ^ (b - 1)) ^ k := by
      rw [hu, hpd, ← pow_mul, ← pow_add, hk]
    have e2 : (C ((b : intermediateFieldAlgebraicClosure p) * ((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ^ a) * X 0 ^ (b - 1) : intermediateFieldFrame p) ^ k =
        C (((b : intermediateFieldAlgebraicClosure p) * ((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ^ a) ^ k) * X 0 ^ ((b - 1) * k) := by
      rw [mul_pow, ← map_pow, ← pow_mul]
    rw [← hk, map_mul, map_natCast]
    calc (i.factorial : intermediateFieldFrame p) * pderiv 0 (castRingHomInProof p (mvPolynomialInProof_15 a b x)) ^ i * (u ^ N * g)
        = (i.factorial : intermediateFieldFrame p) * (pderiv 0 (castRingHomInProof p (mvPolynomialInProof_15 a b x)) ^ i * u ^ N) * g := by ring
      _ = (i.factorial : intermediateFieldFrame p) * (C (((b : intermediateFieldAlgebraicClosure p) * ((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ^ a) ^ k) * X 0 ^ ((b - 1) * k)) * g := by
        rw [e1, e2]
      _ = _ := by ring
  rw [hshapeImpl] at hmainImpl
  have hfac : (i.factorial : intermediateFieldAlgebraicClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (intermediateFieldAlgebraicClosure p) p, hp.dvd_factorial]
    omega
  have hSuccIdentity_4 : castRingHomInProof p (mvPolynomialInProof_15 a b x) ∣ g := by
    have h1 := hDvdY hX _ hmainImpl
    exact (IsUnit.dvd_mul_left ((Ne.isUnit (mul_ne_zero hfac (pow_ne_zero _ hc))).map C)).1 h1
  apply hnot
  refine ⟨s, w, n, c, hs, hrel, fun j => ?_, heq⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.mul_zero, Nat.sub_zero, pow_succ, hg']
    exact mul_dvd_mul_left _ hSuccIdentity_4
  · have hpj : p ≤ p * j := Nat.le_mul_of_pos_right p hj
    rw [show i + 1 - p * j = 0 by omega, pow_zero]
    exact one_dvd _

end Arithmetic.Roth.WittDerivationOperator
