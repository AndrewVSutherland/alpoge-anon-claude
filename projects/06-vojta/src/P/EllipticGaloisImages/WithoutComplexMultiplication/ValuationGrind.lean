module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.MulLeOfLeOneOfLeXRep

@[expose] public section

open Corollaries UpperHalfPlane Matrix Finset
open scoped MatrixGroups Classical

namespace LargeGaloisImage.I
open A
noncomputable section
variable {O : ValuationSubring ℂ} {p l : ℕ} [Fact p.Prime]

theorem le1Impl {x : ℂ} (h : x ∈ O) : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 h
theorem constantCoeffIff {x : ℂ} (h : O.valuation x ≤ 1) : x ∈ O := (O.valuation_le_one_iff _).1 h
theorem valuationEqOne_36 {n : ℕ} (n0 : n ≠ 0) (h : (n : ℂ)⁻¹ ∈ O) : O.valuation n = 1 :=
  le_antisymm (le1Impl (natCast_mem O n)) (by
    have := le1Impl h
    rwa [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using n0)] at this)
theorem sumEqSubmodule (h : (6 * p : ℂ)⁻¹ ∈ O) : O.valuation 2 = 1 ∧ O.valuation 3 = 1 ∧ O.valuation p = 1 :=
  ⟨valuationEqOne_36 (n := 2) (by simp) (matrixMulMemMem h).1, valuationEqOne_36 (n := 3) (by simp) (matrixMulMemMem h).2.1,
    valuationEqOne_36 (Fact.out : p.Prime).ne_zero (matrixMulMemMem h).2.2⟩
theorem oMembership_34 {P : frameInProof} (c : P.c₄ ∈ O) : P.c₆ ∈ O := zMemO (n := 2) (by simp) (by
  rw [← subEqPow, powIdentity_7]; exact sub_mem (pow_mem c 3) (natCast_mem O 1728))
theorem matrixMemO_4 (h : (6 * p : ℂ)⁻¹ ∈ O) {τ : ℍ} (c : modularFormDiscriminant τ ∈ O) {a : Fin 2 → ZMod p} (ha : a ≠ 0) : matrixInProof_32 p a τ ∈ O := by
  obtain ⟨P, rfl⟩ := existsFrame_2 τ
  have c := zMemO (n := 3) (by simp) (powIdentity_7 P ▸ c)
  rw [toCIdentity_2]
  exact mul_mem (mul_mem (mul_mem (mul_mem (natCast_mem O 12) (natCast_mem O p)) c) (oMembership_34 c)) (mvPolynomialInr h c ha)
theorem valuationEqOne_74 (h : (6 * p : ℂ)⁻¹ ∈ O) : O.valuation (12 * p) = 1 := by
  rw [show (12 * p : ℂ) = 2 * 2 * 3 * p by ring]; simp only [map_mul, sumEqSubmodule h, mul_one]

theorem valuationBound_125 (hl : l.Prime) (h : (6 * p : ℂ)⁻¹ ∈ O) {P : frameInProof} (ofNatCond : O.valuation P.c₄ = 1)
    (dvdRflAlg : O.valuation P.c₆ = 1) {τ : ℍ} (hj : modularFormDiscriminant τ ∈ O) {N : matrixZMod_2 p} (hN : N.det ≠ 0) {ε : O.ValueGroup} (e1 : ε < 1)
    (el : O.valuation l ≤ ε) (H : ∀ a, a ≠ 0 → O.valuation (matrixInProof_32 p (N *ᵥ a) τ - matrixInProof_32 p a P.τ ^ l) ≤ ε) :
    O.valuation (modularFormDiscriminant τ - modularFormDiscriminant P.τ ^ l) ≤ ε := by
  let I : Ideal O := { carrier := {x | O.valuation x ≤ ε}
                       zero_mem' := by simp
                       add_mem' := fun a b => Valuation.map_add_le O.valuation a b
                       smul_mem' := fun c x b => (map_mul _ _ _).trans_le (mul_le_of_le_one_of_le (le1Impl c.2) b) }
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 ((Ideal.ne_top_iff_one I).2 fun z =>
    e1.not_ge ((map_one O.valuation).ge.trans z))
  have := Fact.mk hl
  have : CharP (O ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).2 (Ideal.Quotient.eq_zero_iff_mem.2 el)
  have fromBlocksInProof_2 : modularFormDiscriminant P.τ ∈ O := powIdentity_7 P ▸ pow_mem (constantCoeffIff ofNatCond.le) 3
  have nz : ∀ {a}, a ≠ 0 → N *ᵥ a ≠ 0 := fun h z => h (eq_zero_of_mulVec_eq_zero hN z)
  let f := (frobenius (O ⧸ I) l).comp (Ideal.Quotient.mk I)
  have k : ∀ {a} (ha : a ≠ 0), Ideal.Quotient.mk I ⟨_, matrixMemO_4 h hj (nz ha)⟩ = f ⟨_, matrixMemO_4 h fromBlocksInProof_2 ha⟩ := fun ha =>
    Ideal.Quotient.eq.2 (H _ ha)
  have r : ∀ {a b} (h1 : a ≠ 0) (h2 : b ≠ 0) (h3 : a + b ≠ 0) (h4 : a - b ≠ 0), subalgebraInProof_9 p (f ⟨_, fromBlocksInProof_2⟩) (f ⟨_, matrixMemO_4 h fromBlocksInProof_2 h1⟩)
      (f ⟨_, matrixMemO_4 h fromBlocksInProof_2 h2⟩) (f ⟨_, matrixMemO_4 h fromBlocksInProof_2 h3⟩) (f ⟨_, matrixMemO_4 h fromBlocksInProof_2 h4⟩) ∧ subalgebraInProof_9 p (Ideal.Quotient.mk I ⟨_, hj⟩)
      (f ⟨_, matrixMemO_4 h fromBlocksInProof_2 h1⟩) (f ⟨_, matrixMemO_4 h fromBlocksInProof_2 h2⟩) (f ⟨_, matrixMemO_4 h fromBlocksInProof_2 h3⟩) (f ⟨_, matrixMemO_4 h fromBlocksInProof_2 h4⟩) := by
    intro a b h1 h2 h3 h4
    refine ⟨subalgebraInProof_9.map f (Subtype.ext (pderivGt _ h1 h2 h3 h4)), ?_⟩
    rw [← k h1, ← k h2, ← k h3, ← k h4]
    have := pderivGt τ (nz h1) (nz h2) (mulVec_add N a b ▸ nz h3) (mulVec_sub N a b ▸ nz h4)
    rw [← mulVec_add, ← mulVec_sub] at this
    exact subalgebraInProof_9.map _ (Subtype.ext this)
  have n : ∀ {a : Fin 2 → ZMod p} (i), a i ≠ 0 → a ≠ 0 := fun i h z => h (congrFun z i)
  have r1 := r (a := ![1, 0]) (b := ![0, 1]) (n 0 (by simp)) (n 1 (by simp)) (n 0 (by simp)) (n 0 (by simp))
  have r2 := r (a := ![1, 0]) (b := ![1, 1]) (n 0 (by simp)) (n 1 (by simp)) (n 1 (by simp)) (n 1 (by simp))
  refine Ideal.Quotient.eq.1 (jIdentity_2 r1.1 r1.2 r2.1 r2.2 ?_).symm
  have s := subNotMemNonunits h (constantCoeffIff ofNatCond.le) (a := ![0, 1]) (b := ![1, 1]) (n 1 (by simp)) (n 1 (by simp))
    (fun z => by simpa using congrFun z 0) fun z => by simpa using congrFun z 0
  rw [ValuationSubring.mem_nonunits_iff, not_lt] at s
  have s := le_antisymm (le1Impl (sub_mem (mvPolynomialInr h (constantCoeffIff ofNatCond.le) (n 1 (by simp))) (mvPolynomialInr h (constantCoeffIff ofNatCond.le) (n 1 (by simp))))) s
  have u : IsUnit ((6 * p) ^ 3 * (⟨_, matrixMemO_4 h fromBlocksInProof_2 (n (a := ![0, 1]) 1 (by simp))⟩ -
      ⟨_, matrixMemO_4 h fromBlocksInProof_2 (n (a := ![1, 1]) 1 (by simp))⟩) * (⟨_, fromBlocksInProof_2⟩ * (⟨_, fromBlocksInProof_2⟩ - 1728)) : O) := by
    rw [ValuationSubring.valuation_eq_one_iff]
    change O.valuation ((6 * p) ^ 3 * (matrixInProof_32 p _ _ - matrixInProof_32 p _ _) * (modularFormDiscriminant _ * (modularFormDiscriminant _ - 1728))) = 1
    rw [subEqPow, powIdentity_7, toCIdentity_2, toCIdentity_2, ← mul_sub, show (6 : ℂ) = 2 * 3 by norm_num, show (12 : ℂ) = 2 * 2 * 3 by norm_num]
    simp only [map_mul, map_pow, sumEqSubmodule h, ofNatCond, dvdRflAlg, s, mul_one, one_pow]
  simpa only [map_mul, map_sub, map_pow, map_ofNat, map_natCast] using u.map f

theorem algebraMapMemNonunits {n : ℕ} (n0 : 0 < n) {c t : ℂ} (h : O.valuation (t - c ^ n) < 1) :
    ∃ a, a ^ n = t ∧ O.valuation (a - c) < 1 := by
  by_contra! k
  have e := (IsAlgClosed.splits (Polynomial.X ^ n - Polynomial.C t)).eval_eq_prod_roots c
  rw [Polynomial.leadingCoeff_X_pow_sub_C n0, one_mul] at e
  rw [Valuation.map_sub_swap, show c ^ n - t = _ by simpa using e, map_multiset_prod, Multiset.map_map] at h
  refine h.not_ge (Multiset.one_le_prod_of_one_le fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  exact (k a ((Polynomial.mem_nthRoots n0).1 ha)).trans_eq (Valuation.map_sub_swap _ _ _)

theorem fieldIdentity {τ : ℍ} {a b : ℂ} (a0 : a ≠ 0) (b0Impl : b ≠ 0) (ha : a ^ 3 = modularFormDiscriminant τ) (hb : b ^ 2 = modularFormDiscriminant τ - 1728) :
    ∃ Q : frameInProof, Q.τ = τ ∧ Q.c₄ = a ∧ Q.c₆ = b := by
  obtain ⟨P, rfl⟩ := existsFrame_2 τ
  rw [subEqPow] at hb
  rw [powIdentity_7] at ha
  have u := valueNeZero_26 P
  have e4 : periodPair_6 P.τ = P.c₄ * P.u ^ 2 := by simp only [frameInProof.c₄]; field_simp
  have e6 : periodPair_8 P.τ = P.c₆ * P.u ^ 3 := by simp only [frameInProof.c₆]; field_simp
  have powBoundInProof_3 : P.c₄ ≠ 0 := fun z => a0 (by simpa [z] using ha)
  have mulLePow_4 : P.c₆ ≠ 0 := fun z => b0Impl (by simpa [z] using hb)
  refine ⟨⟨P.τ, P.u * (P.c₆ * a / (b * P.c₄)), ?_⟩, rfl, ?_, ?_⟩
  · rw [← P.metricStrictBound]; field_simp; grind
  · rw [frameInProof.c₄, e4]; field_simp; grind
  · rw [frameInProof.c₆, e6]; field_simp; grind

theorem valuationEqOne_52 {a c : ℂ} (hc : O.valuation c = 1) (h : O.valuation (a - c) < 1) : O.valuation a = 1 := by
  rw [← hc, ← sub_add_cancel a c]; exact Valuation.map_add_eq_of_lt_right _ (hc ▸ h)
theorem valuationLtOne_33 {a b c d : ℂ} (ha : O.valuation a ≤ 1) (hd : O.valuation d ≤ 1) (h : O.valuation (a - c) < 1)
    (k : O.valuation (b - d) < 1) : O.valuation (a * b - c * d) < 1 := by
  rw [show a * b - c * d = a * (b - d) + d * (a - c) by ring]
  exact Valuation.map_add_lt _ (by rw [map_mul]; exact (mul_le_of_le_one_left' ha).trans_lt k)
    (by rw [map_mul]; exact (mul_le_of_le_one_left' hd).trans_lt h)

theorem valuationIdentity_55 (h : (6 * p : ℂ)⁻¹ ∈ O) {P : frameInProof} (ofNatCond : O.valuation P.c₄ = 1) (dvdRflAlg : O.valuation P.c₆ = 1) {τ : ℍ}
    (hj : O.valuation (modularFormDiscriminant τ - modularFormDiscriminant P.τ) < 1) : ∃ Q : frameInProof, Q.τ = τ ∧
      O.valuation (Q.c₄ - P.c₄) = O.valuation (modularFormDiscriminant τ - modularFormDiscriminant P.τ) ∧
      O.valuation (Q.c₆ - P.c₆) = O.valuation (modularFormDiscriminant τ - modularFormDiscriminant P.τ) := by
  obtain ⟨a, ha, sumLeMul⟩ := algebraMapMemNonunits (n := 3) (by simp) (powIdentity_7 P ▸ hj)
  obtain ⟨b, hb, nb⟩ := algebraMapMemNonunits (O := O) (n := 2) (c := P.c₆) (t := modularFormDiscriminant τ - 1728) (by simp) (by
    rwa [← subEqPow, sub_sub_sub_cancel_right])
  have arithmeticActionDistBound := valuationEqOne_52 ofNatCond sumLeMul
  have ub := valuationEqOne_52 dvdRflAlg nb
  obtain ⟨Q, e, rfl, rfl⟩ := fieldIdentity (fun z => by simp [z] at arithmeticActionDistBound) (fun z => by simp [z] at ub) ha hb
  refine ⟨Q, e, ?_, ?_⟩
  · rw [← ha, powIdentity_7, show Q.c₄ ^ 3 - P.c₄ ^ 3 = (Q.c₄ - P.c₄) * (Q.c₄ ^ 2 + Q.c₄ * P.c₄ + P.c₄ ^ 2) by ring, map_mul,
      valuationEqOne_52 (a := _ + _) (c := 3 * P.c₄ ^ 2) (by simp only [map_mul, map_pow, sumEqSubmodule h, ofNatCond, one_pow, mul_one]), mul_one]
    rw [show Q.c₄ ^ 2 + Q.c₄ * P.c₄ + P.c₄ ^ 2 - 3 * P.c₄ ^ 2 = (Q.c₄ + P.c₄ + P.c₄) * (Q.c₄ - P.c₄) by ring, map_mul]
    exact (mul_le_of_le_one_left' (Valuation.map_add_le _ (Valuation.map_add_le _ arithmeticActionDistBound.le ofNatCond.le) ofNatCond.le)).trans_lt sumLeMul
  · rw [← sub_sub_sub_cancel_right _ _ (1728 : ℂ) |>.trans (rfl : modularFormDiscriminant τ - modularFormDiscriminant P.τ = _), ← hb, subEqPow, sq_sub_sq, map_mul,
      valuationEqOne_52 (a := _ + _) (c := 2 * P.c₆) (by simp only [map_mul, sumEqSubmodule h, dvdRflAlg, mul_one]), one_mul]
    rwa [two_mul, add_sub_add_right_eq_sub]

theorem detLog (Φ : polynomialInProof_2) (hl : l.Prime) (h6Impl : ¬l ∣ 6 * p) (polynomialMvPolynomial_3 : O.valuation l < 1) (h : (6 * p : ℂ)⁻¹ ∈ O)
    {P P' : frameInProof} (ofNatCond : O.valuation P.c₄ = 1) (dvdRflAlg : O.valuation P.c₆ = 1) (hValuationEqOne_5 : O.valuation P'.c₄ = 1)
    (hValuationEqOne_7 : O.valuation P'.c₆ = 1) {M : matrixZMod_2 p} (hM : M.det = l)
    (hx : ∀ a, a ≠ 0 → O.valuation (matrixInProof_32 p (M *ᵥ a) P'.τ - matrixInProof_32 p a P.τ ^ l) < 1)
    (hj : O.valuation (modularFormDiscriminant P'.τ - modularFormDiscriminant P.τ ^ l) ≤ O.valuation l) :
    ∃ S : Finset (Option (Fin l)), ∏ B ∈ S, O.valuation (modularFormDiscriminant (ofComplexInProof l B P.τ) - modularFormDiscriminant P'.τ) ≤ O.valuation l ∧
      ∀ B ∈ S, O.valuation (modularFormDiscriminant (ofComplexInProof l B P.τ) - modularFormDiscriminant P'.τ) < 1 ∧ ∃ (Q : frameInProof) (X : subringInProof_33), NullCondition X P.τ Q.τ ∧
        X.det = l ∧ polynomialIdentity p X = M ∧ modularFormDiscriminant Q.τ = modularFormDiscriminant (ofComplexInProof l B P.τ) ∧
        O.valuation (Q.c₄ - P'.c₄) = O.valuation (modularFormDiscriminant Q.τ - modularFormDiscriminant P'.τ) ∧
        O.valuation (Q.c₆ - P'.c₆) = O.valuation (modularFormDiscriminant Q.τ - modularFormDiscriminant P'.τ) ∧
        ∀ a, a ≠ 0 → O.valuation (Q.x p a - P'.x p a) < 1 ∧ ∃ b, b ≠ 0 ∧ matrixInProof_32 p a Q.τ = matrixInProof_32 p b (ofComplexInProof l B P.τ) := by
  have fromBlocksInProof_2 : modularFormDiscriminant P.τ ∈ O := powIdentity_7 P ▸ pow_mem (constantCoeffIff ofNatCond.le) 3
  have analyticAtInProof : (l : ZMod p) ≠ 0 := fun z => h6Impl (((Nat.prime_dvd_prime_iff_eq Fact.out hl).1
    ((ZMod.natCast_eq_zero_iff _ _).1 z)) ▸ dvd_mul_left _ _)
  have dBImpl : ∀ B, (polynomialIdentity p (matrixInProof_134 l B)).det = l := fun B => by rw [H.polynomialIdentityEqDet, (nullConditionEqL hl.pos B P.τ).2]; simp
  have nz : ∀ {N : matrixZMod_2 p} {a}, N.det = l → a ≠ 0 → N *ᵥ a ≠ 0 := fun e h z =>
    h (eq_zero_of_mulVec_eq_zero (e ▸ analyticAtInProof) z)
  have mvPolynomialCodRestrict := ofComplexMemO Φ hl fromBlocksInProof_2
  obtain ⟨u, hu, g⟩ := specIdentity (O := O) (fun B a => matrixInProof_32 p a P.τ ^ l - matrixInProof_32 p (polynomialIdentity p (matrixInProof_134 l B) *ᵥ a) (ofComplexInProof l B P.τ))
    (univ.filter (· ≠ 0))
  have k := le1Impl (mvPolynomialMemO_2 hl h6Impl (constantCoeffIff ofNatCond.le) (fun o => o.elim (∑ a ∈ univ.filter (· ≠ 0), u a * matrixInProof_32 p a P.τ ^ l) u) (by
    rintro (_ | a)
    exacts [sum_mem fun a ha => mul_mem (hu a) (pow_mem (matrixMemO_4 h fromBlocksInProof_2 (mem_filter.1 ha).2) _), hu a]))
  rw [map_div₀, div_le_one₀ (by simpa [zero_lt_iff] using hl.ne_zero)] at k
  obtain ⟨δ, hδ⟩ : ∃ δ : Option (Fin l) → O.ValueGroup, ∀ B, δ B = O.valuation (∑ a ∈ univ.filter (· ≠ 0),
    u a * (matrixInProof_32 p a P.τ ^ l - matrixInProof_32 p (polynomialIdentity p (matrixInProof_134 l B) *ᵥ a) (ofComplexInProof l B P.τ))) := ⟨_, fun _ => rfl⟩
  have k' : ∏ B, δ B ≤ O.valuation l := by
    refine le_of_eq_of_le ?_ k
    simp only [hδ, ← map_prod, mvPolynomialZMod_2, map_sub, map_mul, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C, map_pow,
      MvPolynomial.eval_prod, Option.elim, mul_sub, sum_sub_distrib, matrixInProof_32, sub_self, zero_mul, sub_zero]
  simp only [← hδ] at g
  have g' : ∀ B a, a ≠ 0 → O.valuation (matrixInProof_32 p (polynomialIdentity p (matrixInProof_134 l B) *ᵥ a) (ofComplexInProof l B P.τ) - matrixInProof_32 p a P.τ ^ l) ≤ δ B :=
    fun B a ha => (Valuation.map_sub_swap _ _ _).trans_le (g B a (mem_filter.2 ⟨mem_univ _, ha⟩))
  have t : ∀ B, δ B < 1 → O.valuation (modularFormDiscriminant (ofComplexInProof l B P.τ) - modularFormDiscriminant P'.τ) ≤ max (δ B) (O.valuation l) := fun B b => by
    rw [← sub_sub_sub_cancel_right _ _ (modularFormDiscriminant P.τ ^ l)]
    exact Valuation.map_sub_le _ (valuationBound_125 hl h ofNatCond dvdRflAlg (mvPolynomialCodRestrict B) (dBImpl B ▸ analyticAtInProof) (max_lt b polynomialMvPolynomial_3) (le_max_right _ _)
      fun a ha => (g' B a ha).trans (le_max_left _ _)) (hj.trans (le_max_right _ _))
  obtain ⟨S, s1, s2⟩ : ∃ S : Finset (Option (Fin l)), ∏ B ∈ S, max (δ B) (O.valuation l) ≤ O.valuation l ∧
      ∀ B ∈ S, δ B < 1 := by
    by_cases c : ∃ B, δ B ≤ O.valuation l
    · obtain ⟨B, b⟩ := c
      exact ⟨{B}, by simpa using b, by simpa using b.trans_lt polynomialMvPolynomial_3⟩
    · push Not at c
      refine ⟨univ.filter (δ · < 1), le_trans ?_ k', fun B b => (mem_filter.1 b).2⟩
      simp only [fun B => max_eq_left (c B).le]
      exact prod_le_prod_of_subset_of_one_le (subset_univ _) fun B _ b => by simpa using b
  refine ⟨S, (prod_le_prod fun B b => t B (s2 B b)).trans s1, fun B b => ?_⟩
  have t1 := (t B (s2 B b)).trans_lt (max_lt (s2 B b) polynomialMvPolynomial_3)
  have valuationEqOne_8 : IsUnit (polynomialIdentity p (matrixInProof_134 l B)).det := (dBImpl B ▸ analyticAtInProof).isUnit
  obtain ⟨γ, hγ⟩ := GenElimCondition.zModEqM (Fact.out : p.Prime).pos (M := M * (polynomialIdentity p (matrixInProof_134 l B))⁻¹) (by
    rw [det_mul, hM, ← dBImpl B, ← det_mul, mul_nonsing_inv _ valuationEqOne_8, det_one])
  have mulBoundInProof_3 : polynomialIdentity p γ.1 * polynomialIdentity p (matrixInProof_134 l B) = M := by rw [polynomialIdentity, hγ, nonsing_inv_mul_cancel_right _ _ valuationEqOne_8]
  have argInProof := ((cardCondition_2.1.2 (ofComplexInProof l B P.τ) _).2 ⟨γ, rfl⟩).symm
  obtain ⟨Q, e, q4Impl, q6⟩ := valuationIdentity_55 h hValuationEqOne_5 hValuationEqOne_7 (argInProof ▸ t1)
  refine ⟨t1, Q, γ.1 * matrixInProof_134 l B, e ▸ H.nullCondition_3 (H.nullCondition_4 γ _) (nullConditionEqL hl.pos B _).1,
    by rw [det_mul, γ.2, (nullConditionEqL hl.pos B P.τ).2, one_mul], (H.polynomialIdentityIdentity _ _ _).trans mulBoundInProof_3, e ▸ argInProof, e ▸ q4Impl, e ▸ q6,
    fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det M).2 (hM ▸ analyticAtInProof).isUnit) a
  have a0 : a ≠ 0 := fun z => ha (by rw [z, mulVec_zero])
  have ex : matrixInProof_32 p (M *ᵥ a) Q.τ = matrixInProof_32 p (polynomialIdentity p (matrixInProof_134 l B) *ᵥ a) (ofComplexInProof l B P.τ) := by
    rw [matrixInProof_32, matrixInProof_32, e, ← mulBoundInProof_3, ← mulVec_mulVec, cardCondition_4.2.1]
  refine ⟨?_, _, nz (dBImpl B) a0, ex⟩
  rw [argInProof] at q4Impl q6
  have n := Valuation.map_sub_lt _ ((g' B a a0).trans_lt (s2 B b)) (hx a a0)
  have u4 := valuationEqOne_52 hValuationEqOne_5 (q4Impl ▸ t1)
  have hSupportEqSumLeCardNsmul := valuationEqOne_52 hValuationEqOne_7 (q6 ▸ t1)
  have n' := Valuation.map_sub_lt _ n (show O.valuation (12 * p * P'.x p (M *ᵥ a) * (Q.c₄ * Q.c₆ - P'.c₄ * P'.c₆)) < 1 by
    rw [map_mul, map_mul, valuationEqOne_74 h, one_mul]
    exact (mul_le_of_le_one_left' (le1Impl (mvPolynomialInr h (constantCoeffIff hValuationEqOne_5.le) ha))).trans_lt (valuationLtOne_33 u4.le hValuationEqOne_7.le (q4Impl ▸ t1) (q6 ▸ t1)))
  rw [← ex, toCIdentity_2 Q, toCIdentity_2 P'] at n'
  refine lt_of_eq_of_lt ?_ n'
  rw [← one_mul (O.valuation (_ - _)), ← show O.valuation (12 * p * Q.c₄ * Q.c₆) = 1 by
    rw [map_mul, map_mul, valuationEqOne_74 h, u4, hSupportEqSumLeCardNsmul, one_mul, one_mul], ← map_mul]
  congr 1; ring

end
end LargeGaloisImage.I
