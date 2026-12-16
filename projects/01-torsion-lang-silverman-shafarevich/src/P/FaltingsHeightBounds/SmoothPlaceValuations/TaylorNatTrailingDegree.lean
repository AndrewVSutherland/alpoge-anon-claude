module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.SmoothPlaceValuations.UnitIsUnitPosEuclideanDomainData
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual Polynomial IntermediateField
open scoped NNReal

namespace RingAutAlgebraicNumbersCondition

theorem submoduleLeOne (s : FieldPointAbsoluteValueStrictData) (N : ℕ) : s.v N ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast
    exact (s.v.map_add _ _).trans (max_le ih (by simp))

theorem powEqOne_71 (s : FieldPointAbsoluteValueStrictData) {n : ℕ} (hn : 0 < n) : s.v ((s.p ^ n - 1 : ℕ) : AlgebraicClosureCarrier) = 1 := by
  refine le_antisymm (submoduleLeOne s _) (not_lt.1 fun hlt => ?_)
  have hp1 : 1 ≤ s.p ^ n := Nat.one_le_pow _ _ s.prime.pos
  have hpn : s.v ((s.p ^ n : ℕ) : AlgebraicClosureCarrier) < 1 := by
    push_cast
    rw [map_pow]
    exact pow_lt_one₀ zero_le s.lt hn.ne'
  have h1 : (1 : AlgebraicClosureCarrier) = ((s.p ^ n : ℕ) : AlgebraicClosureCarrier) - ((s.p ^ n - 1 : ℕ) : AlgebraicClosureCarrier) := by
    rw [Nat.cast_sub hp1]
    ring
  have h2 := s.v.map_sub ((s.p ^ n : ℕ) : AlgebraicClosureCarrier) ((s.p ^ n - 1 : ℕ) : AlgebraicClosureCarrier)
  rw [← h1, map_one] at h2
  exact lt_irrefl _ (h2.trans_lt (max_lt hpn hlt))

def memISupOfDirected (s : FieldPointAbsoluteValueStrictData) : Set AlgebraicClosureCarrier := {d | ∃ n : ℕ, 0 < n ∧ d ^ s.p ^ n = d}

theorem subfieldClosure_12 (hF : DualDualConeConditionFreeRingData) (s : FieldPointAbsoluteValueStrictData) : ArithmeticAbelianHeightsCondition_11 s (Subfield.closure (memISupOfDirected s)) := by
  intro c hc
  obtain ⟨n, hn, hlt⟩ := (hF.dualInProof_19 s).2.1 c hc
  have hq : 1 < s.p ^ n := Nat.one_lt_pow hn.ne' s.prime.one_lt
  set P : AlgebraicClosureCarrier[X] := X ^ s.p ^ n - X with hP
  have hSubringGtMvPolynomial : P.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hq
  have heval : c ^ s.p ^ n - c = (P.roots.map fun d => c - d).prod := by
    have h := (IsAlgClosed.splits P).eval_eq_prod_roots c
    rw [hSubringGtMvPolynomial.leadingCoeff, one_mul] at h
    simpa [hP] using h
  by_contra hallImpl
  push_neg at hallImpl
  have hgeImpl : ∀ d ∈ P.roots, 1 ≤ s.v (c - d) := fun d hd => hallImpl d (Subfield.subset_closure ⟨n, hn, by
      have h := (mem_roots hSubringGtMvPolynomial.ne_zero).1 hd
      simpa [hP, sub_eq_zero] using h⟩)
  have h1 : 1 ≤ s.v (c ^ s.p ^ n - c) := by
    rw [heval, map_multiset_prod, Multiset.map_map]
    refine Multiset.one_le_prod_of_one_le fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hx
    exact hgeImpl d hd
  exact absurd hlt (not_lt.2 h1)

theorem powIdentity_459 {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {s : FieldPointAbsoluteValueStrictData} {v : Valuation F ℝ≥0} {K : Subfield F}
    {π : AlgebraicClosureCarrier} (hvImpl : ∀ c, v (algebraMap AlgebraicClosureCarrier F c) = s.v c) (hK : CharZeroCondition_2 s v K π) {N : ℕ} (hN : 0 < N)
    (hN1 : s.v (N : AlgebraicClosureCarrier) = 1) {y : F} (hy : y ^ N = 1) :
    ∀ x ∈ (adjoin K {y}).toSubfield, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n := by
  obtain ⟨hK0Membership, hValueNeZero, primrecSuccPolynomial, hdisc⟩ := hK
  have hvy : v y = 1 := by
    have h : v y ^ N = 1 := by rw [← map_pow, hy, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le hN.ne').1 h
  have hr0 : 0 < s.v π := (Valuation.pos_iff _).2 hValueNeZero
  have key : ∀ r : K[X], aeval y r ≠ 0 → ∃ n : ℤ, v (aeval y r) = s.v π ^ n := by
    intro r hr
    have hf : aeval y (X ^ N - 1 : F[X]) = 0 := by simp [hy]
    have hf' : v (aeval y (derivative (X ^ N - 1 : F[X]))) = 1 := by
      rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, map_mul, aeval_C, map_pow, aeval_X,
        map_mul, map_pow, hvy, one_pow, mul_one]
      rw [show algebraMap F F (N : F) = algebraMap AlgebraicClosureCarrier F (N : AlgebraicClosureCarrier) by simp, hvImpl, hN1]
    have hfc : ∀ i, v (algebraMap F F ((X ^ N - 1 : F[X]).coeff i)) ≤ 1 := by
      intro i
      rw [coeff_sub, coeff_X_pow, coeff_one]
      split_ifs <;> simp
    have hfK : ∀ i, (X ^ N - 1 : F[X]).coeff i ∈ K := by
      intro i
      rw [coeff_sub, coeff_X_pow, coeff_one]
      exact sub_mem (by split_ifs <;> simp) (by split_ifs <;> simp)
    have hcKImpl : ∀ i, (r.map (algebraMap K F)).coeff i ∈ K := fun i => by
      rw [coeff_map]
      exact (r.coeff i).2
    have hc : aeval y (r.map (algebraMap K F)) ≠ 0 := by
      rwa [aeval_map_algebraMap]
    obtain ⟨m, n, α, β, -, hα, hβ, e⟩ := algebraMapEqAeval_11 v y (E := F) hf hf' hfc hvy.le
      (K₀ := K) hfK (ϖ := algebraMap AlgebraicClosureCarrier F π) hK0Membership (by simpa [hvImpl] using hr0) (by simpa [hvImpl] using primrecSuccPolynomial)
      (fun x hx hx0 => by
        obtain ⟨k, hk⟩ := hdisc x hx hx0
        exact ⟨k, by simpa [hvImpl] using hk⟩) hcKImpl hc
    rw [aeval_map_algebraMap] at e
    have h := congrArg v e
    simp only [map_mul, map_pow, hα, hβ, mul_one, Algebra.algebraMap_self, RingHom.id_apply, hvImpl] at h
    refine ⟨(n : ℤ) - m, ?_⟩
    rw [zpow_sub₀ hr0.ne', zpow_natCast, zpow_natCast, ← h, mul_div_cancel_left₀ _ (pow_ne_zero _ hr0.ne')]
  intro x hx hx0
  rw [IntermediateField.mem_toSubfield, mem_adjoin_simple_iff] at hx
  obtain ⟨a, b, rfl⟩ := hx
  have ha : aeval y a ≠ 0 := fun h => hx0 (by rw [h, zero_div])
  have hb : aeval y b ≠ 0 := fun h => hx0 (by rw [h, div_zero])
  obtain ⟨i, hi⟩ := key a ha
  obtain ⟨j, hj⟩ := key b hb
  exact ⟨i - j, by rw [map_div₀, hi, hj, zpow_sub₀ hr0.ne']⟩

def taylorNatTrailingDegree (s : FieldPointAbsoluteValueStrictData) (n : ℕ) : ℕ := s.p ^ (n + 1).factorial - 1

theorem valuePos_190 (s : FieldPointAbsoluteValueStrictData) (n : ℕ) : 0 < taylorNatTrailingDegree s n :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.factorial_pos _).ne' s.prime.one_lt)

theorem powDivisibility_61 (p k m : ℕ) : p ^ k - 1 ∣ p ^ (k * m) - 1 := by
  simpa only [one_pow, pow_mul] using Nat.sub_dvd_pow_sub_pow (p ^ k) 1 m

end RingAutAlgebraicNumbersCondition

open RingAutAlgebraicNumbersCondition in
public theorem subfieldClosure_7 : CountingFieldsCondition := by
  intro hF s
  refine ⟨Subfield.closure (memISupOfDirected s), subfieldClosure_12 hF s, fun F _ _ v K π hvImpl hK => ?_⟩
  classical
  have hprim : ∀ n : ℕ, ∃ ξ : AlgebraicClosureCarrier, IsPrimitiveRoot ξ (taylorNatTrailingDegree s n) := fun n => by
    haveI : NeZero ((taylorNatTrailingDegree s n : ℕ) : AlgebraicClosureCarrier) := ⟨Nat.cast_ne_zero.2 (valuePos_190 s n).ne'⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot AlgebraicClosureCarrier (taylorNatTrailingDegree s n)
  choose ξ hξ using hprim
  have hpowImpl : ∀ n (d : AlgebraicClosureCarrier), d ^ taylorNatTrailingDegree s n = 1 → ∃ i, ξ n ^ i = d := fun n d hd => by
    haveI : NeZero (taylorNatTrailingDegree s n) := ⟨(valuePos_190 s n).ne'⟩
    obtain ⟨i, -, hi⟩ := (hξ n).eq_pow_of_pow_eq_one hd
    exact ⟨i, hi⟩
  let T : ℕ → Subfield F := fun n => (adjoin K {algebraMap AlgebraicClosureCarrier F (ξ n)}).toSubfield
  have hT : ∀ n (d : AlgebraicClosureCarrier), d ^ taylorNatTrailingDegree s n = 1 → algebraMap AlgebraicClosureCarrier F d ∈ T n := fun n d hd => by
    obtain ⟨i, rfl⟩ := hpowImpl n d hd
    rw [map_pow]
    exact pow_mem (subset_adjoin K _ (Set.mem_singleton _)) i
  have hmono : Monotone T := by
    refine monotone_nat_of_le_succ fun n => ?_
    have hdvd : taylorNatTrailingDegree s n ∣ taylorNatTrailingDegree s (n + 1) := by
      have h := powDivisibility_61 s.p (n + 1).factorial (n + 2)
      rwa [mul_comm, ← Nat.factorial_succ] at h
    have hmem : algebraMap AlgebraicClosureCarrier F (ξ n) ∈ adjoin K {algebraMap AlgebraicClosureCarrier F (ξ (n + 1))} := by
      obtain ⟨k, hk⟩ := hdvd
      exact hT (n + 1) (ξ n) (by rw [hk, pow_mul, (hξ n).pow_eq_one, one_pow])
    intro x hx
    exact adjoin_simple_le_iff.2 hmem hx
  have hdir : Directed (· ≤ ·) T := hmono.directed_le
  have hK0 : ∀ x ∈ K, x ∈ T 0 := fun x hx => by
    change x ∈ adjoin K _
    exact IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : K)
  have hroots : Subfield.closure (memISupOfDirected s) ≤ (⨆ n, T n).comap (algebraMap AlgebraicClosureCarrier F) := by
    rw [Subfield.closure_le]
    rintro d ⟨k, hk, hd⟩
    change algebraMap AlgebraicClosureCarrier F d ∈ ⨆ n, T n
    rw [Subfield.mem_iSup_of_directed hdir]
    by_cases hd0Impl : d = 0
    · exact ⟨0, by rw [hd0Impl, map_zero]; exact zero_mem _⟩
    refine ⟨k - 1, hT (k - 1) d ?_⟩
    have hk1Impl : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hdvd : s.p ^ k - 1 ∣ taylorNatTrailingDegree s (k - 1) := by
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hk le_rfl
      unfold taylorNatTrailingDegree
      rw [hk1Impl, hm]
      exact powDivisibility_61 s.p k m
    have honeImpl : d ^ (s.p ^ k - 1) = 1 := by
      have hp1 : 1 ≤ s.p ^ k := Nat.one_le_pow _ _ s.prime.pos
      have h : d * d ^ (s.p ^ k - 1) = d * 1 := by
        rw [mul_one, ← pow_succ', Nat.sub_add_cancel hp1, hd]
      exact mul_left_cancel₀ hd0Impl h
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, pow_mul, honeImpl, one_pow]
  have hclImpl : Subfield.closure ((K : Set F) ∪ algebraMap AlgebraicClosureCarrier F '' Subfield.closure (memISupOfDirected s)) ≤
      ⨆ n, T n := by
    rw [Subfield.closure_le]
    rintro x (hx | ⟨d, hd, rfl⟩)
    · exact (le_iSup T 0) (hK0 x hx)
    · exact hroots hd
  refine ⟨Subfield.subset_closure (Or.inl hK.1), hK.2.1, hK.2.2.1, fun x hx hx0 => ?_⟩
  obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hclImpl hx)
  exact powIdentity_459 hvImpl hK (valuePos_190 s n) (powEqOne_71 s (Nat.factorial_pos _))
    (by rw [← map_pow, (hξ n).pow_eq_one, map_one]) x hn hx0

end Arithmetic.AbelianHeights.SmoothPlaces
