module
public import P.FaltingsHeightBounds.GaussValuationResidues.Reduce
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.GroupTheory.Archimedean

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.PrimeIsPrimitiveRootCondition
open Polynomial IsLocalRing
open scoped NNReal

variable (s : FieldPointAbsoluteValueStrictData)

theorem submoduleLeOne (n : ℕ) : s.v (n : AlgebraicClosureCarrier) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact Valuation.map_add_le _ ih (by simp)

theorem oneIdentity_24 {m : ℕ} (h : Nat.Coprime m s.p) : s.v (m : AlgebraicClosureCarrier) = 1 := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
  refine le_antisymm (submoduleLeOne s m) (not_lt.1 fun hlt => ?_)
  have h1 : (a : AlgebraicClosureCarrier) * m + (b : AlgebraicClosureCarrier) * s.p = 1 := by exact_mod_cast hab
  have hint : ∀ z : ℤ, s.v (z : AlgebraicClosureCarrier) ≤ 1 := fun z => by
    rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩ <;> simp [submoduleLeOne]
  have h2 : s.v ((a : AlgebraicClosureCarrier) * m + (b : AlgebraicClosureCarrier) * s.p) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (hint a) (by simp) hlt
    · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (hint b) (by simp) s.lt
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

theorem valueNeZero_532 : s.v (s.p : AlgebraicClosureCarrier) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (by exact_mod_cast s.prime.ne_zero)

theorem powIdentity_1061 {n : ℕ} (hn : n ≠ 0) : ∃ e : ℕ, s.v (n : AlgebraicClosureCarrier) = s.v s.p ^ e := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn s.p s.prime.one_lt.ne'
  refine ⟨e, ?_⟩
  rw [Nat.cast_mul, map_mul, Nat.cast_pow, map_pow,
    oneIdentity_24 s ((s.prime.coprime_iff_not_dvd).2 hm).symm, mul_one]

theorem powIdentity_566 {q : ℚ} (hq : q ≠ 0) : ∃ e : ℤ, s.v (q : AlgebraicClosureCarrier) = s.v s.p ^ e := by
  have hvImpl : ∀ n : ℤ, s.v (n : AlgebraicClosureCarrier) = s.v (n.natAbs : AlgebraicClosureCarrier) := fun n => by
    rcases Int.natAbs_eq n with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp
  obtain ⟨e₁, h₁⟩ := powIdentity_1061 s (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hq))
  obtain ⟨e₂, h₂⟩ := powIdentity_1061 s q.den_nz
  refine ⟨e₁ - e₂, ?_⟩
  rw [Rat.cast_def, map_div₀, hvImpl, h₁, h₂, zpow_sub₀ (valueNeZero_532 s), zpow_natCast, zpow_natCast]

theorem algebraMapEqMatrixDependent {n : ℕ} (a : ℕ → AlgebraicClosureCarrier) (hsum : ∑ i ∈ Finset.range n, a i = 0) (i₀ : ℕ)
    (hi₀ : i₀ ∈ Finset.range n) (hmax : ∀ i ∈ Finset.range n, s.v (a i) ≤ s.v (a i₀)) (h0 : a i₀ ≠ 0) :
    ∃ j ∈ Finset.range n, j ≠ i₀ ∧ s.v (a j) = s.v (a i₀) := by
  by_contra hNeInProof
  push_neg at hNeInProof
  have hlt : s.v (∑ i ∈ (Finset.range n).erase i₀, a i) < s.v (a i₀) :=
    Valuation.map_sum_lt _ ((Valuation.ne_zero_iff _).2 h0) fun i hi =>
      lt_of_le_of_ne (hmax i (Finset.mem_of_mem_erase hi)) (hNeInProof i (Finset.mem_of_mem_erase hi)
        (Finset.ne_of_mem_erase hi))
  rw [← Finset.add_sum_erase _ _ hi₀] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

theorem powIdentity_795 {x : AlgebraicClosureCarrier} (hx : x ≠ 0) {i j : ℕ} (hij : i < j) {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0)
    (h : s.v (q : AlgebraicClosureCarrier) * s.v x ^ i = s.v (r : AlgebraicClosureCarrier) * s.v x ^ j) :
    ∃ m : ℤ, s.v x ^ (j - i) = s.v s.p ^ m := by
  obtain ⟨eq, hq'⟩ := powIdentity_566 s hq
  obtain ⟨erImpl, hr'⟩ := powIdentity_566 s hr
  have hxv : s.v x ^ i ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hx)
  have hrv : s.v (r : AlgebraicClosureCarrier) ≠ 0 := (Valuation.ne_zero_iff _).2 (by exact_mod_cast hr)
  have h2 : s.v (q : AlgebraicClosureCarrier) * s.v x ^ i = (s.v (r : AlgebraicClosureCarrier) * s.v x ^ (j - i)) * s.v x ^ i := by
    rw [h, mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]
  have h3 := mul_right_cancel₀ hxv h2
  refine ⟨eq - erImpl, ?_⟩
  rw [zpow_sub₀ (valueNeZero_532 s), ← hq', ← hr', eq_div_iff hrv, h3, mul_comm]

theorem finrankEqValuation (x : AlgebraicClosureCarrier) (hx : x ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (minpoly ℚ x).natDegree ∧ ∃ m : ℤ, s.v x ^ k = s.v s.p ^ m := by
  classical
  have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let d := (minpoly ℚ x).natDegree
  let a : ℕ → AlgebraicClosureCarrier := fun i => algebraMap ℚ AlgebraicClosureCarrier ((minpoly ℚ x).coeff i) * x ^ i
  have hsum : ∑ i ∈ Finset.range (d + 1), a i = 0 := by
    rw [← minpoly.aeval ℚ x, aeval_eq_sum_range]
    simp [a, d, Algebra.smul_def]
  obtain ⟨i₀, hi₀, hmax⟩ :=
    (Finset.range (d + 1)).exists_max_image (fun i => s.v (a i)) ⟨d, Finset.self_mem_range_succ d⟩
  have hd : a d ≠ 0 := by
    simp only [a, d, (minpoly.monic hint).coeff_natDegree, map_one, one_mul]
    exact pow_ne_zero _ hx
  have h0 : a i₀ ≠ 0 := fun h => by
    have := hmax d (Finset.self_mem_range_succ d)
    rw [h, map_zero] at this
    exact hd ((Valuation.zero_iff s.v).1 (nonpos_iff_eq_zero.1 this))
  obtain ⟨j, hj, hji, hvImpl⟩ := algebraMapEqMatrixDependent s a hsum i₀ hi₀ hmax h0
  have hcoeff : ∀ i, a i ≠ 0 → (minpoly ℚ x).coeff i ≠ 0 := fun i hi h => hi (by simp [a, h])
  have hj0 : a j ≠ 0 := fun h => h0 ((Valuation.zero_iff s.v).1 (by rw [← hvImpl, h, map_zero]))
  have hvalImpl : ∀ i, s.v (a i) = s.v (((minpoly ℚ x).coeff i : ℚ) : AlgebraicClosureCarrier) * s.v x ^ i := fun i => by
    simp [a, map_mul, map_pow]
  have hLtSuccIffIdentity_7 : i₀ ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi₀)
  have hjd : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rcases lt_or_gt_of_ne hji with h | h
  · obtain ⟨m, hm⟩ := powIdentity_795 s hx h (hcoeff j hj0) (hcoeff i₀ h0) (by rw [← hvalImpl, ← hvalImpl, hvImpl])
    exact ⟨i₀ - j, by omega, by omega, m, hm⟩
  · obtain ⟨m, hm⟩ := powIdentity_795 s hx h (hcoeff i₀ h0) (hcoeff j hj0) (by rw [← hvalImpl, ← hvalImpl, hvImpl])
    exact ⟨j - i₀, by omega, by omega, m, hm⟩

theorem powIdentity_208 (S : Finset AlgebraicClosureCarrier) : ∃ (K : Subfield AlgebraicClosureCarrier) (π : AlgebraicClosureCarrier), (S : Set AlgebraicClosureCarrier) ⊆ K ∧ π ∈ K ∧
    π ≠ 0 ∧ s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, s.v x = s.v π ^ n := by
  classical
  let L := IntermediateField.adjoin ℚ (S : Set AlgebraicClosureCarrier)
  haveI : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let N := (Module.finrank ℚ L).factorial
  have hN : 0 < N := Nat.factorial_pos _
  have hpowImpl : ∀ x ∈ L, x ≠ 0 → ∃ m : ℤ, s.v x ^ N = s.v s.p ^ m := by
    intro x hxL hx
    obtain ⟨k, hk, factorialInProof_2, m, hm⟩ := finrankEqValuation s x hx
    have hKStrictBound : k ≤ Module.finrank ℚ L := by
      refine factorialInProof_2.trans ?_
      rw [← IntermediateField.minpoly_eq (⟨x, hxL⟩ : L)]
      exact minpoly.natDegree_le _
    obtain ⟨t, ht⟩ := Nat.dvd_factorial hk hKStrictBound
    refine ⟨m * t, ?_⟩
    rw [show N = k * t from ht, pow_mul, hm, ← zpow_natCast, ← zpow_mul]
  let Λ : AddSubgroup ℤ :=
    { carrier := {m | ∃ x ∈ L, x ≠ 0 ∧ s.v x ^ N = s.v s.p ^ m}
      add_mem' := by
        rintro a b ⟨x, hxL, hx, hxa⟩ ⟨y, hyL, hy, hyb⟩
        exact ⟨x * y, mul_mem hxL hyL, mul_ne_zero hx hy,
          by rw [map_mul, mul_pow, hxa, hyb, zpow_add₀ (valueNeZero_532 s)]⟩
      zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro a ⟨x, hxL, hx, hxa⟩
        exact ⟨x⁻¹, inv_mem hxL, inv_ne_zero hx, by rw [map_inv₀, inv_pow, hxa, zpow_neg]⟩ }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic Λ
  have realInProof_92 : (N : ℤ) ∈ Λ := ⟨s.p, natCast_mem L s.p, by exact_mod_cast s.prime.ne_zero, by simp⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [ha, AddSubgroup.mem_closure_singleton] at realInProof_92
    obtain ⟨n, hn⟩ := realInProof_92
    simp at hn
    omega
  have hm₀ : (a.natAbs : ℤ) ∈ Λ := by
    rw [ha]
    rcases Int.natAbs_eq a with h | h
    · rw [← h]
      exact AddSubgroup.subset_closure rfl
    · rw [show (a.natAbs : ℤ) = -a by omega]
      exact neg_mem (AddSubgroup.subset_closure rfl)
  obtain ⟨π, hSpanEqBy, hValueNeZero, hπ⟩ := hm₀
  have key : ∀ (x : AlgebraicClosureCarrier) (n : ℤ), s.v x ^ N = s.v s.p ^ (n * a.natAbs) → s.v x = s.v π ^ n :=
    fun x n h => by
      have e : (s.v π ^ n) ^ N = s.v s.p ^ (n * a.natAbs) := by
        rw [← zpow_natCast (s.v π ^ n), ← zpow_mul, mul_comm n (N : ℤ), zpow_mul (s.v π) (N : ℤ) n,
          zpow_natCast (s.v π) N, hπ, ← zpow_mul (s.v s.p) (a.natAbs : ℤ) n]
        congr 1
        ring
      exact (pow_left_inj₀ (by simp) (by simp) hN.ne').1 (h.trans e.symm)
  refine ⟨L.toSubfield, π, fun x hx => IntermediateField.subset_adjoin ℚ _ hx, hSpanEqBy, hValueNeZero, ?_, ?_⟩
  · have h1 : s.v s.p ^ a.natAbs < 1 := pow_lt_one₀ (by simp) s.lt (Int.natAbs_ne_zero.2 ha0)
    refine lt_of_not_ge fun hgeImpl => ?_
    have := one_le_pow₀ (n := N) hgeImpl
    rw [hπ, zpow_natCast] at this
    exact absurd h1 (not_lt.2 this)
  · intro x hxL hx
    obtain ⟨m, hm⟩ := hpowImpl x hxL hx
    have hValuationSubring : m ∈ Λ := ⟨x, hxL, hx, hm⟩
    rw [ha, AddSubgroup.mem_closure_singleton] at hValuationSubring
    obtain ⟨n, rfl⟩ := hValuationSubring
    rcases Int.natAbs_eq a with h | h
    · exact ⟨n, key x n (by rw [hm, smul_eq_mul, ← h])⟩
    · exact ⟨-n, key x (-n) (by rw [hm, smul_eq_mul, neg_mul, ← mul_neg, ← h])⟩

theorem powIdentity_325 : ArithmeticCondition_4 s s.v := ⟨fun c => by simp, fun S => by
  obtain ⟨K, π, hS, hπ, h0, h1, h⟩ := powIdentity_208 s S
  exact ⟨K, π, hS, by simpa using hπ, h0, h1, h⟩⟩

theorem powPos_23 (c : AlgebraicClosureCarrier) (hc : s.v c ≤ 1) : ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1 := by
  classical
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (ResidueField s.v.valuationSubring) s.p := by
    refine (CharP.charP_iff_prime_eq_zero s.prime).2 ?_
    rw [← map_natCast (residue s.v.valuationSubring), ArithmeticAbelianHeightsCondition_18.residueIff]
    have : ((s.p : s.v.valuationSubring) : AlgebraicClosureCarrier) = s.p := by simp
    rw [this]
    exact s.lt
  letI : Algebra (ZMod s.p) (ResidueField s.v.valuationSubring) := ZMod.algebra _ _
  obtain ⟨P, hP0, hPc⟩ : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff (A := ℤ) (K := ℚ) (C := AlgebraicClosureCarrier)).2 (Algebra.IsAlgebraic.isAlgebraic c)
  have hprim : P.primPart.IsPrimitive := P.isPrimitive_primPart
  have hCoeffIdentity_9 : aeval c P.primPart = 0 := by
    have hcont : (P.content : AlgebraicClosureCarrier) ≠ 0 := by exact_mod_cast (Polynomial.content_eq_zero_iff.not.2 hP0)
    have := hPc
    rw [P.eq_C_content_mul_primPart, map_mul, aeval_C] at this
    exact (mul_eq_zero.1 this).resolve_left (by simpa using hcont)
  let zModPrimPart : (ZMod s.p)[X] := P.primPart.map (Int.castRingHom (ZMod s.p))
  have hValuationSubring_7 : zModPrimPart ≠ 0 := by
    intro h0
    have hdvd : ∀ i, (s.p : ℤ) ∣ P.primPart.coeff i := fun i => by
      have := congrArg (fun q : (ZMod s.p)[X] => q.coeff i) h0
      simp only [zModPrimPart, coeff_map, coeff_zero, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    have := hprim (s.p : ℤ) ((C_dvd_iff_dvd_coeff _ _).2 hdvd)
    rw [Int.isUnit_iff] at this
    have := s.prime.two_le
    omega
  have h1 : s.v.valuationSubring.subtype
      (P.primPart.eval₂ (Int.castRingHom s.v.valuationSubring) ⟨c, hc⟩) = aeval c P.primPart := by
    rw [hom_eval₂, aeval_def]
    exact congrArg₂ (fun f x => eval₂ f x P.primPart) (RingHom.ext_int _ _) rfl
  have h2 : P.primPart.eval₂ (Int.castRingHom s.v.valuationSubring) ⟨c, hc⟩ = 0 :=
    Subtype.ext (h1.trans hCoeffIdentity_9)
  have hy : aeval (residue s.v.valuationSubring ⟨c, hc⟩) zModPrimPart = 0 := by
    rw [aeval_def, eval₂_map, RingHom.ext_int ((algebraMap (ZMod s.p) (ResidueField s.v.valuationSubring)).comp
      (Int.castRingHom (ZMod s.p))) ((residue s.v.valuationSubring).comp (Int.castRingHom _)), ← hom_eval₂, h2,
      map_zero]
  have hint : IsIntegral (ZMod s.p) (residue s.v.valuationSubring ⟨c, hc⟩) :=
    IsAlgebraic.isIntegral (show IsAlgebraic (ZMod s.p) (residue s.v.valuationSubring ⟨c, hc⟩) from
      ⟨zModPrimPart, hValuationSubring_7, hy⟩)
  haveI : FiniteDimensional (ZMod s.p)
      (IntermediateField.adjoin (ZMod s.p) {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)}) :=
    IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite (IntermediateField.adjoin (ZMod s.p)
      {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)}) := Module.finite_of_finite (ZMod s.p)
  letI := Fintype.ofFinite (IntermediateField.adjoin (ZMod s.p)
      {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)})
  haveI : CharP (IntermediateField.adjoin (ZMod s.p)
      {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)}) s.p :=
    charP_of_injective_algebraMap (algebraMap (ZMod s.p) _).injective s.p
  obtain ⟨n, -, hcard⟩ := FiniteField.card (IntermediateField.adjoin (ZMod s.p)
      {residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)}) s.p
  refine ⟨n, n.pos, ?_⟩
  have hfix := FiniteField.pow_card (IntermediateField.AdjoinSimple.gen (ZMod s.p)
    (residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring)))
  rw [hcard] at hfix
  have hCastToBlocks : residue s.v.valuationSubring (⟨c, hc⟩ : s.v.valuationSubring) ^ s.p ^ (n : ℕ) =
      residue s.v.valuationSubring ⟨c, hc⟩ := by
    simpa using congrArg Subtype.val hfix
  have h3 : residue s.v.valuationSubring ((⟨c, hc⟩ : s.v.valuationSubring) ^ s.p ^ (n : ℕ) - ⟨c, hc⟩) = 0 := by
    rw [map_sub, map_pow, hCastToBlocks, sub_self]
  rw [ArithmeticAbelianHeightsCondition_18.residueIff] at h3
  simpa using h3

theorem aevalIdentity_16 (t : ℝ≥0) (ht : t < 1) : ∃ c, t < s.v c ∧ s.v c < 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 (valueNeZero_532 s)) ht
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact absurd s.lt (not_lt.2 hn.le)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (s.p : AlgebraicClosureCarrier) (Nat.pos_of_ne_zero hn0Impl)
  have hvImpl : s.v c ^ n = s.v s.p := by rw [← map_pow, hc]
  refine ⟨c, lt_of_pow_lt_pow_left₀ n (by simp) (by rw [hvImpl]; exact hn), ?_⟩
  refine lt_of_not_ge fun hgeImpl => absurd s.lt (not_lt.2 ?_)
  rw [← hvImpl]
  exact one_le_pow₀ hgeImpl

theorem haveIPrimeNe (l : ℕ) (ζ : AlgebraicClosureCarrier) (hl : l.Prime) (hζ : IsPrimitiveRoot ζ l) :
    s.v (ζ - 1) ^ (l - 1) = s.v l ∧ (l ≠ s.p → s.v l = 1) := by
  classical
  haveI : Fact l.Prime := ⟨hl⟩
  haveI : NeZero l := ⟨hl.ne_zero⟩
  refine ⟨?_, fun h => oneIdentity_24 s ((Nat.coprime_primes hl s.prime).2 h)⟩
  have honeImpl : ∀ μ : AlgebraicClosureCarrier, IsPrimitiveRoot μ l → s.v μ = 1 := fun μ hμ =>
    (pow_left_inj₀ (by simp) (by simp) hl.ne_zero).1 (by rw [one_pow, ← map_pow, hμ.pow_eq_one, map_one])
  have hle : ∀ μ ν : AlgebraicClosureCarrier, IsPrimitiveRoot μ l → IsPrimitiveRoot ν l → s.v (ν - 1) ≤ s.v (μ - 1) := by
    intro μ ν hμ hν
    obtain ⟨i, -, rfl⟩ := hμ.eq_pow_of_pow_eq_one hν.pow_eq_one
    rw [← geom_sum_mul, map_mul]
    refine mul_le_of_le_one_left (by simp) (Valuation.map_sum_le _ fun j _ => ?_)
    rw [map_pow, honeImpl μ hμ, one_pow]
  have heq : ∀ μ ∈ primitiveRoots l AlgebraicClosureCarrier, s.v (1 - μ) = s.v (ζ - 1) := fun μ hμ => by
    rw [mem_primitiveRoots hl.pos] at hμ
    rw [Valuation.map_sub_swap]
    exact le_antisymm (hle ζ μ hζ hμ) (hle μ ζ hμ hζ)
  have hprodImpl : (l : AlgebraicClosureCarrier) = ∏ μ ∈ primitiveRoots l AlgebraicClosureCarrier, (1 - μ) := by
    have := eval_one_cyclotomic_prime (R := AlgebraicClosureCarrier) (p := l)
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod] at this
    simpa using this.symm
  rw [hprodImpl, map_prod, Finset.prod_congr rfl heq, Finset.prod_const, hζ.card_primitiveRoots,
    Nat.totient_prime hl]

end Arithmetic.AbelianHeights.Dual.PrimeIsPrimitiveRootCondition

namespace Arithmetic.AbelianHeights.Dual

public theorem powIdentityPowPos : ArithmeticAbelianHeightsCondition_322 := fun s =>
  ⟨PrimeIsPrimitiveRootCondition.powIdentity_325 s, PrimeIsPrimitiveRootCondition.powPos_23 s, PrimeIsPrimitiveRootCondition.aevalIdentity_16 s,
    fun l ζ hl hζ => PrimeIsPrimitiveRootCondition.haveIPrimeNe s l ζ hl hζ⟩

end Arithmetic.AbelianHeights.Dual
