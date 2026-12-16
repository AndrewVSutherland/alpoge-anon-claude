import P.DiophantineApplications.PadicValuationGraphs.Complex

noncomputable section

namespace Arithmetic.FourTermSeventhPowers

open Classical

namespace uniformCondition_3

open Polynomial

abbrev intermediateFieldInProof_13 (p : ℕ) [Fact p.Prime] := PadicAlgCl p

abbrev hcoordEachInl (p : ℕ) [Fact p.Prime] := RatFunc (PadicAlgCl p)

def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def ex {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) : (intermediateFieldInProof_13 p)[X] := P.comp (X + C a)

def inrLeValuation {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (t : Bool) (s : ℝ) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X]) : Γ :=
  (ex a P).support.sup fun n =>
    mk ((if t then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))

theorem mulEqAdd_115 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem oneIdentity_352 : mk 0 0 = 1 := rfl

theorem powEqMul_92 (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simpa using oneIdentity_352.symm
  | succ n ih =>
    rw [pow_succ, ih, mulEqAdd_115]
    congr 1 <;> push_cast <;> ring

theorem valueNeZero_369 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem unfoldWithZeroLe_2 {x y : ℝ} (h : x ≤ y) (k : ℤ) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex'.2 ⟨h, fun _ => le_rfl⟩

theorem mulStrictBound_37 {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) :
    a * c < b * d :=
  (mul_le_mul' le_rfl h2).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))

theorem logIdentity_213 (p : ℕ) [Fact p.Prime] : ∃ φ : Valuation (intermediateFieldInProof_13 p) Γ,
    ∀ c, φ c = if c = 0 then 0 else mk (Real.log ‖c‖) 0 := by
  refine ⟨
    { toFun := fun c => if c = 0 then 0 else mk (Real.log ‖c‖) 0
      map_zero' := by simp
      map_one' := by simpa using oneIdentity_352
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [mul_eq_zero, hx, hy, or_self, ite_false, mulEqAdd_115, add_zero, norm_mul]
        rw [Real.log_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy)]
      map_add_le_max' := fun x y => by
        by_cases hxy : x + y = 0
        · simp [hxy]
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [hxy, hx, hy, ite_false]
        have hl : Real.log ‖x + y‖ ≤ max (Real.log ‖x‖) (Real.log ‖y‖) := by
          rcases le_total ‖x‖ ‖y‖ with h | h
          · exact (Real.log_le_log (norm_pos_iff.2 hxy) ((PadicAlgCl.isNonarchimedean p x y).trans
              (max_le h le_rfl))).trans (le_max_right _ _)
          · exact (Real.log_le_log (norm_pos_iff.2 hxy) ((PadicAlgCl.isNonarchimedean p x y).trans
              (max_le le_rfl h))).trans (le_max_left _ _)
        rcases le_total (Real.log ‖x‖) (Real.log ‖y‖) with h | h
        · rw [max_eq_right h] at hl
          exact (unfoldWithZeroLe_2 hl 0).trans (le_max_right _ _)
        · rw [max_eq_left h] at hl
          exact (unfoldWithZeroLe_2 hl 0).trans (le_max_left _ _) }, fun _ => rfl⟩

theorem logIdentity_201 (p : ℕ) [Fact p.Prime] (t : Bool) : ∃ φ : Valuation (intermediateFieldInProof_13 p) Γ,
    ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0 := by
  cases t
  · exact ⟨1, fun c hc => by simp [Valuation.one_apply_of_ne_zero hc, oneIdentity_352]⟩
  · obtain ⟨φ, hφ⟩ := logIdentity_213 p
    exact ⟨φ, fun c hc => by simp [hφ, hc]⟩

def supportSup_10 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) : Γ₀ :=
  P.support.sup fun n => φ (P.coeff n) * g ^ n

theorem coeffLeSupportSup_3 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) (n : ℕ) :
    φ (P.coeff n) * g ^ n ≤ supportSup_10 φ g P := by
  by_cases hn : n ∈ P.support
  · exact Finset.le_sup (f := fun n => φ (P.coeff n) * g ^ n) hn
  · rw [Polynomial.notMem_support_iff.1 hn, φ.map_zero, zero_mul]
    exact zero_le

theorem supportSupNeZero_2 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    {P : R[X]} (hP : P ≠ 0) : supportSup_10 φ g P ≠ 0 := by
  intro h
  have h1 := coeffLeSupportSup_3 φ g P P.natDegree
  rw [h, le_zero_iff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Polynomial.leadingCoeff_ne_zero.2 hP ((Valuation.zero_iff φ).1 h1)
  · exact pow_ne_zero _ hg h1

theorem supportSupEqZero {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) :
    supportSup_10 φ g 0 = 0 := by
  simp only [supportSup_10, Polynomial.support_zero, Finset.sup_empty]
  exact le_antisymm bot_le zero_le

theorem coeffEqSupportSup {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P : R[X]) (hP : P ≠ 0) : ∃ n, φ (P.coeff n) * g ^ n = supportSup_10 φ g P ∧
      ∀ m < n, φ (P.coeff m) * g ^ m < supportSup_10 φ g P := by
  obtain ⟨n0, hn0Impl, he⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun n => φ (P.coeff n) * g ^ n
  let S := P.support.filter fun n => φ (P.coeff n) * g ^ n = supportSup_10 φ g P
  have hS : S.Nonempty := ⟨n0, Finset.mem_filter.2 ⟨hn0Impl, he.symm⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun m hm => ?_⟩
  refine lt_of_le_of_ne (coeffLeSupportSup_3 φ g P m) fun h => ?_
  have hm0 : m ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, φ.map_zero, zero_mul] at h
    exact supportSupNeZero_2 φ hg hP h.symm
  exact absurd (S.min'_le m (Finset.mem_filter.2 ⟨hm0, h⟩)) (not_le.2 hm)

theorem supportSupLeMax_2 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P Q : R[X]) :
    supportSup_10 φ g (P + Q) ≤ max (supportSup_10 φ g P) (supportSup_10 φ g Q) := by
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.coeff_add]
  refine (mul_le_mul' (φ.map_add _ _) le_rfl).trans ?_
  rcases le_total (φ (P.coeff n)) (φ (Q.coeff n)) with h | h
  · rw [max_eq_right h]
    exact (coeffLeSupportSup_3 φ g Q n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (coeffLeSupportSup_3 φ g P n).trans (le_max_left _ _)

theorem supportSupBound_6 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    supportSup_10 φ g (P * Q) ≤ supportSup_10 φ g P * supportSup_10 φ g Q := by
  refine Finset.sup_le fun n _ => ?_
  have hgn : 0 < g ^ n := zero_lt_iff.2 (pow_ne_zero _ hg)
  rw [← le_mul_inv_iff₀ hgn, Polynomial.coeff_mul]
  refine φ.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hgn, φ.map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul' (coeffLeSupportSup_3 φ g P x.1) (coeffLeSupportSup_3 φ g Q x.2)

theorem supportSupIdentity_5 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    supportSup_10 φ g (P * Q) = supportSup_10 φ g P * supportSup_10 φ g Q := by
  by_cases hP : P = 0
  · simp [hP, supportSupEqZero]
  by_cases hQ : Q = 0
  · simp [hQ, supportSupEqZero]
  refine le_antisymm (supportSupBound_6 φ hg P Q) ?_
  obtain ⟨i, hi, hi'⟩ := coeffEqSupportSup φ hg P hP
  obtain ⟨j, hj, hj'⟩ := coeffEqSupportSup φ hg Q hQ
  have hA := supportSupNeZero_2 φ hg hP
  have hB := supportSupNeZero_2 φ hg hQ
  have hgn : 0 < g ^ (i + j) := zero_lt_iff.2 (pow_ne_zero _ hg)
  have hprodImpl : ∀ x y : ℕ, φ (P.coeff x * Q.coeff y) * g ^ (x + y) =
      (φ (P.coeff x) * g ^ x) * (φ (Q.coeff y) * g ^ y) := fun x y => by
    rw [φ.map_mul, pow_add, mul_mul_mul_comm]
  have key : φ ((P * Q).coeff (i + j)) = φ (P.coeff i * Q.coeff j) := by
    rw [Polynomial.coeff_mul]
    refine φ.map_sum_eq_of_lt (f := fun x => P.coeff x.1 * Q.coeff x.2) (j := (i, j))
      (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx1
    refine lt_of_mul_lt_mul_right ?_ (zero_le (a := g ^ (i + j)))
    show φ (P.coeff x.1 * Q.coeff x.2) * g ^ (i + j) < φ (P.coeff i * Q.coeff j) * g ^ (i + j)
    rw [← hs, hprodImpl, hs, hprodImpl, hi, hj]
    rcases lt_trichotomy x.1 i with h | h | h
    · exact mulStrictBound_37 (hi' _ h) (coeffLeSupportSup_3 φ g Q _) hB
    · exfalso
      refine hx2 (Finset.mem_singleton.2 (Prod.ext h ?_))
      simp only
      omega
    · rw [mul_comm, mul_comm (supportSup_10 φ g P)]
      exact mulStrictBound_37 (hj' _ (by omega)) (coeffLeSupportSup_3 φ g P _) hA
  calc supportSup_10 φ g P * supportSup_10 φ g Q
      = φ ((P * Q).coeff (i + j)) * g ^ (i + j) := by rw [key, hprodImpl, hi, hj]
    _ ≤ supportSup_10 φ g (P * Q) := coeffLeSupportSup_3 φ g _ _

def valuationInProof_79 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0) :
    Valuation R[X] Γ₀ where
  toFun := supportSup_10 φ g
  map_zero' := supportSupEqZero φ g
  map_one' := by
    show supportSup_10 φ g 1 = 1
    rw [supportSup_10, ← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton]
    simp
  map_mul' := supportSupIdentity_5 φ hg
  map_add_le_max' := supportSupLeMax_2 φ g

theorem supportSupIdentity_3 (p : ℕ) [Fact p.Prime] (a : intermediateFieldInProof_13 p) (t : Bool) (s : ℝ) (k : ℤ)
    (φ : Valuation (intermediateFieldInProof_13 p) Γ) (hφ : ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0)
    (P : (intermediateFieldInProof_13 p)[X]) : inrLeValuation a t s k P = supportSup_10 φ (mk s k) (ex a P) := by
  unfold inrLeValuation supportSup_10
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [hφ _ (Polynomial.mem_support_iff.1 hn), powEqMul_92,
    mulEqAdd_115]
  congr 1
  ring

theorem valueNeZero_485 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) {P : (intermediateFieldInProof_13 p)[X]} (hP : P ≠ 0) :
    ex a P ≠ 0 := by
  intro h
  apply hP
  have h2 : (ex a P).comp (X - C a) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← h2, h, Polynomial.zero_comp]

theorem intermediateFieldIdentity_55 (p : ℕ) [Fact p.Prime] (a : intermediateFieldInProof_13 p) (t : Bool) (s : ℝ) (k : ℤ) :
    ∃ v : Valuation (hcoordEachInl p) Γ, ∀ P : (intermediateFieldInProof_13 p)[X],
      v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation a t s k P := by
  obtain ⟨φ, hφ⟩ := logIdentity_201 p t
  let V : Valuation (intermediateFieldInProof_13 p)[X] Γ :=
    (valuationInProof_79 φ (valueNeZero_369 s k)).comap (Polynomial.compRingHom (X + C a))
  have hS : nonZeroDivisors (intermediateFieldInProof_13 p)[X] ≤ V.supp.primeCompl := by
    intro P hP hsupp
    rw [SetLike.mem_coe, Valuation.mem_supp_iff] at hsupp
    exact supportSupNeZero_2 _ (valueNeZero_369 s k)
      (valueNeZero_485 a (nonZeroDivisors.ne_zero hP)) hsupp
  refine ⟨V.extendToLocalization hS (hcoordEachInl p), fun P => ?_⟩
  rw [Valuation.extendToLocalization_apply_map_apply, supportSupIdentity_3 p a t s k φ hφ]
  rfl

def valuationStrictBound {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (t : Bool) (s : ℝ) (k : ℤ) : Valuation (hcoordEachInl p) Γ :=
  Classical.choose (intermediateFieldIdentity_55 p a t s k)

theorem ratFuncEqAlgebraMap (K : Type*) [Field K] :
    ∃ D : Derivation K (RatFunc K) (RatFunc K), D RatFunc.X = 1 ∧
      ∀ P : K[X], D (algebraMap K[X] (RatFunc K) P) =
        algebraMap K[X] (RatFunc K) (derivative P) := by
  let F := RatFunc K
  let i : K[X] →+* F := algebraMap K[X] F
  let g : K[X] →+* TrivSqZeroExt F F :=
    { toFun := fun P => TrivSqZeroExt.inl (i P) + TrivSqZeroExt.inr (i (derivative P))
      map_one' := by ext <;> simp
      map_mul' := by
        intro P Q
        ext
        · simp
          ring
        · simp [derivative_mul, smul_eq_mul]
          ring
      map_zero' := by ext <;> simp
      map_add' := by intro P Q; ext <;> simp <;> ring }
  have hgf : ∀ P, (g P).fst = i P := fun P => by simp [g]
  have hgs : ∀ P, (g P).snd = i (derivative P) := fun P => by simp [g]
  have hg : ∀ y : nonZeroDivisors K[X], IsUnit (g y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have : (y : K[X]) ≠ 0 := nonZeroDivisors.ne_zero y.2
    rw [hgf]
    have h2 := (IsFractionRing.injective K[X] F).ne this
    rw [map_zero] at h2
    exact isUnit_iff_ne_zero.mpr h2
  let L : F →+* TrivSqZeroExt F F := IsLocalization.lift (M := nonZeroDivisors K[X]) hg
  have isIntegralInProof_182 : ∀ P : K[X], L (i P) = g P := fun P => IsLocalization.lift_eq hg P
  have hfst : ∀ x : F, (L x).fst = x := by
    have h : ((TrivSqZeroExt.fstHom F F F).toRingHom).comp L = RingHom.id F := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
      refine RingHom.ext fun P => ?_
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [isIntegralInProof_182 P]
      exact hgf P
    intro x
    exact congrArg (fun f : F →+* F => f x) h
  have hC : ∀ c : K, (L (algebraMap K F c)).snd = 0 := by
    intro c
    have : algebraMap K F c = i (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
    rw [this, isIntegralInProof_182, hgs]
    simp
  let endInProof_3 : F →ₗ[K] F :=
    { toFun := fun x => (L x).snd
      map_add' := by intro x y; simp
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hfst, hC]
        simp }
  refine ⟨Derivation.mk' endInProof_3 ?_, ?_, ?_⟩
  · intro a b
    show (L (a * b)).snd = a • (L b).snd + b • (L a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp [smul_eq_mul]
    ring
  · show (L RatFunc.X).snd = 1
    rw [← RatFunc.algebraMap_X]
    show (L (i Polynomial.X)).snd = 1
    rw [isIntegralInProof_182, hgs]
    simp [i]
  · intro P
    show (L (i P)).snd = i (derivative P)
    rw [isIntegralInProof_182, hgs]

theorem ratFuncEqIntermediateField (p : ℕ) [Fact p.Prime] :
    ∃ D : Derivation (intermediateFieldInProof_13 p) (hcoordEachInl p) (hcoordEachInl p), D RatFunc.X = 1 ∧
      ∀ P : (intermediateFieldInProof_13 p)[X], D (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (derivative P) := by
  exact ratFuncEqAlgebraMap (intermediateFieldInProof_13 p)

def D0Impl (p : ℕ) [Fact p.Prime] : Derivation (intermediateFieldInProof_13 p) (hcoordEachInl p) (hcoordEachInl p) := Classical.choose (ratFuncEqIntermediateField p)

def IntermediateFieldMaxCondition (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) : Prop :=
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖

def intermediateFieldInProof_79 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) : (intermediateFieldInProof_13 p)[X] :=
  ((ex b P).sum fun n c => C (c * l c) * X ^ n).comp (X - C b)

def matrixIdentity_10 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p) (g : hcoordEachInl p) : hcoordEachInl p :=
  (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b g.num) -
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b g.denom)) /
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ^ 2

theorem normLeMax_16 {p : ℕ} [Fact p.Prime] (x y : intermediateFieldInProof_13 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem sumLeR_3 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → intermediateFieldInProof_13 p)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (normLeMax_16 _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem addIdentity_885 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (A B : (intermediateFieldInProof_13 p)[X]) :
    ex b (A + B) = ex b A + ex b B := by simp [ex, add_comp]

theorem subIdentity_221 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (A B : (intermediateFieldInProof_13 p)[X]) :
    ex b (A - B) = ex b A - ex b B := by simp [ex, sub_comp]

theorem mulIdentity_1132 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (A B : (intermediateFieldInProof_13 p)[X]) :
    ex b (A * B) = ex b A * ex b B := by simp [ex, mul_comp]

theorem intermediateFieldEqCoeff_3 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p)
    (P : (intermediateFieldInProof_13 p)[X]) (n : ℕ) :
    (ex b (intermediateFieldInProof_79 l b P)).coeff n = (ex b P).coeff n * l ((ex b P).coeff n) := by
  have h1 : ex b (intermediateFieldInProof_79 l b P) = (ex b P).sum fun n c => C (c * l c) * X ^ n := by
    simp only [ex, intermediateFieldInProof_79, comp_assoc]
    simp
  rw [h1, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]; simp

theorem intermediateFieldEqMul_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b c : intermediateFieldInProof_13 p) :
    intermediateFieldInProof_79 l b (C c) = C (c * l c) := by
  simp only [intermediateFieldInProof_79, ex, C_comp]
  rw [Polynomial.sum_C_index (by simp)]
  simp

theorem unfoldWithZeroLe_5 {x y : ℝ} (k : ℤ) (h : x ≤ y) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem mulEqAdd_159 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem logIdentity_192 {p : ℕ} [Fact p.Prime] (b c : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (hc : c ≠ 0) :
    inrLeValuation b true s k (C c) = mk (Real.log ‖c‖) 0 := by
  simp [inrLeValuation, ex, C_comp, Polynomial.support_C hc]

theorem logBound_541 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X])
    (n : ℕ) (hn : (ex b P).coeff n ≠ 0) :
    mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ inrLeValuation b true s k P := by
  unfold inrLeValuation
  exact Finset.le_sup (f := fun n =>
    mk ((if true then Real.log ‖(ex b P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ)))
    (Polynomial.mem_support_iff.mpr hn)

theorem tBound_19 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X])
    (T : Γ) (h : ∀ n, (ex b P).coeff n ≠ 0 →
      mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ T) :
    inrLeValuation b true s k P ≤ T := by
  unfold inrLeValuation
  refine Finset.sup_le fun n hn => ?_
  simpa using h n (Polynomial.mem_support_iff.mp hn)

theorem logBound_554 {p : ℕ} [Fact p.Prime] (s : ℝ) (k : ℤ) (n : ℕ) (e a : intermediateFieldInProof_13 p)
    (he : e ≠ 0) (ha : a ≠ 0) (h : ‖e‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * ‖a‖) :
    mk (Real.log ‖e‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤
      mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 * mk (Real.log ‖a‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  have hp : (p : intermediateFieldInProof_13 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [mulEqAdd_159, zero_add]
  apply unfoldWithZeroLe_5
  have := Real.log_le_log (norm_pos_iff.mpr he) h
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at this
  linarith

theorem aNeZero_11 {p : ℕ} [Fact p.Prime] {e a : intermediateFieldInProof_13 p} {c : ℝ} (he : e ≠ 0)
    (h : ‖e‖ ≤ c * ‖a‖) : a ≠ 0 := by
  rintro rfl
  rw [norm_zero, mul_zero] at h
  exact he (norm_le_zero_iff.mp h)

theorem sumLeIntermediateField_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) {ι : Type*}
    (s : Finset ι) (f : ι → intermediateFieldInProof_13 p) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg (norm_nonneg _) hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hl.2.1 (f a) (∑ i ∈ s, f i)
    have h2 := ih fun i hi => h i (by simp [hi])
    have h3 : ‖∑ i ∈ s, f i‖ ≤ r := sumLeR_3 s f r hr fun i hi => h i (by simp [hi])
    have h4 : ‖f a‖ ≤ r := h a (by simp)
    have e : (f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) -
        (f a * l (f a) + ∑ i ∈ s, f i * l (f i)) =
        ((f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) - f a * l (f a) -
          (∑ i ∈ s, f i) * l (∑ i ∈ s, f i)) +
        ((∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)) := by ring
    rw [e]
    refine (normLeMax_16 _ _).trans (max_le (h1.trans ?_) h2)
    exact mul_le_mul_of_nonneg_left (max_le h4 h3) (norm_nonneg _)

theorem intermediateFieldLeLog_4 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (A B : (intermediateFieldInProof_13 p)[X]) :
    inrLeValuation b true s k (intermediateFieldInProof_79 l b (A + B) - intermediateFieldInProof_79 l b A - intermediateFieldInProof_79 l b B) ≤
      mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 * max (inrLeValuation b true s k A) (inrLeValuation b true s k B) := by
  refine tBound_19 b s k _ _ fun n hn => ?_
  have hc : (ex b (intermediateFieldInProof_79 l b (A + B) - intermediateFieldInProof_79 l b A - intermediateFieldInProof_79 l b B)).coeff n =
      ((ex b A).coeff n + (ex b B).coeff n) * l ((ex b A).coeff n + (ex b B).coeff n) -
        (ex b A).coeff n * l ((ex b A).coeff n) - (ex b B).coeff n * l ((ex b B).coeff n) := by
    simp only [subIdentity_221, coeff_sub, intermediateFieldEqCoeff_3, addIdentity_885, coeff_add]
  rw [hc] at hn ⊢
  have hb := hl.2.1 ((ex b A).coeff n) ((ex b B).coeff n)
  rcases le_total ‖(ex b A).coeff n‖ ‖(ex b B).coeff n‖ with h | h
  · rw [max_eq_right h] at hb
    have hB : (ex b B).coeff n ≠ 0 := aNeZero_11 hn hb
    refine (logBound_554 s k n _ _ hn hB hb).trans ?_
    exact mul_le_mul_right ((logBound_541 b s k B n hB).trans (le_max_right _ _)) _
  · rw [max_eq_left h] at hb
    have hA : (ex b A).coeff n ≠ 0 := aNeZero_11 hn hb
    refine (logBound_554 s k n _ _ hn hA hb).trans ?_
    exact mul_le_mul_right ((logBound_541 b s k A n hA).trans (le_max_left _ _)) _

theorem hasAntidiagonalLeIntermediateField_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l)
    (a h : ℕ → intermediateFieldInProof_13 p) (n : ℕ) :
    ∃ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖(∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2) *
          l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2)
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * (h y.2 * l (h y.2))
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * l (a y.1) * h y.2‖ ≤
        ‖(p : intermediateFieldInProof_13 p)‖ * ‖a x.1 * h x.2‖ := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.HasAntidiagonal.antidiagonal n)
    (fun y => ‖a y.1 * h y.2‖) ⟨(0, n), by simp⟩
  refine ⟨x, hx, ?_⟩
  set S := Finset.HasAntidiagonal.antidiagonal n
  have e : (∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2)
        - ∑ y ∈ S, a y.1 * (h y.2 * l (h y.2)) - ∑ y ∈ S, a y.1 * l (a y.1) * h y.2 =
      ((∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2) -
        ∑ y ∈ S, a y.1 * h y.2 * l (a y.1 * h y.2)) +
      ∑ y ∈ S, a y.1 * h y.2 * (l (a y.1 * h y.2) - l (a y.1) - l (h y.2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 : ∀ y ∈ S, a y.1 * (h y.2 * l (h y.2)) = a y.1 * h y.2 * l (h y.2) := fun _ _ => by ring
    have e2 : ∀ y ∈ S, a y.1 * l (a y.1) * h y.2 = a y.1 * h y.2 * l (a y.1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    ring
  rw [e]
  have hr : 0 ≤ ‖a x.1 * h x.2‖ := norm_nonneg _
  refine (normLeMax_16 _ _).trans (max_le ?_ ?_)
  · exact sumLeIntermediateField_2 l hl S (fun y => a y.1 * h y.2) _ hr hmax
  · refine sumLeR_3 S _ _ (mul_nonneg (norm_nonneg _) hr) fun y hy => ?_
    by_cases h0 : a y.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    by_cases h1 : h y.2 = 0
    · simp only [h1, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hl.1 _ _ h0 h1) (hmax y hy) (norm_nonneg _) (norm_nonneg _)

theorem intermediateFieldLeLog_3 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (A H : (intermediateFieldInProof_13 p)[X]) :
    inrLeValuation b true s k (intermediateFieldInProof_79 l b (A * H) - A * intermediateFieldInProof_79 l b H - intermediateFieldInProof_79 l b A * H) ≤
      mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 * (inrLeValuation b true s k A * inrLeValuation b true s k H) := by
  refine tBound_19 b s k _ _ fun n hn => ?_
  have hc : (ex b (intermediateFieldInProof_79 l b (A * H) - A * intermediateFieldInProof_79 l b H - intermediateFieldInProof_79 l b A * H)).coeff n =
      (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2) *
        l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2)
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 *
          ((ex b H).coeff y.2 * l ((ex b H).coeff y.2))
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * l ((ex b A).coeff y.1) *
          (ex b H).coeff y.2 := by
    simp only [subIdentity_221, coeff_sub, intermediateFieldEqCoeff_3, mulIdentity_1132, coeff_mul]
  rw [hc] at hn ⊢
  obtain ⟨x, hx, hb⟩ := hasAntidiagonalLeIntermediateField_2 l hl (fun i => (ex b A).coeff i)
    (fun i => (ex b H).coeff i) n
  have hComputableGt_2 : (ex b A).coeff x.1 * (ex b H).coeff x.2 ≠ 0 := aNeZero_11 hn hb
  have hA : (ex b A).coeff x.1 ≠ 0 := left_ne_zero_of_mul hComputableGt_2
  have hH : (ex b H).coeff x.2 ≠ 0 := right_ne_zero_of_mul hComputableGt_2
  refine (logBound_554 s k n _ _ hn hComputableGt_2 hb).trans ?_
  refine mul_le_mul_right ?_ _
  have hn' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : mk (Real.log ‖(ex b A).coeff x.1 * (ex b H).coeff x.2‖ + (n : ℝ) * s) (k * (n : ℤ)) =
      mk (Real.log ‖(ex b A).coeff x.1‖ + (x.1 : ℝ) * s) (k * (x.1 : ℤ)) *
        mk (Real.log ‖(ex b H).coeff x.2‖ + (x.2 : ℝ) * s) (k * (x.2 : ℤ)) := by
    rw [mulEqAdd_159, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (norm_ne_zero_iff.mpr hH), ← hn']
    push_cast
    congr 1 <;> ring
  rw [e]
  exact mul_le_mul' (logBound_541 b s k A _ hA) (logBound_541 b s k H _ hH)

def algebraMapIntermediateField_5 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p) (A B : (intermediateFieldInProof_13 p)[X]) : hcoordEachInl p :=
  (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b A) -
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b B)) /
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B ^ 2

theorem matrixIdentityEqNum {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p) (g : hcoordEachInl p) :
    matrixIdentity_10 l b g = algebraMapIntermediateField_5 l b g.num g.denom := rfl

theorem algebraMapIdentity_437 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X]) :
    valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P :=
  Classical.choose_spec (intermediateFieldIdentity_55 p b true s k) P

theorem logIdentity_170 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) :
    valuationStrictBound b true s k (p : hcoordEachInl p) = mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 := by
  have hp : (p : intermediateFieldInProof_13 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : hcoordEachInl p) = algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C (p : intermediateFieldInProof_13 p)) := by simp
  rw [e, algebraMapIdentity_437, logIdentity_192 b _ s k hp]

theorem mulBoundInProof_439 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t y z : F)
    (h : v e ≤ c * v t) (hz : t / y = z) : v (e / y) ≤ c * v z := by
  rw [← hz, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_left h _


theorem powEqMul_121 {F : Type*} [Field F] (x y h derivationRatFunc_2 valueEqZero_14 detIsHomogeneous denomInProof_5 denomInProof : F) (hy : y ≠ 0)
    (hh : h ≠ 0) :
    (y * h * denomInProof_5 - x * h * denomInProof) / (y * h) ^ 2 - (y * derivationRatFunc_2 - x * valueEqZero_14) / y ^ 2 =
      (denomInProof_5 - x * detIsHomogeneous - derivationRatFunc_2 * h) / (y * h) - x * (denomInProof - y * detIsHomogeneous - valueEqZero_14 * h) / (y * (y * h)) := by
  field_simp
  ring

theorem mulLeAlgebraMap_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p) (s : ℝ)
    (k : ℤ) (X Y H : (intermediateFieldInProof_13 p)[X]) (hY : Y ≠ 0) (hH : H ≠ 0) :
    valuationStrictBound b true s k (algebraMapIntermediateField_5 l b (X * H) (Y * H) - algebraMapIntermediateField_5 l b X Y) ≤
      valuationStrictBound b true s k (p : hcoordEachInl p) *
        valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) Y) := by
  have hY' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) Y ≠ 0 := by simpa using hY
  have hHImpl : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H ≠ 0 := by simpa using hH
  have hm := intermediateFieldLeLog_3 l hl b s k
  simp only [← algebraMapIdentity_437, map_sub, map_mul] at hm
  unfold algebraMapIntermediateField_5
  rw [map_mul, map_mul, powEqMul_121 _ _ _ _ _ _ _ _ hY' hHImpl]
  refine Valuation.map_sub_le _ ?_ ?_
  · refine mulBoundInProof_439 _ _ _ (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)
      _ _ ?_ (by field_simp)
    rw [logIdentity_170, map_mul]
    exact hm X H
  · refine mulBoundInProof_439 _ _ _ (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X *
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) Y * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)) _ _ ?_ (by field_simp)
    rw [logIdentity_170, map_mul, map_mul]
    calc _ ≤ valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X) * (mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 *
          (valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) Y) *
            valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H))) := mul_le_mul_right (hm Y H) _
      _ = _ := by rw [map_mul]; exact mul_left_comm _ _ _

theorem maxBound_186 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t1 t2 y z1Impl z2Impl : F)
    (h : v e ≤ c * max (v t1) (v t2)) (h1 : t1 / y = z1Impl) (h2 : t2 / y = z2Impl) :
    v (e / y) ≤ c * max (v z1Impl) (v z2Impl) := by
  rcases le_total (v t1) (v t2) with h' | h'
  · rw [max_eq_right h'] at h
    exact (mulBoundInProof_439 v c e t2 y z2Impl h h2).trans (mul_le_mul_right (le_max_right _ _) _)
  · rw [max_eq_left h'] at h
    exact (mulBoundInProof_439 v c e t1 y z1Impl h h1).trans (mul_le_mul_right (le_max_left _ _) _)

theorem matrixIdentityLeAlgebraMap_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p) (s : ℝ)
    (k : ℤ) (A B : (intermediateFieldInProof_13 p)[X]) (hB : B ≠ 0) :
    valuationStrictBound b true s k (algebraMapIntermediateField_5 l b A B -
        matrixIdentity_10 l b (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B)) ≤
      valuationStrictBound b true s k (p : hcoordEachInl p) *
        valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B) := by
  have hM := RatFunc.denom_ne_zero (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B)
  have hB' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B ≠ 0 := by simpa using hB
  have transcendentalZMod := RatFunc.num_div_denom
    (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B)
  set g := algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) A / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) B with hg
  have hM' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ≠ 0 := by simpa using hM
  have hPowIdentity_9 : A * g.denom = g.num * B := by
    apply IsFractionRing.injective (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)
    rw [map_mul, map_mul]
    rw [hg, div_eq_div_iff hM' hB'] at transcendentalZMod
    exact transcendentalZMod.symm
  have e : algebraMapIntermediateField_5 l b A B - matrixIdentity_10 l b g =
      -(algebraMapIntermediateField_5 l b (A * g.denom) (B * g.denom) - algebraMapIntermediateField_5 l b A B) +
        (algebraMapIntermediateField_5 l b (g.num * B) (g.denom * B) - algebraMapIntermediateField_5 l b g.num g.denom) := by
    rw [matrixIdentityEqNum, hPowIdentity_9, mul_comm B g.denom]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact mulLeAlgebraMap_2 l hl b s k A B g.denom hB hM
  · have := mulLeAlgebraMap_2 l hl b s k g.num g.denom B hM hB
    rwa [transcendentalZMod] at this

theorem powEqAdd_24 {F : Type*} [Field F] (a bbImpl c e uniformPointsSucc dbImpl supportEqUpdate de sumMemSubmodule denomInProof_3 hValuationSubringIdentity_3 denomInProof_2 : F)
    (hb : bbImpl ≠ 0) (he : e ≠ 0) :
    ((bbImpl * e) * sumMemSubmodule - (a * e + c * bbImpl) * denomInProof_2) / (bbImpl * e) ^ 2 - (bbImpl * uniformPointsSucc - a * dbImpl) / bbImpl ^ 2 -
        (e * supportEqUpdate - c * de) / e ^ 2 =
      (sumMemSubmodule - denomInProof_3 - hValuationSubringIdentity_3) / (bbImpl * e) + (denomInProof_3 - a * de - uniformPointsSucc * e) / (bbImpl * e) +
        (hValuationSubringIdentity_3 - c * dbImpl - supportEqUpdate * bbImpl) / (bbImpl * e) -
        (a * e + c * bbImpl) * (denomInProof_2 - bbImpl * de - dbImpl * e) / ((bbImpl * e) * (bbImpl * e)) := by
  field_simp
  ring

theorem powEqMul_63 {F : Type*} [Field F] (a bbImpl c e uniformPointsSucc dbImpl supportEqUpdate de denomInProof_4 denomInProof_2 : F)
    (hb : bbImpl ≠ 0) (he : e ≠ 0) :
    ((bbImpl * e) * denomInProof_4 - (a * c) * denomInProof_2) / (bbImpl * e) ^ 2 - a / bbImpl * ((e * supportEqUpdate - c * de) / e ^ 2) -
        c / e * ((bbImpl * uniformPointsSucc - a * dbImpl) / bbImpl ^ 2) =
      (denomInProof_4 - a * supportEqUpdate - uniformPointsSucc * c) / (bbImpl * e) -
        (a * c) * (denomInProof_2 - bbImpl * de - dbImpl * e) / ((bbImpl * e) * (bbImpl * e)) := by
  field_simp
  ring

theorem algebraMapBound_56 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (x : hcoordEachInl p) (X H : (intermediateFieldInProof_13 p)[X]) :
    valuationStrictBound b true s k (x * (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b (X * H)) -
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b H) -
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b X) * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)) ≤
      valuationStrictBound b true s k (p : hcoordEachInl p) *
        valuationStrictBound b true s k (x * (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)) := by
  have hm := intermediateFieldLeLog_3 l hl b s k X H
  simp only [← algebraMapIdentity_437, map_sub, map_mul] at hm
  rw [logIdentity_170, map_mul, map_mul]
  calc _ ≤ valuationStrictBound b true s k x * (mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 *
        (valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X) *
          valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H))) := mul_le_mul_right hm _
    _ = _ := by
      rw [Valuation.map_mul (valuationStrictBound b true s k) (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X)]
      exact mul_left_comm _ _ _

theorem algebraMapLeMax_3 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (X H : (intermediateFieldInProof_13 p)[X]) :
    valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b (X + H)) -
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b X) - algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b H)) ≤
      valuationStrictBound b true s k (p : hcoordEachInl p) * max (valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) X))
        (valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) H)) := by
  have ha := intermediateFieldLeLog_4 l hl b s k X H
  simp only [← algebraMapIdentity_437, map_sub] at ha
  rwa [logIdentity_170]

theorem matrixIdentityLeMax {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (g h : hcoordEachInl p) :
    valuationStrictBound b true s k (matrixIdentity_10 l b (g + h) - matrixIdentity_10 l b g - matrixIdentity_10 l b h) ≤
      valuationStrictBound b true s k (p : hcoordEachInl p) * max (valuationStrictBound b true s k g) (valuationStrictBound b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ≠ 0 := by simpa using hB
  have hEImpl : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom ≠ 0 := by simpa using hE
  have hsum : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (g.num * h.denom + h.num * g.denom) /
      algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (g.denom * h.denom) = g + h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_add, map_mul]; field_simp
  have hR := matrixIdentityLeAlgebraMap_2 l hl b s k (g.num * h.denom + h.num * g.denom) (g.denom * h.denom)
    (mul_ne_zero hB hE)
  rw [hsum] at hR
  have e : matrixIdentity_10 l b (g + h) - matrixIdentity_10 l b g - matrixIdentity_10 l b h =
      -(algebraMapIntermediateField_5 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) - matrixIdentity_10 l b (g + h)) +
        (algebraMapIntermediateField_5 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) -
          algebraMapIntermediateField_5 l b g.num g.denom - algebraMapIntermediateField_5 l b h.num h.denom) := by
    rw [matrixIdentityEqNum l b g, matrixIdentityEqNum l b h]; ring
  rw [e]
  have hmax : valuationStrictBound b true s k (g + h) ≤ max (valuationStrictBound b true s k g) (valuationStrictBound b true s k h) :=
    Valuation.map_add _ _ _
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR.trans (mul_le_mul_right hmax _)
  simp only [algebraMapIntermediateField_5]
  rw [map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.denom h.denom,
    map_add (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) (g.num * h.denom) (h.num * g.denom),
    map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.num h.denom,
    map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) h.num g.denom,
    powEqAdd_24 _ _ _ _ _ _ _ _ _ (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b (g.num * h.denom)))
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l b (h.num * g.denom))) _ hB' hEImpl]
  have hMulIdentity_13 : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom /
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom) = g := by
    conv_rhs => rw [← hg]
    field_simp
  have houseInProof_9 : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom /
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom) = h := by
    conv_rhs => rw [← hh]
    field_simp
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · have ha := algebraMapLeMax_3 l hl b s k (g.num * h.denom) (h.num * g.denom)
    rw [map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.num h.denom,
      map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) h.num g.denom] at ha
    exact maxBound_186 _ _ _ _ _ _ _ _ ha hMulIdentity_13 houseInProof_9
  · have hm := algebraMapBound_56 l hl b s k 1 g.num h.denom
    rw [one_mul, one_mul] at hm
    exact (mulBoundInProof_439 _ _ _ _ _ _ hm hMulIdentity_13).trans (mul_le_mul_right (le_max_left _ _) _)
  · have hm := algebraMapBound_56 l hl b s k 1 h.num g.denom
    rw [one_mul, one_mul] at hm
    exact (mulBoundInProof_439 _ _ _ _ _ _ hm houseInProof_9).trans (mul_le_mul_right (le_max_right _ _) _)
  · have hm := algebraMapBound_56 l hl b s k
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom +
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom) g.denom h.denom
    refine (mulBoundInProof_439 _ _ _ _ _ (g + h) hm ?_).trans (mul_le_mul_right hmax _)
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem matrixIdentityLeMul_6 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) (g h : hcoordEachInl p) :
    valuationStrictBound b true s k (matrixIdentity_10 l b (g * h) - g * matrixIdentity_10 l b h - h * matrixIdentity_10 l b g) ≤
      valuationStrictBound b true s k (p : hcoordEachInl p) * (valuationStrictBound b true s k g * valuationStrictBound b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ≠ 0 := by simpa using hB
  have hEImpl : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom ≠ 0 := by simpa using hE
  have hprodImpl : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (g.num * h.num) /
      algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (g.denom * h.denom) = g * h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_mul]; field_simp
  have hR := matrixIdentityLeAlgebraMap_2 l hl b s k (g.num * h.num) (g.denom * h.denom) (mul_ne_zero hB hE)
  rw [hprodImpl] at hR
  rw [← Valuation.map_mul (valuationStrictBound b true s k) g h]
  have e : matrixIdentity_10 l b (g * h) - g * matrixIdentity_10 l b h - h * matrixIdentity_10 l b g =
      -(algebraMapIntermediateField_5 l b (g.num * h.num) (g.denom * h.denom) - matrixIdentity_10 l b (g * h)) +
        (algebraMapIntermediateField_5 l b (g.num * h.num) (g.denom * h.denom) -
          algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom *
            algebraMapIntermediateField_5 l b h.num h.denom -
          algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.num / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.denom *
            algebraMapIntermediateField_5 l b g.num g.denom) := by
    rw [hg, hh, matrixIdentityEqNum l b g, matrixIdentityEqNum l b h]; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR
  simp only [algebraMapIntermediateField_5]
  rw [map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.denom h.denom,
    map_mul (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)) g.num h.num,
    powEqMul_63 _ _ _ _ _ _ _ _ _ _ hB' hEImpl]
  refine Valuation.map_sub_le _ ?_ ?_
  · have hm := algebraMapBound_56 l hl b s k 1 g.num h.num
    rw [one_mul, one_mul] at hm
    refine mulBoundInProof_439 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
  · have hm := algebraMapBound_56 l hl b s k
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) h.num) g.denom h.denom
    refine mulBoundInProof_439 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem matrixIdentityLeMul_3 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p)
    (s : ℝ) (k : ℤ) :
    valuationStrictBound b true s k (matrixIdentity_10 l b (p : hcoordEachInl p) - p) ≤
      valuationStrictBound b true s k (p : hcoordEachInl p) * valuationStrictBound b true s k (p : hcoordEachInl p) := by
  have hp0 : (p : intermediateFieldInProof_13 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C (p : intermediateFieldInProof_13 p)) / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) 1 =
      (p : hcoordEachInl p) := by simp
  have hR := matrixIdentityLeAlgebraMap_2 l hl b s k (C (p : intermediateFieldInProof_13 p)) 1 one_ne_zero
  rw [hp] at hR
  have hQ : algebraMapIntermediateField_5 l b (C (p : intermediateFieldInProof_13 p)) 1 - (p : hcoordEachInl p) =
      algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C ((p : intermediateFieldInProof_13 p) * (l p - 1 - l 1))) := by
    unfold algebraMapIntermediateField_5
    rw [← C_1, intermediateFieldEqMul_2, intermediateFieldEqMul_2]
    simp only [map_one, one_mul, one_pow, div_one, mul_sub, mul_one, map_sub, map_mul]
    simp
    ring
  have e : matrixIdentity_10 l b (p : hcoordEachInl p) - p =
      -(algebraMapIntermediateField_5 l b (C (p : intermediateFieldInProof_13 p)) 1 - matrixIdentity_10 l b (p : hcoordEachInl p)) +
        (algebraMapIntermediateField_5 l b (C (p : intermediateFieldInProof_13 p)) 1 - p) := by ring
  rw [e]
  refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact hR) ?_
  rw [hQ, algebraMapIdentity_437, logIdentity_170]
  have h1 : ‖l 1‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ := by
    have := hl.1 1 1 one_ne_zero one_ne_zero
    rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
  have h2 : ‖l p - 1 - l 1‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ := by
    rw [sub_eq_add_neg (l p - 1)]
    exact (normLeMax_16 _ _).trans (max_le hl.2.2 (by rwa [norm_neg]))
  by_cases he : (p : intermediateFieldInProof_13 p) * (l p - 1 - l 1) = 0
  · rw [he, C_0]
    simp [inrLeValuation, ex]
  rw [logIdentity_192 b _ s k he]
  have hb : ‖(p : intermediateFieldInProof_13 p) * (l p - 1 - l 1)‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * ‖(p : intermediateFieldInProof_13 p)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  simpa using logBound_554 s k 0 _ _ he hp0 hb

theorem matrixIdentity_1300 (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (b : intermediateFieldInProof_13 p) (s : ℝ)
    (k : ℤ) : IsHomogeneousSubalgebraCondition p (valuationStrictBound b true s k) (matrixIdentity_10 l b) :=
  ⟨matrixIdentityLeMax l hl b s k, matrixIdentityLeMul_6 l hl b s k, matrixIdentityLeMul_3 l hl b s k⟩

theorem normLeMax_11 {p : ℕ} [Fact p.Prime] (x y : intermediateFieldInProof_13 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem mulEqAdd_180 (x y : ℝ) : mk x 0 * mk y 0 = mk (x + y) 0 := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem unfoldWithZeroLe_8 {x y : ℝ} (h : x ≤ y) : mk x 0 ≤ mk y 0 := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_mono ⟨h, le_rfl⟩

theorem powEqMul_102 (x : ℝ) (n : ℕ) : mk x 0 ^ n = mk (n * x) 0 := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, mulEqAdd_180]
    congr 1
    push_cast
    ring

theorem sumLeM_6 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → intermediateFieldInProof_13 p)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (normLeMax_11 _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem normLeIntermediateField {p : ℕ} [Fact p.Prime] {l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p} (hl : IntermediateFieldMaxCondition p l) :
    ‖l 1‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ := by
  have h := hl.1 1 1 one_ne_zero one_ne_zero
  have e : l (1 * 1) - l 1 - l 1 = -l 1 := by rw [mul_one]; ring
  rwa [e, norm_neg] at h

theorem intermediateFieldLeOne {p : ℕ} [Fact p.Prime] (j : ℕ) : ‖(j : intermediateFieldInProof_13 p)‖ ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    exact (normLeMax_11 _ _).trans (max_le ih norm_one.le)

theorem intermediateFieldBound_11 {p : ℕ} [Fact p.Prime] {l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p} (hl : IntermediateFieldMaxCondition p l) (j : ℕ) :
    ‖(j : intermediateFieldInProof_13 p) * l j‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 := hl.2.1 (j : intermediateFieldInProof_13 p) 1
    have hm : max ‖(j : intermediateFieldInProof_13 p)‖ ‖(1 : intermediateFieldInProof_13 p)‖ ≤ 1 := max_le (intermediateFieldLeOne j) norm_one.le
    have h3 : ‖((j : intermediateFieldInProof_13 p) + 1) * l ((j : intermediateFieldInProof_13 p) + 1) - (j : intermediateFieldInProof_13 p) * l j - 1 * l 1‖ ≤
        ‖(p : intermediateFieldInProof_13 p)‖ :=
      h2.trans ((mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans (le_of_eq (mul_one _)))
    have e : ((j + 1 : ℕ) : intermediateFieldInProof_13 p) * l ((j + 1 : ℕ) : intermediateFieldInProof_13 p) =
        (((j : intermediateFieldInProof_13 p) + 1) * l ((j : intermediateFieldInProof_13 p) + 1) - (j : intermediateFieldInProof_13 p) * l j - 1 * l 1) +
          ((j : intermediateFieldInProof_13 p) * l j + 1 * l 1) := by push_cast; ring
    rw [e]
    refine (normLeMax_11 _ _).trans (max_le h3 ((normLeMax_11 _ _).trans (max_le ih ?_)))
    simpa using normLeIntermediateField hl

theorem intermediateFieldBound_13 {p : ℕ} [Fact p.Prime] {l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p} (hl : IntermediateFieldMaxCondition p l) {β : intermediateFieldInProof_13 p}
    (hβ : β ≠ 0) (m : ℕ) : ‖l (β ^ m) - (m : intermediateFieldInProof_13 p) * l β‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ := by
  induction m with
  | zero => simpa using normLeIntermediateField hl
  | succ m ih =>
    have h := hl.1 (β ^ m) β (pow_ne_zero _ hβ) hβ
    have e : l (β ^ (m + 1)) - ((m + 1 : ℕ) : intermediateFieldInProof_13 p) * l β =
        (l (β ^ m * β) - l (β ^ m) - l β) + (l (β ^ m) - (m : intermediateFieldInProof_13 p) * l β) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact (normLeMax_11 _ _).trans (max_le h ih)

theorem sumLeIntermediateField {p : ℕ} [Fact p.Prime] {l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p} (hl : IntermediateFieldMaxCondition p l) {ι : Type*}
    (s : Finset ι) (f : ι → intermediateFieldInProof_13 p) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hi' := h i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, ‖f j‖ ≤ M := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hS := sumLeM_6 s f hM hs
    have h3 : ‖(f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
        (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * M :=
      (hl.2.1 (f i) (∑ j ∈ s, f j)).trans
        (mul_le_mul_of_nonneg_left (max_le hi' hS) (norm_nonneg _))
    have e : (f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) -
        (f i * l (f i) + ∑ j ∈ s, f j * l (f j)) =
        ((f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
          (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)) +
        ((∑ j ∈ s, f j) * l (∑ j ∈ s, f j) - ∑ j ∈ s, f j * l (f j)) := by ring
    rw [e]
    exact (normLeMax_11 _ _).trans (max_le h3 (ih hs))

theorem intermediateFieldBound_14 {p : ℕ} [Fact p.Prime] {l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p} (hl : IntermediateFieldMaxCondition p l) (c β : intermediateFieldInProof_13 p)
    (hβ : β ≠ 0) (n k : ℕ) {M : ℝ} (hM : 0 ≤ M) (hc : k ≤ n → ‖c * β ^ (n - k)‖ ≤ M) :
    ‖c * (n.choose k : intermediateFieldInProof_13 p) * β ^ (n - k) * l (c * (n.choose k : intermediateFieldInProof_13 p) * β ^ (n - k)) -
      c * (n.choose k : intermediateFieldInProof_13 p) * β ^ (n - k) * (l c + ((n - k : ℕ) : intermediateFieldInProof_13 p) * l β)‖ ≤
      ‖(p : intermediateFieldInProof_13 p)‖ * M := by
  have hPDvdM : 0 ≤ ‖(p : intermediateFieldInProof_13 p)‖ * M := mul_nonneg (norm_nonneg _) hM
  by_cases hknImpl : k ≤ n
  swap
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hknImpl)]
    simpa using hPDvdM
  by_cases hc0 : c = 0
  · simpa [hc0] using hPDvdM
  set C : intermediateFieldInProof_13 p := (n.choose k : intermediateFieldInProof_13 p) with hCdef
  set q : intermediateFieldInProof_13 p := β ^ (n - k) with hq
  have hC0Impl : C ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hknImpl).ne'
  have hq0Impl : q ≠ 0 := pow_ne_zero _ hβ
  have shortInProof_3 : ‖C‖ ≤ 1 := intermediateFieldLeOne _
  have hT : ‖c * C * q‖ ≤ M := by
    have := hc hknImpl
    rw [norm_mul] at this
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖C‖ * ‖q‖ ≤ ‖c‖ * 1 * ‖q‖ := by gcongr
      _ ≤ M := by rw [mul_one]; exact this
  have e : c * C * q * l (c * C * q) - c * C * q * (l c + ((n - k : ℕ) : intermediateFieldInProof_13 p) * l β) =
      ((c * C * q * (l (c * (C * q)) - l c - l (C * q)) +
        c * C * q * (l (C * q) - l C - l q)) +
        c * C * q * (l q - ((n - k : ℕ) : intermediateFieldInProof_13 p) * l β)) + c * q * (C * l C) := by
    rw [← mul_assoc c C q]; ring
  rw [e]
  have b1Impl : ‖c * C * q * (l (c * (C * q)) - l c - l (C * q))‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : intermediateFieldInProof_13 p)‖]
    exact mul_le_mul hT (hl.1 _ _ hc0 (mul_ne_zero hC0Impl hq0Impl)) (norm_nonneg _) hM
  have b2Impl : ‖c * C * q * (l (C * q) - l C - l q)‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : intermediateFieldInProof_13 p)‖]
    exact mul_le_mul hT (hl.1 _ _ hC0Impl hq0Impl) (norm_nonneg _) hM
  have b3Impl : ‖c * C * q * (l q - ((n - k : ℕ) : intermediateFieldInProof_13 p) * l β)‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : intermediateFieldInProof_13 p)‖]
    exact mul_le_mul hT (intermediateFieldBound_13 hl hβ _) (norm_nonneg _) hM
  have b4Impl : ‖c * q * (C * l C)‖ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : intermediateFieldInProof_13 p)‖]
    exact mul_le_mul (hc hknImpl) (intermediateFieldBound_11 hl _) (norm_nonneg _) hM
  exact (normLeMax_11 _ _).trans (max_le ((normLeMax_11 _ _).trans
    (max_le ((normLeMax_11 _ _).trans (max_le b1Impl b2Impl)) b3Impl)) b4Impl)

theorem algebraMapIdentity_382 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s : ℝ) (P : (intermediateFieldInProof_13 p)[X]) :
    valuationStrictBound a true s 0 (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation a true s 0 P :=
  Classical.choose_spec (intermediateFieldIdentity_55 p a true s 0) P

theorem logLeAlgebraMap {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s : ℝ) (P : (intermediateFieldInProof_13 p)[X]) (n : ℕ)
    (hn : (ex a P).coeff n ≠ 0) :
    mk (Real.log ‖(ex a P).coeff n‖ + n * s) 0 ≤
      valuationStrictBound a true s 0 (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) := by
  rw [algebraMapIdentity_382]
  unfold inrLeValuation
  have h := Finset.le_sup (f := fun n : ℕ => mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) +
    (n : ℝ) * s) (0 * (n : ℤ))) (mem_support_iff.mpr hn)
  simpa using h

theorem algebraMapBound_54 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s t : ℝ) (P : (intermediateFieldInProof_13 p)[X])
    (h : ∀ n, (ex a P).coeff n ≠ 0 → Real.log ‖(ex a P).coeff n‖ + n * s ≤ t) :
    valuationStrictBound a true s 0 (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) ≤ mk t 0 := by
  rw [algebraMapIdentity_382]
  unfold inrLeValuation
  refine Finset.sup_le fun n hn => ?_
  simp only [↓reduceIte, zero_mul]
  exact unfoldWithZeroLe_8 (h n (mem_support_iff.mp hn))

theorem algebraMapBound_24 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s t : ℝ) (e : intermediateFieldInProof_13 p)
    (he : ‖e‖ ≤ Real.exp t) :
    valuationStrictBound a true s 0 (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C e)) ≤ mk t 0 := by
  refine algebraMapBound_54 a s t _ fun n hn => ?_
  simp only [ex, C_comp, coeff_C] at hn ⊢
  split_ifs at hn ⊢ with h0
  · subst h0
    have hpos : 0 < ‖e‖ := norm_pos_iff.mpr hn
    simpa using (Real.log_le_iff_le_exp hpos).mpr he
  · exact absurd rfl hn

theorem logBound_534 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s : ℝ) :
    mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 ≤ valuationStrictBound a true s 0 (p : hcoordEachInl p) := by
  have hp : (p : intermediateFieldInProof_13 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have e : (p : hcoordEachInl p) = algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C (p : intermediateFieldInProof_13 p)) := by simp
  have h := logLeAlgebraMap a s (C (p : intermediateFieldInProof_13 p)) 0 (by simpa [ex] using hp)
  rw [e]
  simpa [ex] using h

theorem algebraMapBound_57 {p : ℕ} [Fact p.Prime] (a b : intermediateFieldInProof_13 p) (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) :
    valuationStrictBound a true s 0 (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (X - C b)) ≤ mk s 0 := by
  refine algebraMapBound_54 a s s _ fun n hn => ?_
  rcases n with _ | _ | n
  · simp only [ex, sub_comp, X_comp, C_comp, coeff_sub, coeff_add, coeff_X_zero, coeff_C_zero,
      zero_add] at hn ⊢
    have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr hn
    rw [norm_sub_rev] at hpos
    have := (Real.log_le_iff_le_exp hpos).mpr hb
    rw [norm_sub_rev]
    simpa using this
  · simp [ex, coeff_X] at hn ⊢
  · exfalso
    apply hn
    simp [ex, coeff_X]

theorem algebraMapBound_58 {p : ℕ} [Fact p.Prime] (a b : intermediateFieldInProof_13 p) (s t : ℝ) (hb : ‖b - a‖ ≤ Real.exp s)
    (N : ℕ) (e : ℕ → intermediateFieldInProof_13 p) (h : ∀ k ∈ Finset.range N, ‖e k‖ ≤ Real.exp (t - k * s)) :
    valuationStrictBound a true s 0 (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (∑ k ∈ Finset.range N, C (e k) * (X - C b) ^ k)) ≤
      mk t 0 := by
  rw [map_sum]
  refine Valuation.map_sum_le _ fun k hk => ?_
  rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
  calc _ ≤ mk (t - k * s) 0 * mk s 0 ^ k :=
        mul_le_mul' (algebraMapBound_24 a s _ _ (h k hk)) (pow_le_pow_left' (algebraMapBound_57 a b s hb) k)
    _ = mk t 0 := by
        rw [powEqMul_102, mulEqAdd_180]
        congr 1
        ring

theorem natDegreeIdentity_20 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) :
    (ex a P).natDegree = P.natDegree := by
  rw [ex, ← taylor_apply, natDegree_taylor]

theorem coeffEqRange_14 {p : ℕ} [Fact p.Prime] (a b : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) (k : ℕ) :
    (ex b P).coeff k = ∑ n ∈ Finset.range (P.natDegree + 1),
      (ex a P).coeff n * (n.choose k : intermediateFieldInProof_13 p) * (b - a) ^ (n - k) := by
  have e1 : ex b P = taylor (b - a) (ex a P) := by
    simp only [ex, ← taylor_apply, taylor_taylor, sub_add_cancel]
  rw [e1, taylor_coeff, hasseDeriv_apply, eval_sum,
    sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
      (by rw [natDegreeIdentity_20]; exact Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval_monomial]
  ring

theorem rangeIdentity_263 {p : ℕ} [Fact p.Prime] (N : ℕ) (f : ℕ → intermediateFieldInProof_13 p) (q : (intermediateFieldInProof_13 p)[X]) :
    (∑ n ∈ Finset.range N, C (f n) * X ^ n).comp q = ∑ n ∈ Finset.range N, C (f n) * q ^ n := by
  simp [sum_comp, mul_comp]

theorem intermediateFieldEqRange {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) :
    intermediateFieldInProof_79 l b P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C ((ex b P).coeff k * l ((ex b P).coeff k)) * (X - C b) ^ k := by
  rw [intermediateFieldInProof_79, sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
    (by rw [natDegreeIdentity_20]; exact Nat.lt_succ_self _), rangeIdentity_263]

theorem pEqRange_3 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) :
    P = ∑ n ∈ Finset.range (P.natDegree + 1), C ((ex a P).coeff n) * (X - C a) ^ n := by
  have e1 : P = (ex a P).comp (X - C a) := by
    rw [ex, comp_assoc]
    simp
  conv_lhs => rw [e1, as_sum_range_C_mul_X_pow' (ex a P)
    (by rw [natDegreeIdentity_20]; exact Nat.lt_succ_self (P.natDegree))]
  rw [rangeIdentity_263]

theorem rangeEqPow_28 {p : ℕ} [Fact p.Prime] (a b : intermediateFieldInProof_13 p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N, C ((n.choose k : intermediateFieldInProof_13 p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      (X - C a) ^ n := by
  have e : X - C a = (X - C b) + C (b - a) := by rw [C_sub]; ring
  have hsub : Finset.range (n + 1) ⊆ Finset.range N := fun x hx => by
    simp only [Finset.mem_range] at hx ⊢; omega
  rw [e, add_pow, ← Finset.sum_subset hsub (fun k _ hk => ?_)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem rangeEqIntermediateField_2 {p : ℕ} [Fact p.Prime] (a b : intermediateFieldInProof_13 p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N,
      C (((n - k : ℕ) : intermediateFieldInProof_13 p) * (n.choose k : intermediateFieldInProof_13 p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      C (b - a) * (n : (intermediateFieldInProof_13 p)[X]) * (X - C a) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  rw [Nat.add_one_sub_one, ← rangeEqPow_28 a b N m (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnatImpl : ((m + 1 - k : ℕ) : intermediateFieldInProof_13 p) * ((m + 1).choose k : intermediateFieldInProof_13 p) =
      ((m + 1 : ℕ) : intermediateFieldInProof_13 p) * (m.choose k : intermediateFieldInProof_13 p) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm, ← Nat.choose_mul_succ_eq, mul_comm]
  by_cases hk : k ≤ m
  · have hp : (b - a) ^ (m + 1 - k) = (b - a) * (b - a) ^ (m - k) := by
      rw [Nat.sub_add_comm hk, pow_succ, mul_comm]
    rw [hnatImpl, hp]
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [not_le] at hk
    have h0 : ((m + 1 - k : ℕ) : intermediateFieldInProof_13 p) * ((m + 1).choose k : intermediateFieldInProof_13 p) = 0 := by
      rw [hnatImpl, Nat.choose_eq_zero_of_lt hk]; simp
    rw [h0, Nat.choose_eq_zero_of_lt hk]
    simp

theorem derivativeEqRange_2 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) :
    derivative P = ∑ n ∈ Finset.range (P.natDegree + 1),
      C ((ex a P).coeff n) * ((n : (intermediateFieldInProof_13 p)[X]) * (X - C a) ^ (n - 1)) := by
  conv_lhs => rw [pEqRange_3 a P]
  rw [derivative_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derivative_C_mul, derivative_pow]
  simp

theorem rangeIdentity_222 {p : ℕ} [Fact p.Prime] (N : ℕ) (w : ℕ → intermediateFieldInProof_13 p) (u : ℕ → ℕ → intermediateFieldInProof_13 p)
    (Y : (intermediateFieldInProof_13 p)[X]) :
    ∑ n ∈ Finset.range N, C (w n) * ∑ k ∈ Finset.range N, C (u n k) * Y ^ k =
      ∑ k ∈ Finset.range N, C (∑ n ∈ Finset.range N, w n * u n k) * Y ^ k := by
  simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  rw [C_mul]
  ring

theorem intermediateFieldEqRange_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (a b : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) :
    intermediateFieldInProof_79 l b P - intermediateFieldInProof_79 l a P - C ((b - a) * l (b - a)) * derivative P =
      ∑ k ∈ Finset.range (P.natDegree + 1), C ((ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : intermediateFieldInProof_13 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : intermediateFieldInProof_13 p) * l (b - a))) *
        (X - C b) ^ k := by
  have hA : intermediateFieldInProof_79 l a P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l ((ex a P).coeff n) *
        ((n.choose k : intermediateFieldInProof_13 p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [intermediateFieldEqRange l a P, ← rangeIdentity_222]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [rangeEqPow_28 a b _ n (Finset.mem_range.mp hn)]
  have hB : C ((b - a) * l (b - a)) * derivative P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l (b - a) *
        (((n - k : ℕ) : intermediateFieldInProof_13 p) * (n.choose k : intermediateFieldInProof_13 p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [derivativeEqRange_2 a P, Finset.mul_sum _ _ (C ((b - a) * l (b - a))), ← rangeIdentity_222]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [rangeEqIntermediateField_2 a b _ n (Finset.mem_range.mp hn)]
    rw [C_mul, C_mul]
    ring
  rw [intermediateFieldEqRange l b P, hA, hB, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_mul, ← sub_mul, ← C_sub, ← C_sub]
  congr 2
  rw [sub_sub, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring

theorem normLeExp_45 {p : ℕ} [Fact p.Prime] (c β : intermediateFieldInProof_13 p) (s L : ℝ) (n k : ℕ) (hknImpl : k ≤ n)
    (hc : ‖c‖ ≤ Real.exp (L - n * s)) (hβ : ‖β‖ ≤ Real.exp s) :
    ‖c * β ^ (n - k)‖ ≤ Real.exp (L - k * s) := by
  rw [norm_mul, norm_pow]
  calc ‖c‖ * ‖β‖ ^ (n - k) ≤ Real.exp (L - n * s) * Real.exp s ^ (n - k) := by gcongr
    _ = Real.exp (L - k * s) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hknImpl]
      congr 1
      ring

theorem algebraMapBound_51 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (a b : intermediateFieldInProof_13 p)
    (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) (hba : b ≠ a) (P : (intermediateFieldInProof_13 p)[X]) :
    valuationStrictBound a true s 0 (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)
      (intermediateFieldInProof_79 l b P - intermediateFieldInProof_79 l a P - C ((b - a) * l (b - a)) * derivative P)) ≤
      valuationStrictBound a true s 0 (p : hcoordEachInl p) * valuationStrictBound a true s 0 (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) := by
  by_cases hP : P = 0
  · subst hP
    simp [intermediateFieldInProof_79, ex]
  have hex : ex a P ≠ 0 := by
    intro h
    apply hP
    rw [pEqRange_3 a P]
    simp [h]
  obtain ⟨n0, hn0Impl, hmax⟩ := Finset.exists_max_image (ex a P).support
    (fun n => Real.log ‖(ex a P).coeff n‖ + n * s) (Polynomial.nonempty_support_iff.mpr hex)
  have hc : ∀ n, ‖(ex a P).coeff n‖ ≤
      Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - n * s) := by
    intro n
    by_cases h0 : (ex a P).coeff n = 0
    · rw [h0, norm_zero]; exact (Real.exp_pos _).le
    · have h1 := hmax n (mem_support_iff.mpr h0)
      have hpos : 0 < ‖(ex a P).coeff n‖ := norm_pos_iff.mpr h0
      rw [← Real.log_le_iff_le_exp hpos]
      linarith
  have hβ : b - a ≠ 0 := sub_ne_zero.mpr hba
  have hp : (p : intermediateFieldInProof_13 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hErrBound : ∀ k ∈ Finset.range (P.natDegree + 1),
      ‖(ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : intermediateFieldInProof_13 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : intermediateFieldInProof_13 p) * l (b - a))‖ ≤
        Real.exp (Real.log ‖(p : intermediateFieldInProof_13 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s) := by
    intro k _
    have hM : 0 ≤ Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
      (Real.exp_pos _).le
    have hT : ∀ n ∈ Finset.range (P.natDegree + 1),
        ‖(ex a P).coeff n * (n.choose k : intermediateFieldInProof_13 p) * (b - a) ^ (n - k)‖ ≤
          Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      intro n _
      by_cases hknImpl : k ≤ n
      · have h1 := normLeExp_45 _ _ s _ n k hknImpl (hc n) hb
        rw [norm_mul, norm_mul]
        rw [norm_mul] at h1
        calc _ ≤ ‖(ex a P).coeff n‖ * 1 * ‖(b - a) ^ (n - k)‖ := by
              gcongr
              exact intermediateFieldLeOne _
          _ ≤ _ := by rw [mul_one]; exact h1
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp hknImpl)]
        simpa using hM
    have h1 := sumLeIntermediateField hl (Finset.range (P.natDegree + 1))
      (fun n => (ex a P).coeff n * (n.choose k : intermediateFieldInProof_13 p) * (b - a) ^ (n - k)) hM hT
    rw [← coeffEqRange_14] at h1
    have h2 : ‖∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : intermediateFieldInProof_13 p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : intermediateFieldInProof_13 p) * (b - a) ^ (n - k)) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : intermediateFieldInProof_13 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : intermediateFieldInProof_13 p) * l (b - a))‖ ≤
        ‖(p : intermediateFieldInProof_13 p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      rw [← Finset.sum_sub_distrib]
      exact sumLeM_6 _ _ (mul_nonneg (norm_nonneg _) hM) fun n _ =>
        intermediateFieldBound_14 hl _ _ hβ n k hM fun hknImpl => normLeExp_45 _ _ s _ n k hknImpl (hc n) hb
    have e : ∀ x y z : intermediateFieldInProof_13 p, x - z = (x - y) + (y - z) := fun x y z => by ring
    rw [e _ (∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : intermediateFieldInProof_13 p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : intermediateFieldInProof_13 p) * (b - a) ^ (n - k)))]
    calc _ ≤ ‖(p : intermediateFieldInProof_13 p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
          (normLeMax_11 _ _).trans (max_le h1 h2)
      _ = _ := by
          rw [show Real.log ‖(p : intermediateFieldInProof_13 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s =
            Real.log ‖(p : intermediateFieldInProof_13 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) by ring,
            Real.exp_add, Real.exp_log (norm_pos_iff.mpr hp)]
  rw [intermediateFieldEqRange_2]
  calc _ ≤ mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s)) 0 :=
        algebraMapBound_58 a b s _ hb _ _ hErrBound
    _ = mk (Real.log ‖(p : intermediateFieldInProof_13 p)‖) 0 * mk (Real.log ‖(ex a P).coeff n0‖ + n0 * s) 0 :=
        (mulEqAdd_180 _ _).symm
    _ ≤ _ := mul_le_mul' (logBound_534 a s) (logLeAlgebraMap a s P n0 (mem_support_iff.mp hn0Impl))

theorem matrixIdentityLeMul_8 (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (a b : intermediateFieldInProof_13 p) (s : ℝ)
    (hb : ‖b - a‖ ≤ Real.exp s) (g : hcoordEachInl p) :
    valuationStrictBound a true s 0 (matrixIdentity_10 l b g - matrixIdentity_10 l a g - algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) ((b - a) * l (b - a)) * D0Impl p g) ≤
      valuationStrictBound a true s 0 (p : hcoordEachInl p) * valuationStrictBound a true s 0 g := by
  by_cases hba : b = a
  · subst hba
    simp
  have hQ : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (intermediateFieldInProof_13 p)[X] (hcoordEachInl p))).mpr g.denom_ne_zero
  have hg : g = algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom :=
    (RatFunc.num_div_denom g).symm
  have hD : ∀ P : (intermediateFieldInProof_13 p)[X], D0Impl p (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) =
      algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (derivative P) := (Classical.choose_spec (ratFuncEqIntermediateField p)).2
  have hCc : ∀ x : intermediateFieldInProof_13 p, algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C x) = algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x :=
    fun x => by
      rw [IsScalarTower.algebraMap_apply (intermediateFieldInProof_13 p) (intermediateFieldInProof_13 p)[X] (hcoordEachInl p), Polynomial.algebraMap_eq]
  have hCastSuccIdentity : D0Impl p g = (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom *
      algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (derivative g.num) - algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num *
      algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (derivative g.denom)) /
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ^ 2 := by
    conv_lhs => rw [hg]
    rw [Derivation.leibniz_div, hD, hD, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  have key : matrixIdentity_10 l b g - matrixIdentity_10 l a g - algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) ((b - a) * l (b - a)) * D0Impl p g =
      (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)
        (intermediateFieldInProof_79 l b g.num - intermediateFieldInProof_79 l a g.num - C ((b - a) * l (b - a)) * derivative g.num) -
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)
        (intermediateFieldInProof_79 l b g.denom - intermediateFieldInProof_79 l a g.denom - C ((b - a) * l (b - a)) * derivative g.denom)) /
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ^ 2 := by
    unfold matrixIdentity_10
    rw [hCastSuccIdentity]
    simp only [map_sub, map_mul, hCc]
    ring
  set v := valuationStrictBound a true s 0
  have hA : v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom) ≠ 0 := (Valuation.ne_zero_iff v).mpr hQ
  have hnum : v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)
        (intermediateFieldInProof_79 l b g.num - intermediateFieldInProof_79 l a g.num - C ((b - a) * l (b - a)) * derivative g.num) -
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)
        (intermediateFieldInProof_79 l b g.denom - intermediateFieldInProof_79 l a g.denom - C ((b - a) * l (b - a)) * derivative g.denom)) ≤
      v (p : hcoordEachInl p) * v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num) *
        v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom) := by
    refine (Valuation.map_sub v _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom) *
            (v (p : hcoordEachInl p) * v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num)) :=
            mul_le_mul' le_rfl (algebraMapBound_51 l hl a b s hb hba g.num)
        _ = _ := by rw [mul_comm]
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num) *
            (v (p : hcoordEachInl p) * v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom)) :=
            mul_le_mul' le_rfl (algebraMapBound_51 l hl a b s hb hba g.denom)
        _ = _ := by rw [mul_left_comm, mul_assoc]
  rw [key]
  conv_rhs => rw [hg]
  rw [map_div₀, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
  calc _ ≤ v (p : hcoordEachInl p) * v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num) *
        v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom) * (v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom) ^ 2)⁻¹ :=
        mul_le_mul' hnum le_rfl
    _ = _ := by
      rw [pow_two, mul_inv_rev, ← mul_assoc, mul_assoc _ (v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom)),
        mul_inv_cancel₀ hA, mul_one, mul_assoc]

def fEqMvPolynomial {p : ℕ} [Fact p.Prime] (s : ℝ) (x : intermediateFieldInProof_13 p) : intermediateFieldInProof_13 p :=
  Classical.epsilon fun y => ‖y - x‖ < Real.exp s

abbrev IntermediateFieldExpCarrier {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s : ℝ) : Type :=
  Option {x : intermediateFieldInProof_13 p // ‖x - a‖ ≤ Real.exp s ∧ fEqMvPolynomial s x = x}

def intermediateFieldInProof_110 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (s : ℝ) (x : intermediateFieldInProof_13 p) : intermediateFieldInProof_13 p :=
  if ∃ y ∈ Z, ‖y - x‖ < Real.exp s then Classical.epsilon fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s
  else x

def intermediateFieldInProof_117 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (a : intermediateFieldInProof_13 p) (s : ℝ) : IntermediateFieldExpCarrier a s → intermediateFieldInProof_13 p
  | none => a
  | some x => intermediateFieldInProof_110 Z s x.1

def lamIdentityBlockSize {p : ℕ} [Fact p.Prime] {a : intermediateFieldInProof_13 p} {s : ℝ} : IntermediateFieldExpCarrier a s → ℤ
  | none => 1
  | some _ => -1

theorem mulEqAdd_167 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem unfoldWithZeroEq_2 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl

theorem xIdentity_158 (x : ℝ) (k : ℤ) : logLeNatAbs (mk x k) = x := by
  simp [logLeNatAbs, mk]

theorem primrecSuccIdentity_61 (x : ℝ) (k : ℤ) : primrecSucc (mk x k) = -k := by
  simp [primrecSucc, mk]

theorem valueEqZero_1171 : logLeNatAbs 0 = 0 := by simp [logLeNatAbs]

theorem primrecSuccEqZero_112 : primrecSucc 0 = 0 := by simp [primrecSucc]

theorem existsWithZeroNeZeroIffExists (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem iffUnfoldWithZero (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem uniformConditionEq_6 : (1 : Γ) = mk 0 0 := rfl

theorem subIdentity_341 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    logLeNatAbs (γ / δ) = logLeNatAbs γ - logLeNatAbs δ := by
  obtain ⟨x, k, rfl⟩ := existsWithZeroNeZeroIffExists γ hγ
  obtain ⟨y, j, rfl⟩ := existsWithZeroNeZeroIffExists δ hδ
  rw [div_eq_mul_inv, unfoldWithZeroEq_2, mulEqAdd_167]
  simp only [xIdentity_158]; ring

theorem primrecSuccIdentity_43 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    primrecSucc (γ / δ) = primrecSucc γ - primrecSucc δ := by
  obtain ⟨x, k, rfl⟩ := existsWithZeroNeZeroIffExists γ hγ
  obtain ⟨y, j, rfl⟩ := existsWithZeroNeZeroIffExists δ hδ
  rw [div_eq_mul_inv, unfoldWithZeroEq_2, mulEqAdd_167]
  simp only [primrecSuccIdentity_61]; ring

theorem algebraMapIdentity_582 {p : ℕ} [Fact p.Prime] (v : Valuation (hcoordEachInl p) Γ) (g : hcoordEachInl p)
    (hg : g ≠ 0) :
    v g = v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num) / v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom) ∧
    v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num) ≠ 0 ∧
    v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom) ≠ 0 := by
  refine ⟨by rw [← map_div₀, RatFunc.num_div_denom], ?_, ?_⟩
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _),
      RatFunc.num_eq_zero_iff]
    exact hg
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _)]
    exact RatFunc.denom_ne_zero g

theorem subIdentityEq_2 {p : ℕ} [Fact p.Prime] (v w : Valuation (hcoordEachInl p) Γ)
    (h : ∀ P, logLeNatAbs (v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P)) = logLeNatAbs (w (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P)))
    (g : hcoordEachInl p) : logLeNatAbs (v g) = logLeNatAbs (w g) := by
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨hvImpl, hv1, hv2Impl⟩ := algebraMapIdentity_582 v g hg
  obtain ⟨hw, hw1, hw2Impl⟩ := algebraMapIdentity_582 w g hg
  rw [hvImpl, hw, subIdentity_341 _ _ hv1 hv2Impl, subIdentity_341 _ _ hw1 hw2Impl, h, h]

theorem primrecSuccEqZero_19 {p : ℕ} [Fact p.Prime] (v : Valuation (hcoordEachInl p) Γ)
    (h : ∀ P, primrecSucc (v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P)) = 0) (g : hcoordEachInl p) : primrecSucc (v g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, primrecSuccEqZero_112]
  obtain ⟨hvImpl, hv1, hv2Impl⟩ := algebraMapIdentity_582 v g hg
  rw [hvImpl, primrecSuccIdentity_43 _ _ hv1 hv2Impl, h, h, sub_zero]

theorem algebraMapIdentity_472 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (intermediateFieldInProof_13 p)[X]) : valuationStrictBound a t s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation a t s k P := by
  unfold valuationStrictBound; exact Classical.choose_spec (intermediateFieldIdentity_55 p a t s k) P

theorem taylorIdentity_5 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) :
    ex a P = taylor a P := by
  rw [taylor_apply]; rfl

theorem valueNeZero_638 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) (h : P ≠ 0) :
    ex a P ≠ 0 := by
  rw [taylorIdentity_5, Ne, taylor_eq_zero]; exact h

theorem intermediateFieldEqZero_4 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (t : Bool) (s : ℝ) (k : ℤ) :
    inrLeValuation a t s k (0 : (intermediateFieldInProof_13 p)[X]) = 0 := by
  simp only [inrLeValuation, ex, zero_comp, support_zero, Finset.sup_empty]; rfl

theorem logIdentity_218 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ)
    (P : (intermediateFieldInProof_13 p)[X]) (h : P ≠ 0) : ∃ n ∈ (ex a P).support,
      inrLeValuation a true s k P = mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  unfold inrLeValuation
  exact Finset.exists_mem_eq_sup _ (nonempty_support_iff.mpr (valueNeZero_638 a P h)) _

theorem logBound_476 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ inrLeValuation a true s k P := by
  unfold inrLeValuation
  exact Finset.le_sup (f := fun n : ℕ =>
    mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))) hn

theorem logBound_546 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    Real.log ‖(ex a P).coeff n‖ + n * s ≤ logLeNatAbs (inrLeValuation a true s k P) := by
  have hP : P ≠ 0 := by
    rintro rfl; simp [ex] at hn
  obtain ⟨m, -, he⟩ := logIdentity_218 a s k P hP
  have hle := logBound_476 a s k P n hn
  rw [he] at hle ⊢
  rw [xIdentity_158]
  rcases (iffUnfoldWithZero _ _ _ _).mp hle with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem logLeM_4 {p : ℕ} [Fact p.Prime] (Q : (intermediateFieldInProof_13 p)[X]) (t : intermediateFieldInProof_13 p) (s M : ℝ)
    (ht : ‖t‖ ≤ Real.exp s) (hM : ∀ m, Q.coeff m ≠ 0 → Real.log ‖Q.coeff m‖ + m * s ≤ M)
    (n : ℕ) (hn : (taylor t Q).coeff n ≠ 0) : Real.log ‖(taylor t Q).coeff n‖ + n * s ≤ M := by
  have key : ‖(taylor t Q).coeff n‖ ≤ Real.exp (M - n * s) := by
    rw [taylor_coeff, eval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le ?_
    intro i _
    rw [hasseDeriv_coeff, norm_mul, norm_mul, norm_pow]
    by_cases hq : Q.coeff (i + n) = 0
    · rw [hq, norm_zero, mul_zero, zero_mul]; exact (Real.exp_pos _).le
    have h1 := hM _ hq
    have hc : ‖(((i + n).choose n : ℕ) : intermediateFieldInProof_13 p)‖ ≤ 1 :=
      IsUltrametricDist.norm_natCast_le_one (intermediateFieldInProof_13 p) _
    have hq' : ‖Q.coeff (i + n)‖ ≤ Real.exp (M - ((i + n : ℕ) : ℝ) * s) := by
      rw [← Real.exp_log (norm_pos_iff.mpr hq)]; exact Real.exp_le_exp.mpr (by linarith)
    have ht' : ‖t‖ ^ i ≤ Real.exp (i * s) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (norm_nonneg _) ht i
    calc ‖(((i + n).choose n : ℕ) : intermediateFieldInProof_13 p)‖ * ‖Q.coeff (i + n)‖ * ‖t‖ ^ i
        ≤ 1 * Real.exp (M - ((i + n : ℕ) : ℝ) * s) * Real.exp (i * s) := by gcongr
      _ = Real.exp (M - n * s) := by
        rw [one_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hpos : 0 < ‖(taylor t Q).coeff n‖ := norm_pos_iff.mpr hn
  have h2 := Real.log_le_log hpos key
  rw [Real.log_exp] at h2; linarith

theorem genIntermediateFieldEq_2 {p : ℕ} [Fact p.Prime] (a b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ)
    (hb : ‖b - a‖ ≤ Real.exp s) (P : (intermediateFieldInProof_13 p)[X]) :
    logLeNatAbs (inrLeValuation b true s k P) = logLeNatAbs (inrLeValuation a true s 0 P) := by
  by_cases hP : P = 0
  · subst hP; rw [intermediateFieldEqZero_4, intermediateFieldEqZero_4]
  have gen : ∀ (c d : intermediateFieldInProof_13 p) (k1Impl k2Impl : ℤ), ‖d - c‖ ≤ Real.exp s →
      logLeNatAbs (inrLeValuation d true s k1Impl P) ≤ logLeNatAbs (inrLeValuation c true s k2Impl P) := by
    intro c d k1Impl k2Impl hcd
    obtain ⟨n, hn, he⟩ := logIdentity_218 d s k1Impl P hP
    have hex : ex d P = taylor (d - c) (ex c P) := by
      rw [taylorIdentity_5, taylorIdentity_5, taylor_taylor, sub_add_cancel]
    rw [he, xIdentity_158]
    rw [hex] at hn ⊢
    exact logLeM_4 (ex c P) (d - c) s _ hcd
      (fun m hm => logBound_546 c s k2Impl P m (mem_support_iff.mpr hm)) n
      (mem_support_iff.mp hn)
  exact le_antisymm (gen a b k 0 hb) (gen b a 0 k (by rwa [norm_sub_rev]))

theorem algebraMapIdentity_580 {p : ℕ} [Fact p.Prime] (x : intermediateFieldInProof_13 p) :
    algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x = algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C x) := by
  rw [IsScalarTower.algebraMap_apply (intermediateFieldInProof_13 p) (intermediateFieldInProof_13 p)[X] (hcoordEachInl p)]; rfl

theorem logIdentity_165 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (x : intermediateFieldInProof_13 p)
    (hx : x ≠ 0) : inrLeValuation a true s k (C x) = mk (Real.log ‖x‖) 0 := by
  unfold inrLeValuation ex; rw [C_comp, support_C hx, Finset.sup_singleton]
  simp

theorem algebraMapEqLog_3 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (x : intermediateFieldInProof_13 p)
    (hx : x ≠ 0) : valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x) = mk (Real.log ‖x‖) 0 := by
  rw [algebraMapIdentity_580, algebraMapIdentity_472, logIdentity_165 _ _ _ _ hx]

theorem primrecSuccEqZero_109 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (x : intermediateFieldInProof_13 p) :
    primrecSucc (valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, primrecSuccEqZero_112]
  rw [algebraMapEqLog_3 _ _ _ _ hx, primrecSuccIdentity_61]; rfl

theorem oneStrictBound_87 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s : ℝ) :
    valuationStrictBound a true s 0 (p : hcoordEachInl p) < 1 := by
  have hp0 : (p : intermediateFieldInProof_13 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hn : ‖(p : intermediateFieldInProof_13 p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]; exact PadicAlgCl.norm_extends p _
  have differentiableOnEqExp : Real.log ‖(p : intermediateFieldInProof_13 p)‖ < 0 :=
    Real.log_neg (norm_pos_iff.mpr hp0) (hn ▸ Padic.norm_p_lt_one)
  rw [← map_natCast (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p)) p, algebraMapEqLog_3 _ _ _ _ hp0,
    uniformConditionEq_6, lt_iff_not_ge, iffUnfoldWithZero]
  rintro (h | ⟨h, -⟩) <;> linarith

theorem primrecSuccEqZero_154 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s : ℝ) (g : hcoordEachInl p) :
    primrecSucc (valuationStrictBound a true s 0 g) = 0 := by
  refine primrecSuccEqZero_19 _ (fun P => ?_) g
  rw [algebraMapIdentity_472]
  by_cases hP : P = 0
  · rw [hP, intermediateFieldEqZero_4, primrecSuccEqZero_112]
  obtain ⟨n, -, he⟩ := logIdentity_218 a s 0 P hP
  rw [he, primrecSuccIdentity_61]; simp

theorem algebraMapIdentity_535 {p : ℕ} [Fact p.Prime] (a ρ : intermediateFieldInProof_13 p) (s : ℝ) (hρ : ρ ≠ 0)
    (hLogEqS : Real.log ‖ρ‖ = s) (P : (intermediateFieldInProof_13 p)[X]) : ∃ x : intermediateFieldInProof_13 p,
      valuationStrictBound a true s 0 (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) =
        valuationStrictBound a true s 0 (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x) := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP]⟩
  obtain ⟨n, hn, he⟩ := logIdentity_218 a s 0 P hP
  have hc := mem_support_iff.mp hn
  refine ⟨(ex a P).coeff n * ρ ^ n, ?_⟩
  rw [algebraMapIdentity_472, he, algebraMapEqLog_3 _ _ _ _ (mul_ne_zero hc (pow_ne_zero _ hρ)),
    norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.mpr hc)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ)), Real.log_pow, hLogEqS]
  simp

theorem algebraMapIdentity_525 {p : ℕ} [Fact p.Prime] (a ρ : intermediateFieldInProof_13 p) (s : ℝ) (hρ : ρ ≠ 0)
    (hLogEqS : Real.log ‖ρ‖ = s) (g : hcoordEachInl p) :
    ∃ x : intermediateFieldInProof_13 p, valuationStrictBound a true s 0 g = valuationStrictBound a true s 0 (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x) := by
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  obtain ⟨hvImpl, -, -⟩ := algebraMapIdentity_582 (valuationStrictBound a true s 0) g hg
  obtain ⟨x, hx⟩ := algebraMapIdentity_535 a ρ s hρ hLogEqS g.num
  obtain ⟨y, hy⟩ := algebraMapIdentity_535 a ρ s hρ hLogEqS g.denom
  exact ⟨x / y, by rw [hvImpl, hx, hy, ← map_div₀ (valuationStrictBound a true s 0),
    ← map_div₀ (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p))]⟩

theorem intermediateFieldLeExp_2 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (a : intermediateFieldInProof_13 p) (s : ℝ)
    (d : IntermediateFieldExpCarrier a s) : ‖intermediateFieldInProof_117 Z a s d - a‖ ≤ Real.exp s := by
  rcases d with _ | ⟨x, hx, -⟩
  · simp [intermediateFieldInProof_117, (Real.exp_pos s).le]
  · simp only [intermediateFieldInProof_117, intermediateFieldInProof_110]
    split_ifs with h
    · have he := Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) h
      calc ‖Classical.epsilon (fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) - a‖
          = ‖(Classical.epsilon (fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) - x) + (x - a)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ Real.exp s := max_le he.2.le hx
    · exact hx

theorem polynomialStrictBound_3 {p : ℕ} [Fact p.Prime] (a ρ : intermediateFieldInProof_13 p) (s : ℝ) (hρ : ρ ≠ 0)
    (hLogEqS : Real.log ‖ρ‖ = s) :
    ∃ σ : hcoordEachInl p, (∀ P : (intermediateFieldInProof_13 p)[X], valuationStrictBound a true s 0 (Polynomial.aeval σ P) =
        P.support.sup fun n => valuationStrictBound a true s 0 (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (P.coeff n))) ∧
      ∀ g, g ≠ 0 → ∃ P Q : (intermediateFieldInProof_13 p)[X], valuationStrictBound a true s 0
        (g - Polynomial.aeval σ P / Polynomial.aeval σ Q) < valuationStrictBound a true s 0 g := by
  have hA : ∀ P : (intermediateFieldInProof_13 p)[X],
      Polynomial.aeval (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C ρ⁻¹ * (X - C a))) P =
        algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (P.comp (C ρ⁻¹ * (X - C a))) := fun P => by
    rw [Polynomial.aeval_algebraMap_apply, ← comp_eq_aeval]
  refine ⟨algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C ρ⁻¹ * (X - C a)), fun P => ?_, fun g hg => ?_⟩
  · rw [hA, algebraMapIdentity_472]
    have hex : ex a (P.comp (C ρ⁻¹ * (X - C a))) = P.comp (C ρ⁻¹ * X) := by
      unfold ex
      rw [comp_assoc, mul_comp, C_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
    unfold inrLeValuation; rw [hex]
    have hsupp : (P.comp (C ρ⁻¹ * X)).support = P.support := by
      ext n; simp [mem_support_iff, hρ]
    rw [hsupp]
    refine Finset.sup_congr rfl fun n hn => ?_
    have hc := mem_support_iff.mp hn
    rw [algebraMapEqLog_3 _ _ _ _ hc, comp_C_mul_X_coeff, norm_mul, norm_pow, norm_inv,
      Real.log_mul (norm_ne_zero_iff.mpr hc)
        (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hρ))),
      Real.log_pow, Real.log_inv, hLogEqS]
    simp only [ite_true]
    congr 1
    · ring
    · simp
  · refine ⟨g.num.comp (C a + C ρ * X), g.denom.comp (C a + C ρ * X), ?_⟩
    have hX : (C a + C ρ * X).comp (C ρ⁻¹ * (X - C a)) = (X : (intermediateFieldInProof_13 p)[X]) := by
      rw [add_comp, mul_comp, C_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hρ, C_1, one_mul, add_sub_cancel]
    rw [hA, hA, comp_assoc, comp_assoc, hX, comp_X, comp_X, RatFunc.num_div_denom, sub_self,
      map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg)

theorem algebraMapMemAdjoin_3 {p : ℕ} [Fact p.Prime] (Q : (intermediateFieldInProof_13 p)[X]) :
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) Q ∈ Algebra.adjoin (intermediateFieldInProof_13 p) {(RatFunc.X : hcoordEachInl p)} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨Q, by change aeval _ Q = _; rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    aeval_X_left_apply]⟩

theorem gEqAlgebraMap_3 {p : ℕ} [Fact p.Prime] (g : hcoordEachInl p)
    (hg : g ∈ Algebra.adjoin (intermediateFieldInProof_13 p) {(RatFunc.X : hcoordEachInl p)}) :
    ∃ P : (intermediateFieldInProof_13 p)[X], g = algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨P, rfl⟩ := hg
  exact ⟨P, by change aeval _ P = _; rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    aeval_X_left_apply]⟩

theorem algebraMapIdentity_337 {p : ℕ} [Fact p.Prime] (P : (intermediateFieldInProof_13 p)[X]) :
    D0Impl p (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (derivative P) := by
  unfold D0Impl; exact (Classical.choose_spec (ratFuncEqIntermediateField p)).2 P

theorem adjoinLePrimrecSucc {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (s : ℝ) :
    ∀ g ∈ Algebra.adjoin (intermediateFieldInProof_13 p) {(RatFunc.X : hcoordEachInl p)},
      D0Impl p g ∈ Algebra.adjoin (intermediateFieldInProof_13 p) {(RatFunc.X : hcoordEachInl p)} ∧
      (∀ b, matrixIdentity_10 l b g ∈ Algebra.adjoin (intermediateFieldInProof_13 p) {(RatFunc.X : hcoordEachInl p)}) ∧
      ∀ b, 0 ≤ primrecSucc (valuationStrictBound b true s (-1) g) := by
  intro g hg
  obtain ⟨P, rfl⟩ := gEqAlgebraMap_3 g hg
  refine ⟨?_, fun b => ?_, fun b => ?_⟩
  · rw [algebraMapIdentity_337]; exact algebraMapMemAdjoin_3 _
  · unfold matrixIdentity_10
    rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, one_pow, div_one, one_mul]
    exact Subalgebra.sub_mem _ (algebraMapMemAdjoin_3 _)
      (Subalgebra.mul_mem _ (algebraMapMemAdjoin_3 _) (algebraMapMemAdjoin_3 _))
  · rw [algebraMapIdentity_472]
    by_cases hP : P = 0
    · rw [hP, intermediateFieldEqZero_4, primrecSuccEqZero_112]
    obtain ⟨n, -, he⟩ := logIdentity_218 b s (-1) P hP
    rw [he, primrecSuccIdentity_61]; omega

theorem logLtPrimrecSucc (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (Z : Finset (intermediateFieldInProof_13 p)) (a c : intermediateFieldInProof_13 p) :
    (∀ d : IntermediateFieldExpCarrier a (Real.log ‖c‖), ‖intermediateFieldInProof_117 Z a (Real.log ‖c‖) d - a‖ ≤ Real.exp (Real.log ‖c‖)) ∧
    valuationStrictBound a true (Real.log ‖c‖) 0 (p : hcoordEachInl p) < 1 ∧
    (∀ g, primrecSucc (valuationStrictBound a true (Real.log ‖c‖) 0 g) = 0) ∧
    (∀ (b : intermediateFieldInProof_13 p) (k : ℤ) (g : hcoordEachInl p), ‖b - a‖ ≤ Real.exp (Real.log ‖c‖) →
      logLeNatAbs (valuationStrictBound b true (Real.log ‖c‖) k g) = logLeNatAbs (valuationStrictBound a true (Real.log ‖c‖) 0 g)) ∧
    (∀ (b : intermediateFieldInProof_13 p) (k : ℤ) (x : intermediateFieldInProof_13 p), primrecSucc (valuationStrictBound b true (Real.log ‖c‖) k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x)) = 0) ∧
    (∀ g, ∃ x : intermediateFieldInProof_13 p, valuationStrictBound a true (Real.log ‖c‖) 0 g =
      valuationStrictBound a true (Real.log ‖c‖) 0 (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x)) ∧
    (∃ s : hcoordEachInl p, (∀ P : (intermediateFieldInProof_13 p)[X], valuationStrictBound a true (Real.log ‖c‖) 0 (Polynomial.aeval s P) =
        P.support.sup fun n => valuationStrictBound a true (Real.log ‖c‖) 0 (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (P.coeff n))) ∧
      ∀ g, g ≠ 0 → ∃ P Q : (intermediateFieldInProof_13 p)[X], valuationStrictBound a true (Real.log ‖c‖) 0
        (g - Polynomial.aeval s P / Polynomial.aeval s Q) < valuationStrictBound a true (Real.log ‖c‖) 0 g) ∧
    (∀ g ∈ Algebra.adjoin (intermediateFieldInProof_13 p) {(RatFunc.X : hcoordEachInl p)},
      D0Impl p g ∈ Algebra.adjoin (intermediateFieldInProof_13 p) {(RatFunc.X : hcoordEachInl p)} ∧
      (∀ b, matrixIdentity_10 l b g ∈ Algebra.adjoin (intermediateFieldInProof_13 p) {(RatFunc.X : hcoordEachInl p)}) ∧
      ∀ b, 0 ≤ primrecSucc (valuationStrictBound b true (Real.log ‖c‖) (-1) g)) := by
  set s := Real.log ‖c‖ with hs
  obtain ⟨ρ, hρ, hLogEqS⟩ : ∃ ρ : intermediateFieldInProof_13 p, ρ ≠ 0 ∧ Real.log ‖ρ‖ = s := by
    by_cases hc : c = 0
    · exact ⟨1, one_ne_zero, by simp [hs, hc]⟩
    · exact ⟨c, hc, rfl⟩
  refine ⟨fun d => intermediateFieldLeExp_2 Z a s d, oneStrictBound_87 a s, fun g => primrecSuccEqZero_154 a s g,
    fun b k g hb => subIdentityEq_2 _ _ (fun P => ?_) g, fun b k x => primrecSuccEqZero_109 b s k x,
    fun g => algebraMapIdentity_525 a ρ s hρ hLogEqS g, polynomialStrictBound_3 a ρ s hρ hLogEqS,
    adjoinLePrimrecSucc l s⟩
  rw [algebraMapIdentity_472, algebraMapIdentity_472]; exact genIntermediateFieldEq_2 a b s k hb P

theorem mulEqAdd_190 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem uniformConditionEq_4 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := rfl

theorem oneIdentity_308 : mk 0 0 = 1 := rfl

theorem valueNeZero_378 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem iffUnfoldWithZero_14 {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem iffUnfoldWithZero_3 {x y : ℝ} {k j : ℤ} : mk x k < mk y j ↔ x < y ∨ x = y ∧ k < j := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem primrecSuccIdentity_52 (x : ℝ) (k : ℤ) : primrecSucc (mk x k) = -k := by
  unfold primrecSucc; rw [dif_neg (valueNeZero_378 x k)]; rfl

theorem xIdentity_231 (x : ℝ) (k : ℤ) : logLeNatAbs (mk x k) = x := by
  unfold logLeNatAbs; rw [dif_neg (valueNeZero_378 x k)]; rfl

theorem existsOfLexMultiplicative_2 {γ : Γ} (h : γ ≠ 0) : ∃ x k, γ = mk x k :=
  ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, (WithZero.coe_unzero h).symm⟩

theorem primrecSuccEqZero_45 : primrecSucc (0 : Γ) = 0 := by
  unfold primrecSucc; simp

theorem primrecSuccEqZero_26 : primrecSucc (1 : Γ) = 0 := by
  rw [← oneIdentity_308, primrecSuccIdentity_52]; rfl

theorem primrecSuccIdentity_229 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ := by
  obtain ⟨x, k, rfl⟩ := existsOfLexMultiplicative_2 hγ
  obtain ⟨y, j, rfl⟩ := existsOfLexMultiplicative_2 hδ
  rw [mulEqAdd_190, primrecSuccIdentity_52, primrecSuccIdentity_52, primrecSuccIdentity_52]; ring

theorem mulEqAdd_111 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : logLeNatAbs (γ * δ) = logLeNatAbs γ + logLeNatAbs δ := by
  obtain ⟨x, k, rfl⟩ := existsOfLexMultiplicative_2 hγ
  obtain ⟨y, j, rfl⟩ := existsOfLexMultiplicative_2 hδ
  rw [mulEqAdd_190, xIdentity_231, xIdentity_231, xIdentity_231]

theorem primrecSuccIdentity_35 (γ : Γ) : primrecSucc γ⁻¹ = -primrecSucc γ := by
  by_cases h : γ = 0
  · subst h; rw [inv_zero, primrecSuccEqZero_45]; rfl
  obtain ⟨x, k, rfl⟩ := existsOfLexMultiplicative_2 h
  rw [uniformConditionEq_4, primrecSuccIdentity_52, primrecSuccIdentity_52]

theorem primrecSuccIdentity_221 {γ : Γ} (h : γ ≠ 0) : γ = mk (logLeNatAbs γ) (-primrecSucc γ) := by
  obtain ⟨x, k, rfl⟩ := existsOfLexMultiplicative_2 h
  rw [xIdentity_231, primrecSuccIdentity_52, neg_neg]

theorem logIdentity_220 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) {x : intermediateFieldInProof_13 p}
    (hx : x ≠ 0) : inrLeValuation b true s k (C x) = mk (Real.log ‖x‖) 0 := by
  have h1 : ex b (C x) = C x := by simp [ex]
  unfold inrLeValuation; rw [h1, support_C hx, Finset.sup_singleton]; simp

theorem subIdentity_278 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) :
    inrLeValuation b true s k (X - C b) = mk s k := by
  have h1 : ex b (X - C b) = X := by simp [ex]
  unfold inrLeValuation; rw [h1, support_X, Finset.sup_singleton]; simp

def algebraMapIntermediateField_4 {p : ℕ} [Fact p.Prime] (α : intermediateFieldInProof_13 p) : hcoordEachInl p :=
  algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (X - C α)

theorem algebraMapIdentity_331 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X]) :
    valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation b true s k P :=
  Classical.choose_spec (intermediateFieldIdentity_55 p b true s k) P

theorem algebraMapIdentity_369 {p : ℕ} [Fact p.Prime] (x : intermediateFieldInProof_13 p) :
    algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x = algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C x) := by
  rw [IsScalarTower.algebraMap_apply (intermediateFieldInProof_13 p) (intermediateFieldInProof_13 p)[X] (hcoordEachInl p), Polynomial.algebraMap_eq]

theorem algebraMapEqLog_2 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) {x : intermediateFieldInProof_13 p}
    (hx : x ≠ 0) : valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x) = mk (Real.log ‖x‖) 0 := by
  rw [algebraMapIdentity_369, algebraMapIdentity_331, logIdentity_220 b s k hx]

theorem unfoldSubIdentityEq {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) :
    valuationStrictBound b true s k (algebraMapIntermediateField_4 b) = mk s k := by
  unfold algebraMapIntermediateField_4; rw [algebraMapIdentity_331, subIdentity_278]

theorem primrecSuccEqZero_17 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (k : ℤ) (x : intermediateFieldInProof_13 p) :
    primrecSucc (valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x)) = 0 := by
  by_cases hx : x = 0
  · subst hx; rw [map_zero, map_zero, primrecSuccEqZero_45]
  rw [algebraMapEqLog_2 b s k hx, primrecSuccIdentity_52, neg_zero]

theorem valueNeZero_623 {p : ℕ} [Fact p.Prime] (α : intermediateFieldInProof_13 p) : algebraMapIntermediateField_4 α ≠ 0 :=
  RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero α)

theorem algebraMapIdentity_416 {p : ℕ} [Fact p.Prime] (b α : intermediateFieldInProof_13 p) :
    algebraMapIntermediateField_4 α = algebraMapIntermediateField_4 b + algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α) := by
  unfold algebraMapIntermediateField_4; rw [algebraMapIdentity_369, ← map_add]; congr 1; rw [C_sub]; ring

theorem primrecSuccEqAlgebraMap_2 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (α : intermediateFieldInProof_13 p) : primrecSucc (valuationStrictBound b true s k (algebraMapIntermediateField_4 α)) =
      if valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α)) < mk s k then -k else 0 := by
  rw [algebraMapIdentity_416 b α]
  split_ifs with h
  · rw [Valuation.map_add_eq_of_lt_left _ (by rwa [unfoldSubIdentityEq]), unfoldSubIdentityEq,
      primrecSuccIdentity_52]
  · have hNeInProof : valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α)) ≠ mk s k := by
      intro he
      have := primrecSuccEqZero_17 b s k (b - α)
      rw [he, primrecSuccIdentity_52] at this; exact hk (neg_eq_zero.mp this)
    have hlt : mk s k < valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α)) :=
      lt_of_le_of_ne (not_lt.mp h) (Ne.symm hNeInProof)
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [unfoldSubIdentityEq]), primrecSuccEqZero_17]

theorem algebraMapIdentity_583 {p : ℕ} [Fact p.Prime] (P : (intermediateFieldInProof_13 p)[X]) :
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P =
      algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) P.leadingCoeff * (P.roots.map algebraMapIntermediateField_4).prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := intermediateFieldInProof_13 p) (p := P))
  conv_lhs => rw [← h]
  rw [map_mul, map_multiset_prod, Multiset.map_map, algebraMapIdentity_369]; rfl

theorem primrecSuccIdentity_166 {p : ℕ} [Fact p.Prime] (V : Valuation (hcoordEachInl p) Γ) {x y : hcoordEachInl p}
    (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (V (x * y)) = primrecSucc (V x) + primrecSucc (V y) := by
  rw [map_mul]; exact primrecSuccIdentity_229 ((V.ne_zero_iff).mpr hx) ((V.ne_zero_iff).mpr hy)

theorem prodNeZero_12 {p : ℕ} [Fact p.Prime] (M : Multiset (intermediateFieldInProof_13 p)) :
    (M.map algebraMapIntermediateField_4).prod ≠ 0 :=
  Multiset.prod_ne_zero (by simp [valueNeZero_623])

theorem primrecSuccIdentity_141 {p : ℕ} [Fact p.Prime] (V : Valuation (hcoordEachInl p) Γ) (M : Multiset (intermediateFieldInProof_13 p)) :
    primrecSucc (V (M.map algebraMapIntermediateField_4).prod) = (M.map fun α => primrecSucc (V (algebraMapIntermediateField_4 α))).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [primrecSuccEqZero_26]
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      primrecSuccIdentity_166 V (valueNeZero_623 a) (prodNeZero_12 M), ih]
    simp

theorem primrecSuccEqNum {p : ℕ} [Fact p.Prime] (V : Valuation (hcoordEachInl p) Γ)
    (hV : ∀ x : intermediateFieldInProof_13 p, primrecSucc (V (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x)) = 0) (g : hcoordEachInl p) (hg : g ≠ 0) :
    primrecSucc (V g) = (g.num.roots.map fun α => primrecSucc (V (algebraMapIntermediateField_4 α))).sum -
      (g.denom.roots.map fun α => primrecSucc (V (algebraMapIntermediateField_4 α))).sum := by
  have hn : g.num ≠ 0 := fun h => hg (by rw [← RatFunc.num_div_denom g, h, map_zero, zero_div])
  have hd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hn' : algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) g.num.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hn
  have hd' : algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) g.denom.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hd
  have hD : algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) g.denom.leadingCoeff * (g.denom.roots.map algebraMapIntermediateField_4).prod
      ≠ 0 := mul_ne_zero hd' (prodNeZero_12 _)
  conv_lhs => rw [← RatFunc.num_div_denom g, algebraMapIdentity_583 g.num, algebraMapIdentity_583 g.denom]
  rw [div_eq_mul_inv, primrecSuccIdentity_166 V (mul_ne_zero hn' (prodNeZero_12 _))
      (inv_ne_zero hD), map_inv₀, primrecSuccIdentity_35,
    primrecSuccIdentity_166 V hn' (prodNeZero_12 _),
    primrecSuccIdentity_166 V hd' (prodNeZero_12 _),
    hV, hV, primrecSuccIdentity_141, primrecSuccIdentity_141]
  ring

theorem algebraMapIffExp {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (α : intermediateFieldInProof_13 p) :
    valuationStrictBound b true s (-1) (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α)) < mk s (-1) ↔ ‖α - b‖ < Real.exp s := by
  rw [norm_sub_rev]
  by_cases h : b - α = 0
  · rw [h, map_zero, map_zero, norm_zero]
    exact ⟨fun _ => Real.exp_pos s, fun _ => zero_lt_iff.mpr (valueNeZero_378 _ _)⟩
  rw [algebraMapEqLog_2 b s _ h, iffUnfoldWithZero_3, ← Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h)]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact h1
    · omega
  · intro h1; exact Or.inl h1

theorem algebraMapIffExp_2 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) (α : intermediateFieldInProof_13 p) :
    valuationStrictBound b true s 1 (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α)) < mk s 1 ↔ ‖α - b‖ ≤ Real.exp s := by
  rw [norm_sub_rev]
  by_cases h : b - α = 0
  · rw [h, map_zero, map_zero, norm_zero]
    exact ⟨fun _ => (Real.exp_pos s).le, fun _ => zero_lt_iff.mpr (valueNeZero_378 _ _)⟩
  rw [algebraMapEqLog_2 b s _ h, iffUnfoldWithZero_3, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr h)]
  constructor
  · rintro (h1 | ⟨h1, _⟩)
    · exact h1.le
    · exact h1.le
  · intro h1
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by norm_num⟩

theorem normLeMax_10 {p : ℕ} [Fact p.Prime] (x y z : intermediateFieldInProof_13 p) :
    ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

theorem normLtExp_3 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : intermediateFieldInProof_13 p) :
    ‖fEqMvPolynomial s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s) ⟨x, by simp [Real.exp_pos]⟩

theorem unfoldPropextEq {p : ℕ} [Fact p.Prime] (s : ℝ) {x y : intermediateFieldInProof_13 p}
    (h : ‖x - y‖ < Real.exp s) : fEqMvPolynomial s x = fEqMvPolynomial s y := by
  unfold fEqMvPolynomial; congr 1; funext z; apply propext; constructor
  · intro hz; exact lt_of_le_of_lt (normLeMax_10 z x y) (max_lt hz h)
  · intro hz; exact lt_of_le_of_lt (normLeMax_10 z y x) (max_lt hz (by rwa [norm_sub_rev]))

theorem uniformConditionEq_2 {p : ℕ} [Fact p.Prime] (s : ℝ) (α : intermediateFieldInProof_13 p) : fEqMvPolynomial s (fEqMvPolynomial s α) = fEqMvPolynomial s α :=
  unfoldPropextEq s (normLtExp_3 s α)

theorem expIff_8 {p : ℕ} [Fact p.Prime] (s : ℝ) {x : intermediateFieldInProof_13 p} (hx : fEqMvPolynomial s x = x)
    (α : intermediateFieldInProof_13 p) : ‖α - x‖ < Real.exp s ↔ fEqMvPolynomial s α = x := by
  constructor
  · intro h; rw [unfoldPropextEq s h, hx]
  · intro h; rw [← h, norm_sub_rev]; exact normLtExp_3 s α

theorem intermediateFieldLtExp {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (s : ℝ) (x : intermediateFieldInProof_13 p) :
    ‖intermediateFieldInProof_110 Z s x - x‖ < Real.exp s := by
  unfold intermediateFieldInProof_110; split_ifs with h
  · obtain ⟨y, hy, h2⟩ := h
    exact (Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) ⟨y, hy, h2⟩).2
  · simp [Real.exp_pos]

theorem primrecSuccEqExp {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s : ℝ) (α : intermediateFieldInProof_13 p) :
    primrecSucc (valuationStrictBound a true s 1 (algebraMapIntermediateField_4 α)) = if ‖α - a‖ ≤ Real.exp s then -1 else 0 := by
  rw [primrecSuccEqAlgebraMap_2 a s one_ne_zero α]; simp only [algebraMapIffExp_2]

theorem primrecSuccIdentity_62 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (s : ℝ) {x : intermediateFieldInProof_13 p}
    (hx : fEqMvPolynomial s x = x) (α : intermediateFieldInProof_13 p) :
    primrecSucc (valuationStrictBound (intermediateFieldInProof_110 Z s x) true s (-1) (algebraMapIntermediateField_4 α)) = if fEqMvPolynomial s α = x then 1 else 0 := by
  rw [primrecSuccEqAlgebraMap_2 _ s (by norm_num) α]; simp only [algebraMapIffExp]
  have : ‖α - intermediateFieldInProof_110 Z s x‖ < Real.exp s ↔ fEqMvPolynomial s α = x := by
    rw [← expIff_8 s hx α]; constructor
    · intro h
      exact lt_of_le_of_lt (normLeMax_10 α (intermediateFieldInProof_110 Z s x) x) (max_lt h (intermediateFieldLtExp Z s x))
    · intro h
      exact lt_of_le_of_lt (normLeMax_10 α x (intermediateFieldInProof_110 Z s x))
        (max_lt h (by rw [norm_sub_rev]; exact intermediateFieldLtExp Z s x))
  simp only [this, neg_neg]

def expInProof_128 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s : ℝ) (α : intermediateFieldInProof_13 p) : IntermediateFieldExpCarrier a s :=
  if h : ‖fEqMvPolynomial s α - a‖ ≤ Real.exp s ∧ fEqMvPolynomial s (fEqMvPolynomial s α) = fEqMvPolynomial s α then some ⟨fEqMvPolynomial s α, h⟩
  else none

theorem primrecSuccEqZero_100 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (a : intermediateFieldInProof_13 p) (s : ℝ)
    (S : Finset (IntermediateFieldExpCarrier a s)) (α : intermediateFieldInProof_13 p) (h0 : none ∈ S) (h1 : expInProof_128 a s α ∈ S) :
    ∑ d ∈ S, primrecSucc (valuationStrictBound (intermediateFieldInProof_117 Z a s d) true s (lamIdentityBlockSize d) (algebraMapIntermediateField_4 α)) = 0 := by
  by_cases hα : ‖α - a‖ ≤ Real.exp s
  · have hvImpl : ‖fEqMvPolynomial s α - a‖ ≤ Real.exp s ∧ fEqMvPolynomial s (fEqMvPolynomial s α) = fEqMvPolynomial s α :=
      ⟨le_trans (normLeMax_10 _ α a) (max_le (normLtExp_3 s α).le hα),
        uniformConditionEq_2 s α⟩
    have hd : expInProof_128 a s α = some ⟨fEqMvPolynomial s α, hvImpl⟩ := by
      unfold expInProof_128; rw [dif_pos hvImpl]
    rw [hd] at h1
    have hptImpl : ∀ d ∈ S, primrecSucc (valuationStrictBound (intermediateFieldInProof_117 Z a s d) true s (lamIdentityBlockSize d) (algebraMapIntermediateField_4 α)) =
        (if d = none then -1 else 0) + (if d = some ⟨fEqMvPolynomial s α, hvImpl⟩ then 1 else 0) := by
      intro d _
      rcases d with _ | x
      · show primrecSucc (valuationStrictBound a true s 1 (algebraMapIntermediateField_4 α)) = _
        rw [primrecSuccEqExp, if_pos hα]; simp
      · show primrecSucc (valuationStrictBound (intermediateFieldInProof_110 Z s x.1) true s (-1) (algebraMapIntermediateField_4 α)) = _
        rw [primrecSuccIdentity_62 Z s x.2.2 α, if_neg (Option.some_ne_none x), zero_add]
        by_cases hx : fEqMvPolynomial s α = x.1
        · obtain rfl : x = ⟨fEqMvPolynomial s α, hvImpl⟩ := Subtype.ext hx.symm
          simp
        · rw [if_neg hx, if_neg (fun h => hx (congrArg Subtype.val (Option.some.inj h)).symm)]
    rw [Finset.sum_congr rfl hptImpl, Finset.sum_add_distrib, Finset.sum_ite_eq' S none,
      Finset.sum_ite_eq' S, if_pos h0, if_pos h1]
    norm_num
  · apply Finset.sum_eq_zero; intro d _
    rcases d with _ | x
    · show primrecSucc (valuationStrictBound a true s 1 (algebraMapIntermediateField_4 α)) = 0
      rw [primrecSuccEqExp, if_neg hα]
    · show primrecSucc (valuationStrictBound (intermediateFieldInProof_110 Z s x.1) true s (-1) (algebraMapIntermediateField_4 α)) = 0
      rw [primrecSuccIdentity_62 Z s x.2.2 α, if_neg]; intro h; apply hα
      exact le_trans (normLeMax_10 α x.1 a)
        (max_le ((expIff_8 s x.2.2 α).mpr h).le x.2.1)

theorem primrecSuccEqZero_160 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (a : intermediateFieldInProof_13 p) (s : ℝ)
    (x : {x : intermediateFieldInProof_13 p // ‖x - a‖ ≤ Real.exp s ∧ fEqMvPolynomial s x = x}) (α : intermediateFieldInProof_13 p)
    (h : expInProof_128 a s α ≠ some x) :
    primrecSucc (valuationStrictBound (intermediateFieldInProof_110 Z s x.1) true s (-1) (algebraMapIntermediateField_4 α)) = 0 := by
  rw [primrecSuccIdentity_62 Z s x.2.2 α, if_neg]; intro he; apply h
  unfold expInProof_128
  rw [dif_pos (by rw [he]; exact x.2)]; congr 1; exact Subtype.ext he

theorem sumIdentity_466 {ι β : Type*} (S : Finset ι) (M : Multiset β) (f : ι → β → ℤ) :
    ∑ d ∈ S, (M.map (f d)).sum = (M.map fun α => ∑ d ∈ S, f d α).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [Finset.sum_add_distrib, ih]

def insertNum {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (s : ℝ) (g : hcoordEachInl p) : Finset (IntermediateFieldExpCarrier a s) :=
  insert none ((g.num.roots + g.denom.roots).toFinset.image (expInProof_128 a s))

theorem primrecSuccEqZero_60 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (a : intermediateFieldInProof_13 p) (s : ℝ)
    (g : hcoordEachInl p) (d : IntermediateFieldExpCarrier a s) (hd : d ∉ insertNum a s g) :
    primrecSucc (valuationStrictBound (intermediateFieldInProof_117 Z a s d) true s (lamIdentityBlockSize d) g) = 0 := by
  by_cases hg : g = 0
  · rw [hg, map_zero, primrecSuccEqZero_45]
  rcases d with _ | x
  · exact absurd (Finset.mem_insert_self _ _) hd
  rw [primrecSuccEqNum _ (primrecSuccEqZero_17 _ _ _) g hg]
  have hz : ∀ α ∈ g.num.roots + g.denom.roots,
      primrecSucc (valuationStrictBound (intermediateFieldInProof_117 Z a s (some x)) true s (lamIdentityBlockSize (some x)) (algebraMapIntermediateField_4 α)) = 0 := by
    intro α hα; apply primrecSuccEqZero_160; intro he; apply hd
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr hα, he⟩)
  rw [Multiset.sum_eq_zero, Multiset.sum_eq_zero, sub_zero]
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact hz α (Multiset.mem_add.mpr (Or.inr hα))
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact hz α (Multiset.mem_add.mpr (Or.inl hα))

theorem primrecSuccDistinct_10 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (a : intermediateFieldInProof_13 p) (s : ℝ) (g : hcoordEachInl p) :
    {d : IntermediateFieldExpCarrier a s | primrecSucc (valuationStrictBound (intermediateFieldInProof_117 Z a s d) true s (lamIdentityBlockSize d) g) ≠ 0}.Finite :=
  (insertNum a s g).finite_toSet.subset fun d hd => by
    by_contra h; exact hd (primrecSuccEqZero_60 Z a s g d h)

theorem primrecSuccEqZero_96 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (a : intermediateFieldInProof_13 p) (s : ℝ) (g : hcoordEachInl p) :
    ∑ᶠ d : IntermediateFieldExpCarrier a s, primrecSucc (valuationStrictBound (intermediateFieldInProof_117 Z a s d) true s (lamIdentityBlockSize d) g) = 0 := by
  rw [finsum_eq_sum_of_support_subset _ (s := insertNum a s g) fun d hd => by
    by_contra h; exact (Function.mem_support.mp hd) (primrecSuccEqZero_60 Z a s g d h)]
  by_cases hg : g = 0
  · apply Finset.sum_eq_zero; intro d _; rw [hg, map_zero, primrecSuccEqZero_45]
  rw [Finset.sum_congr rfl fun d _ => primrecSuccEqNum _ (primrecSuccEqZero_17 _ _ _) g hg,
    Finset.sum_sub_distrib, sumIdentity_466, sumIdentity_466, Multiset.sum_eq_zero,
    Multiset.sum_eq_zero, sub_zero]
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact primrecSuccEqZero_100 Z a s _ α (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hα)), rfl⟩))
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact primrecSuccEqZero_100 Z a s _ α (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hα)), rfl⟩))

theorem oneStrictBound_108 {p : ℕ} [Fact p.Prime] (V : Valuation (hcoordEachInl p) Γ) {x y : hcoordEachInl p}
    (hy : y ≠ 0) (h : V x < V y) : V (x / y) < 1 := by
  rw [Valuation.map_div]; exact (div_lt_one₀ (zero_lt_iff.mpr ((V.ne_zero_iff).mpr hy))).mpr h

theorem oneIdentity_416 {p : ℕ} [Fact p.Prime] (V : Valuation (hcoordEachInl p) Γ) {x : hcoordEachInl p}
    (h : V (x - 1) < 1) : V x = 1 := by
  have := Valuation.map_one_add_of_lt V h; rwa [add_sub_cancel] at this

theorem mulLtOne_10 {p : ℕ} [Fact p.Prime] (V : Valuation (hcoordEachInl p) Γ) {x y : hcoordEachInl p}
    (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x * y - 1) < 1 := by
  have : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [this]; apply Valuation.map_add_lt V
  · rw [map_mul, oneIdentity_416 V hx, one_mul]; exact hy
  · exact hx

theorem subLtOne_31 {p : ℕ} [Fact p.Prime] (V : Valuation (hcoordEachInl p) Γ) {x y : hcoordEachInl p}
    (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x / y - 1) < 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_sub, Valuation.map_neg, map_one] at hy; exact lt_irrefl _ hy
  have : x / y - 1 = ((x - 1) - (y - 1)) / y := by field_simp; ring
  rw [this, Valuation.map_div, oneIdentity_416 V hy, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub V _ _) (max_lt hx hy)

theorem prodLtOne_6 {p : ℕ} [Fact p.Prime] (V : Valuation (hcoordEachInl p) Γ) (u : intermediateFieldInProof_13 p → hcoordEachInl p)
    (hu : ∀ α, V (u α - 1) < 1) (M : Multiset (intermediateFieldInProof_13 p)) : V ((M.map u).prod - 1) < 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact mulLtOne_10 V (hu a) ih

theorem primrecSuccIdentity_53 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : primrecSucc (γ ^ n) = n * primrecSucc γ := by
  induction n with
  | zero => simp [primrecSuccEqZero_26]
  | succ n ih => rw [pow_succ, primrecSuccIdentity_229 (pow_ne_zero _ h) h, ih]; push_cast; ring

theorem prodEqAlgebraMap {p : ℕ} [Fact p.Prime] (y : hcoordEachInl p) (c : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (e : intermediateFieldInProof_13 p → ℕ)
    (u : intermediateFieldInProof_13 p → hcoordEachInl p) (h : ∀ α, algebraMapIntermediateField_4 α = algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (c α) * y ^ e α * u α)
    (M : Multiset (intermediateFieldInProof_13 p)) : (M.map algebraMapIntermediateField_4).prod =
      algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (M.map c).prod * y ^ (M.map e).sum * (M.map u).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, map_mul, pow_add]
    rw [h a]; ring

theorem algebraMapNeZero_18 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0) (α : intermediateFieldInProof_13 p)
    (h : ¬ valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α)) < mk s k) :
    mk s k < valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α)) ∧ b - α ≠ 0 := by
  have hNeInProof : valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α)) ≠ mk s k := by
    intro he; have := primrecSuccEqZero_17 b s k (b - α); rw [he, primrecSuccIdentity_52] at this
    exact hk (neg_eq_zero.mp this)
  refine ⟨lt_of_le_of_ne (not_lt.mp h) (Ne.symm hNeInProof), fun h0 => h ?_⟩
  rw [h0, map_zero, map_zero]; exact zero_lt_iff.mpr (valueNeZero_378 _ _)

theorem algebraMapLtOne_42 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0) :
    ∃ (c : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (e : intermediateFieldInProof_13 p → ℕ) (u : intermediateFieldInProof_13 p → hcoordEachInl p), (∀ α, c α ≠ 0) ∧
      (∀ α, algebraMapIntermediateField_4 α = algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (c α) * algebraMapIntermediateField_4 b ^ e α * u α) ∧
      ∀ α, valuationStrictBound b true s k (u α - 1) < 1 := by
  have hLbImpl : algebraMapIntermediateField_4 b ≠ 0 := valueNeZero_623 b
  refine ⟨fun α => if valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α)) < mk s k then 1 else b - α,
    fun α => if valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α)) < mk s k then 1 else 0,
    fun α => if valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α)) < mk s k then
      algebraMapIntermediateField_4 α / algebraMapIntermediateField_4 b else algebraMapIntermediateField_4 α / algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α),
    ?_, ?_, ?_⟩
  · intro α; by_cases h : valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α)) < mk s k
    · simp only [h, if_true]; exact one_ne_zero
    · simp only [h, if_false]; exact (algebraMapNeZero_18 b s hk α h).2
  · intro α; by_cases h : valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α)) < mk s k
    · simp only [h, if_true]; rw [map_one, one_mul, pow_one, mul_div_cancel₀ _ hLbImpl]
    · simp only [h, if_false]
      have hC : algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (algebraMapNeZero_18 b s hk α h).2
      rw [pow_zero, mul_one, mul_div_cancel₀ _ hC]
  · intro α; by_cases h : valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α)) < mk s k
    · simp only [h, if_true]
      have : algebraMapIntermediateField_4 α / algebraMapIntermediateField_4 b - 1 =
          algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α) / algebraMapIntermediateField_4 b := by
        rw [algebraMapIdentity_416 b α, add_div, div_self hLbImpl]; ring
      rw [this]; exact oneStrictBound_108 _ hLbImpl (by rwa [unfoldSubIdentityEq])
    · simp only [h, if_false]
      have hC : algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (algebraMapNeZero_18 b s hk α h).2
      have : algebraMapIntermediateField_4 α / algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α) - 1 =
          algebraMapIntermediateField_4 b / algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) (b - α) := by
        rw [algebraMapIdentity_416 b α, add_div, div_self hC]; ring
      rw [this]
      exact oneStrictBound_108 _ hC (by rw [unfoldSubIdentityEq]; exact (algebraMapNeZero_18 b s hk α h).1)

theorem algebraMapLtOne_11 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (g : hcoordEachInl p) (hg1 : valuationStrictBound b true s k g ≤ 1) :
    ∃ x : intermediateFieldInProof_13 p, valuationStrictBound b true s k (g - algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x) < 1 := by
  by_cases hlt : valuationStrictBound b true s k g < 1
  · exact ⟨0, by rwa [map_zero, sub_zero]⟩
  have hV1 : valuationStrictBound b true s k g = 1 := le_antisymm hg1 (not_lt.mp hlt)
  have hg : g ≠ 0 := by rintro rfl; rw [map_zero] at hV1; exact zero_ne_one hV1
  obtain ⟨c, e, u, hc, hdec, hu⟩ := algebraMapLtOne_42 b s hk
  have hn : g.num ≠ 0 := fun h => hg (by rw [← RatFunc.num_div_denom g, h, map_zero, zero_div])
  have hd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hLbImpl : algebraMapIntermediateField_4 b ≠ 0 := valueNeZero_623 b
  set V := valuationStrictBound b true s k with hV
  set FrameCondition := algebraMapIntermediateField_4 b with frameConditionMax
  set subfieldInProof_2 := (g.num.roots.map u).prod with hUn
  set denomRoots := (g.denom.roots.map u).prod with hUdImpl
  set nN := (g.num.roots.map e).sum with hnN
  set boundRange := (g.denom.roots.map e).sum with hnDImpl
  set PullBindCondition := (g.num.roots.map c).prod with hSumMemRange
  set RangeIsAlgClosedCondition := (g.denom.roots.map c).prod with hNatDegreeLeN
  have hSubfieldEqNum : V (subfieldInProof_2 - 1) < 1 := prodLtOne_6 V u hu g.num.roots
  have hSubEqDenom : V (denomRoots - 1) < 1 := prodLtOne_6 V u hu g.denom.roots
  have hDenom : denomRoots ≠ 0 := fun h => by
    rw [h, zero_sub, Valuation.map_neg, map_one] at hSubEqDenom; exact lt_irrefl _ hSubEqDenom
  have hW : V (subfieldInProof_2 / denomRoots - 1) < 1 := subLtOne_31 V hSubfieldEqNum hSubEqDenom
  have hPolynomialGtAlgebraMap : subfieldInProof_2 / denomRoots ≠ 0 := fun h => by
    rw [h, zero_sub, Valuation.map_neg, map_one] at hW; exact lt_irrefl _ hW
  have hPowEqPowPos_4 : PullBindCondition ≠ 0 := Multiset.prod_ne_zero (by simp [hc])
  have hMapZeroDistinct_5 : RangeIsAlgClosedCondition ≠ 0 := Multiset.prod_ne_zero (by simp [hc])
  have hln : g.num.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have hLdNonneg : g.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd
  have hA : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num = algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) g.num.leadingCoeff *
      (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) PullBindCondition * FrameCondition ^ nN * subfieldInProof_2) := by
    rw [algebraMapIdentity_583, prodEqAlgebraMap FrameCondition c e u hdec]
  have hB : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom = algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) g.denom.leadingCoeff *
      (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) RangeIsAlgClosedCondition * FrameCondition ^ boundRange * denomRoots) := by
    rw [algebraMapIdentity_583, prodEqAlgebraMap FrameCondition c e u hdec]
  set c0 := g.num.leadingCoeff * PullBindCondition / (g.denom.leadingCoeff * RangeIsAlgClosedCondition) with hc0
  have hC0NeDivNeZero : c0 ≠ 0 := div_ne_zero (mul_ne_zero hln hPowEqPowPos_4) (mul_ne_zero hLdNonneg hMapZeroDistinct_5)
  have hC0Impl : algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) c0 ≠ 0 := (_root_.map_ne_zero _).mpr hC0NeDivNeZero
  have hkeyImpl : g * FrameCondition ^ boundRange = algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) c0 * FrameCondition ^ nN * (subfieldInProof_2 / denomRoots) := by
    have hg' := RatFunc.num_div_denom g
    rw [hA, hB] at hg'
    rw [← hg', hc0, map_div₀, map_mul, map_mul]
    have h1 : algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) g.denom.leadingCoeff ≠ 0 := (_root_.map_ne_zero _).mpr hLdNonneg
    have h2 : algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) RangeIsAlgClosedCondition ≠ 0 := (_root_.map_ne_zero _).mpr hMapZeroDistinct_5
    field_simp
  have subgroupZMod_3 : primrecSucc (V (g * FrameCondition ^ boundRange)) =
      primrecSucc (V (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) c0 * FrameCondition ^ nN * (subfieldInProof_2 / denomRoots))) := by rw [hkeyImpl]
  rw [primrecSuccIdentity_166 V hg (pow_ne_zero _ hLbImpl),
    primrecSuccIdentity_166 V (mul_ne_zero hC0Impl (pow_ne_zero _ hLbImpl)) hPolynomialGtAlgebraMap,
    primrecSuccIdentity_166 V hC0Impl (pow_ne_zero _ hLbImpl), map_pow, map_pow,
    primrecSuccIdentity_53 ((V.ne_zero_iff).mpr hLbImpl), primrecSuccIdentity_53 ((V.ne_zero_iff).mpr hLbImpl),
    primrecSuccEqZero_17, hV1, oneIdentity_416 V hW, primrecSuccEqZero_26, frameConditionMax, unfoldSubIdentityEq,
    primrecSuccIdentity_52] at subgroupZMod_3
  have hnn : boundRange = nN := by
    have : (boundRange : ℤ) * -k = (nN : ℤ) * -k := by linarith
    exact_mod_cast mul_right_cancel₀ (neg_ne_zero.mpr hk) this
  rw [hnn] at hkeyImpl
  have hg2 : g = algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) c0 * (subfieldInProof_2 / denomRoots) := by
    apply mul_right_cancel₀ (pow_ne_zero nN hLbImpl)
    rw [hkeyImpl]; ring
  refine ⟨c0, ?_⟩
  have hVc : V (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) c0) = 1 := by
    have := hV1; rw [hg2, map_mul, oneIdentity_416 V hW, mul_one] at this; exact this
  rw [hg2, ← mul_sub_one, map_mul, hVc, one_mul]; exact hW

theorem algebraMapIdentity_350 {p : ℕ} [Fact p.Prime] (b b' : intermediateFieldInProof_13 p) (s : ℝ) (k k' : ℤ) (x : intermediateFieldInProof_13 p) :
    valuationStrictBound b true s k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x) = valuationStrictBound b' true s k' (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [algebraMapEqLog_2 b s k hx, algebraMapEqLog_2 b' s k' hx]

theorem logIdentity_212 (p : ℕ) [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (a c : intermediateFieldInProof_13 p) :
    (∀ (d : IntermediateFieldExpCarrier a (Real.log ‖c‖)) (g : hcoordEachInl p),
      valuationStrictBound (intermediateFieldInProof_117 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (lamIdentityBlockSize d) g ≤ 1 →
      ∃ x : intermediateFieldInProof_13 p, valuationStrictBound (intermediateFieldInProof_117 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (lamIdentityBlockSize d)
        (g - algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x) < 1) ∧
    (∀ g : hcoordEachInl p, {d : IntermediateFieldExpCarrier a (Real.log ‖c‖) |
      primrecSucc (valuationStrictBound (intermediateFieldInProof_117 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (lamIdentityBlockSize d) g) ≠ 0}.Finite) ∧
    (∀ g : hcoordEachInl p, ∑ᶠ d : IntermediateFieldExpCarrier a (Real.log ‖c‖),
      primrecSucc (valuationStrictBound (intermediateFieldInProof_117 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (lamIdentityBlockSize d) g) = 0) ∧
    (∀ g : hcoordEachInl p, (∀ d : IntermediateFieldExpCarrier a (Real.log ‖c‖),
      valuationStrictBound (intermediateFieldInProof_117 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (lamIdentityBlockSize d) g ≤ 1) →
      ∃ x : intermediateFieldInProof_13 p, valuationStrictBound a true (Real.log ‖c‖) 0 (g - algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x) < 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d g hg
    rcases d with _ | x
    · exact algebraMapLtOne_11 (k := 1) a _ one_ne_zero g hg
    · exact algebraMapLtOne_11 (k := -1) (intermediateFieldInProof_110 Z _ x.1) _ (by norm_num) g hg
  · intro g; exact primrecSuccDistinct_10 Z a _ g
  · intro g; exact primrecSuccEqZero_96 Z a _ g
  · intro g hreg
    set s := Real.log ‖c‖ with hs
    have hE := logLtPrimrecSucc p (fun y => y) Z a c
    obtain ⟨x, hx⟩ := algebraMapLtOne_11 (k := 1) a s one_ne_zero g (hreg none)
    refine ⟨x, ?_⟩
    set h := g - algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x with hh
    by_cases h0 : h = 0
    · rw [h0, map_zero]; exact zero_lt_one
    have heightLeFinrank : ∀ d : IntermediateFieldExpCarrier a s,
        logLeNatAbs (valuationStrictBound (intermediateFieldInProof_117 Z a s d) true s (lamIdentityBlockSize d) h) = logLeNatAbs (valuationStrictBound a true s 0 h) :=
      fun d => hE.2.2.2.1 _ _ h (hE.1 d)
    have hNeInProof : ∀ (b : intermediateFieldInProof_13 p) (k : ℤ), valuationStrictBound b true s k h ≠ 0 :=
      fun b k => (Valuation.ne_zero_iff _).mpr h0
    by_cases hL : logLeNatAbs (valuationStrictBound a true s 0 h) < 0
    · rw [primrecSuccIdentity_221 (hNeInProof a 0), ← oneIdentity_308, iffUnfoldWithZero_3]; exact Or.inl hL
    exfalso
    have hDenom_2 : logLeNatAbs (valuationStrictBound a true s 1 h) = logLeNatAbs (valuationStrictBound a true s 0 h) := heightLeFinrank none
    have hupImpl := hx
    rw [primrecSuccIdentity_221 (hNeInProof a 1), ← oneIdentity_308, iffUnfoldWithZero_3, hDenom_2] at hupImpl
    rcases hupImpl with hupImpl | ⟨hL0Impl, subgroupZMod_3⟩
    · exact hL hupImpl
    have hxv : valuationStrictBound a true s 1 (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x) ≤ 1 := by
      have : algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x = g - h := by rw [hh]; ring
      rw [this]; exact le_trans (Valuation.map_sub _ _ _) (max_le (hreg none) hx.le)
    have hdn : ∀ y, 0 ≤ primrecSucc (valuationStrictBound (intermediateFieldInProof_117 Z a s (some y)) true s (lamIdentityBlockSize (some y)) h) := by
      intro y
      have h1 : valuationStrictBound (intermediateFieldInProof_117 Z a s (some y)) true s (lamIdentityBlockSize (some y)) h ≤ 1 := by
        rw [hh]; refine le_trans (Valuation.map_sub _ _ _) (max_le (hreg (some y)) ?_)
        rw [algebraMapIdentity_350 _ a s _ 1]; exact hxv
      rw [primrecSuccIdentity_221 (hNeInProof _ _), ← oneIdentity_308, iffUnfoldWithZero_14, heightLeFinrank (some y),
        hL0Impl] at h1
      rcases h1 with h1 | ⟨_, h1⟩
      · exact absurd h1 (lt_irrefl 0)
      · linarith
    have hsum := primrecSuccEqZero_96 Z a s h
    rw [finsum_eq_sum_of_support_subset _ (s := insertNum a s h) fun d hd => by
      by_contra hn; exact (Function.mem_support.mp hd) (primrecSuccEqZero_60 Z a s h d hn)] at hsum
    rw [← Finset.add_sum_erase _ _ (by unfold insertNum; exact Finset.mem_insert_self none _)]
      at hsum
    have hpos : 0 ≤ ∑ d ∈ (insertNum a s h).erase none,
        primrecSucc (valuationStrictBound (intermediateFieldInProof_117 Z a s d) true s (lamIdentityBlockSize d) h) := by
      apply Finset.sum_nonneg; intro d hd
      rcases d with _ | y
      · exact absurd rfl (Finset.ne_of_mem_erase hd)
      · exact hdn y
    have : 0 < primrecSucc (valuationStrictBound (intermediateFieldInProof_117 Z a s none) true s (lamIdentityBlockSize (none : IntermediateFieldExpCarrier a s)) h) := by
      show 0 < primrecSucc (valuationStrictBound a true s 1 h); linarith
    linarith

def star (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (Z : Finset (intermediateFieldInProof_13 p)) (a c : intermediateFieldInProof_13 p) :
    DualNumberInProof p (intermediateFieldInProof_13 p) (hcoordEachInl p) (D0Impl p) where
  finsuppStrictBound := valuationStrictBound a true (Real.log ‖c‖) 0
  δ0 := matrixIdentity_10 l a
  Dir := IntermediateFieldExpCarrier a (Real.log ‖c‖)
  w d := valuationStrictBound (intermediateFieldInProof_117 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (lamIdentityBlockSize d)
  δ d := matrixIdentity_10 l (intermediateFieldInProof_117 Z a (Real.log ‖c‖) d)
  small := (logLtPrimrecSucc p l Z a c).2.1
  hPrimrecSuccEqZero := (logLtPrimrecSucc p l Z a c).2.2.1
  size d g := (logLtPrimrecSucc p l Z a c).2.2.2.1 _ _ g ((logLtPrimrecSucc p l Z a c).1 d)
  const _ x := (logLtPrimrecSucc p l Z a c).2.2.2.2.1 _ _ x
  scale := (logLtPrimrecSucc p l Z a c).2.2.2.2.2.1
  value := (logIdentity_212 p Z a c).1
  fin := (logIdentity_212 p Z a c).2.1
  sum := (logIdentity_212 p Z a c).2.2.1
  regular := (logIdentity_212 p Z a c).2.2.2
  subgroupEquivIdentity := matrixIdentity_1300 p l hl a _ 0
  ap _ := matrixIdentity_1300 p l hl _ _ _
  compat d := ⟨_, matrixIdentityLeMul_8 p l hl a _ _ ((logLtPrimrecSucc p l Z a c).1 d)⟩

def existsMonicNatDegree {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (g : hcoordEachInl p) : Set ℝ :=
  {σ | ∃ P ∈ ({g.num, g.denom} : Set (intermediateFieldInProof_13 p)[X]), ∃ Q ∈ ({g.num, g.denom} : Set (intermediateFieldInProof_13 p)[X]),
    ∃ i j : ℕ, i ≠ j ∧ (ex b P).coeff i ≠ 0 ∧ (ex b Q).coeff j ≠ 0 ∧
      Real.log ‖(ex b P).coeff i‖ + i * σ = Real.log ‖(ex b Q).coeff j‖ + j * σ}

def BaseIntermediateFieldCondition {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (base : Set (hcoordEachInl p)) : Prop :=
  ∀ g ∈ base, g ≠ 0 → ∀ x : intermediateFieldInProof_13 p, g.num.eval x = 0 ∨ g.denom.eval x = 0 → x ∈ Z

theorem mulEqAdd_171 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem uniformConditionEq (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := rfl

theorem subIdentity_318 (x y : ℝ) (k j : ℤ) : mk x k / mk y j = mk (x - y) (k - j) := by
  rw [div_eq_mul_inv, uniformConditionEq, mulEqAdd_171, ← sub_eq_add_neg, ← sub_eq_add_neg]

theorem valueNeZero_564 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem uniformConditionEq_7 : (1 : Γ) = mk 0 0 := rfl

theorem iffUnfoldWithZero_10 (x y : ℝ) (k j : ℤ) : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem iffUnfoldWithZero_5 (x y : ℝ) (k j : ℤ) : mk x k < mk y j ↔ x < y ∨ x = y ∧ k < j := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem xIdentity_186 (x : ℝ) (k : ℤ) : logLeNatAbs (mk x k) = x := by
  unfold logLeNatAbs
  split_ifs with h
  · exact absurd h (valueNeZero_564 x k)
  · rfl

theorem primrecSuccIdentity_224 (x : ℝ) (k : ℤ) : primrecSucc (mk x k) = -k := by
  unfold primrecSucc
  split_ifs with h
  · exact absurd h (valueNeZero_564 x k)
  · rfl

theorem algebraMapIdentity_458 {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (intermediateFieldInProof_13 p)[X]) : valuationStrictBound c t s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation c t s k P :=
  Classical.choose_spec (intermediateFieldIdentity_55 p c t s k) P

theorem algebraMapIdentity_526 {p : ℕ} [Fact p.Prime] (v : Valuation (hcoordEachInl p) Γ) (g : hcoordEachInl p) :
    v g = v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num) / v (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀]

theorem subEqP {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) :
    (ex c P).comp (X - C c) = P := by
  simp [ex, Polynomial.comp_assoc]

theorem valueNeZero_489 {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) {P : (intermediateFieldInProof_13 p)[X]} (hP : P ≠ 0) :
    ex c P ≠ 0 := by
  intro h
  apply hP
  rw [← subEqP c P, h, Polynomial.zero_comp]

theorem supportIdentity_43 {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X]) :
    inrLeValuation c false 0 k P = (ex c P).support.sup fun n => mk 0 (k * n) := by
  simp [inrLeValuation]

theorem supportIdentity_54 {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) (k : ℤ) {P : (intermediateFieldInProof_13 p)[X]}
    (hP : P ≠ 0) : ∃ i ∈ (ex c P).support, inrLeValuation c false 0 k P = mk 0 (k * i) ∧
      ∀ n ∈ (ex c P).support, k * (n : ℤ) ≤ k * i := by
  rw [supportIdentity_43]
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup _
    (Polynomial.support_nonempty.2 (valueNeZero_489 c hP)) (fun n : ℕ => mk 0 (k * n))
  refine ⟨i, hi, h, fun n hn => ?_⟩
  have := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) hn
  rw [h, iffUnfoldWithZero_10] at this
  rcases this with h1 | h1
  · exact absurd h1 (lt_irrefl _)
  · exact h1.2

theorem derivativeIdentity_49 {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) :
    ex c (derivative P) = derivative (ex c P) := by
  simp [ex, Polynomial.derivative_comp]

theorem derivativeLeMul_2 {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) (k : ℤ) (P : (intermediateFieldInProof_13 p)[X]) :
    inrLeValuation c false 0 k (derivative P) ≤ inrLeValuation c false 0 k P * mk 0 (-k) := by
  rw [supportIdentity_43, supportIdentity_43, derivativeIdentity_49]
  refine Finset.sup_le fun n hn => ?_
  have h1 : n + 1 ∈ (ex c P).support := by
    rw [Polynomial.mem_support_iff] at hn ⊢
    intro h
    apply hn
    rw [Polynomial.coeff_derivative, h, zero_mul]
  have := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) h1
  calc mk 0 (k * n) = mk 0 (k * ((n + 1 : ℕ) : ℤ)) * mk 0 (-k) := by
        rw [mulEqAdd_171]
        congr 1
        · ring
        · push_cast
          ring
    _ ≤ _ := mul_le_mul_left this _

theorem intermediateFieldEqCoeff_2 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (c : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X])
    (n : ℕ) : (ex c (intermediateFieldInProof_79 l c P)).coeff n = (ex c P).coeff n * l ((ex c P).coeff n) := by
  have : ex c (intermediateFieldInProof_79 l c P) = (ex c P).sum fun n x => C (x * l x) * X ^ n := by
    simp [ex, intermediateFieldInProof_79, Polynomial.comp_assoc]
  rw [this, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, zero_mul]

theorem intermediateFieldBound_9 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (c : intermediateFieldInProof_13 p) (k : ℤ)
    (P : (intermediateFieldInProof_13 p)[X]) : inrLeValuation c false 0 k (intermediateFieldInProof_79 l c P) ≤ inrLeValuation c false 0 k P := by
  rw [supportIdentity_43, supportIdentity_43]
  refine Finset.sup_mono fun n hn => ?_
  rw [Polynomial.mem_support_iff] at hn ⊢
  intro h
  apply hn
  rw [intermediateFieldEqCoeff_2, h, zero_mul]

theorem algebraMapIdentity_420 {p : ℕ} [Fact p.Prime] (x : intermediateFieldInProof_13 p) :
    algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x = algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (C x) := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem existsSupportIdentityRatFunc {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) (k : ℤ) {g : hcoordEachInl p} (hg : g ≠ 0) :
    ∃ j : ℤ, valuationStrictBound c false 0 k g = mk 0 j := by
  rw [algebraMapIdentity_526, algebraMapIdentity_458, algebraMapIdentity_458]
  obtain ⟨i, -, hi, -⟩ := supportIdentity_54 c k (RatFunc.num_ne_zero hg)
  obtain ⟨j, -, hj, -⟩ := supportIdentity_54 c k (RatFunc.denom_ne_zero g)
  exact ⟨_, by rw [hi, hj, subIdentity_318, sub_self]⟩

theorem valueEqZero_961 {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) (k : ℤ) (g : hcoordEachInl p) :
    logLeNatAbs (valuationStrictBound c false 0 k g) = 0 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    simp [logLeNatAbs]
  · obtain ⟨j, hj⟩ := existsSupportIdentityRatFunc c k hg
    rw [hj, xIdentity_186]

theorem primrecSuccEqZero_35 {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) (k : ℤ) (x : intermediateFieldInProof_13 p) :
    primrecSucc (valuationStrictBound c false 0 k (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
    simp [primrecSucc]
  · rw [algebraMapIdentity_420, algebraMapIdentity_458, supportIdentity_43]
    simp [ex, Polynomial.support_C hx, primrecSuccIdentity_224]

theorem algebraMapIdentity_464 {p : ℕ} [Fact p.Prime] (P : (intermediateFieldInProof_13 p)[X]) :
    D0Impl p (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (derivative P) :=
  (Classical.choose_spec (ratFuncEqIntermediateField p)).2 P

theorem mulBoundInProof_300 {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) (k : ℤ) (g : hcoordEachInl p) :
    valuationStrictBound c false 0 k (D0Impl p g) ≤ valuationStrictBound c false 0 k g * mk 0 (-k) := by
  have fMembership : ∀ P : (intermediateFieldInProof_13 p)[X], valuationStrictBound c false 0 k (D0Impl p (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P)) ≤
      valuationStrictBound c false 0 k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) * mk 0 (-k) := by
    intro P
    rw [algebraMapIdentity_464, algebraMapIdentity_458, algebraMapIdentity_458]
    exact derivativeLeMul_2 c k P
  have hM0Impl : valuationStrictBound c false 0 k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  conv_lhs => rw [← RatFunc.num_div_denom g]
  conv_rhs => rw [algebraMapIdentity_526]
  set u := valuationStrictBound c false 0 k
  set N := algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num
  set M := algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h1 : u (M * D0Impl p N - N * D0Impl p M) ≤ u M * u N * mk 0 (-k) := by
    refine (Valuation.map_sub u _ _).trans (max_le ?_ ?_)
    · rw [map_mul, mul_assoc]
      exact mul_le_mul_right (fMembership _) _
    · rw [map_mul, mul_comm (u M) (u N), mul_assoc]
      exact mul_le_mul_right (fMembership _) _
  rw [map_mul, map_pow, map_inv₀]
  calc (u M)⁻¹ ^ 2 * u (M * D0Impl p N - N * D0Impl p M) ≤ (u M)⁻¹ ^ 2 * (u M * u N * mk 0 (-k)) :=
        mul_le_mul_right h1 _
    _ = (u M)⁻¹ * u M * ((u M)⁻¹ * u N * mk 0 (-k)) := by rw [pow_two]; ac_rfl
    _ = u N / u M * mk 0 (-k) := by
      rw [inv_mul_cancel₀ hM0Impl, one_mul, div_eq_mul_inv, mul_comm (u N)]

theorem matrixIdentityBound_11 {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (c : intermediateFieldInProof_13 p) (k : ℤ) (g : hcoordEachInl p) :
    valuationStrictBound c false 0 k (matrixIdentity_10 l c g) ≤ valuationStrictBound c false 0 k g := by
  have hM0Impl : valuationStrictBound c false 0 k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  conv_rhs => rw [algebraMapIdentity_526]
  unfold matrixIdentity_10
  set u := valuationStrictBound c false 0 k
  have hd : ∀ P : (intermediateFieldInProof_13 p)[X], u (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l c P)) ≤
      u (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) := by
    intro P
    rw [algebraMapIdentity_458, algebraMapIdentity_458]
    exact intermediateFieldBound_9 l c k P
  set N := algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.num
  set M := algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom
  have h1 : u (M * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l c g.num) -
      N * algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_79 l c g.denom)) ≤ u M * u N := by
    refine (Valuation.map_sub u _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_right (hd _) _
    · rw [map_mul, mul_comm (u M) (u N)]
      exact mul_le_mul_right (hd _) _
  rw [map_div₀, map_pow, div_eq_mul_inv]
  calc _ ≤ u M * u N * (u M ^ 2)⁻¹ := mul_le_mul_left h1 _
    _ = (u M)⁻¹ * u M * (u N * (u M)⁻¹) := by rw [pow_two, mul_inv]; ac_rfl
    _ = u N / u M := by rw [inv_mul_cancel₀ hM0Impl, one_mul, div_eq_mul_inv]

theorem iffAbsurdLtIrrefl_2 (a b : ℤ) : mk 0 a ≤ mk 0 b ↔ a ≤ b := by
  rw [iffUnfoldWithZero_10]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem iffAbsurdLtIrrefl (a b : ℤ) : mk 0 a < mk 0 b ↔ a < b := by
  rw [iffUnfoldWithZero_5]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem algebraMapLtOne_17 {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) {k : ℤ} (hk : k ≠ 0) {g : hcoordEachInl p}
    (hg : valuationStrictBound c false 0 k g ≤ 1) :
    ∃ x : intermediateFieldInProof_13 p, valuationStrictBound c false 0 k (g - algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x) < 1 := by
  obtain ⟨i, hi, hLe_76, hmax⟩ := supportIdentity_54 c k (RatFunc.denom_ne_zero g)
  have hci : (ex c g.denom).coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  refine ⟨(ex c g.num).coeff i / (ex c g.denom).coeff i, ?_⟩
  set x := (ex c g.num).coeff i / (ex c g.denom).coeff i with hxdef
  set R := g.num - C x * g.denom with hSubmoduleConditionEqMaxSubmodule
  have hM : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hsub : g - algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x =
      algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) R / algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom := by
    rw [hSubmoduleConditionEqMaxSubmodule, map_sub, map_mul, sub_div, mul_div_assoc, div_self hM, mul_one,
      RatFunc.num_div_denom, algebraMapIdentity_420]
  have hNM : inrLeValuation c false 0 k g.num ≤ mk 0 (k * i) := by
    rw [algebraMapIdentity_526, algebraMapIdentity_458, algebraMapIdentity_458, hLe_76] at hg
    calc inrLeValuation c false 0 k g.num = inrLeValuation c false 0 k g.num / mk 0 (k * i) * mk 0 (k * i) := by
          rw [div_mul_cancel₀ _ (valueNeZero_564 _ _)]
      _ ≤ 1 * mk 0 (k * i) := mul_le_mul_left hg _
      _ = _ := one_mul _
  have hNumIdentity_3 : ex c R = ex c g.num - C x * ex c g.denom := by
    simp [hSubmoduleConditionEqMaxSubmodule, ex, Polynomial.sub_comp, Polynomial.mul_comp]
  have hlt : ∀ n ∈ (ex c R).support, k * (n : ℤ) < k * i := by
    intro n hn
    rw [Polynomial.mem_support_iff, hNumIdentity_3, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hn
    have hni : n ≠ i := by
      rintro rfl
      apply hn
      rw [hxdef, div_mul_cancel₀ _ hci, sub_self]
    have hle : k * (n : ℤ) ≤ k * i := by
      by_cases hN : (ex c g.num).coeff n = 0
      · have : (ex c g.denom).coeff n ≠ 0 := by
          intro h
          apply hn
          rw [hN, h, mul_zero, sub_zero]
        exact hmax n (Polynomial.mem_support_iff.2 this)
      · have h1 := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) (Polynomial.mem_support_iff.2 hN)
        rw [← supportIdentity_43] at h1
        exact (iffAbsurdLtIrrefl_2 _ _).1 (h1.trans hNM)
    refine lt_of_le_of_ne hle fun h => hni ?_
    have := mul_left_cancel₀ hk h
    exact_mod_cast this
  rw [hsub, map_div₀, algebraMapIdentity_458, algebraMapIdentity_458, hLe_76]
  by_cases hR : R = 0
  · have h0 : inrLeValuation c false 0 k 0 = 0 := by simp [inrLeValuation, ex]
    rw [hR, h0, zero_div]
    exact zero_lt_one
  · obtain ⟨j, hj, hHasFDerivAtIdentity, -⟩ := supportIdentity_54 c k hR
    rw [hHasFDerivAtIdentity, subIdentity_318, sub_self, uniformConditionEq_7, iffAbsurdLtIrrefl]
    linarith [hlt j hj]

theorem addIdentity_893 {k : ℤ} (hk : k = 1 ∨ k = -1) {i j : ℕ} (hij : k * (j : ℤ) < k * i)
    (StarIdentityConstantCoeffCondition naturalInProof_57 s : ℝ) (h : StarIdentityConstantCoeffCondition + i * s ≤ naturalInProof_57 + j * s) :
    ∃ σ : ℝ, StarIdentityConstantCoeffCondition + i * σ = naturalInProof_57 + j * σ ∧ (k : ℝ) * s ≤ k * σ := by
  have hNeInProof : (i : ℝ) - j ≠ 0 := by
    intro h'
    have : (i : ℤ) = j := by exact_mod_cast sub_eq_zero.1 h'
    rw [this] at hij
    exact lt_irrefl _ hij
  set σ := (naturalInProof_57 - StarIdentityConstantCoeffCondition) / ((i : ℝ) - j)
  have hσ : ((i : ℝ) - j) * σ = naturalInProof_57 - StarIdentityConstantCoeffCondition := mul_div_cancel₀ _ hNeInProof
  refine ⟨σ, by linear_combination hσ, ?_⟩
  rcases hk with rfl | rfl
  · have hij' : (j : ℝ) < i := by exact_mod_cast (by linarith : (j : ℤ) < i)
    push_cast
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_pos_left (by linarith : σ < s) (by linarith : (0 : ℝ) < i - j)
    linarith
  · have hij' : (i : ℝ) < j := by exact_mod_cast (by linarith : (i : ℤ) < j)
    push_cast
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_neg_left (by linarith : s < σ) (by linarith : (i : ℝ) - j < 0)
    linarith

theorem logIdentity_168 {p : ℕ} [Fact p.Prime] (c : intermediateFieldInProof_13 p) {k : ℤ} (hk : k = 1 ∨ k = -1) (s : ℝ)
    (g : hcoordEachInl p) (hcrit : ∀ σ ∈ existsMonicNatDegree c g, (k : ℝ) * σ < k * s) {P : (intermediateFieldInProof_13 p)[X]}
    (hP : P ∈ ({g.num, g.denom} : Set (intermediateFieldInProof_13 p)[X])) (hP0 : P ≠ 0) :
    ∃ i ∈ (ex c P).support, inrLeValuation c false 0 k P = mk 0 (k * i) ∧
      inrLeValuation c true s k P = mk (Real.log ‖(ex c P).coeff i‖ + i * s) (k * i) := by
  obtain ⟨i, hi, hu, hmax⟩ := supportIdentity_54 c k hP0
  refine ⟨i, hi, hu, ?_⟩
  have hdom : ∀ n ∈ (ex c P).support, n ≠ i →
      Real.log ‖(ex c P).coeff n‖ + n * s < Real.log ‖(ex c P).coeff i‖ + i * s := by
    intro n hn hni
    by_contra hle
    rw [not_lt] at hle
    have hlt : k * (n : ℤ) < k * i :=
      lt_of_le_of_ne (hmax n hn) (fun h => hni (by rcases hk with rfl | rfl <;> omega))
    obtain ⟨σ, hσ, mulIdentity_8⟩ := addIdentity_893 hk hlt _ _ s hle
    have := hcrit σ ⟨P, hP, P, hP, i, n, fun h => hni h.symm, Polynomial.mem_support_iff.1 hi,
      Polynomial.mem_support_iff.1 hn, hσ⟩
    linarith
  show ((ex c P).support.sup fun n =>
    mk (Real.log ‖(ex c P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ))) = _
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    by_cases hni : n = i
    · rw [hni]
    · rw [iffUnfoldWithZero_10]
      exact Or.inl (hdom n hn hni)
  · exact Finset.le_sup (f := fun n : ℕ =>
      mk (Real.log ‖(ex c P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ))) hi

theorem existsValuationIntermediateField {p : ℕ} [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (c : intermediateFieldInProof_13 p) {k : ℤ}
    (hk : k = 1 ∨ k = -1) (s : ℝ) (T : Set (hcoordEachInl p)) (n : ℤ) (hn : n = 1 + k)
    (hT : ∀ g ∈ T, ∀ σ ∈ existsMonicNatDegree c g, (k : ℝ) * σ < k * s) :
    ∃ u : Valuation (hcoordEachInl p) Γ, (∀ g, logLeNatAbs (u g) = 0) ∧
      (∀ x : intermediateFieldInProof_13 p, primrecSucc (u (algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x)) = 0) ∧
      (∀ g, D0Impl p g ≠ 0 → (0 ≤ primrecSucc (u g) → n ≤ primrecSucc (u (D0Impl p g))) ∧
        n - 1 ≤ primrecSucc (u (D0Impl p g)) - primrecSucc (u g)) ∧
      (∀ g, u (matrixIdentity_10 l c g) ≤ u g) ∧
      ∀ g ∈ T, primrecSucc (valuationStrictBound c true s k g) = primrecSucc (u g) ∧ (valuationStrictBound c true s k g ≤ 1 → u g ≤ 1) := by
  subst hn
  refine ⟨valuationStrictBound c false 0 k, valueEqZero_961 c k, primrecSuccEqZero_35 c k, ?_, matrixIdentityBound_11 l c k,
    ?_⟩
  · intro g hCastSuccIdentity
    have hg : g ≠ 0 := by
      rintro rfl
      exact hCastSuccIdentity (map_zero _)
    obtain ⟨j, hj⟩ := existsSupportIdentityRatFunc c k hg
    obtain ⟨j', hj'⟩ := existsSupportIdentityRatFunc c k hCastSuccIdentity
    have h1 := mulBoundInProof_300 c k g
    rw [hj, hj', mulEqAdd_171, zero_add, iffAbsurdLtIrrefl_2] at h1
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [hj, primrecSuccIdentity_224] at h0
      have hle : valuationStrictBound c false 0 k g ≤ 1 := by
        rw [hj, uniformConditionEq_7, iffAbsurdLtIrrefl_2]
        omega
      obtain ⟨x, hx⟩ := algebraMapLtOne_17 c (by rcases hk with rfl | rfl <;> norm_num) hle
      have hD : D0Impl p (g - algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x) = D0Impl p g := by
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      have hNeInProof : g - algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x ≠ 0 := by
        intro h
        rw [h, map_zero] at hD
        exact hCastSuccIdentity hD.symm
      obtain ⟨m, hm⟩ := existsSupportIdentityRatFunc c k hNeInProof
      have h2 := mulBoundInProof_300 c k (g - algebraMap (intermediateFieldInProof_13 p) (hcoordEachInl p) x)
      rw [hD, hj', hm, mulEqAdd_171, zero_add, iffAbsurdLtIrrefl_2] at h2
      rw [hm, uniformConditionEq_7, iffAbsurdLtIrrefl] at hx
      rw [hj', primrecSuccIdentity_224]
      omega
    · rw [hj, hj', primrecSuccIdentity_224, primrecSuccIdentity_224]
      omega
  · intro g hg
    by_cases g0Impl : g = 0
    · subst g0Impl
      simp only [map_zero]
      exact ⟨trivial, fun h => h⟩
    have hcrImpl := hT g hg
    obtain ⟨i, hi, hui, hwi⟩ :=
      logIdentity_168 c hk s g hcrImpl (P := g.num) (by simp) (RatFunc.num_ne_zero g0Impl)
    obtain ⟨j, hj, hujImpl, hwjImpl⟩ :=
      logIdentity_168 c hk s g hcrImpl (P := g.denom) (by simp) (RatFunc.denom_ne_zero g)
    rw [algebraMapIdentity_526 (valuationStrictBound c true s k), algebraMapIdentity_526 (valuationStrictBound c false 0 k), algebraMapIdentity_458,
      algebraMapIdentity_458, algebraMapIdentity_458, algebraMapIdentity_458, hui, hujImpl, hwi, hwjImpl,
      subIdentity_318, subIdentity_318, primrecSuccIdentity_224, primrecSuccIdentity_224]
    refine ⟨rfl, fun hle => ?_⟩
    rw [uniformConditionEq_7, iffUnfoldWithZero_10] at hle
    rw [sub_self, uniformConditionEq_7, iffAbsurdLtIrrefl_2]
    by_contra hlt
    rw [not_le] at hlt
    have hij : k * (j : ℤ) < k * i := by linarith
    have hgt : Real.log ‖(ex c g.denom).coeff j‖ + j * s <
        Real.log ‖(ex c g.num).coeff i‖ + i * s := by
      by_contra hle2
      rw [not_lt] at hle2
      obtain ⟨σ, hσ, mulIdentity_8⟩ := addIdentity_893 hk hij _ _ s hle2
      have hNeInProof : i ≠ j := by
        rintro rfl
        exact lt_irrefl _ hij
      have := hcrImpl σ ⟨g.num, by simp, g.denom, by simp, i, j, hNeInProof, Polynomial.mem_support_iff.1 hi,
        Polynomial.mem_support_iff.1 hj, hσ⟩
      linarith
    rcases hle with h | h
    · linarith
    · linarith [h.1]

theorem logNeIntermediateField (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (Z : Finset (intermediateFieldInProof_13 p))
    (a c : intermediateFieldInProof_13 p) (T : Set (hcoordEachInl p)) :
    ((∀ g ∈ T, ∀ σ ∈ existsMonicNatDegree a g, σ < Real.log ‖c‖) →
      (star p l hl Z a c).AddSubgroupRealCondition T 2 (none : IntermediateFieldExpCarrier a (Real.log ‖c‖))) ∧
    ∀ d : IntermediateFieldExpCarrier a (Real.log ‖c‖), d ≠ none →
      (∀ g ∈ T, ∀ σ ∈ existsMonicNatDegree (intermediateFieldInProof_117 Z a (Real.log ‖c‖) d) g, Real.log ‖c‖ < σ) →
      (star p l hl Z a c).AddSubgroupRealCondition T 0 d := by
  refine ⟨fun h => ?_, ?_⟩
  · exact existsValuationIntermediateField l a (Or.inl rfl) _ T 2 (by norm_num) fun g hg σ hσ => by
      have := h g hg σ hσ
      push_cast
      linarith
  · rintro (_ | x) hd h
    · exact absurd rfl hd
    · exact existsValuationIntermediateField l _ (Or.inr rfl) _ T 0 (by norm_num) fun g hg σ hσ => by
        have := h g hg σ hσ
        push_cast
        linarith

theorem mulEqAdd_99 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem unfoldWithZeroEq (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk
  rw [← WithZero.coe_inv, ← ofAdd_neg]
  rfl

theorem primrecSuccIdentity_148 (x : ℝ) (k : ℤ) : primrecSucc (mk x k) = -k := by
  unfold primrecSucc mk
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem unfoldWithZeroLe_7 {x y : ℝ} {k j : ℤ} (h : toLex (x, k) ≤ toLex (y, j)) :
    mk x k ≤ mk y j := by
  unfold mk
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr h)

def intermediateFieldInProof_95 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) : (intermediateFieldInProof_13 p)[X] := ∏ y ∈ Z, (X - C y)

theorem intermediateFieldNeZero_12 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) : intermediateFieldInProof_95 Z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun y _ => X_sub_C_ne_zero y

def subalgebraIntermediateField {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) : Subalgebra (intermediateFieldInProof_13 p) (hcoordEachInl p) where
  carrier := {g | ∃ (P : (intermediateFieldInProof_13 p)[X]) (n : ℕ), g = algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P *
    (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_95 Z ^ n))⁻¹}
  mul_mem' := by
    rintro _ _ ⟨P, n, rfl⟩ ⟨P', n', rfl⟩
    exact ⟨P * P', n + n', by simp only [map_mul, map_pow, pow_add, mul_inv]; ring⟩
  add_mem' := by
    rintro _ _ ⟨P, n, rfl⟩ ⟨P', n', rfl⟩
    refine ⟨P * intermediateFieldInProof_95 Z ^ n' + P' * intermediateFieldInProof_95 Z ^ n, n + n', ?_⟩
    have hq : algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_95 Z) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (intermediateFieldNeZero_12 Z)
    simp only [map_add, map_mul, map_pow, pow_add]
    field_simp
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  algebraMap_mem' c := ⟨C c, 0, by
    rw [pow_zero, map_one, inv_one, mul_one, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]⟩

theorem algebraMapMembership_50 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (P : (intermediateFieldInProof_13 p)[X]) :
    algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P ∈ subalgebraIntermediateField Z :=
  ⟨P, 0, by simp⟩

theorem algebraMapMembership_52 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) {P : (intermediateFieldInProof_13 p)[X]} {n : ℕ}
    (hP : P ≠ 0) (h : P ∣ intermediateFieldInProof_95 Z ^ n) :
    (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P)⁻¹ ∈ subalgebraIntermediateField Z := by
  obtain ⟨S, hS⟩ := h
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact pow_ne_zero n (intermediateFieldNeZero_12 Z) hS
  refine ⟨S, n, ?_⟩
  have h1 := RatFunc.algebraMap_ne_zero hP
  have h2 := RatFunc.algebraMap_ne_zero hS0
  rw [hS, map_mul]
  field_simp

theorem pDvdIntermediateField {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) {P : (intermediateFieldInProof_13 p)[X]} (hP : P ≠ 0)
    (hZImpl : ∀ x, P.eval x = 0 → x ∈ Z) : P ∣ intermediateFieldInProof_95 Z ^ Multiset.card P.roots := by
  have key : ∀ s : Multiset (intermediateFieldInProof_13 p), (∀ a ∈ s, a ∈ Z) →
      (s.map fun a => X - C a).prod ∣ intermediateFieldInProof_95 Z ^ Multiset.card s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      refine mul_dvd_mul ?_ (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      unfold intermediateFieldInProof_95
      exact Finset.dvd_prod_of_mem (fun y => X - C y) (hs a (Multiset.mem_cons.mpr (Or.inl rfl)))
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [(isUnit_C.mpr (leadingCoeff_ne_zero.mpr hP).isUnit).mul_left_dvd]
  exact key _ fun a ha => hZImpl a ((mem_roots hP).mp ha)

theorem gMembership_26 {p : ℕ} [Fact p.Prime] {Z : Finset (intermediateFieldInProof_13 p)} {base : Set (hcoordEachInl p)}
    (hB : BaseIntermediateFieldCondition Z base) {g : hcoordEachInl p} (hg : g ∈ base) :
    g ∈ subalgebraIntermediateField Z ∧ g⁻¹ ∈ subalgebraIntermediateField Z := by
  by_cases h0 : g = 0
  · subst h0
    rw [inv_zero]
    exact ⟨zero_mem _, zero_mem _⟩
  have hn : g.num ≠ 0 := fun h => h0 (RatFunc.num_eq_zero_iff.mp h)
  have hd := g.denom_ne_zero
  have hnm := algebraMapMembership_52 Z hn (pDvdIntermediateField Z hn fun x hx => hB g hg h0 x (Or.inl hx))
  have hdm := algebraMapMembership_52 Z hd (pDvdIntermediateField Z hd fun x hx => hB g hg h0 x (Or.inr hx))
  have e := RatFunc.num_div_denom g
  constructor
  · rw [← e, div_eq_mul_inv]
    exact mul_mem (algebraMapMembership_50 Z _) hdm
  · rw [← e, inv_div, div_eq_mul_inv]
    exact mul_mem (algebraMapMembership_50 Z _) hnm

theorem algebraMapMembership_41 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) {g : hcoordEachInl p}
    (hg : g ∈ subalgebraIntermediateField Z) : (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) g.denom)⁻¹ ∈ subalgebraIntermediateField Z := by
  obtain ⟨P, n, rfl⟩ := hg
  refine algebraMapMembership_52 Z (n := n) (RatFunc.denom_ne_zero _) ?_
  have := RatFunc.denom_div_dvd P (intermediateFieldInProof_95 Z ^ n)
  rwa [div_eq_mul_inv] at this

theorem intermediateFieldAlgebraMapMem {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) {g : hcoordEachInl p}
    (hg : g ∈ subalgebraIntermediateField Z) : D0Impl p g ∈ subalgebraIntermediateField Z := by
  obtain ⟨P, n, rfl⟩ := hg
  have hD : ∀ P : (intermediateFieldInProof_13 p)[X], D0Impl p (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) =
      algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (derivative P) := (Classical.choose_spec (ratFuncEqIntermediateField p)).2
  have hu : (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_95 Z ^ n))⁻¹ ∈ subalgebraIntermediateField Z :=
    ⟨1, n, by simp⟩
  simp only [Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, hD]
  exact add_mem (mul_mem (algebraMapMembership_50 Z _) (mul_mem (neg_mem (pow_mem hu 2))
    (algebraMapMembership_50 Z _))) (mul_mem hu (algebraMapMembership_50 Z _))

theorem matrixIdentityMembership {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (b : intermediateFieldInProof_13 p)
    {g : hcoordEachInl p} (hg : g ∈ subalgebraIntermediateField Z) : matrixIdentity_10 l b g ∈ subalgebraIntermediateField Z := by
  have hd := algebraMapMembership_41 Z hg
  unfold matrixIdentity_10
  rw [div_eq_mul_inv, pow_two, mul_inv]
  exact mul_mem (sub_mem (mul_mem (algebraMapMembership_50 Z _) (algebraMapMembership_50 Z _))
    (mul_mem (algebraMapMembership_50 Z _) (algebraMapMembership_50 Z _))) (mul_mem hd hd)

theorem subEqLog {p : ℕ} [Fact p.Prime] (z y : intermediateFieldInProof_13 p) (s : ℝ)
    (h : Real.exp s ≤ ‖y - z‖) : inrLeValuation z true s (-1) (X - C y) = mk (Real.log ‖z - y‖) 0 := by
  have he : ex z (X - C y) = X + C (z - y) := by
    unfold ex
    rw [sub_comp, X_comp, C_comp, C_sub]
    ring
  have hL : s ≤ Real.log ‖z - y‖ := by
    have := Real.log_le_log (Real.exp_pos s) h
    rwa [Real.log_exp, norm_sub_rev] at this
  have hzy : z - y ≠ 0 := by
    intro h0
    rw [← norm_neg, neg_sub, h0, norm_zero] at h
    exact absurd h (not_le.mpr (Real.exp_pos s))
  unfold inrLeValuation
  rw [he]
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    rw [mem_support_iff] at hn
    rcases n with _ | _ | n
    · simp
    · simp
      exact unfoldWithZeroLe_7 (Prod.Lex.toLex_le_toLex.mpr
        (hL.lt_or_eq.imp id fun h => ⟨h, by norm_num⟩))
    · exfalso
      apply hn
      simp [coeff_X]
  · have h0 : (0 : ℕ) ∈ (X + C (z - y)).support := by
      rw [mem_support_iff]
      simpa using hzy
    refine le_trans (le_of_eq ?_) (Finset.le_sup h0)
    simp

theorem existsSupportNonemptyIffNeEmpty {p : ℕ} [Fact p.Prime] (z : intermediateFieldInProof_13 p) (s : ℝ) {P : (intermediateFieldInProof_13 p)[X]}
    (hP : P ≠ 0) : ∃ (x : ℝ) (m : ℕ), inrLeValuation z true s (-1) P = mk x (-(m : ℤ)) := by
  have hNeInProof : (ex z P).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    intro h
    unfold ex at h
    rcases comp_eq_zero_iff.mp h with h | ⟨_, h⟩
    · exact hP h
    · have := congrArg natDegree h
      rw [natDegree_X_add_C, natDegree_C] at this
      exact one_ne_zero this
  unfold inrLeValuation
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup _ hNeInProof
    (fun n => mk ((if true then Real.log ‖(ex z P).coeff n‖ else 0) + (n : ℝ) * s)
      (-1 * (n : ℤ)))
  exact ⟨_, n, by rw [hn, neg_one_mul]⟩

theorem algebraMapIdentity_544 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (z : intermediateFieldInProof_13 p) (s : ℝ)
    (hz : ∀ y ∈ Z, Real.exp s ≤ ‖y - z‖) (n : ℕ) :
    ∃ x : ℝ, valuationStrictBound z true s (-1) (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_95 Z ^ n)) = mk x 0 := by
  have hvImpl : ∀ P : (intermediateFieldInProof_13 p)[X], valuationStrictBound z true s (-1) (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) =
      inrLeValuation z true s (-1) P := Classical.choose_spec (intermediateFieldIdentity_55 p z true s (-1))
  have h1 : ∃ x : ℝ, valuationStrictBound z true s (-1) (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) (intermediateFieldInProof_95 Z)) =
      mk x 0 := by
    unfold intermediateFieldInProof_95
    rw [map_prod, map_prod]
    refine Finset.prod_induction _ (fun γ => ∃ x : ℝ, γ = mk x 0) ?_ ⟨0, ?_⟩ ?_
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, by rw [mulEqAdd_99, add_zero]⟩
    · rfl
    · intro y hy
      exact ⟨_, (hvImpl _).trans (subEqLog z y s (hz y hy))⟩
  obtain ⟨x, hx⟩ := h1
  rw [map_pow, map_pow, hx]
  clear hx
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨y + x, by rw [pow_succ, hy, mulEqAdd_99, add_zero]⟩

theorem primrecSuccNonneg_26 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (z : intermediateFieldInProof_13 p) (s : ℝ)
    (hz : ∀ y ∈ Z, Real.exp s ≤ ‖y - z‖) {g : hcoordEachInl p} (hg : g ∈ subalgebraIntermediateField Z) :
    0 ≤ primrecSucc (valuationStrictBound z true s (-1) g) := by
  obtain ⟨P, n, rfl⟩ := hg
  by_cases hP : P = 0
  · subst hP
    simp [primrecSucc]
  have hvImpl : ∀ P : (intermediateFieldInProof_13 p)[X], valuationStrictBound z true s (-1) (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) =
      inrLeValuation z true s (-1) P := Classical.choose_spec (intermediateFieldIdentity_55 p z true s (-1))
  obtain ⟨x, m, hx⟩ := existsSupportNonemptyIffNeEmpty z s hP
  obtain ⟨y, hy⟩ := algebraMapIdentity_544 Z z s hz n
  rw [map_mul, map_inv₀, hy, hvImpl, hx, unfoldWithZeroEq, mulEqAdd_99, primrecSuccIdentity_148]
  simp

theorem starBase (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (Z : Finset (intermediateFieldInProof_13 p))
    (base : Set (hcoordEachInl p)) (hB : BaseIntermediateFieldCondition Z base) (a c : intermediateFieldInProof_13 p)
    (z : {x : intermediateFieldInProof_13 p // ‖x - a‖ ≤ Real.exp (Real.log ‖c‖) ∧ fEqMvPolynomial (Real.log ‖c‖) x = x})
    (hz : ∀ y ∈ Z, Real.exp (Real.log ‖c‖) ≤ ‖y - z.1‖) :
    (star p l hl Z a c).LeadInlCarrier base (some z : IntermediateFieldExpCarrier a (Real.log ‖c‖)) := by
  have hc : intermediateFieldInProof_117 Z a (Real.log ‖c‖) (some z) = z.1 := by
    show intermediateFieldInProof_110 Z _ z.1 = z.1
    unfold intermediateFieldInProof_110
    rw [if_neg]
    rintro ⟨y, hy, hlt⟩
    exact absurd (hz y hy) (not_le.mpr hlt)
  refine ⟨subalgebraIntermediateField Z, fun g hg => gMembership_26 hB hg,
    fun g hg => ⟨intermediateFieldAlgebraMapMem Z hg, matrixIdentityMembership Z l (intermediateFieldInProof_117 Z a (Real.log ‖c‖) (some z)) hg, ?_⟩⟩
  show 0 ≤ primrecSucc (valuationStrictBound (intermediateFieldInProof_117 Z a (Real.log ‖c‖) (some z)) true (Real.log ‖c‖) (-1) g)
  rw [hc]
  exact primrecSuccNonneg_26 Z z.1 _ hz hg

def ValuationCondition (p : ℕ) [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (T : intermediateFieldInProof_13 p → Set (hcoordEachInl p)) (m : ℕ)
    (idealMembership : ℕ → intermediateFieldInProof_13 p) : Prop :=
  0 ∈ Z ∧ (∀ j ≤ m, idealMembership j ≠ 0) ∧ (∀ j < m, ‖idealMembership (j + 1)‖ < ‖idealMembership j‖) ∧
  (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ‖idealMembership m‖ < ‖a - b‖ ∧ ‖a - b‖ < ‖idealMembership 0‖ ∧ ∃ j ≤ m, ‖idealMembership j‖ = ‖a - b‖) ∧
  ∀ b ∈ Z, ∀ g ∈ T b, ∀ σ ∈ existsMonicNatDegree b g, Real.log ‖idealMembership m‖ < σ ∧ σ < Real.log ‖idealMembership 0‖ ∧
    ∀ j < m, ¬ (Real.log ‖idealMembership (j + 1)‖ < σ ∧ σ < Real.log ‖idealMembership j‖)

theorem xNeExp {p : ℕ} [Fact p.Prime] {a b : intermediateFieldInProof_13 p} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ}
    (hn : 0 < n) {σ : ℝ} (h : (n : ℝ) * σ = Real.log ‖a‖ - Real.log ‖b‖) :
    ∃ x : intermediateFieldInProof_13 p, x ≠ 0 ∧ ‖x‖ = Real.exp σ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) hn
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact div_ne_zero ha hb hz.symm
  refine ⟨z, hz0Impl, ?_⟩
  have h1 : ‖z‖ ^ n = Real.exp σ ^ n := by
    rw [← norm_pow, hz, norm_div, ← Real.exp_nat_mul, h, Real.exp_sub,
      Real.exp_log (norm_pos_iff.2 ha), Real.exp_log (norm_pos_iff.2 hb)]
  exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le hn.ne').1 h1

theorem xNeExp_2 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (g : hcoordEachInl p) {σ : ℝ}
    (hσ : σ ∈ existsMonicNatDegree b g) : ∃ x : intermediateFieldInProof_13 p, x ≠ 0 ∧ ‖x‖ = Real.exp σ := by
  obtain ⟨P, -, Q, -, i, j, hij, hi, hj, h⟩ := hσ
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine xNeExp hi hj (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le]
    linear_combination -h
  · refine xNeExp hj hi (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le]
    linear_combination h

theorem maxNumInProof_5 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (g : hcoordEachInl p) :
    (existsMonicNatDegree b g).Finite := by
  set M := max (ex b g.num).natDegree (ex b g.denom).natDegree
  have hS : ({g.num, g.denom} : Set (intermediateFieldInProof_13 p)[X]).Finite := Set.toFinite _
  refine (((hS.prod hS).prod ((Set.finite_Iic M).prod (Set.finite_Iic M))).image
    (fun q => (Real.log ‖(ex b q.1.2).coeff q.2.2‖ - Real.log ‖(ex b q.1.1).coeff q.2.1‖) /
      ((q.2.1 : ℝ) - q.2.2))).subset ?_
  rintro σ ⟨P, hP, Q, hQ, i, j, hij, hi, hj, h⟩
  have hM : ∀ R ∈ ({g.num, g.denom} : Set (intermediateFieldInProof_13 p)[X]), (ex b R).natDegree ≤ M := by
    rintro R (rfl | rfl)
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨((P, Q), (i, j)), ⟨⟨hP, hQ⟩, (le_natDegree_of_ne_zero hi).trans (hM P hP),
    (le_natDegree_of_ne_zero hj).trans (hM Q hQ)⟩, ?_⟩
  have hNeInProof : (i : ℝ) - j ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hij)
  show (Real.log ‖(ex b Q).coeff j‖ - Real.log ‖(ex b P).coeff i‖) / ((i : ℝ) - j) = σ
  rw [div_eq_iff hNeInProof]
  linear_combination -h

theorem idealMembershipEqW {p : ℕ} [Fact p.Prime] (W : Finset ℝ) (hNeInProof : W.Nonempty)
    (hW : ∀ w ∈ W, ∃ x : intermediateFieldInProof_13 p, x ≠ 0 ∧ ‖x‖ = w) :
    ∃ (m : ℕ) (idealMembership : ℕ → intermediateFieldInProof_13 p), (∀ j ≤ m, idealMembership j ≠ 0) ∧
      (∀ i j, i < j → j ≤ m → ‖idealMembership j‖ < ‖idealMembership i‖) ∧ (∀ j ≤ m, ‖idealMembership j‖ ∈ W) ∧
      ∀ w ∈ W, ∃ j ≤ m, ‖idealMembership j‖ = w := by
  revert hNeInProof hW
  refine Finset.induction_on_max W (fun h => absurd h Finset.not_nonempty_empty) ?_
  intro a s hasImpl ih _ hW
  obtain ⟨x, hx0, hx⟩ := hW a (Finset.mem_insert_self a s)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨0, fun _ => x, fun _ _ => hx0, fun i j hij hj => by omega, ?_, ?_⟩
    · intro j _
      rw [hx]
      exact Finset.mem_insert_self a _
    · intro w hw
      have hwa : w = a := by simpa using hw
      exact ⟨0, le_rfl, hx.trans hwa.symm⟩
  · obtain ⟨m, idealMembership, h0, hlt, hmem, hallImpl⟩ :=
      ih hs (fun w hw => hW w (Finset.mem_insert_of_mem hw))
    refine ⟨m + 1, fun j => match j with | 0 => x | k + 1 => idealMembership k, ?_, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact hx0
      | succ k => exact h0 k (by omega)
    · intro i j hij hj
      cases j with
      | zero => omega
      | succ k =>
        cases i with
        | zero =>
          show ‖idealMembership k‖ < ‖x‖
          rw [hx]
          exact hasImpl _ (hmem k (by omega))
        | succ i => exact hlt i k (by omega) (by omega)
    · intro j hj
      cases j with
      | zero =>
        show ‖x‖ ∈ insert a s
        rw [hx]
        exact Finset.mem_insert_self a s
      | succ k => exact Finset.mem_insert_of_mem (hmem k (by omega))
    · intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨0, Nat.zero_le _, hx⟩
      · obtain ⟨j, hj, e⟩ := hallImpl w hw
        exact ⟨j + 1, by omega, e⟩

theorem existsIntermediateFieldIdeal (p : ℕ) [Fact p.Prime] (base : Set (hcoordEachInl p)) (T : intermediateFieldInProof_13 p → Set (hcoordEachInl p))
    (hb : base.Finite) (hT : ∀ b, (T b).Finite) :
    ∃ (Z : Finset (intermediateFieldInProof_13 p)) (m : ℕ) (idealMembership : ℕ → intermediateFieldInProof_13 p), BaseIntermediateFieldCondition Z base ∧ ValuationCondition p Z T m idealMembership := by
  let Z : Finset (intermediateFieldInProof_13 p) := insert 0
    (hb.toFinset.biUnion fun g => g.num.roots.toFinset ∪ g.denom.roots.toFinset)
  have hZImpl : BaseIntermediateFieldCondition Z base := by
    intro g hg hg0 x hx
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨g, hb.mem_toFinset.2 hg, ?_⟩)
    rcases hx with hx | hx
    · exact Finset.mem_union_left _
        (Multiset.mem_toFinset.2 ((mem_roots (RatFunc.num_ne_zero hg0)).2 hx))
    · exact Finset.mem_union_right _
        (Multiset.mem_toFinset.2 ((mem_roots (RatFunc.denom_ne_zero g)).2 hx))
  let S : Set ℝ := ((fun q : intermediateFieldInProof_13 p × intermediateFieldInProof_13 p => ‖q.1 - q.2‖) ''
      (((Z : Set (intermediateFieldInProof_13 p)) ×ˢ (Z : Set (intermediateFieldInProof_13 p))) ∩ {q | q.1 ≠ q.2})) ∪
    ⋃ b ∈ (Z : Set (intermediateFieldInProof_13 p)), ⋃ g ∈ T b, Real.exp '' existsMonicNatDegree b g
  have hSfLeMul : S.Finite := by
    refine Set.Finite.union
      ((((Z.finite_toSet).prod Z.finite_toSet).inter_of_left _).image _) ?_
    exact Z.finite_toSet.biUnion fun b _ =>
      (hT b).biUnion fun g _ => (maxNumInProof_5 b g).image _
  have hSPos : ∀ w ∈ S, ∃ x : intermediateFieldInProof_13 p, x ≠ 0 ∧ ‖x‖ = w := by
    rintro w (⟨q, ⟨-, hq⟩, rfl⟩ | hw)
    · exact ⟨q.1 - q.2, sub_ne_zero.2 hq, rfl⟩
    · simp only [Set.mem_iUnion] at hw
      obtain ⟨b, -, g, -, σ, hσ, rfl⟩ := hw
      exact xNeExp_2 b g hσ
  obtain ⟨M, hM⟩ := hSfLeMul.bddAbove
  obtain ⟨M', hM'⟩ := (hSfLeMul.image fun w => w⁻¹).bddAbove
  obtain ⟨matrixInProof_30, hxt⟩ := NormedField.exists_lt_norm (intermediateFieldInProof_13 p) (max (max M M') 0)
  have hMatrixEqLtOfLeOfLt : 0 < ‖matrixInProof_30‖ := lt_of_le_of_lt (le_max_right _ _) hxt
  have hMatrixNeNormPosIff : matrixInProof_30 ≠ 0 := norm_pos_iff.1 hMatrixEqLtOfLeOfLt
  have hPosIffNeZeroIdentity : ∀ w ∈ S, 0 < w := fun w hw => by
    obtain ⟨x, hx0, rfl⟩ := hSPos w hw
    exact norm_pos_iff.2 hx0
  have hupImpl : ∀ w ∈ S, w < ‖matrixInProof_30‖ := fun w hw =>
    lt_of_le_of_lt ((hM hw).trans ((le_max_left _ _).trans (le_max_left _ _))) hxt
  have hdownImpl : ∀ w ∈ S, ‖matrixInProof_30⁻¹‖ < w := fun w hw => by
    rw [norm_inv, inv_lt_comm₀ hMatrixEqLtOfLeOfLt (hPosIffNeZeroIdentity w hw)]
    exact lt_of_le_of_lt ((hM' ⟨w, hw, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _)))
      hxt
  let W : Finset ℝ := insert ‖matrixInProof_30‖ (insert ‖matrixInProof_30⁻¹‖ hSfLeMul.toFinset)
  have hSubmoduleIdentity_19 : ∀ w ∈ S, w ∈ W := fun w hw =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSfLeMul.mem_toFinset.2 hw))
  have hWr : ∀ w ∈ W, ∃ x : intermediateFieldInProof_13 p, x ≠ 0 ∧ ‖x‖ = w := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨matrixInProof_30, hMatrixNeNormPosIff, rfl⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨matrixInProof_30⁻¹, inv_ne_zero hMatrixNeNormPosIff, rfl⟩
    exact hSPos w (hSfLeMul.mem_toFinset.1 hw)
  obtain ⟨m, idealMembership, h0, hlt, -, hallImpl⟩ :=
    idealMembershipEqW W ⟨_, Finset.mem_insert_self _ _⟩ hWr
  have hanti : ∀ i j, i ≤ j → j ≤ m → ‖idealMembership j‖ ≤ ‖idealMembership i‖ := by
    intro i j hij hj
    rcases hij.lt_or_eq with h | rfl
    · exact (hlt i j h hj).le
    · exact le_rfl
  have hpos : ∀ k ≤ m, 0 < ‖idealMembership k‖ := fun k hk => norm_pos_iff.2 (h0 k hk)
  obtain ⟨jt, hjtImpl, etaleLam⟩ := hallImpl _ (Finset.mem_insert_self _ _)
  obtain ⟨finValuation, hjb, evalIdentity⟩ :=
    hallImpl _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have htop : ∀ w ∈ S, w < ‖idealMembership 0‖ := fun w hw =>
    lt_of_lt_of_le (etaleLam ▸ hupImpl w hw) (hanti 0 jt (Nat.zero_le _) hjtImpl)
  have hbot : ∀ w ∈ S, ‖idealMembership m‖ < w := fun w hw =>
    lt_of_le_of_lt (hanti finValuation m hjb le_rfl) (evalIdentity ▸ hdownImpl w hw)
  refine ⟨Z, m, idealMembership, hZImpl, Finset.mem_insert_self 0 _, h0,
    fun j hj => hlt j (j + 1) (Nat.lt_succ_self j) hj, ?_, ?_⟩
  · intro a ha b hb' hab
    have hw : ‖a - b‖ ∈ S := Or.inl ⟨(a, b), ⟨⟨ha, hb'⟩, hab⟩, rfl⟩
    obtain ⟨j, hj, e⟩ := hallImpl _ (hSubmoduleIdentity_19 _ hw)
    exact ⟨hbot _ hw, htop _ hw, j, hj, e⟩
  · intro b hKMemSpan g hg σ hσ
    have hw : Real.exp σ ∈ S := by
      refine Or.inr ?_
      simp only [Set.mem_iUnion]
      exact ⟨b, hKMemSpan, g, hg, σ, hσ, rfl⟩
    obtain ⟨j, hj, e⟩ := hallImpl _ (hSubmoduleIdentity_19 _ hw)
    have hLogIdentity_27 : σ = Real.log ‖idealMembership j‖ := by rw [e, Real.log_exp]
    refine ⟨(Real.log_lt_iff_lt_exp (hpos m le_rfl)).2 (hbot _ hw),
      (Real.lt_log_iff_exp_lt (hpos 0 (Nat.zero_le _))).2 (htop _ hw), ?_⟩
    rintro k hk ⟨h1, h2⟩
    rw [hLogIdentity_27] at h1 h2
    have h1Impl := (Real.log_lt_log_iff (hpos _ hk) (hpos j hj)).1 h1
    have h2' := (Real.log_lt_log_iff (hpos j hj) (hpos k hk.le)).1 h2
    rcases le_or_gt j k with hjk | hjk
    · exact absurd (hanti j k hjk hk.le) (not_le.2 h2')
    · exact absurd (hanti (k + 1) j hjk hj) (not_le.2 h1Impl)

def intermediateFieldInProof_92 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (s : ℝ) (b : intermediateFieldInProof_13 p) : intermediateFieldInProof_13 p :=
  Classical.epsilon fun y => y ∈ Z ∧ ‖y - b‖ ≤ Real.exp s

theorem hyperfilterNeMul {p : ℕ} [Fact p.Prime] (x y : intermediateFieldInProof_13 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem intermediateFieldLeExp {p : ℕ} [Fact p.Prime] {Z : Finset (intermediateFieldInProof_13 p)} (s : ℝ) {b : intermediateFieldInProof_13 p} (h : b ∈ Z) :
    intermediateFieldInProof_92 Z s b ∈ Z ∧ ‖intermediateFieldInProof_92 Z s b - b‖ ≤ Real.exp s :=
  Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - b‖ ≤ Real.exp s)
    ⟨b, h, by simpa using (Real.exp_pos s).le⟩

theorem intermediateFieldIdentity_73 {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (s : ℝ) {b b' : intermediateFieldInProof_13 p}
    (h : ‖b - b'‖ ≤ Real.exp s) : intermediateFieldInProof_92 Z s b = intermediateFieldInProof_92 Z s b' := by
  unfold intermediateFieldInProof_92
  congr 1
  funext y
  apply propext
  constructor
  · rintro ⟨hy, h1⟩
    refine ⟨hy, ?_⟩
    have := hyperfilterNeMul (y - b) (b - b')
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le h1 h)
  · rintro ⟨hy, h1⟩
    refine ⟨hy, ?_⟩
    have := hyperfilterNeMul (y - b') (b' - b)
    rw [sub_add_sub_cancel, ← norm_neg (b' - b), neg_sub] at this
    exact this.trans (max_le h1 h)

def FinrankCondition {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (m : ℕ) (idealMembership : ℕ → intermediateFieldInProof_13 p) : Type :=
  {x : ℕ × intermediateFieldInProof_13 p // x.1 ≤ m ∧ x.2 ∈ Z ∧ intermediateFieldInProof_92 Z (Real.log ‖idealMembership x.1‖) x.2 = x.2}

def signInr {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (m : ℕ) (idealMembership : ℕ → intermediateFieldInProof_13 p) (h0 : (0 : intermediateFieldInProof_13 p) ∈ Z) :
    FinrankCondition Z m idealMembership :=
  ⟨(0, intermediateFieldInProof_92 Z (Real.log ‖idealMembership 0‖) 0), Nat.zero_le _, (intermediateFieldLeExp _ h0).1,
    intermediateFieldIdentity_73 Z _ (intermediateFieldLeExp _ h0).2⟩

def dualNumberIntermediateField (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (Z : Finset (intermediateFieldInProof_13 p)) (m : ℕ)
    (idealMembership : ℕ → intermediateFieldInProof_13 p) (x : FinrankCondition Z m idealMembership) : DualNumberInProof p (intermediateFieldInProof_13 p) (hcoordEachInl p) (D0Impl p) :=
  star p l hl Z x.1.2 (idealMembership x.1.1)

def IdealMembershipCondition_2 {p : ℕ} [Fact p.Prime] {Z : Finset (intermediateFieldInProof_13 p)} {m : ℕ} {idealMembership : ℕ → intermediateFieldInProof_13 p} (x : FinrankCondition Z m idealMembership)
    (d : IntermediateFieldExpCarrier x.1.2 (Real.log ‖idealMembership x.1.1‖)) (y : FinrankCondition Z m idealMembership) : Prop :=
  y.1.1 = x.1.1 + 1 ∧ ∃ z, d = some z ∧ ‖z.1 - y.1.2‖ < ‖idealMembership x.1.1‖

def UniformConditionCondition_6 (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (Z : Finset (intermediateFieldInProof_13 p)) (m : ℕ)
    (idealMembership : ℕ → intermediateFieldInProof_13 p) (e e' : Σ x : FinrankCondition Z m idealMembership, (dualNumberIntermediateField p l hl Z m idealMembership x).Dir) : Prop :=
  (IdealMembershipCondition_2 e.1 e.2 e'.1 ∧ e'.2 = none) ∨ (IdealMembershipCondition_2 e'.1 e'.2 e.1 ∧ e.2 = none)

theorem normLtExp {p : ℕ} [Fact p.Prime] (s : ℝ) (x : intermediateFieldInProof_13 p) :
    ‖fEqMvPolynomial s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s)
    ⟨x, by simpa using Real.exp_pos s⟩

theorem unfoldPropextEq_3 {p : ℕ} [Fact p.Prime] (s : ℝ) {x y : intermediateFieldInProof_13 p}
    (h : ‖y - x‖ < Real.exp s) : fEqMvPolynomial s y = fEqMvPolynomial s x := by
  unfold fEqMvPolynomial
  congr 1
  funext w
  apply propext
  constructor
  · intro hw
    have := hyperfilterNeMul (w - y) (y - x)
    rw [sub_add_sub_cancel] at this
    exact lt_of_le_of_lt this (max_lt hw h)
  · intro hw
    have := hyperfilterNeMul (w - x) (x - y)
    rw [sub_add_sub_cancel, ← norm_neg (x - y), neg_sub] at this
    exact lt_of_le_of_lt this (max_lt hw h)

theorem uniformConditionEq_5 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : intermediateFieldInProof_13 p) :
    fEqMvPolynomial s (fEqMvPolynomial s x) = fEqMvPolynomial s x :=
  unfoldPropextEq_3 s (normLtExp s x)

theorem idealMembershipBound_5 (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (base : Set (hcoordEachInl p))
    (algebraMapIff : (hcoordEachInl p → hcoordEachInl p) → Set (hcoordEachInl p)) (Z : Finset (intermediateFieldInProof_13 p)) (m : ℕ) (idealMembership : ℕ → intermediateFieldInProof_13 p)
    (hG : ValuationCondition p Z (fun b => algebraMapIff (matrixIdentity_10 l b)) m idealMembership) (hB : BaseIntermediateFieldCondition Z base) (x : FinrankCondition Z m idealMembership)
    (d : (dualNumberIntermediateField p l hl Z m idealMembership x).Dir) :
    (∃ e', UniformConditionCondition_6 p l hl Z m idealMembership ⟨x, d⟩ e') ∨ (dualNumberIntermediateField p l hl Z m idealMembership x).LeadInlCarrier base d ∨
      ∃ n : ℤ, 0 ≤ n ∧ (dualNumberIntermediateField p l hl Z m idealMembership x).AddSubgroupRealCondition (algebraMapIff ((dualNumberIntermediateField p l hl Z m idealMembership x).δ d)) n d := by
  obtain ⟨⟨j, a⟩, hj, ha, hca⟩ := x
  have hr : ∀ i ≤ m, Real.exp (Real.log ‖idealMembership i‖) = ‖idealMembership i‖ := fun i hi =>
    Real.exp_log (norm_pos_iff.mpr (hG.2.1 i hi))
  change IntermediateFieldExpCarrier a (Real.log ‖idealMembership j‖) at d
  rcases d with _ | z
  · rcases j with _ | j
    · right; right
      refine ⟨2, by norm_num, ?_⟩
      exact (logNeIntermediateField p l hl Z a (idealMembership 0) _).1
        (fun g hg σ hσ => (hG.2.2.2.2 a ha g hg σ hσ).2.1)
    · left
      have h1 : ‖fEqMvPolynomial (Real.log ‖idealMembership j‖) a - intermediateFieldInProof_92 Z (Real.log ‖idealMembership j‖) a‖ ≤
          Real.exp (Real.log ‖idealMembership j‖) := by
        have := hyperfilterNeMul (fEqMvPolynomial (Real.log ‖idealMembership j‖) a - a) (a - intermediateFieldInProof_92 Z (Real.log ‖idealMembership j‖) a)
        rw [sub_add_sub_cancel, ← norm_neg (a - _), neg_sub] at this
        exact this.trans (max_le (normLtExp _ a).le (intermediateFieldLeExp _ ha).2)
      refine ⟨⟨⟨(j, intermediateFieldInProof_92 Z (Real.log ‖idealMembership j‖) a), by omega, (intermediateFieldLeExp _ ha).1,
        intermediateFieldIdentity_73 Z _ (intermediateFieldLeExp _ ha).2⟩,
        (some ⟨fEqMvPolynomial (Real.log ‖idealMembership j‖) a, h1, uniformConditionEq_5 _ a⟩ :
          IntermediateFieldExpCarrier (intermediateFieldInProof_92 Z (Real.log ‖idealMembership j‖) a) (Real.log ‖idealMembership j‖))⟩, ?_⟩
      refine Or.inr ⟨⟨rfl, _, rfl, ?_⟩, rfl⟩
      have := normLtExp (Real.log ‖idealMembership j‖) a
      rwa [hr j (by omega)] at this
  · by_cases hb : ∃ y ∈ Z, ‖y - z.1‖ < Real.exp (Real.log ‖idealMembership j‖)
    · obtain ⟨b, hKMemSpan, hbz⟩ := hb
      rcases lt_or_eq_of_le hj with hjm | rfl
      · left
        refine ⟨⟨⟨(j + 1, intermediateFieldInProof_92 Z (Real.log ‖idealMembership (j + 1)‖) b), hjm, (intermediateFieldLeExp _ hKMemSpan).1,
          intermediateFieldIdentity_73 Z _ (intermediateFieldLeExp _ hKMemSpan).2⟩, none⟩, Or.inl ⟨⟨rfl, z, rfl, ?_⟩, rfl⟩⟩
        have h2 := hyperfilterNeMul (z.1 - b) (b - intermediateFieldInProof_92 Z (Real.log ‖idealMembership (j + 1)‖) b)
        rw [sub_add_sub_cancel] at h2
        have h3 : ‖z.1 - b‖ < ‖idealMembership j‖ := by
          rw [← norm_neg, neg_sub]
          exact lt_of_lt_of_eq hbz (hr j hj)
        have h4 : ‖b - intermediateFieldInProof_92 Z (Real.log ‖idealMembership (j + 1)‖) b‖ < ‖idealMembership j‖ := by
          rw [← norm_neg, neg_sub]
          have := (intermediateFieldLeExp (Real.log ‖idealMembership (j + 1)‖) hKMemSpan).2
          rw [hr (j + 1) hjm] at this
          exact lt_of_le_of_lt this (hG.2.2.1 j hjm)
        exact lt_of_le_of_lt h2 (max_lt h3 h4)
      · right; right
        refine ⟨0, le_rfl, ?_⟩
        refine (logNeIntermediateField p l hl Z a (idealMembership j) _).2 (some z) (by simp) ?_
        intro g hg σ hσ
        have hc : intermediateFieldInProof_117 Z a (Real.log ‖idealMembership j‖) (some z) ∈ Z := by
          show intermediateFieldInProof_110 Z _ z.1 ∈ Z
          unfold intermediateFieldInProof_110
          rw [ite_cond_eq_true _ _ (eq_true ⟨b, hKMemSpan, hbz⟩)]
          exact (Classical.epsilon_spec
            (p := fun y => y ∈ Z ∧ ‖y - z.1‖ < Real.exp (Real.log ‖idealMembership j‖)) ⟨b, hKMemSpan, hbz⟩).1
        exact (hG.2.2.2.2 _ hc g hg σ hσ).1
    · right; left
      push Not at hb
      exact starBase p l hl Z base hB a (idealMembership j) z hb

theorem valueNeZero_561 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem xIdentity_140 (x : ℝ) (k : ℤ) : logLeNatAbs (mk x k) = x := by
  simp [logLeNatAbs, mk]

theorem primrecSuccIdentity_197 (x : ℝ) (k : ℤ) : primrecSucc (mk x k) = -k := by
  simp [primrecSucc, mk]

theorem iffUnfoldWithZero_13 (x x' : ℝ) (k k' : ℤ) :
    mk x k ≤ mk x' k' ↔ x < x' ∨ (x = x' ∧ k ≤ k') := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem uniformConditionEq_3 : (1 : Γ) = mk 0 0 := rfl

theorem subIdentity_274 (x x' : ℝ) (k k' : ℤ) : mk x k / mk x' k' = mk (x - x') (k - k') := by
  unfold mk
  rw [← WithZero.coe_div]
  rfl

theorem algebraMapIdentity_487 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (intermediateFieldInProof_13 p)[X]) : valuationStrictBound a t s k (algebraMap (intermediateFieldInProof_13 p)[X] (hcoordEachInl p) P) = inrLeValuation a t s k P :=
  Classical.choose_spec (intermediateFieldIdentity_55 p a t s k) P

theorem numIdentity_6 {p : ℕ} [Fact p.Prime] (a : intermediateFieldInProof_13 p) (t : Bool) (s : ℝ) (k : ℤ)
    (g : hcoordEachInl p) : valuationStrictBound a t s k g = inrLeValuation a t s k g.num / inrLeValuation a t s k g.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀, algebraMapIdentity_487, algebraMapIdentity_487]

theorem addEqZero_33 (A B lo hi : ℝ) (hle : lo ≤ hi) (h1 : A + B * lo < 0)
    (h2 : 0 < A + B * hi) : ∃ σ, lo < σ ∧ σ < hi ∧ A + B * σ = 0 := by
  have hc : ContinuousOn (fun σ : ℝ => A + B * σ) (Set.Icc lo hi) := by fun_prop
  obtain ⟨σ, ⟨hs1, hs2Impl⟩, hs⟩ := intermediate_value_Ioo hle hc ⟨h1, h2⟩
  exact ⟨σ, hs1, hs2Impl, hs⟩

theorem valueNeZero_652 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) (hP : P ≠ 0) :
    ex b P ≠ 0 := by
  intro h
  apply hP
  have : (ex b P).comp (X - C b) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← this, h, Polynomial.zero_comp]

theorem logIdentity_182 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (P : (intermediateFieldInProof_13 p)[X]) (hP : P ≠ 0)
    (lo hi : ℝ) (hlt : lo < hi)
    (hc : ∀ i ∈ (ex b P).support, ∀ j ∈ (ex b P).support, i ≠ j → ∀ σ, lo < σ → σ < hi →
      Real.log ‖(ex b P).coeff i‖ + i * σ ≠ Real.log ‖(ex b P).coeff j‖ + j * σ) :
    ∃ n ∈ (ex b P).support,
      inrLeValuation b true hi (-1) P = mk (Real.log ‖(ex b P).coeff n‖ + n * hi) (-1 * n) ∧
      inrLeValuation b true lo 1 P = mk (Real.log ‖(ex b P).coeff n‖ + n * lo) (1 * n) := by
  have hNeInProof : (ex b P).support.Nonempty :=
    Polynomial.support_nonempty.2 (valueNeZero_652 b P hP)
  set L : ℕ → ℝ := fun i => Real.log ‖(ex b P).coeff i‖ with hL
  set mid := (lo + hi) / 2 with hmid
  have hm1 : lo < mid := by rw [hmid]; linarith
  have hm2Impl : mid < hi := by rw [hmid]; linarith
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image _ (fun i : ℕ => L i + i * mid) hNeInProof
  have hstrict : ∀ i ∈ (ex b P).support, i ≠ n → L i + i * mid < L n + n * mid := fun i hi hinImpl =>
    lt_of_le_of_ne (hmax i hi) (hc i hi n hn hinImpl mid hm1 hm2Impl)
  have hIDistinct_4 : ∀ i ∈ (ex b P).support, i ≠ n →
      L i + i * hi < L n + n * hi ∨ (L i + i * hi = L n + n * hi ∧ n < i) := by
    intro i hi' hinImpl
    have hs := hstrict i hi' hinImpl
    rcases lt_trichotomy (L i + i * hi) (L n + n * hi) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 : ((n : ℝ) - i) * (mid - hi) > 0 := by nlinarith
      have h2 : (n : ℝ) - i < 0 := by
        by_contra hh
        nlinarith [not_lt.mp hh]
      exact_mod_cast (show (n : ℝ) < i by linarith)
    · exfalso
      obtain ⟨σ, hs1, hs2Impl, hEquivIdentity⟩ := addEqZero_33 (L i - L n) ((i : ℝ) - n) mid hi hm2Impl.le
        (by linarith) (by linarith)
      exact hc i hi' n hn hinImpl σ (by linarith) hs2Impl (by linarith)
  have hIDistinct_3 : ∀ i ∈ (ex b P).support, i ≠ n →
      L i + i * lo < L n + n * lo ∨ (L i + i * lo = L n + n * lo ∧ i < n) := by
    intro i hi' hinImpl
    have hs := hstrict i hi' hinImpl
    rcases lt_trichotomy (L i + i * lo) (L n + n * lo) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 : ((n : ℝ) - i) * (mid - lo) > 0 := by nlinarith
      have h2 : (n : ℝ) - i > 0 := by
        by_contra hh
        nlinarith [not_lt.mp hh]
      exact_mod_cast (show (i : ℝ) < n by linarith)
    · exfalso
      obtain ⟨σ, hs1, hs2Impl, hEquivIdentity⟩ := addEqZero_33 (L n - L i) ((n : ℝ) - i) lo mid hm1.le
        (by linarith) (by linarith)
      exact hc i hi' n hn hinImpl σ hs1 (by linarith) (by linarith)
  refine ⟨n, hn, ?_, ?_⟩
  · unfold inrLeValuation
    simp only [↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun i hi' => ?_
      by_cases hinImpl : i = n
      · rw [hinImpl]
      · rw [iffUnfoldWithZero_13]
        rcases hIDistinct_4 i hi' hinImpl with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
    · exact Finset.le_sup (f := fun i : ℕ =>
        mk ((if true = true then Real.log ‖(ex b P).coeff i‖ else 0) + (i : ℝ) * hi) (-1 * (i : ℤ)))
        hn
  · unfold inrLeValuation
    simp only [↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun i hi' => ?_
      by_cases hinImpl : i = n
      · rw [hinImpl]
      · rw [iffUnfoldWithZero_13]
        rcases hIDistinct_3 i hi' hinImpl with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
    · exact Finset.le_sup (f := fun i : ℕ =>
        mk ((if true = true then Real.log ‖(ex b P).coeff i‖ else 0) + (i : ℝ) * lo) (1 * (i : ℤ)))
        hn

theorem polynomialMemSupportIffMem {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (g : hcoordEachInl p) (P Q : (intermediateFieldInProof_13 p)[X])
    (hP : P = g.num ∨ P = g.denom) (hQ : Q = g.num ∨ Q = g.denom) (i j : ℕ) (hij : i ≠ j)
    (hi : i ∈ (ex b P).support) (hj : j ∈ (ex b Q).support) (σ : ℝ)
    (h : Real.log ‖(ex b P).coeff i‖ + i * σ = Real.log ‖(ex b Q).coeff j‖ + j * σ) :
    σ ∈ existsMonicNatDegree b g :=
  ⟨P, by rcases hP with rfl | rfl <;> simp, Q, by rcases hQ with rfl | rfl <;> simp, i, j, hij,
    Polynomial.mem_support_iff.1 hi, Polynomial.mem_support_iff.1 hj, h⟩

theorem primrecSuccIdentity_37 {p : ℕ} [Fact p.Prime] (b : intermediateFieldInProof_13 p) (lo hi : ℝ) (hlt : lo < hi)
    (g : hcoordEachInl p) (hc : ∀ σ ∈ existsMonicNatDegree b g, ¬ (lo < σ ∧ σ < hi)) :
    primrecSucc (valuationStrictBound b true lo 1 g) = -primrecSucc (valuationStrictBound b true hi (-1) g) ∧
    logLeNatAbs (valuationStrictBound b true lo 1 g) = logLeNatAbs (valuationStrictBound b true hi (-1) g) - (hi - lo) * primrecSucc (valuationStrictBound b true hi (-1) g) ∧
    (valuationStrictBound b true hi (-1) g ≤ 1 ↔ valuationStrictBound b true lo 1 g ≤ 1) := by
  by_cases hg : g = 0
  · subst hg
    simp [primrecSucc, logLeNatAbs]
  have hnum := RatFunc.num_ne_zero hg
  have hden := RatFunc.denom_ne_zero g
  have own : ∀ P : (intermediateFieldInProof_13 p)[X], (P = g.num ∨ P = g.denom) →
      ∀ i ∈ (ex b P).support, ∀ j ∈ (ex b P).support, i ≠ j → ∀ σ, lo < σ → σ < hi →
        Real.log ‖(ex b P).coeff i‖ + i * σ ≠ Real.log ‖(ex b P).coeff j‖ + j * σ :=
    fun P hP i hi j hj hij σ h1 h2 h =>
      hc σ (polynomialMemSupportIffMem b g P P hP hP i j hij hi hj σ h) ⟨h1, h2⟩
  obtain ⟨n1, hn1, hAddEqFieldSimp_2, hLogIdentityNum⟩ := logIdentity_182 b g.num hnum lo hi hlt (own _ (Or.inl rfl))
  obtain ⟨n2Impl, hn2, hLogIdentityDenom, hMulEqMulLeOfLeOneRight⟩ := logIdentity_182 b g.denom hden lo hi hlt (own _ (Or.inr rfl))
  have cross : n1 ≠ n2Impl → ∀ σ, lo < σ → σ < hi →
      Real.log ‖(ex b g.num).coeff n1‖ + n1 * σ ≠ Real.log ‖(ex b g.denom).coeff n2Impl‖ + n2Impl * σ :=
    fun hNeInProof σ h1 h2 h =>
      hc σ (polynomialMemSupportIffMem b g _ _ (Or.inl rfl) (Or.inr rfl) n1 n2Impl hNeInProof hn1 hn2 σ h) ⟨h1, h2⟩
  set A1 := Real.log ‖(ex b g.num).coeff n1‖
  set A2 := Real.log ‖(ex b g.denom).coeff n2Impl‖
  rw [numIdentity_6, numIdentity_6, hAddEqFieldSimp_2, hLogIdentityNum, hLogIdentityDenom, hMulEqMulLeOfLeOneRight, subIdentity_274,
    subIdentity_274, primrecSuccIdentity_197, primrecSuccIdentity_197, xIdentity_140, xIdentity_140,
    uniformConditionEq_3, iffUnfoldWithZero_13, iffUnfoldWithZero_13]
  refine ⟨by ring, by push_cast; ring, ?_⟩
  by_cases hn : n1 = n2Impl
  · subst hn
    constructor
    · rintro (h | ⟨h, _⟩)
      · left; linarith
      · right; constructor <;> linarith
    · rintro (h | ⟨h, _⟩)
      · left; linarith
      · right; constructor <;> linarith
  · have cr := cross hn
    have hlen : 0 < hi - lo := by linarith
    rcases lt_or_gt_of_ne hn with h12 | h12
    · have hB : (n1 : ℝ) < n2Impl := by exact_mod_cast h12
      have hd : A1 + n1 * lo - (A2 +      n2Impl * lo) - (A1 + n1 * hi - (A2 + n2Impl * hi)) =
          (hi - lo) * (n2Impl - n1) := by ring
      have hpos : 0 < (hi - lo) * ((n2Impl : ℝ) - n1) := mul_pos hlen (by linarith)
      constructor
      · rintro (h | ⟨_, h'⟩)
        · by_cases hl : A1 + n1 * lo      - (A2 + n2Impl * lo) ≤ 0
          · rcases hl.lt_or_eq with hl    | hl
            · exact Or.inl hl
            · exact Or.inr ⟨hl, by omega⟩
          · exfalso
            push Not at hl
            obtain ⟨σ, s1, s2, s3Impl⟩ := addEqZero_33 (A2 - A1) ((n2Impl : ℝ) - n1) lo hi hlt.le
              (by linarith) (by linarith)
            exact cr σ s1 s2 (by linarith)
        · exfalso; omega
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
    · have hB : (n2Impl : ℝ) < n1 := by exact_mod_cast h12
      have hd : A1 + n1 * hi - (A2 +      n2Impl * hi) - (A1 + n1 * lo - (A2 + n2Impl * lo)) =
          (hi - lo) * (n1 - n2Impl) := by ring
      have hpos : 0 < (hi - lo) * ((n1    : ℝ) - n2Impl) := mul_pos hlen (by linarith)
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | ⟨_, h'⟩)
        · by_cases hh : A1 + n1 * hi      - (A2 + n2Impl * hi) ≤ 0
          · rcases hh.lt_or_eq with hh    | hh
            · exact Or.inl hh
            · exact Or.inr ⟨hh, by omega⟩
          · exfalso
            push Not at hh
            obtain ⟨σ, s1, s2, s3Impl⟩ := addEqZero_33 (A1 - A2) ((n1 : ℝ) - n2Impl) lo hi hlt.le
              (by linarith) (by linarith)
            exact cr σ s1 s2 (by linarith)
        · exfalso; omega

theorem idealMembershipBound_6 {p : ℕ} [Fact p.Prime] (m : ℕ) (idealMembership : ℕ → intermediateFieldInProof_13 p)
    (h : ∀ j < m, ‖idealMembership (j + 1)‖ < ‖idealMembership j‖) (i i' : ℕ) (hii : i ≤ i') (hi' : i' ≤ m) :
    ‖idealMembership i'‖ ≤ ‖idealMembership i‖ := by
  induction i', hii using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (h k (by omega)).le.trans (ih (by omega))

theorem intermediateFieldIdentity_75 {p : ℕ} [Fact p.Prime] (T : intermediateFieldInProof_13 p → Set (hcoordEachInl p)) (Z : Finset (intermediateFieldInProof_13 p))
    (m : ℕ) (idealMembership : ℕ → intermediateFieldInProof_13 p) (hG : ValuationCondition p Z T m idealMembership) (j : ℕ) (y : FinrankCondition Z m idealMembership)
    (hy : y.1.1 = j + 1) (z : intermediateFieldInProof_13 p) (hz : ‖z - y.1.2‖ < ‖idealMembership j‖) :
    intermediateFieldInProof_110 Z (Real.log ‖idealMembership j‖) z = y.1.2 := by
  have hjm : j < m := by have := y.2.1; omega
  have hr : ∀ i ≤ m, Real.exp (Real.log ‖idealMembership i‖) = ‖idealMembership i‖ := fun i hi =>
    Real.exp_log (norm_pos_iff.2 (hG.2.1 i hi))
  have hyZ : y.1.2 ∈ Z := y.2.2.1
  have hlt : ‖idealMembership (j + 1)‖ < ‖idealMembership j‖ := hG.2.2.1 j hjm
  unfold intermediateFieldInProof_110
  have hex : ∃ w ∈ Z, ‖w - z‖ < Real.exp (Real.log ‖idealMembership j‖) :=
    ⟨y.1.2, hyZ, by rw [hr j hjm.le, ← norm_neg, neg_sub]; exact hz⟩
  simp only [hex, ↓reduceIte]
  calc _ = intermediateFieldInProof_92 Z (Real.log ‖idealMembership y.1.1‖) y.1.2 := ?_
    _ = y.1.2 := y.2.2.2
  unfold intermediateFieldInProof_92
  congr 1
  funext w
  apply propext
  rw [hr j hjm.le, hr _ y.2.1, hy]
  constructor
  · rintro ⟨hw, h1⟩
    refine ⟨hw, ?_⟩
    by_cases hwy : w = y.1.2
    · rw [hwy, sub_self, norm_zero]; exact norm_nonneg _
    obtain ⟨-, -, i, himImpl, hi⟩ := hG.2.2.2.1 w hw y.1.2 hyZ hwy
    have h2 : ‖w - y.1.2‖ < ‖idealMembership j‖ := by
      have := hyperfilterNeMul (w - z) (z - y.1.2)
      rw [sub_add_sub_cancel] at this
      exact this.trans_lt (max_lt h1 hz)
    rw [← hi] at h2 ⊢
    have hji : j < i := by
      by_contra hh
      exact absurd (idealMembershipBound_6 m idealMembership hG.2.2.1 i j (by omega) hjm.le) (not_le.2 h2)
    exact idealMembershipBound_6 m idealMembership hG.2.2.1 (j + 1) i (by omega) himImpl
  · rintro ⟨hw, h1⟩
    refine ⟨hw, ?_⟩
    have := hyperfilterNeMul (w - y.1.2) (y.1.2 - z)
    rw [sub_add_sub_cancel] at this
    refine this.trans_lt (max_lt (h1.trans_lt hlt) ?_)
    rw [← norm_neg, neg_sub]
    exact hz

theorem idealMembershipIdentity (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l)
    (algebraMapIff : (hcoordEachInl p → hcoordEachInl p) → Set (hcoordEachInl p)) (Z : Finset (intermediateFieldInProof_13 p)) (m : ℕ) (idealMembership : ℕ → intermediateFieldInProof_13 p)
    (hG : ValuationCondition p Z (fun b => algebraMapIff (matrixIdentity_10 l b)) m idealMembership) (e e' : Σ x : FinrankCondition Z m idealMembership, (dualNumberIntermediateField p l hl Z m idealMembership x).Dir)
    (h : UniformConditionCondition_6 p l hl Z m idealMembership e e') :
    (dualNumberIntermediateField p l hl Z m idealMembership e.1).δ e.2 = (dualNumberIntermediateField p l hl Z m idealMembership e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
      ∀ g ∈ algebraMapIff ((dualNumberIntermediateField p l hl Z m idealMembership e.1).δ e.2),
        primrecSucc ((dualNumberIntermediateField p l hl Z m idealMembership e'.1).w e'.2 g) = -primrecSucc ((dualNumberIntermediateField p l hl Z m idealMembership e.1).w e.2 g) ∧
        logLeNatAbs ((dualNumberIntermediateField p l hl Z m idealMembership e'.1).w e'.2 g) =
          logLeNatAbs ((dualNumberIntermediateField p l hl Z m idealMembership e.1).w e.2 g) - len * primrecSucc ((dualNumberIntermediateField p l hl Z m idealMembership e.1).w e.2 g) ∧
        ((dualNumberIntermediateField p l hl Z m idealMembership e.1).w e.2 g ≤ 1 ↔ (dualNumberIntermediateField p l hl Z m idealMembership e'.1).w e'.2 g ≤ 1) := by
  rcases h with ⟨hd, heImpl⟩ | ⟨hd, he⟩
  · obtain ⟨x, d⟩ := e
    obtain ⟨y, d'⟩ := e'
    dsimp only at hd heImpl
    subst heImpl
    obtain ⟨hlev, z, rfl, hz⟩ := hd
    have hc := intermediateFieldIdentity_75 _ Z m idealMembership hG x.1.1 y hlev z.1 hz
    have hjm : x.1.1 < m := by have := y.2.1; omega
    have hyZ : y.1.2 ∈ Z := y.2.2.1
    have hlt : Real.log ‖idealMembership (x.1.1 + 1)‖ < Real.log ‖idealMembership x.1.1‖ :=
      Real.log_lt_log (norm_pos_iff.2 (hG.2.1 _ (by omega))) (hG.2.2.1 _ hjm)
    refine ⟨?_, Real.log ‖idealMembership x.1.1‖ - Real.log ‖idealMembership y.1.1‖, by rw [hlev]; linarith,
      fun g hg => ?_⟩
    · show matrixIdentity_10 l (intermediateFieldInProof_110 Z (Real.log ‖idealMembership x.1.1‖) z.1) = matrixIdentity_10 l y.1.2
      rw [hc]
    · change g ∈ algebraMapIff (matrixIdentity_10 l (intermediateFieldInProof_110 Z (Real.log ‖idealMembership x.1.1‖) z.1)) at hg
      rw [hc] at hg
      have hcrImpl : ∀ σ ∈ existsMonicNatDegree y.1.2 g,
          ¬ (Real.log ‖idealMembership (x.1.1 + 1)‖ < σ ∧ σ < Real.log ‖idealMembership x.1.1‖) :=
        fun σ hσ => (hG.2.2.2.2 _ hyZ g hg σ hσ).2.2 _ hjm
      obtain ⟨c1, c2, c3Impl⟩ := primrecSuccIdentity_37 y.1.2 _ _ hlt g hcrImpl
      rw [← hlev] at c1 c2 c3Impl
      have hw1 : (dualNumberIntermediateField p l hl Z m idealMembership x).w (some z) g =
          valuationStrictBound y.1.2 true (Real.log ‖idealMembership x.1.1‖) (-1) g := by
        show valuationStrictBound (intermediateFieldInProof_110 Z (Real.log ‖idealMembership x.1.1‖) z.1) true (Real.log ‖idealMembership x.1.1‖) (-1) g = _
        rw [hc]
      have hw2Impl : (dualNumberIntermediateField p l hl Z m idealMembership y).w none g = valuationStrictBound y.1.2 true (Real.log ‖idealMembership y.1.1‖) 1 g :=
        rfl
      dsimp only
      rw [hw1, hw2Impl]
      exact ⟨c1, c2, c3Impl⟩
  · obtain ⟨y, d'⟩ := e
    obtain ⟨x, d⟩ := e'
    dsimp only at hd he
    subst he
    obtain ⟨hlev, z, rfl, hz⟩ := hd
    have hc := intermediateFieldIdentity_75 _ Z m idealMembership hG x.1.1 y hlev z.1 hz
    have hjm : x.1.1 < m := by have := y.2.1; omega
    have hyZ : y.1.2 ∈ Z := y.2.2.1
    have hlt : Real.log ‖idealMembership (x.1.1 + 1)‖ < Real.log ‖idealMembership x.1.1‖ :=
      Real.log_lt_log (norm_pos_iff.2 (hG.2.1 _ (by omega))) (hG.2.2.1 _ hjm)
    refine ⟨?_, Real.log ‖idealMembership x.1.1‖ - Real.log ‖idealMembership y.1.1‖, by rw [hlev]; linarith,
      fun g hg => ?_⟩
    · show matrixIdentity_10 l y.1.2 = matrixIdentity_10 l (intermediateFieldInProof_110 Z (Real.log ‖idealMembership x.1.1‖) z.1)
      rw [hc]
    · change g ∈ algebraMapIff (matrixIdentity_10 l y.1.2) at hg
      have hcrImpl : ∀ σ ∈ existsMonicNatDegree y.1.2 g,
          ¬ (Real.log ‖idealMembership (x.1.1 + 1)‖ < σ ∧ σ < Real.log ‖idealMembership x.1.1‖) :=
        fun σ hσ => (hG.2.2.2.2 _ hyZ g hg σ hσ).2.2 _ hjm
      obtain ⟨c1, c2, c3Impl⟩ := primrecSuccIdentity_37 y.1.2 _ _ hlt g hcrImpl
      rw [← hlev] at c1 c2 c3Impl
      have hw1 : (dualNumberIntermediateField p l hl Z m idealMembership x).w (some z) g =
          valuationStrictBound y.1.2 true (Real.log ‖idealMembership x.1.1‖) (-1) g := by
        show valuationStrictBound (intermediateFieldInProof_110 Z (Real.log ‖idealMembership x.1.1‖) z.1) true (Real.log ‖idealMembership x.1.1‖) (-1) g = _
        rw [hc]
      have hw2Impl : (dualNumberIntermediateField p l hl Z m idealMembership y).w none g = valuationStrictBound y.1.2 true (Real.log ‖idealMembership y.1.1‖) 1 g :=
        rfl
      dsimp only
      rw [hw1, hw2Impl]
      refine ⟨by omega, ?_, c3Impl.symm⟩
      rw [c2, c1]
      push_cast
      ring


theorem normLtExp_2 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : intermediateFieldInProof_13 p) :
    ‖fEqMvPolynomial s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s)
    ⟨x, by simpa using Real.exp_pos s⟩

theorem unfoldPropextEq_2 {p : ℕ} [Fact p.Prime] (s : ℝ) {x x' : intermediateFieldInProof_13 p}
    (h : ‖x - x'‖ < Real.exp s) : fEqMvPolynomial s x = fEqMvPolynomial s x' := by
  unfold fEqMvPolynomial
  congr 1
  funext y
  apply propext
  constructor
  · intro h1
    have := hyperfilterNeMul (y - x) (x - x')
    rw [sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt h1 h)
  · intro h1
    have := hyperfilterNeMul (y - x') (x' - x)
    rw [sub_add_sub_cancel, ← norm_neg (x' - x), neg_sub] at this
    exact this.trans_lt (max_lt h1 h)

theorem expEqIdealMembership {p : ℕ} [Fact p.Prime] {Z : Finset (intermediateFieldInProof_13 p)} {T : intermediateFieldInProof_13 p → Set (hcoordEachInl p)}
    {m : ℕ} {idealMembership : ℕ → intermediateFieldInProof_13 p} (hG : ValuationCondition p Z T m idealMembership) {j : ℕ} (hj : j ≤ m) :
    Real.exp (Real.log ‖idealMembership j‖) = ‖idealMembership j‖ :=
  Real.exp_log (norm_pos_iff.mpr (hG.2.1 j hj))

theorem xEqSignInr {p : ℕ} [Fact p.Prime] {Z : Finset (intermediateFieldInProof_13 p)} {T : intermediateFieldInProof_13 p → Set (hcoordEachInl p)}
    {m : ℕ} {idealMembership : ℕ → intermediateFieldInProof_13 p} (hG : ValuationCondition p Z T m idealMembership) (x : FinrankCondition Z m idealMembership) (hx : x.1.1 = 0) :
    x = signInr Z m idealMembership hG.1 := by
  obtain ⟨⟨j, a⟩, hjm, ha, hc⟩ := x
  simp only at hx
  subst hx
  have hc' : intermediateFieldInProof_92 Z (Real.log ‖idealMembership 0‖) a = a := hc
  have hd : ‖a - 0‖ ≤ Real.exp (Real.log ‖idealMembership 0‖) := by
    rw [expEqIdealMembership hG (Nat.zero_le m)]
    by_cases h0 : a = 0
    · simp [h0]
    · exact (hG.2.2.2.1 a ha 0 hG.1 h0).2.1.le
  apply Subtype.ext
  show ((0 : ℕ), a) = (0, intermediateFieldInProof_92 Z (Real.log ‖idealMembership 0‖) 0)
  rw [Prod.mk.injEq]
  exact ⟨rfl, hc'.symm.trans (intermediateFieldIdentity_73 Z _ hd)⟩

theorem dDistinct_3 {p : ℕ} [Fact p.Prime] {Z : Finset (intermediateFieldInProof_13 p)} {T : intermediateFieldInProof_13 p → Set (hcoordEachInl p)}
    {m : ℕ} {idealMembership : ℕ → intermediateFieldInProof_13 p} (hG : ValuationCondition p Z T m idealMembership) (x : FinrankCondition Z m idealMembership) (i : ℕ)
    (hi : x.1.1 = i + 1) :
    ∃ (y : FinrankCondition Z m idealMembership) (d : IntermediateFieldExpCarrier y.1.2 (Real.log ‖idealMembership y.1.1‖)),
      d ≠ none ∧ IdealMembershipCondition_2 y d x := by
  have himImpl : i ≤ m := by have := x.2.1; omega
  have hcs := intermediateFieldLeExp (Real.log ‖idealMembership i‖) x.2.2.1
  have hr := normLtExp_2 (Real.log ‖idealMembership i‖) x.1.2
  have hrrImpl := unfoldPropextEq_2 (Real.log ‖idealMembership i‖) hr
  have hz : ‖fEqMvPolynomial (Real.log ‖idealMembership i‖) x.1.2 - intermediateFieldInProof_92 Z (Real.log ‖idealMembership i‖) x.1.2‖ ≤
      Real.exp (Real.log ‖idealMembership i‖) := by
    have := hyperfilterNeMul (fEqMvPolynomial (Real.log ‖idealMembership i‖) x.1.2 - x.1.2)
      (x.1.2 - intermediateFieldInProof_92 Z (Real.log ‖idealMembership i‖) x.1.2)
    rw [sub_add_sub_cancel] at this
    refine this.trans (max_le hr.le ?_)
    rw [← norm_neg, neg_sub]
    exact hcs.2
  refine ⟨⟨(i, intermediateFieldInProof_92 Z (Real.log ‖idealMembership i‖) x.1.2), himImpl, hcs.1, intermediateFieldIdentity_73 Z _ hcs.2⟩,
    some ⟨fEqMvPolynomial (Real.log ‖idealMembership i‖) x.1.2, hz, hrrImpl⟩, Option.some_ne_none _, hi, _, rfl, ?_⟩
  show ‖fEqMvPolynomial (Real.log ‖idealMembership i‖) x.1.2 - x.1.2‖ < ‖idealMembership i‖
  exact hr.trans_eq (expEqIdealMembership hG himImpl)

theorem relationReflTransGen_5 (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (Z : Finset (intermediateFieldInProof_13 p))
    (T : intermediateFieldInProof_13 p → Set (hcoordEachInl p)) (m : ℕ) (idealMembership : ℕ → intermediateFieldInProof_13 p) (hG : ValuationCondition p Z T m idealMembership) :
    (∀ x, Relation.ReflTransGen (fun y z => ∃ d d', UniformConditionCondition_6 p l hl Z m idealMembership ⟨y, d⟩ ⟨z, d'⟩)
      (signInr Z m idealMembership hG.1) x) ∧
    (∀ x, x ≠ signInr Z m idealMembership hG.1 → ∃ (y : FinrankCondition Z m idealMembership) (d : (dualNumberIntermediateField p l hl Z m idealMembership y).Dir),
      d ≠ none ∧ UniformConditionCondition_6 p l hl Z m idealMembership ⟨x, none⟩ ⟨y, d⟩ ∧ m - x.1.1 < m - y.1.1) ∧
    (∀ x (d : (dualNumberIntermediateField p l hl Z m idealMembership x).Dir) e', d ≠ none → UniformConditionCondition_6 p l hl Z m idealMembership ⟨x, d⟩ e' →
      e'.2 = none ∧ m - e'.1.1.1 < m - x.1.1) ∧
    (∀ x e', UniformConditionCondition_6 p l hl Z m idealMembership ⟨x, none⟩ e' → e'.2 ≠ none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · suffices h : ∀ (n : ℕ) (x : FinrankCondition Z m idealMembership), x.1.1 = n →
        Relation.ReflTransGen (fun y z => ∃ d d', UniformConditionCondition_6 p l hl Z m idealMembership ⟨y, d⟩ ⟨z, d'⟩)
          (signInr Z m idealMembership hG.1) x from fun x => h _ x rfl
    intro n
    induction n with
    | zero =>
      intro x hx
      obtain rfl := xEqSignInr hG x hx
      exact Relation.ReflTransGen.refl
    | succ i ih =>
      intro x hx
      obtain ⟨y, d, _, hd⟩ := dDistinct_3 hG x i hx
      exact (ih y (by have := hd.1; omega)).tail ⟨d, none, Or.inl ⟨hd, rfl⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x.1.1 = i + 1 := by
      rcases h : x.1.1 with _ | i
      · exact absurd (xEqSignInr hG x h) hx
      · exact ⟨i, rfl⟩
    obtain ⟨y, d, hdn, hd⟩ := dDistinct_3 hG x i hi
    refine ⟨y, d, hdn, Or.inr ⟨hd, rfl⟩, ?_⟩
    have := x.2.1
    have := hd.1
    omega
  · rintro x d e' hdn (⟨hd, he⟩ | ⟨_, hd⟩)
    · refine ⟨he, ?_⟩
      have h1 : e'.1.1.1 ≤ m := e'.1.2.1
      have h2 : e'.1.1.1 = x.1.1 + 1 := hd.1
      omega
    · exact absurd hd hdn
  · rintro x e' (⟨⟨_, z, hz, _⟩, _⟩ | ⟨⟨_, z, hz, _⟩, _⟩)
    · cases hz
    · rw [hz]
      exact Option.some_ne_none _

theorem finrankConditionIdealMembership {p : ℕ} [Fact p.Prime] (Z : Finset (intermediateFieldInProof_13 p)) (m : ℕ) (idealMembership : ℕ → intermediateFieldInProof_13 p) :
    Finite (FinrankCondition Z m idealMembership) :=
  Finite.of_injective (β := Fin (m + 1) × Z)
    (fun x => (⟨x.1.1, Nat.lt_succ_of_le x.2.1⟩, ⟨x.1.2, x.2.2.1⟩)) (by
      rintro ⟨⟨j, a⟩, h⟩ ⟨⟨j', a'⟩, h'⟩ hh
      simp only [Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      rfl)

def morGtBound (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (base : Set (hcoordEachInl p))
    (algebraMapIff : (hcoordEachInl p → hcoordEachInl p) → Set (hcoordEachInl p)) (Z : Finset (intermediateFieldInProof_13 p)) (m : ℕ) (idealMembership : ℕ → intermediateFieldInProof_13 p)
    (hG : ValuationCondition p Z (fun b => algebraMapIff (matrixIdentity_10 l b)) m idealMembership) (hB : BaseIntermediateFieldCondition Z base) :
    Complex p (intermediateFieldInProof_13 p) (hcoordEachInl p) (D0Impl p) base algebraMapIff where
  V := FinrankCondition Z m idealMembership
  finite := finrankConditionIdealMembership Z m idealMembership
  root := signInr Z m idealMembership hG.1
  S := dualNumberIntermediateField p l hl Z m idealMembership
  Edge := UniformConditionCondition_6 p l hl Z m idealMembership
  symm _ _ h := h.symm
  kinds x d := idealMembershipBound_5 p l hl base algebraMapIff Z m idealMembership hG hB x d
  edge e e' h := idealMembershipIdentity p l hl algebraMapIff Z m idealMembership hG e e' h
  conn := (relationReflTransGen_5 p l hl Z _ m idealMembership hG).1

def baseIdealMembership (p : ℕ) [Fact p.Prime] (l : intermediateFieldInProof_13 p → intermediateFieldInProof_13 p) (hl : IntermediateFieldMaxCondition p l) (base : Set (hcoordEachInl p))
    (algebraMapIff : (hcoordEachInl p → hcoordEachInl p) → Set (hcoordEachInl p)) (Z : Finset (intermediateFieldInProof_13 p)) (m : ℕ) (idealMembership : ℕ → intermediateFieldInProof_13 p)
    (hG : ValuationCondition p Z (fun b => algebraMapIff (matrixIdentity_10 l b)) m idealMembership) (hB : BaseIntermediateFieldCondition Z base) :
    (morGtBound p l hl base algebraMapIff Z m idealMembership hG hB).SubalgebraIdealCondition_2 (Algebra.adjoin (intermediateFieldInProof_13 p) {(RatFunc.X : hcoordEachInl p)}) where
  up _ := none
  height x := m - x.1.1
  mvPolynomialDistinct x := (logLtPrimrecSucc p l Z x.1.2 (idealMembership x.1.1)).2.2.2.2.2.2.1
  top := (logNeIntermediateField p l hl Z _ _ _).1 fun g hg σ hσ =>
    (hG.2.2.2.2 _ (intermediateFieldLeExp _ hG.1).1 g hg σ hσ).2.1
  parent := (relationReflTransGen_5 p l hl Z _ m idealMembership hG).2.1
  child := (relationReflTransGen_5 p l hl Z _ m idealMembership hG).2.2.1
  edgeInProof_3 := (relationReflTransGen_5 p l hl Z _ m idealMembership hG).2.2.2
  poly x g hg := by
    obtain ⟨h1, h2, h3⟩ := (logLtPrimrecSucc p l Z x.1.2 (idealMembership x.1.1)).2.2.2.2.2.2.2 g hg
    refine ⟨h1, h2 _, fun d => ⟨h2 _, ?_⟩⟩
    rcases d with _ | d
    · intro h
      exact absurd rfl h
    · intro _
      exact h3 _

end uniformCondition_3

theorem uniformCondition_3 : UniformCondition := by
  intro hE p hp
  obtain ⟨l, hl⟩ := hE p
  refine ⟨Arithmetic.FourTermSeventhPowers.uniformCondition_3.D0Impl p,
    (Classical.choose_spec (Arithmetic.FourTermSeventhPowers.uniformCondition_3.ratFuncEqIntermediateField p)).1, ?_⟩
  intro base algebraMapIff hb ht
  obtain ⟨Z, m, idealMembership, hB, hG⟩ := Arithmetic.FourTermSeventhPowers.uniformCondition_3.existsIntermediateFieldIdeal p base
    (fun b => algebraMapIff (Arithmetic.FourTermSeventhPowers.uniformCondition_3.matrixIdentity_10 l b)) hb (fun b => ht _)
  exact ⟨Arithmetic.FourTermSeventhPowers.uniformCondition_3.morGtBound p l hl base algebraMapIff Z m idealMembership hG hB,
    ⟨Arithmetic.FourTermSeventhPowers.uniformCondition_3.baseIdealMembership p l hl base algebraMapIff Z m idealMembership hG hB⟩⟩

end Arithmetic.FourTermSeventhPowers
