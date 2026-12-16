module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition5

@[expose] public section

namespace Corollaries.ReduceMulShiftTheory

open Corollaries AbcStatement Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

section Reduce

variable {K : Type} [Field K] (χ : subringInProof_6 p →+* K)

noncomputable def huHcard (z : ℂ) : K :=
  if h : z ∈ subringInProof_6 p then χ ⟨z, h⟩ else 0

theorem huHcardIdentity_8 {z : ℂ} (h : z ∈ subringInProof_6 p) : huHcard χ z = χ ⟨z, h⟩ := by
  simp [huHcard, h]

theorem huHcardIdentity_5 {z w : ℂ} (hz : z ∈ subringInProof_6 p) (hw : w ∈ subringInProof_6 p) :
    huHcard χ (z + w) = huHcard χ z + huHcard χ w := by
  rw [huHcardIdentity_8 χ (add_mem hz hw), huHcardIdentity_8 χ hz, huHcardIdentity_8 χ hw, ← map_add]
  rfl

theorem huHcardIdentity_4 {z w : ℂ} (hz : z ∈ subringInProof_6 p) (hw : w ∈ subringInProof_6 p) :
    huHcard χ (z * w) = huHcard χ z * huHcard χ w := by
  rw [huHcardIdentity_8 χ (mul_mem hz hw), huHcardIdentity_8 χ hz, huHcardIdentity_8 χ hw, ← map_mul]
  rfl

theorem huHcardEqM_2 (m : ℕ) : huHcard χ (m : ℂ) = m := by
  rw [huHcardIdentity_8 χ (natCast_mem _ m), ← map_natCast χ m]
  rfl

theorem huHcardEqM (m : ℤ) : huHcard χ (m : ℂ) = m := by
  rw [huHcardIdentity_8 χ (intCast_mem _ m), ← map_intCast χ m]
  rfl

theorem huHcardEqZero : huHcard χ 0 = 0 := by exact_mod_cast huHcardEqM_2 χ 0

theorem huHcardEqOne_2 : huHcard χ 1 = 1 := by exact_mod_cast huHcardEqM_2 χ 1

theorem huHcardIdentity_7 {ι : Type*} (t : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ t, f i ∈ subringInProof_6 p) :
    huHcard χ (∑ i ∈ t, f i) = ∑ i ∈ t, huHcard χ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [huHcardEqZero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      huHcardIdentity_5 χ (h a (Finset.mem_insert_self a t))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Reduce

theorem zModMemSubring : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ subringInProof_6 p := by
  unfold subringInProof_6
  exact Subring.subset_closure (Set.mem_singleton _)

theorem addEqMul_12 (s t : ZMod p) : zModStdAddChar_4 (s + t) = zModStdAddChar_4 s * zModStdAddChar_4 t := by
  simp only [zModStdAddChar_4, mul_add, AddChar.map_add_eq_mul]

theorem zModEqOne_8 : zModStdAddChar_4 (0 : ZMod p) = 1 := by
  simp [zModStdAddChar_4]

theorem subringMembership_24 (t : ZMod p) : zModStdAddChar_4 t ∈ subringInProof_6 p := by
  have h : zModStdAddChar_4 t = (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ ((48 : ZMod p)⁻¹ * t).val := by
    rw [zModStdAddChar_4, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [h]
  exact pow_mem zModMemSubring _

theorem mulEqOne_75 (t : ZMod p) : zModStdAddChar_4 t * zModStdAddChar_4 (-t) = 1 := by
  rw [← addEqMul_12, add_neg_cancel, zModEqOne_8]

theorem zModEqZero_10 (zMod_269 : (48 : ZMod p) ≠ 0) : ∑ t : ZMod p, zModStdAddChar_4 t = 0 := by
  have hNeInProof : (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p (inv_ne_zero zMod_269)
  simpa [AddChar.mulShift_apply, zModStdAddChar_4] using AddChar.sum_eq_zero_of_ne_one hNeInProof

theorem starRingEndMemSubring {z : ℂ} (hz : z ∈ subringInProof_6 p) :
    starRingEnd ℂ z ∈ subringInProof_6 p := by
  have hgen : starRingEnd ℂ (ZMod.stdAddChar (1 : ZMod p)) ∈ subringInProof_6 p := by
    rw [← AddChar.map_neg_eq_conj]
    have h : (ZMod.stdAddChar (-1 : ZMod p) : ℂ) =
        (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (-1 : ZMod p).val := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [h]
    exact pow_mem zModMemSubring _
  have hmapImpl : (subringInProof_6 p).map (starRingEnd ℂ) ≤ subringInProof_6 p := by
    unfold subringInProof_6
    rw [RingHom.map_closure, Subring.closure_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [Set.mem_singleton_iff.1 hy]
    exact hgen
  exact hmapImpl ⟨z, hz, rfl⟩

theorem zModIdentity_91 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g h : SL(2, ZMod p))
    (f : (Fin 3 → ZMod p) → ℂ) : zMod_13 ρ (g * h) f = zMod_13 ρ g (zMod_13 ρ h f) := by
  funext x
  simp only [zMod_13, map_mul, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun y _ => by rw [Finset.prod_univ_sum]]
  simp only [Fintype.piFinset_univ, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

def piFinsetIcc_4 (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-6 : ℤ) 6).filter
    fun w => w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2

theorem cardBound_114 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) :
    (piFinsetIcc_4 n).card ≤ 36 ∧ 0 < (piFinsetIcc_4 n).card := by
  rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem addIff_14 {n : ℕ} {w : Fin 3 → ℤ} : w ∈ piFinsetIcc_4 n ↔ (∀ i, -6 ≤ w i ∧ w i ≤ 6) ∧
    w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2 := by
  simp [piFinsetIcc_4, Fintype.mem_piFinset]

theorem zModIff_8 {n : ℕ} (hn : n ≤ 19) {w : Fin 3 → ℤ} (hw : w ⬝ᵥ w = 2 * n)
    (h6Impl : (6 : ℤ) ∣ ∑ i, w i) : w ∈ piFinsetIcc_4 n := by
  simp only [dotProduct, Fin.sum_univ_three] at hw h6Impl
  have hn' : (n : ℤ) ≤ 19 := by exact_mod_cast hn
  refine addIff_14.2 ⟨fun i => ?_, hw, h6Impl⟩
  fin_cases i <;> simp <;> constructor <;>
    nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]

theorem wIdentity_23 (hp : 13 ≤ p) {n : ℕ} {w w' : Fin 3 → ℤ} (hw : w ∈ piFinsetIcc_4 n)
    (hw' : w' ∈ piFinsetIcc_4 n) (h : (fun i => (w i : ZMod p)) = fun i => (w' i : ZMod p)) : w = w' := by
  funext i
  have hi := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have b := (addIff_14.1 hw).1 i
  have b' := (addIff_14.1 hw').1 i
  have hlt : |w' i - w i| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hi hlt
  omega

theorem addIffZMODEq {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : ZMODIsCoprimeCondition n κ)
    {w : Fin 3 → ℤ} (hw : w ∈ piFinsetIcc_4 n) : κ w = 1 ∨ κ w = -1 := by
  obtain ⟨-, hsq, h6Impl⟩ := addIff_14.1 hw
  have h := hκ.1 w
  have hc : (6 : ℤ) ∣ ∑ i, w i ∧ w ⬝ᵥ w ≡ 2 * n [ZMOD 48] := by
    refine ⟨by simpa [Fin.sum_univ_three] using h6Impl, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three]
    rw [hsq]
  simp only [hc, and_self, ite_true] at h
  have h2 : (κ w - 1) * (κ w + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h1 | h1
  · left; linarith
  · right; linarith

theorem zModIdentity_145 {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : ZMODIsCoprimeCondition n κ) (x : Fin 3 → ZMod p) :
    zMod_42 n κ x = ∑ w ∈ piFinsetIcc_4 n, if (fun i => (w i : ZMod p)) = x then κ w else 0 := by
  classical
  unfold zMod_42
  have hinImpl : ∀ w : Fin 3 → ℤ, (∑ᶠ (_ : w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x), κ w) =
      if w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x then κ w else 0 := fun w => finsum_eq_if
  simp_rw [hinImpl]
  rw [finsum_eq_sum_of_support_subset (s := piFinsetIcc_4 n)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hsq : w ⬝ᵥ w = 2 * n := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (addIff_14.1 hw).2.1
    simp [hsq]
  · intro w hw
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hw
    obtain ⟨⟨hsq, -⟩, hMulLeMulOfNonnegLeftIdentity_10⟩ := hw
    refine zModIff_8 hn hsq ?_
    have h := hκ.1 w
    have hNeInProof : κ w ^ 2 ≠ 0 := pow_ne_zero 2 hMulLeMulOfNonnegLeftIdentity_10
    rw [h] at hNeInProof
    by_contra h6Impl
    exact hNeInProof (ite_eq_right_iff.2 fun hc => absurd hc.1 h6Impl)

section Cube

variable {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}

theorem zModEqSum (hρ : SubringZModCondition ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : ∀ y ∉ V, φ y = 0)
    (hV : ∀ y ∈ V, y ⬝ᵥ y = ν) (x : Fin 3 → ZMod p) :
    zMod_13 ρ g φ x = ∑ y ∈ V, (ρ g 0 0 ^ 3 * zModStdAddChar_4 (g 1 1 * ν / g 1 0) * φ y) *
      zModStdAddChar_4 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have hC0Impl : ρ g 0 0 = C := by rw [hC]; simp [zModEqOne_8]
  unfold zMod_13
  rw [← Finset.sum_subset (Finset.subset_univ V) fun y _ hy => by rw [hφ y hy, mul_zero]]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hC0Impl]
  simp only [hC, Fin.prod_univ_three]
  have key : zModStdAddChar_4 ((g 0 0 * x 0 ^ 2 - 2 * x 0 * y 0 + g 1 1 * y 0 ^ 2) / g 1 0) *
      zModStdAddChar_4 ((g 0 0 * x 1 ^ 2 - 2 * x 1 * y 1 + g 1 1 * y 1 ^ 2) / g 1 0) *
      zModStdAddChar_4 ((g 0 0 * x 2 ^ 2 - 2 * x 2 * y 2 + g 1 1 * y 2 ^ 2) / g 1 0) =
      zModStdAddChar_4 (g 1 1 * ν / g 1 0) * zModStdAddChar_4 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
    rw [← addEqMul_12, ← addEqMul_12, ← addEqMul_12]
    congr 1
    rw [← hV y hy]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  linear_combination (C ^ 3 * φ y) * key

theorem zModEqZero_9 (hρ : SubringZModCondition ρ) {g : SL(2, ZMod p)} (hg : g 1 0 = 0)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) (hx : φ (fun i => g 0 0 * x i) = 0) :
    zMod_13 ρ g φ x = 0 := by
  classical
  obtain ⟨C, -, hC⟩ := hρ.2.2.2 g hg
  unfold zMod_13
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y = fun i => g 0 0 * x i
  · rw [hy, hx, mul_zero]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ g 0 0 * x i := by
      by_contra h
      push Not at h
      exact hy (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [hC]; exact ite_eq_right_iff.2 fun h => absurd h hi), zero_mul]

theorem starRingEndEqOne (hρ : SubringZModCondition ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) :
    (p : ℂ) * (ρ g 0 0 * starRingEnd ℂ (ρ g 0 0)) = 1 := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have hC0Impl : ρ g 0 0 = C := by rw [hC]; simp [zModEqOne_8]
  have h1 := congrFun (congrFun (hρ.1 g) 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have htermImpl : ∀ y, ρ g 0 y * (ρ g)ᴴ y 0 = C * starRingEnd ℂ C := fun y => by
    rw [Matrix.conjTranspose_apply, hC]
    simp only [star_mul', RCLike.star_def]
    have hw : ∀ t : ZMod p, zModStdAddChar_4 t * starRingEnd ℂ (zModStdAddChar_4 t) = 1 := fun t => by
      rw [zModStdAddChar_4, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one]
    linear_combination (C * starRingEnd ℂ C) *
      hw ((g 0 0 * 0 ^ 2 - 2 * 0 * y + g 1 1 * y ^ 2) / g 1 0)
  simp only [htermImpl, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h1
  rw [hC0Impl]
  exact h1

end Cube

theorem zModNeZero_24 {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem valueNeZero_196 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (htrImpl : J.trace = 0) (h10Impl : J 1 0 ≠ 0) : ∃ g ∈ zMod_21 J, g 1 0 ≠ 0 := by
  classical
  have h11Impl : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at htrImpl
    linear_combination htrImpl
  set d : ZMod p := -J 0 0 ^ 2 - J 0 1 * J 1 0 with hd
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast zModNeZero_24 (p := p) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast zModNeZero_24 (p := p) (m := 3) (by omega) (by omega)
  obtain ⟨a, ha, hN⟩ : ∃ a : ZMod p, a ≠ 0 ∧ a ^ 2 + d ≠ 0 := by
    by_cases h1 : (1 : ZMod p) + d = 0
    · refine ⟨2, h2, fun h => h3 ?_⟩
      linear_combination h - h1
    · exact ⟨1, one_ne_zero, by simpa using h1⟩
  set N := a ^ 2 + d
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    !![N⁻¹ * (a ^ 2 - d + 2 * a * J 0 0), N⁻¹ * (2 * a * J 0 1);
      N⁻¹ * (2 * a * J 1 0), N⁻¹ * (a ^ 2 - d - 2 * a * J 0 0)]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_two_of]
    field_simp
    rw [hd]
    ring
  refine ⟨⟨M, hM⟩, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ?_⟩
    change M * J = J * M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, h11Impl] <;> ring
  · change N⁻¹ * (2 * a * J 1 0) ≠ 0
    exact mul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero h2 ha) h10Impl)

theorem traceEqDet {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hp : p ≠ 2) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (haJ : a ᵥ* J = c • a)
    (hbJImpl : b ᵥ* J = -c • b) : J.trace = 0 ∧ J.det = -c ^ 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have e1 := congrFun haJ 0
  have e2 := congrFun haJ 1
  have e3Impl := congrFun hbJImpl 0
  have e4 := congrFun hbJImpl 1
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e1 e2 e3Impl e4
  have h00Impl : (a 0 * b 1 - a 1 * b 0) * J 0 0 = c * (a 0 * b 1 + a 1 * b 0) := by
    linear_combination b 1 * e1 - a 1 * e3Impl
  have h11Impl : (a 0 * b 1 - a 1 * b 0) * J 1 1 = -c * (a 1 * b 0 + a 0 * b 1) := by
    linear_combination -b 0 * e2 + a 0 * e4
  have h01Impl : (a 0 * b 1 - a 1 * b 0) * J 0 1 = 2 * c * a 1 * b 1 := by
    linear_combination b 1 * e2 - a 1 * e4
  have h10Impl : (a 0 * b 1 - a 1 * b 0) * J 1 0 = -2 * c * a 0 * b 0 := by
    linear_combination -b 0 * e1 + a 0 * e3Impl
  have hd : a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h00Impl h01Impl h10Impl
    have s1 : a 0 * b 1 + a 1 * b 0 = 0 := (mul_eq_zero.mp h00Impl.symm).resolve_left hc
    have hAlgebraMapAlgebraicClosure : a 0 * b 1 = 0 := by
      have h' : 2 * (a 0 * b 1) = 0 := by linear_combination s1 + h0
      exact (mul_eq_zero.mp h').resolve_left h2
    have hMulEqZeroIdentity : a 1 * b 0 = 0 := by linear_combination s1 - hAlgebraMapAlgebraicClosure
    have hMulIdentity_133 : a 1 * b 1 = 0 := by
      have h' : (2 * c) * (a 1 * b 1) = 0 := by linear_combination -h01Impl
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hc)
    have hFinCasesIdentity_2 : a 0 * b 0 = 0 := by
      have h' : (2 * c) * (a 0 * b 0) = 0 := by linear_combination h10Impl
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hc)
    apply hb
    by_cases ha0 : a 0 = 0
    · have ha1Impl : a 1 ≠ 0 := by
        intro ha1Impl
        apply ha
        ext i
        fin_cases i <;> simp [ha0, ha1Impl]
      ext i
      fin_cases i
      · simpa using (mul_eq_zero.mp hMulEqZeroIdentity).resolve_left ha1Impl
      · simpa using (mul_eq_zero.mp hMulIdentity_133).resolve_left ha1Impl
    · ext i
      fin_cases i
      · simpa using (mul_eq_zero.mp hFinCasesIdentity_2).resolve_left ha0
      · simpa using (mul_eq_zero.mp hAlgebraMapAlgebraicClosure).resolve_left ha0
  constructor
  · rw [trace_fin_two]
    refine mul_left_cancel₀ hd ?_
    linear_combination h00Impl + h11Impl
  · rw [det_fin_two]
    refine mul_left_cancel₀ (pow_ne_zero 2 hd) ?_
    linear_combination ((a 0 * b 1 - a 1 * b 0) * J 1 1) * h00Impl +
      (c * (a 0 * b 1 + a 1 * b 0)) * h11Impl - ((a 0 * b 1 - a 1 * b 0) * J 1 0) * h01Impl -
      (2 * c * a 1 * b 1) * h10Impl

theorem filterBound_5 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (h10Impl : J 1 0 ≠ 0)
    {R : Finset SL(2, ZMod p)} (hR : R ⊆ zMod_21 J) :
    (R.filter fun g => g 1 0 = 0).card ≤ 4 := by
  have key : ∀ g ∈ R.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), g 1 0 = 0 ∧
      g 0 0 ^ 4 = 1 ∧ g 0 0 * g 1 1 = 1 ∧
      g 0 1 * J 1 0 = (g 0 0 ^ 2 - 1) * g 0 0 * J 0 0 := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨hMulBound_24, hg10⟩ := hg
    have hN := hR hMulBound_24
    simp only [zMod_21, Finset.mem_filter, Finset.mem_univ, true_and] at hN
    have hdetImpl : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have h' := g.2
      rwa [det_fin_two] at h'
    rw [hg10, mul_zero, sub_zero] at hdetImpl
    rcases hN with h | h
    · have hAddEqAddBound := congrFun (congrFun h 0) 0
      have valuePosOneNeZero := congrFun (congrFun h 1) 0
      simp only [mul_apply, Fin.sum_univ_two] at hAddEqAddBound valuePosOneNeZero
      have e11 : g 1 1 = g 0 0 :=
        mul_right_cancel₀ h10Impl (by linear_combination valuePosOneNeZero - J 0 0 * hg10 + J 1 1 * hg10)
      have hPermIdentity : g 0 1 * J 1 0 = 0 := by linear_combination hAddEqAddBound + J 0 1 * hg10
      have sq : g 0 0 ^ 2 = 1 := by linear_combination hdetImpl - g 0 0 * e11
      refine ⟨hg10, ?_, hdetImpl, ?_⟩
      · linear_combination (g 0 0 ^ 2 + 1) * sq
      · rw [hPermIdentity, sq]; ring
    · have hAddEqAddBound := congrFun (congrFun h 0) 0
      have valuePosOneNeZero := congrFun (congrFun h 1) 0
      simp only [mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at hAddEqAddBound valuePosOneNeZero
      have e11 : g 1 1 = -g 0 0 :=
        mul_right_cancel₀ h10Impl (by linear_combination valuePosOneNeZero - J 0 0 * hg10 - J 1 1 * hg10)
      have sq : g 0 0 ^ 2 = -1 := by
        linear_combination -hdetImpl + g 0 0 * e11
      refine ⟨hg10, ?_, hdetImpl, ?_⟩
      · linear_combination (g 0 0 ^ 2 - 1) * sq
      · linear_combination hAddEqAddBound - J 0 1 * hg10 - (g 0 0 * J 0 0) * sq
  calc (R.filter fun g => g 1 0 = 0).card
      ≤ (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun g => g 0 0) ?_ ?_
        · intro g hg
          simp only [Finset.mem_coe, Multiset.mem_toFinset]
          rw [Polynomial.mem_nthRoots (by norm_num)]
          exact (key g hg).2.1
        · intro g hg h hh e
          obtain ⟨hGBound, -, valuationLtOne, mulVecMulVecMulVecSmulMem⟩ := key g hg
          obtain ⟨hZeroLeIdentity_2, -, hd, h01Impl⟩ := key h hh
          simp only at e
          have hg0 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one valuationLtOne
          have hMulRightCancelIdentity_2 : g 0 1 = h 0 1 := mul_right_cancel₀ h10Impl (by rw [mulVecMulVecMulVecSmulMem, h01Impl, e])
          have powBoundInProof_88 : g 1 1 = h 1 1 := mul_left_cancel₀ hg0 (by rw [valuationLtOne, e, hd])
          apply Subtype.ext
          rw [eta_fin_two g.1, eta_fin_two h.1]
          rw [e, hMulRightCancelIdentity_2, powBoundInProof_88, hGBound, hZeroLeIdentity_2]
    _ ≤ 4 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 4 1)

theorem mulMemZMod (δ : SL(2, ZMod p)) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ zMod_21 J) :
    δ⁻¹ * g * δ ∈ zMod_21 ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) := by
  have hδ : δ.1 * (δ⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  unfold zMod_21 at hg ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  have e1 : (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * (g.1 * J) * δ.1 := by
    rw [show (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * (δ.1 * (δ⁻¹ : SL(2, ZMod p)).1) * J * δ.1 by
        simp only [Matrix.mul_assoc], hδ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have e2 : (δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * (J * g.1) * δ.1 := by
    rw [show (δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * J * (δ.1 * (δ⁻¹ : SL(2, ZMod p)).1) * g.1 * δ.1 by
        simp only [Matrix.mul_assoc], hδ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [e1, e2]
  rcases hg with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, Matrix.mul_neg, Matrix.neg_mul])

theorem zModIdentity_137 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (h : SL(2, ZMod p)) {ι : Type*} (t : Finset ι) (f : ι → (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) :
    zMod_13 ρ h (fun y => ∑ i ∈ t, f i y) x = ∑ i ∈ t, zMod_13 ρ h (f i) x := by
  unfold zMod_13
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

end Corollaries.ReduceMulShiftTheory
