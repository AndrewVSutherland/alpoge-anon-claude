import Mathlib
import P.InvariantKernelsAndNorms.RootOfUnityAverages.NhdsCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open MeasureTheory Metric

theorem posDefInProof_32 (D : Dt) {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) : (D.summableGtExp x).PosDef := by
  have h1 : x ∈ pts D.L := connectedComponentIn_subset (pts D.L) D.y₀ hx
  simp only [pts, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem valueNonneg_339 (D : Dt) {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ instValuationSubringMax D x v := by
  have h := (posDefInProof_32 D hx).posSemidef.dotProduct_mulVec_nonneg v
  simpa [instValuationSubringMax] using h

theorem matrixMulVecNegEq (D : Dt) (y v : MatrixMvPolynomialCondition D.n ℝ) : instValuationSubringMax D y (-v) = instValuationSubringMax D y v := by
  simp [instValuationSubringMax, Matrix.mulVec_neg]

theorem mulIdentity_1115 (D : Dt) (y v : MatrixMvPolynomialCondition D.n ℝ) (l : ℝ) : v ⬝ᵥ (l • D.summableGtExp y) *ᵥ v = l * instValuationSubringMax D y v := by
  have e : (l • D.summableGtExp y) *ᵥ v = l • (D.summableGtExp y *ᵥ v) := by
    ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [e, dotProduct_smul, smul_eq_mul, instValuationSubringMax]

theorem filterLePow_7 (sepInProof_2 : PosDefCardCondition) (D : Dt) {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) (c₀ : ℕ)
    (hcomp : ∀ y ∈ D.X, ∀ v, instValuationSubringMax D y v ≤ (1 + √(derivLogDeriv D x y)) ^ c₀ * instValuationSubringMax D x v)
    {δ r A : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (hA : 1 ≤ A) (hABound_2 : (1 + √r) ^ c₀ * r / δ ≤ A)
    (s : Finset (MatrixMvPolynomialCondition D.n ℝ)) (hs : ∀ y ∈ s, y ∈ D.X ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ derivLogDeriv D y y') :
    ((s.filter (fun y => derivLogDeriv D x y ≤ r)).card : ℝ) ≤ (3 * A) ^ D.n := by
  set l : ℝ := (1 + √r) ^ c₀ / δ with hl
  have hAlgebraMapNeZero : 0 < l := by rw [hl]; positivity
  set s' := (s.filter (fun y => derivLogDeriv D x y ≤ r)).image (fun y => y - x) with hs'
  have hcard : s'.card = (s.filter (fun y => derivLogDeriv D x y ≤ r)).card :=
    Finset.card_image_of_injective _ sub_left_injective
  have hP : (s'.card : ℝ) ≤ (2 * √(l * r) + 1) ^ D.n := by
    apply sepInProof_2 D.n (l • D.summableGtExp x) (√(l * r)) s' ((posDefInProof_32 D hx).smul hAlgebraMapNeZero) (Real.sqrt_nonneg _)
    intro v hvImpl
    simp only [hs', Finset.mem_image, Finset.mem_filter] at hvImpl
    obtain ⟨y, ⟨hy, hyr⟩, rfl⟩ := hvImpl
    constructor
    · rw [mulIdentity_1115, Real.sq_sqrt (mul_nonneg hAlgebraMapNeZero.le hr)]
      exact mul_le_mul_of_nonneg_left hyr hAlgebraMapNeZero.le
    · intro w hw hvw
      simp only [hs', Finset.mem_image, Finset.mem_filter] at hw
      obtain ⟨y', ⟨hy', hCastLEIdentity⟩, rfl⟩ := hw
      have hNeInProof : y ≠ y' := fun h => hvw (by rw [h])
      have hsep : δ ≤ derivLogDeriv D y y' := (hs y hy).2 y' hy' hNeInProof
      have distInProof_15 := (hs y hy).1
      have hc := hcomp y distInProof_15 (y' - y)
      have hsub : y - x - (y' - x) = -(y' - y) := by abel
      rw [hsub, mulIdentity_1115, matrixMulVecNegEq]
      have hmono : (1 + √(derivLogDeriv D x y)) ^ c₀ ≤ (1 + √r) ^ c₀ := by
        apply pow_le_pow_left₀ (by positivity)
        have := Real.sqrt_le_sqrt hyr
        linarith
      have hn0Impl := valueNonneg_339 D hx (y' - y)
      rw [hl, div_mul_eq_mul_div, le_div_iff₀ hδ, one_mul]
      calc δ ≤ instValuationSubringMax D y (y' - y) := hsep
        _ ≤ (1 + √(derivLogDeriv D x y)) ^ c₀ * instValuationSubringMax D x (y' - y) := hc
        _ ≤ (1 + √r) ^ c₀ * instValuationSubringMax D x (y' - y) := mul_le_mul_of_nonneg_right hmono hn0Impl
  rw [← hcard]
  refine hP.trans ?_
  apply pow_le_pow_left₀ (by positivity)
  have h1 : l * r ≤ A := by
    rw [hl]
    calc (1 + √r) ^ c₀ / δ * r = (1 + √r) ^ c₀ * r / δ := by ring
      _ ≤ A := hABound_2
  have h2 : √(l * r) ≤ A := by
    calc √(l * r) ≤ √(A ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = A := Real.sqrt_sq (by linarith)
  linarith

theorem powBoundInProof_1487 (m q : ℕ) {u : ℝ} (hu : 0 ≤ u) : (m.choose q : ℝ) * u ^ q ≤ (1 + u) ^ m := by
  by_cases hq : q ≤ m
  · rw [add_comm, add_pow]
    have hmem : q ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
    have h := Finset.single_le_sum (f := fun i => u ^ i * 1 ^ (m - i) * (m.choose i : ℝ))
      (fun i _ => by positivity) hmem
    calc (m.choose q : ℝ) * u ^ q = u ^ q * 1 ^ (m - q) * (m.choose q : ℝ) := by rw [one_pow, mul_one, mul_comm]
      _ ≤ _ := h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    positivity

theorem powLeFactorial_7 (q c₀ k j : ℕ) (hc₀ : 0 < c₀) (hk : 8 * q ≤ k) (hKBound_2 : 8 ≤ k) :
    ((j : ℝ) + 1) ^ q ≤ 2 ^ (q + 1) * (8 * (c₀ : ℝ)) ^ q * (q.factorial : ℝ) *
      (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ (k / 4) := by
  set m := k / 4 with hm
  set u : ℝ := (j : ℝ) / ((k : ℝ) * c₀) with hu
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hCeilPosIdentity : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h8Impl : k ≤ 8 * (m + 1 - q) := by omega
  have hAddIdentity_371 : (k : ℝ) ≤ 8 * ((m + 1 - q : ℕ) : ℝ) := by exact_mod_cast h8Impl
  have hch := Nat.pow_le_choose (α := ℝ) q m
  have hfac : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  rw [div_le_iff₀ hfac] at hch
  have hAddLeB : (k : ℝ) ^ q ≤ 8 ^ q * ((m.choose q : ℝ) * q.factorial) := by
    have h1 : (k : ℝ) ^ q ≤ (8 * ((m + 1 - q : ℕ) : ℝ)) ^ q := pow_le_pow_left₀ hkInProof.le hAddIdentity_371 q
    calc (k : ℝ) ^ q ≤ (8 * ((m + 1 - q : ℕ) : ℝ)) ^ q := h1
      _ = 8 ^ q * ((m + 1 - q : ℕ) : ℝ) ^ q := by rw [mul_pow]
      _ ≤ 8 ^ q * ((m.choose q : ℝ) * q.factorial) := by gcongr
  have submoduleDep_17 := powBoundInProof_1487 m q hu0
  have honeImpl : 1 ≤ (1 + u) ^ m := one_le_pow₀ (by linarith)
  have hjqImpl : (j : ℝ) ^ q = ((k : ℝ) * c₀) ^ q * u ^ q := by
    rw [hu, ← mul_pow]
    congr 1
    field_simp
  have hK0 : (j : ℝ) ^ q ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m := by
    rw [hjqImpl]
    calc ((k : ℝ) * c₀) ^ q * u ^ q = (k : ℝ) ^ q * ((c₀ : ℝ) ^ q * u ^ q) := by ring
      _ ≤ (8 ^ q * ((m.choose q : ℝ) * q.factorial)) * ((c₀ : ℝ) ^ q * u ^ q) :=
          mul_le_mul_of_nonneg_right hAddLeB (by positivity)
      _ = (8 * (c₀ : ℝ)) ^ q * q.factorial * ((m.choose q : ℝ) * u ^ q) := by ring
      _ ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m :=
          mul_le_mul_of_nonneg_left submoduleDep_17 (by positivity)
  have hj2 : ((j : ℝ) + 1) ^ q ≤ 2 ^ q * (1 + (j : ℝ) ^ q) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ q := by positivity
      have h2 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
      simp only [Nat.cast_zero, zero_add, one_pow]
      nlinarith
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h
      calc ((j : ℝ) + 1) ^ q ≤ (2 * (j : ℝ)) ^ q := pow_le_pow_left₀ (by positivity) (by linarith) q
        _ = 2 ^ q * (j : ℝ) ^ q := by ring
        _ ≤ 2 ^ q * (1 + (j : ℝ) ^ q) := by
          have : (0:ℝ) ≤ 2 ^ q := by positivity
          nlinarith
  have hK1 : (1 : ℝ) ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial := by
    have hc1 : (1 : ℝ) ≤ c₀ := by exact_mod_cast hc₀
    have a : (1 : ℝ) ≤ (8 * (c₀ : ℝ)) ^ q := one_le_pow₀ (by linarith)
    have b : (1 : ℝ) ≤ q.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero q)
    nlinarith
  have hX : 0 ≤ (1 + u) ^ m := by positivity
  have hMulEqValuation : (0 : ℝ) ≤ 2 ^ q := by positivity
  have h3 : (1 + u) ^ m ≤ (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m := by nlinarith
  have h4 : ((j : ℝ) + 1) ^ q ≤ 2 ^ q * ((1 + u) ^ m + (8 * (c₀ : ℝ)) ^ q * q.factorial * (1 + u) ^ m) :=
    hj2.trans (mul_le_mul_of_nonneg_left (by linarith) hMulEqValuation)
  have h5 := mul_le_mul_of_nonneg_left h3 hMulEqValuation
  rw [pow_succ]
  nlinarith

theorem sumBound_240 (S : Finset ℕ) : ∑ j ∈ S, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, S ⊆ Finset.range N :=
    ⟨S.sup id + 1, fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  have hS : S.image (fun j : ℕ => j + 1) ⊆ Finset.Ioo 0 (N + 1) := by
    intro i hi
    simp only [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    have := Finset.mem_range.1 (hN hj)
    simp only [Finset.mem_Ioo]
    omega
  have hsum := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have e2 : (2 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 2 := by norm_num
  calc ∑ j ∈ S, 1 / ((j : ℝ) + 1) ^ 2 = ∑ i ∈ S.image (fun j : ℕ => j + 1), ((i : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [one_div]
        push_cast
        ring
    _ ≤ ∑ i ∈ Finset.Ioo 0 (N + 1), ((i : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
    _ ≤ 2 := by linarith

def factorialInProof_185 (k c₀ m j : ℕ) : ℝ := 1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m

theorem matrixZModBound_6 (hMulDistinct_2 : ModelClosedConditionCondition) (sepInProof_2 : PosDefCardCondition) (n c₀ c : ℕ) (hc₀ : 0 < c₀)
    (hN : ∀ D : Dt, D.n ≤ n → ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < matrixZMod D x y ∧ matrixZMod D x y * (1 + derivLogDeriv D y x / c₀) ≤ 1 ∧
      (∀ v, instValuationSubringMax D x v ≤ (1 + √(derivLogDeriv D y x)) ^ c₀ * instValuationSubringMax D y v))
    (hc1 : c₀ ≤ c) (hc2Impl : 8 * ((c₀ + 1) * n + 2) ≤ c) (hc3 : n ≤ c) (hc4Impl : 8 ≤ c)
    (complexInProof_9 : 2 * (2 ^ ((c₀ + 1) * n + 2 + 1) * (8 * (c₀ : ℝ)) ^ ((c₀ + 1) * n + 2) *
      ((((c₀ + 1) * n + 2).factorial : ℕ) : ℝ)) * ((3 : ℝ) * 3 ^ c₀) ^ n ≤ c) :
    ∀ D : Dt, D.n ≤ n → ∀ (δ R : ℝ) (k : ℕ) (s : Finset (MatrixMvPolynomialCondition D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
      (∀ y ∈ s, y ∈ D.X ∧ R ≤ derivLogDeriv D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ derivLogDeriv D y y') →
        ∑ y ∈ s, √(matrixZMod D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4) := by
  intro D hDn δ R k s x hx hδ hδ1 hR hTotalDegreeLePow hs
  set q := (c₀ + 1) * n + 2 with hq
  set m := k / 4 with hm
  set K : ℝ := 2 ^ (q + 1) * (8 * (c₀ : ℝ)) ^ q * ((q.factorial : ℕ) : ℝ) with hK
  set subalgebraInProof_4 : ℝ := (3 : ℝ) * 3 ^ c₀ with hE0
  have hRecInlEqMulLeMulOfNonnegRight : 2 * K * subalgebraInProof_4 ^ n ≤ (c : ℝ) := complexInProof_9
  have hKBound_2 : 8 ≤ k := by omega
  have hAddLeB : 8 * q ≤ k := by omega
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hHconj : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have hcc : (c₀ : ℝ) ≤ c := by exact_mod_cast hc1
  have hcrImpl : (0 : ℝ) < c := by linarith
  set T : ℝ := 1 + 1 / (k * δ) with hT
  have coefficientNormInProof : 1 ≤ T := by
    have : 0 ≤ 1 / ((k : ℝ) * δ) := by positivity
    rw [hT]; linarith
  set b : ℝ := 1 + R / c with hb
  have hb1 : 1 ≤ b := by
    have : 0 ≤ R / (c : ℝ) := by positivity
    rw [hb]; linarith
  have hb0Impl : 0 < b := by linarith
  have hstep1 : ∀ y ∈ s, √(matrixZMod D x y ^ k) ≤ 1 / b ^ m * (1 / (1 + derivLogDeriv D x y / c₀) ^ m) := by
    intro y hy
    obtain ⟨distInProof_15, natAddInProof_5, -⟩ := hs y hy
    obtain ⟨kInProof, algebraMapInProof_148, -⟩ := hN D hDn x hx y distInProof_15
    have hsym : derivLogDeriv D y x = derivLogDeriv D x y := ((hMulDistinct_2 D y distInProof_15).2.2.1 x hx).2.2.1
    rw [hsym] at algebraMapInProof_148
    have hDistBound_15 : 0 ≤ derivLogDeriv D x y := valueNonneg_339 D hx _
    set a : ℝ := 1 + derivLogDeriv D x y / c₀ with ha
    have hba : b ≤ a := by
      rw [hb, ha]
      have : R / (c : ℝ) ≤ derivLogDeriv D x y / c₀ := by
        calc R / (c : ℝ) ≤ R / c₀ := by gcongr
          _ ≤ derivLogDeriv D x y / c₀ := by gcongr
      linarith
    have ha1Impl : 1 ≤ a := le_trans hb1 hba
    have ha0 : 0 < a := by linarith
    have hpowImpl : (b ^ m * a ^ m) ^ 2 ≤ a ^ k := by
      calc (b ^ m * a ^ m) ^ 2 ≤ (a ^ m * a ^ m) ^ 2 := by gcongr
        _ = a ^ (4 * m) := by ring
        _ ≤ a ^ k := pow_le_pow_right₀ ha1Impl (by omega)
    have hP : 0 < (b ^ m * a ^ m) ^ 2 := by positivity
    have hrk : matrixZMod D x y ^ k ≤ 1 / (b ^ m * a ^ m) ^ 2 := by
      rw [le_div_iff₀ hP]
      calc matrixZMod D x y ^ k * (b ^ m * a ^ m) ^ 2 ≤ matrixZMod D x y ^ k * a ^ k := by gcongr
        _ = (matrixZMod D x y * a) ^ k := (mul_pow _ _ _).symm
        _ ≤ 1 := pow_le_one₀ (by positivity) algebraMapInProof_148
    calc √(matrixZMod D x y ^ k) ≤ √((1 / (b ^ m * a ^ m)) ^ 2) := by
          rw [_root_.one_div_pow]; exact Real.sqrt_le_sqrt hrk
      _ = 1 / (b ^ m * a ^ m) := Real.sqrt_sq (by positivity)
      _ = 1 / b ^ m * (1 / a ^ m) := by rw [one_div_mul_one_div]
  have hstep2 : ∀ y ∈ s, 1 / (1 + derivLogDeriv D x y / c₀) ^ m ≤ factorialInProof_185 k c₀ m (⌊(k : ℝ) * derivLogDeriv D x y⌋₊) := by
    intro y hy
    have hDistBound_15 : 0 ≤ derivLogDeriv D x y := valueNonneg_339 D hx _
    have hfl := Nat.floor_le (mul_nonneg hkInProof.le hDistBound_15)
    unfold factorialInProof_185
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have : (⌊(k : ℝ) * derivLogDeriv D x y⌋₊ : ℝ) / (k * c₀) ≤ derivLogDeriv D x y / c₀ := by
      rw [div_le_div_iff₀ (by positivity) hHconj]
      nlinarith
    linarith
  have hcomp : ∀ y ∈ D.X, ∀ v, instValuationSubringMax D y v ≤ (1 + √(derivLogDeriv D x y)) ^ c₀ * instValuationSubringMax D x v :=
    fun y hy v => (hN D hDn y hy x hx).2.2 v
  have hs' : ∀ y ∈ s, y ∈ D.X ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ derivLogDeriv D y y' :=
    fun y hy => ⟨(hs y hy).1, (hs y hy).2.2⟩
  have hper : ∀ j : ℕ, ((s.filter (fun y => ⌊(k : ℝ) * derivLogDeriv D x y⌋₊ = j)).card : ℝ) * factorialInProof_185 k c₀ m j ≤
      subalgebraInProof_4 ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j
    have hw1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hw0 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have hr0 : (0 : ℝ) ≤ ((j : ℝ) + 1) / k := by positivity
    have hA1 : (1 : ℝ) ≤ 3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by
      have h1 : (1 : ℝ) ≤ 3 ^ c₀ := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ (c₀ + 1) := one_le_pow₀ hw1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) coefficientNormInProof
    have hABound_2 : (1 + √(((j : ℝ) + 1) / k)) ^ c₀ * (((j : ℝ) + 1) / k) / δ ≤
        3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by
      have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hrw : ((j : ℝ) + 1) / k ≤ (j : ℝ) + 1 := by
        rw [div_le_iff₀ hkInProof]; nlinarith
      set r : ℝ := ((j : ℝ) + 1) / k with hr
      have hsq : √r ≤ 1 + r := by nlinarith [Real.sq_sqrt hr0, Real.sqrt_nonneg r]
      have h1 : 1 + √r ≤ 3 * ((j : ℝ) + 1) := by linarith
      have h2 : (1 + √r) ^ c₀ ≤ 3 ^ c₀ * ((j : ℝ) + 1) ^ c₀ := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 c₀
      have h3 : r / δ ≤ ((j : ℝ) + 1) * T := by
        have e : r / δ = ((j : ℝ) + 1) * (1 / (k * δ)) := by rw [hr, div_div, mul_one_div]
        rw [e]
        apply mul_le_mul_of_nonneg_left _ hw0.le
        rw [hT]; linarith
      rw [mul_div_assoc]
      calc (1 + √r) ^ c₀ * (r / δ) ≤ (3 ^ c₀ * ((j : ℝ) + 1) ^ c₀) * (((j : ℝ) + 1) * T) :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
        _ = 3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T := by ring
    have hcnt := filterLePow_7 sepInProof_2 D hx c₀ hcomp hδ hr0 hA1 hABound_2 s hs'
    have hsub : s.filter (fun y => ⌊(k : ℝ) * derivLogDeriv D x y⌋₊ = j) ⊆
        s.filter (fun y => derivLogDeriv D x y ≤ ((j : ℝ) + 1) / k) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have hlt := Nat.lt_floor_add_one ((k : ℝ) * derivLogDeriv D x y)
      rw [hy.2] at hlt
      rw [le_div_iff₀ hkInProof, mul_comm]
      exact hlt.le
    have hOneLeC_3 : ((s.filter (fun y => ⌊(k : ℝ) * derivLogDeriv D x y⌋₊ = j)).card : ℝ) ≤
        (subalgebraInProof_4 * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n := by
      calc ((s.filter (fun y => ⌊(k : ℝ) * derivLogDeriv D x y⌋₊ = j)).card : ℝ)
          ≤ ((s.filter (fun y => derivLogDeriv D x y ≤ ((j : ℝ) + 1) / k)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ (3 * (3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T)) ^ D.n := hcnt
        _ ≤ (3 * (3 ^ c₀ * ((j : ℝ) + 1) ^ (c₀ + 1) * T)) ^ n := pow_le_pow_right₀ (by linarith) hDn
        _ = (subalgebraInProof_4 * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n := by rw [hE0]; ring
    have aevalEqEvalEval := powLeFactorial_7 q c₀ k j hc₀ hAddLeB hKBound_2
    rw [← hm] at aevalEqEvalEval
    have hX : 0 < (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m := by positivity
    have hkeyImpl : ((j : ℝ) + 1) ^ ((c₀ + 1) * n) / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m ≤
        K / ((j : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ hX (by positivity), ← pow_add]
      exact aevalEqEvalEval
    unfold factorialInProof_185
    calc ((s.filter (fun y => ⌊(k : ℝ) * derivLogDeriv D x y⌋₊ = j)).card : ℝ) *
          (1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m)
        ≤ (subalgebraInProof_4 * ((j : ℝ) + 1) ^ (c₀ + 1) * T) ^ n * (1 / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m) :=
          mul_le_mul_of_nonneg_right hOneLeC_3 (by positivity)
      _ = subalgebraInProof_4 ^ n * T ^ n * (((j : ℝ) + 1) ^ ((c₀ + 1) * n) / (1 + (j : ℝ) / ((k : ℝ) * c₀)) ^ m) := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ subalgebraInProof_4 ^ n * T ^ n * (K / ((j : ℝ) + 1) ^ 2) := by gcongr
      _ = subalgebraInProof_4 ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by ring
  have hsum : ∑ y ∈ s, √(matrixZMod D x y ^ k) ≤ 1 / b ^ m * (subalgebraInProof_4 ^ n * T ^ n * K * 2) := by
    have hG0Impl : ∀ j, 0 ≤ factorialInProof_185 k c₀ m j := fun j => by unfold factorialInProof_185; positivity
    calc ∑ y ∈ s, √(matrixZMod D x y ^ k)
        ≤ ∑ y ∈ s, 1 / b ^ m * factorialInProof_185 k c₀ m (⌊(k : ℝ) * derivLogDeriv D x y⌋₊) :=
          Finset.sum_le_sum (fun y hy => (hstep1 y hy).trans
            (mul_le_mul_of_nonneg_left (hstep2 y hy) (by positivity)))
      _ = 1 / b ^ m * ∑ y ∈ s, factorialInProof_185 k c₀ m (⌊(k : ℝ) * derivLogDeriv D x y⌋₊) := by rw [Finset.mul_sum]
      _ = 1 / b ^ m * ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * derivLogDeriv D x y⌋₊),
            ((s.filter (fun y => ⌊(k : ℝ) * derivLogDeriv D x y⌋₊ = j)).card : ℝ) * factorialInProof_185 k c₀ m j := by
          rw [Finset.sum_comp (factorialInProof_185 k c₀ m) (fun y => ⌊(k : ℝ) * derivLogDeriv D x y⌋₊)]
          simp only [nsmul_eq_mul]
      _ ≤ 1 / b ^ m * ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * derivLogDeriv D x y⌋₊),
            subalgebraInProof_4 ^ n * T ^ n * K * (1 / ((j : ℝ) + 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun j _ => hper j)
      _ = 1 / b ^ m * (subalgebraInProof_4 ^ n * T ^ n * K *
            ∑ j ∈ s.image (fun y => ⌊(k : ℝ) * derivLogDeriv D x y⌋₊), 1 / ((j : ℝ) + 1) ^ 2) := by
          simp only [Finset.mul_sum]
      _ ≤ 1 / b ^ m * (subalgebraInProof_4 ^ n * T ^ n * K * 2) := by
          have h0 : 0 ≤ subalgebraInProof_4 ^ n * T ^ n * K := by positivity
          have h1 := sumBound_240 (s.image (fun y => ⌊(k : ℝ) * derivLogDeriv D x y⌋₊))
          gcongr
  calc ∑ y ∈ s, √(matrixZMod D x y ^ k) ≤ 1 / b ^ m * (subalgebraInProof_4 ^ n * T ^ n * K * 2) := hsum
    _ = (2 * K * subalgebraInProof_4 ^ n) * T ^ n / b ^ m := by ring
    _ ≤ c * T ^ c / b ^ m := by
        have h2 : T ^ n ≤ T ^ c := pow_le_pow_right₀ coefficientNormInProof hc3
        gcongr

theorem torsionPointsFactorial : MatrixConditionMemPtsCondition := by
  intro hMulDistinct_2 torsionPoints_5 sepInProof_2 n
  obtain ⟨c₀, hc₀, hN⟩ := torsionPoints_5 n
  set subringMvPolynomial_2 : ℝ := 2 * (2 ^ ((c₀ + 1) * n + 2 + 1) * (8 * (c₀ : ℝ)) ^ ((c₀ + 1) * n + 2) *
      ((((c₀ + 1) * n + 2).factorial : ℕ) : ℝ)) * ((3 : ℝ) * 3 ^ c₀) ^ n with hCf
  refine ⟨c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈subringMvPolynomial_2⌉₊, by omega, ?_⟩
  apply matrixZModBound_6 hMulDistinct_2 sepInProof_2 n c₀ _ hc₀
    (fun D hD x hx y hy => ⟨(hN D hD x hx y hy).1, (hN D hD x hx y hy).2.1, (hN D hD x hx y hy).2.2.2.1⟩)
    (by omega) (by omega) (by omega) (by omega)
  have h1 := Nat.le_ceil subringMvPolynomial_2
  have h2 : ((⌈subringMvPolynomial_2⌉₊ : ℕ) : ℝ) ≤ ((c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈subringMvPolynomial_2⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  linarith

end PureShimura.InvariantKernel
