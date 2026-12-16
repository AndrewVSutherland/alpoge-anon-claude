import Mathlib
import P.InvariantKernelsAndNorms.RootOfUnityAverages.NhdsCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix Complex
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition
open AutomorphicForms (Bd adjoinEqA StarCastGtCondition cardEqT kroneckerMapEqTrace)
open MeasureTheory Metric

theorem differentiableGtSum {m : ℕ} {ι : Type} (u : Finset ι) (F : ι → (Fin m → ℂ) → ℂ)
    (h : ∀ i, Differentiable ℂ (F i)) : Differentiable ℂ (fun Z => ∑ i ∈ u, F i Z) := by
  have := Differentiable.sum (u := u) (A := F) (fun i _ => h i)
  convert this using 1
  ext Z
  simp [Finset.sum_apply]

theorem differentiableGtProd_3 {m : ℕ} {ι : Type} (u : Finset ι) (F : ι → (Fin m → ℂ) → ℂ)
    (h : ∀ i, Differentiable ℂ (F i)) : Differentiable ℂ (fun Z => ∏ i ∈ u, F i Z) := by
  classical
  refine Finset.induction_on u (by simp only [Finset.prod_empty]; exact differentiable_const _) ?_
  intro a s ha ih
  simp only [Finset.prod_insert ha]
  exact (h a).mul ih

theorem differentiableGtMul {m : ℕ} (C : FlipCondition m ℂ) (A : (Fin m → ℂ) → FlipCondition m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (C * A Z) i j) := by
  simp only [Matrix.mul_apply]
  exact differentiableGtSum _ (fun l Z => C i l * A Z l j) (fun l => (hA l j).const_mul _)

theorem differentiableGtMul_4 {m : ℕ} (C : FlipCondition m ℂ) (A : (Fin m → ℂ) → FlipCondition m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (A Z * C) i j) := by
  simp only [Matrix.mul_apply]
  exact differentiableGtSum _ (fun l Z => A Z i l * C l j) (fun l => (hA i l).mul_const _)

theorem differentiableGtMul_3 {m : ℕ} (A B : (Fin m → ℂ) → FlipCondition m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) (hB : ∀ i j, Differentiable ℂ (fun Z => B Z i j)) (i j : Fin m) :
    Differentiable ℂ (fun Z => (A Z * B Z) i j) := by
  simp only [Matrix.mul_apply]
  exact differentiableGtSum _ (fun l Z => A Z i l * B Z l j) (fun l => (hA i l).mul (hB l j))

theorem differentiableGtDet_3 {m : ℕ} (A : (Fin m → ℂ) → FlipCondition m ℂ)
    (hA : ∀ i j, Differentiable ℂ (fun Z => A Z i j)) : Differentiable ℂ (fun Z => (A Z).det) := by
  simp only [Matrix.det_apply']
  exact differentiableGtSum _ (fun σ Z => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A Z (σ i) i)
    (fun σ => (differentiableGtProd_3 _ (fun i Z => A Z (σ i) i) (fun i => hA _ _)).const_mul _)

theorem differentiableGt_11 (D : Dt) (i j : Fin D.n) : Differentiable ℂ (fun Z : MatrixMvPolynomialCondition D.n ℂ => ad D.L ℂ Z i j) := by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact differentiableGtSum _ (fun l Z => Z l * ((D.L.c l).map (Int.cast : ℤ → ℂ)) i j) (fun l => (differentiable_apply l).mul_const _)

theorem differentiableGt_7 (D : Dt) (i j : Fin D.n) : Differentiable ℂ (fun Z : MatrixMvPolynomialCondition D.n ℂ => D.e2 Z i j) := by
  have h2 : ∀ i j, Differentiable ℂ (fun Z : MatrixMvPolynomialCondition D.n ℂ => (ad D.L ℂ Z ^ 2) i j) := by
    intro i j
    simp only [sq]
    exact differentiableGtMul_3 _ _ (differentiableGt_11 D) (differentiableGt_11 D) i j
  simp only [Dt.e2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((differentiable_const _).add (differentiableGt_11 D i j)).add ((h2 i j).const_mul _)

theorem castGtGt (D : Dt) (M : FlipCondition D.n ℂ) : D.OpensDifferentiableAtToMulData (fun x => D.castGt M x) := by
  refine ⟨fun Z => (D.natDegreeNeEval_2 D.y₀ * M * D.e2 Z * D.natDegreeNeEval_2 D.y₀ + (1 - D.natDegreeNeEval_2 D.y₀)).det, ?_, fun y _ => rfl⟩
  apply Differentiable.differentiableOn
  apply differentiableGtDet_3
  intro i j
  simp only [Matrix.add_apply]
  exact (differentiableGtMul_4 _ _ (differentiableGtMul _ _ (differentiableGt_7 D)) i j).add (differentiable_const _)

theorem castGtIdentity_5 (D : Dt) (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (x y : MatrixMvPolynomialCondition D.n ℝ)
    (hJImpl : D.castGt (kroneckerMapEqTrace D y) x ≠ 0) (hg : 0 < AutomorphicForms.cardEqT D y) :
    idealEqLog D k f x = ‖f x * D.castGt (kroneckerMapEqTrace D y) x ^ k / ((√(AutomorphicForms.cardEqT D y ^ k) : ℝ) : ℂ)‖ * √(matrixZMod D x y ^ k) := by
  have hJ0Impl : 0 < ‖D.castGt (kroneckerMapEqTrace D y) x‖ := norm_pos_iff.2 hJImpl
  have hgx : 0 ≤ AutomorphicForms.cardEqT D x := by
    show 0 ≤ ‖D.castGt (kroneckerMapEqTrace D x) x‖
    exact norm_nonneg _
  have hs : 0 < √(AutomorphicForms.cardEqT D y ^ k) := Real.sqrt_pos.2 (pow_pos hg k)
  unfold idealEqLog matrixZMod
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [div_pow, mul_pow, Real.sqrt_div' _ (pow_nonneg (sq_nonneg ‖D.castGt (kroneckerMapEqTrace D y) x‖) k),
    Real.sqrt_mul (pow_nonneg hgx k),
    show (‖D.castGt (kroneckerMapEqTrace D y) x‖ ^ 2) ^ k = (‖D.castGt (kroneckerMapEqTrace D y) x‖ ^ k) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg (norm_nonneg _) k)]
  field_simp

theorem powBoundInProof_861 (c₀ k : ℕ) (hk : 0 < k) : (1 + 1 / (k : ℝ)) ^ (c₀ * k) ≤ 3 ^ c₀ := by
  have hMulNonneg : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / k) := by
    have := Real.add_one_le_exp (1 / (k : ℝ)); linarith
  have h2 : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / k) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  rw [mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h2 c₀

theorem mulLePow_84 (N : ℕ) {d : ℝ} (hd : 0 ≤ d) : 1 - N * d ≤ 1 / (1 + d) ^ N := by
  have h1 : (1 + d) ^ N ≤ Real.exp (N * d) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by have := Real.add_one_le_exp d; linarith) N
  have h2 : Real.exp (-(N * d)) ≤ 1 / (1 + d) ^ N := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h1
  have h3 := Real.add_one_le_exp (-(N * d))
  linarith

theorem posDefInProof_12 (D : Dt) {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) : (D.summableGtExp x).PosDef := by
  have h1 : x ∈ pts D.L := connectedComponentIn_subset (pts D.L) D.y₀ hx
  simp only [pts, Set.mem_ofPred_eq] at h1
  exact h1.2

theorem valueNonneg_134 (D : Dt) {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ instValuationSubringMax D x v := by
  have h := (posDefInProof_12 D hx).posSemidef.dotProduct_mulVec_nonneg v
  simpa [instValuationSubringMax] using h

set_option maxHeartbeats 1000000 in
theorem torsionPoints_16 : MatrixConditionMatrixCondition_4 := by
  intro hMulDistinct_2 torsionPoints_5 torsionPoints_36 n
  obtain ⟨c₀, hc₀, hN⟩ := torsionPoints_5 n
  obtain ⟨c₁, hc₁, hC⟩ := torsionPoints_36 n
  refine ⟨c₁ + 2 * 3 ^ c₀ * c₁ + c₀ + 1, ?_⟩
  intro D hDn t k f r hRA httImpl hf hk hr hbdImpl x hx y hy hclImpl
  have hCr : ((c₁ + 2 * 3 ^ c₀ * c₁ + c₀ + 1 : ℕ) : ℝ) = (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by push_cast; ring
  rw [hCr]
  have distInProof_15 : y ∈ D.X := hy.1
  have hAddLeX : x ∈ D.X := hx.1
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hMaxEqLeMaxLeft_2 : (1 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
  have hHconj : (1 : ℝ) ≤ c₀ := by exact_mod_cast hc₀
  have h3 : (1 : ℝ) ≤ 3 ^ c₀ := one_le_pow₀ (by norm_num)
  have hnx : idealEqLog D k f x ≤ 1 := hbdImpl x hx
  have hny : idealEqLog D k f y ≤ 1 := hbdImpl y hy
  have hCasesZeroNonneg : 0 ≤ idealEqLog D k f x := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have hNyNonneg : 0 ≤ idealEqLog D k f y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  by_cases hbig : 1 ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k * r
  · exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  push Not at hbig
  have hcomapImpl : (1 : ℝ) ≤ (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by
    have : (0 : ℝ) ≤ 2 * 3 ^ c₀ * c₁ := by positivity
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
    linarith
  have hFinrankEqBy_2 : (1 : ℝ) ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k := one_le_mul_of_one_le_of_one_le hcomapImpl hk1Impl
  have hr1 : r < 1 := by
    calc r = 1 * r := (one_mul r).symm
      _ ≤ (((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k) * r := mul_le_mul_of_nonneg_right hFinrankEqBy_2 hr
      _ < 1 := hbig
  have hMulEqBy_64 : (c₁ : ℝ) * k * r < 1 := by
    have hcCImpl : (c₁ : ℝ) ≤ (c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1 := by
      have : (0 : ℝ) ≤ 2 * 3 ^ c₀ * c₁ := by positivity
      have : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
      linarith
    calc (c₁ : ℝ) * k * r ≤ ((c₁ : ℝ) + 2 * 3 ^ c₀ * c₁ + c₀ + 1) * k * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcCImpl hkInProof.le) hr
      _ < 1 := hbig
  have hrrImpl : r ^ 2 ≤ k * r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1.le hr
      _ ≤ k * r := mul_le_mul_of_nonneg_right hk1Impl hr
  have hrr1 : r ^ 2 ≤ r := by
    calc r ^ 2 = r * r := sq r
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hr1.le hr
      _ = r := one_mul r
  have hInv : IsAlgebraicInlIdentityCondition D t y := ⟨hRA, httImpl, hy.2, distInProof_15⟩
  obtain ⟨d, -, -, β, χ, hch⟩ := hC D hDn t y hInv
  have hDLtQ : derivLogDeriv D y x ≤ r ^ 2 := hclImpl.2
  have hDistBound_15 : 0 ≤ derivLogDeriv D y x := valueNonneg_134 D distInProof_15 _
  have hsym : derivLogDeriv D y x = derivLogDeriv D x y := ((hMulDistinct_2 D y distInProof_15).2.2.1 x hAddLeX).2.2.1
  have carrierInProof_18 : (c₁ : ℝ) * derivLogDeriv D y x < 1 := by
    have e1 : (c₁ : ℝ) * derivLogDeriv D y x ≤ c₁ * r ^ 2 := mul_le_mul_of_nonneg_left hDLtQ (by positivity)
    have e2 := mul_le_mul_of_nonneg_left hrrImpl (by positivity : (0 : ℝ) ≤ c₁)
    linarith
  obtain ⟨a₀, ha₀, hxa⟩ := hch.gEqInl.2 x hx carrierInProof_18
  have hValueEqZero_20 : χ 0 = y := hch.gEqInl.1
  have hMemBallSelfIdentity_2 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) 1 := mem_ball_self one_pos
  have hAddZeroIdentity := hch.pt 0 hMemBallSelfIdentity_2
  have hBall_5 := hch.pt a₀ ha₀
  have hNormEqBy_18 : ‖a₀‖ ^ 2 ≤ c₁ * derivLogDeriv D x y := by
    have := ((hBall_5.2.2) 0 hMemBallSelfIdentity_2).1
    rwa [sub_zero, hxa, hValueEqZero_20] at this
  have hNormEqBy_26 : ‖a₀‖ ≤ c₁ * r := by
    have h2 : ‖a₀‖ ^ 2 ≤ ((c₁ : ℝ) * r) ^ 2 := by
      rw [← hsym] at hNormEqBy_18
      calc ‖a₀‖ ^ 2 ≤ c₁ * derivLogDeriv D y x := hNormEqBy_18
        _ ≤ c₁ * r ^ 2 := mul_le_mul_of_nonneg_left hDLtQ (by positivity)
        _ = 1 * (c₁ * r ^ 2) := (one_mul _).symm
        _ ≤ c₁ * (c₁ * r ^ 2) := mul_le_mul_of_nonneg_right hMaxEqLeMaxLeft_2 (by positivity)
        _ = ((c₁ : ℝ) * r) ^ 2 := by ring
    calc ‖a₀‖ = √(‖a₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(((c₁ : ℝ) * r) ^ 2) := Real.sqrt_le_sqrt h2
      _ = c₁ * r := Real.sqrt_sq (by positivity)
  have hJne : ∀ x' ∈ D.X, D.castGt (kroneckerMapEqTrace D y) x' ≠ 0 := fun x' hx' => ((hMulDistinct_2 D y distInProof_15).2.2.1 x' hx').2.1
  have hg : 0 < AutomorphicForms.cardEqT D y := by
    show 0 < ‖D.castGt (kroneckerMapEqTrace D y) y‖
    exact norm_pos_iff.2 (hJne y distInProof_15)
  obtain ⟨φ, hHasDerivAtEqDifferentiableAt, hφ⟩ := ((hMulDistinct_2 D y distInProof_15).1 f).1 hf
  obtain ⟨ψ, differentiableOnInProof_13, hψ⟩ := ((hMulDistinct_2 D y distInProof_15).1 (fun x' => D.castGt (kroneckerMapEqTrace D y) x')).1 (castGtGt D (kroneckerMapEqTrace D y))
  set s : ℂ := ((√(AutomorphicForms.cardEqT D y ^ k) : ℝ) : ℂ) with hs
  set F : (Fin d → ℂ) → ℂ := fun b => φ (β b) * ψ (β b) ^ k / s with hArgIdentity
  have hFeqImpl : ∀ b ∈ ball (0 : Fin d → ℂ) 1, F b = f (χ b) * D.castGt (kroneckerMapEqTrace D y) (χ b) ^ k / s := by
    intro b hb
    have hpb := hch.pt b hb
    have hPowEqLtTwoPowSelf : χ b ∈ D.X := hpb.1.1
    rw [hArgIdentity]
    simp only
    rw [← hpb.2.1, ← hφ _ hPowEqLtTwoPowSelf, ← hψ _ hPowEqLtTwoPowSelf]
  have hmaps : Set.MapsTo β (ball 0 1) (D.co y '' D.X) := fun b hb => ⟨χ b, (hch.pt b hb).1.1, (hch.pt b hb).2.1⟩
  have finiteDimensionalInProof_43 : DifferentiableOn ℂ F (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (fun b => φ (β b)) (ball 0 1) := hHasDerivAtEqDifferentiableAt.comp β.differentiable.differentiableOn hmaps
    have h2 : DifferentiableOn ℂ (fun b => ψ (β b)) (ball 0 1) := differentiableOnInProof_13.comp β.differentiable.differentiableOn hmaps
    have h3 : DifferentiableOn ℂ (fun b => φ (β b) * ψ (β b) ^ k) (ball 0 1) := h1.mul (h2.pow k)
    rw [hArgIdentity]
    simp only [div_eq_mul_inv]
    exact h3.mul_const s⁻¹
  have hMatrixZModIdentity_5 : ∀ b ∈ ball (0 : Fin d → ℂ) 1, idealEqLog D k f (χ b) = ‖F b‖ * √(matrixZMod D (χ b) y ^ k) := by
    intro b hb
    rw [hFeqImpl b hb]
    exact castGtIdentity_5 D k f (χ b) y (hJne _ (hch.pt b hb).1.1) hg
  have hk1' : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hkInProof]; exact hk1Impl
  have hk0Impl : (0 : ℝ) < 1 / k := by positivity
  have modelInProof_49 : ∀ b ∈ ball (0 : Fin d → ℂ) (1 / k), ‖F b‖ ≤ 3 ^ c₀ := by
    intro b hb
    have hb1 : b ∈ ball (0 : Fin d → ℂ) 1 := ball_subset_ball hk1' hb
    have hpb := hch.pt b hb1
    have hPowEqLtTwoPowSelf : χ b ∈ D.X := hpb.1.1
    have hnb : idealEqLog D k f (χ b) ≤ 1 := hbdImpl _ hpb.1
    have hbnImpl : ‖b‖ < 1 / k := by rwa [mem_ball, dist_zero_right] at hb
    have hByIdentity_305 : derivLogDeriv D y (χ b) ≤ 1 / k := by
      have h := (hAddZeroIdentity.2.2 b hb1).2
      rw [hValueEqZero_20, zero_sub, norm_neg] at h
      have hIfPosIdentity : ‖b‖ ≤ 1 := le_trans hbnImpl.le hk1'
      calc derivLogDeriv D y (χ b) ≤ ‖b‖ ^ 2 := h
        _ = ‖b‖ * ‖b‖ := sq _
        _ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left hIfPosIdentity (norm_nonneg _)
        _ = ‖b‖ := mul_one _
        _ ≤ 1 / k := hbnImpl.le
    have hValueNonnegIdentity_6 : 0 ≤ derivLogDeriv D y (χ b) := valueNonneg_134 D distInProof_15 _
    obtain ⟨kInProof, -, algebraMapInProof_151, -⟩ := hN D hDn (χ b) hPowEqLtTwoPowSelf y distInProof_15
    have hk' : 1 ≤ matrixZMod D (χ b) y ^ k * (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by
      calc (1 : ℝ) ≤ (matrixZMod D (χ b) y * (1 + derivLogDeriv D y (χ b)) ^ c₀) ^ k := one_le_pow₀ algebraMapInProof_151
        _ = matrixZMod D (χ b) y ^ k * (1 + derivLogDeriv D y (χ b)) ^ (c₀ * k) := by rw [mul_pow, ← pow_mul]
        _ ≤ matrixZMod D (χ b) y ^ k * (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by gcongr
    have hE := powBoundInProof_861 c₀ k hk
    rw [hMatrixZModIdentity_5 b hb1] at hnb
    have hMatrixZModEqPowPos : 0 < matrixZMod D (χ b) y ^ k := pow_pos kInProof k
    have hsq : ‖F b‖ ^ 2 * matrixZMod D (χ b) y ^ k ≤ 1 := by
      have h := pow_le_one₀ (n := 2) (by positivity) hnb
      rwa [mul_pow, Real.sq_sqrt hMatrixZModEqPowPos.le] at h
    have hClosedBallMembership : (0 : ℝ) ≤ (1 + 1 / (k : ℝ)) ^ (c₀ * k) := by positivity
    have e1 := mul_le_mul_of_nonneg_left hk' (sq_nonneg ‖F b‖)
    have e2 := mul_le_mul_of_nonneg_right hsq hClosedBallMembership
    have famCondition_2 : (3 : ℝ) ^ c₀ ≤ (3 ^ c₀ : ℝ) ^ 2 := le_self_pow₀ h3 two_ne_zero
    have hMap_2 : ‖F b‖ ^ 2 ≤ (3 ^ c₀ : ℝ) ^ 2 := by linarith
    calc ‖F b‖ = √(‖F b‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((3 ^ c₀ : ℝ) ^ 2) := Real.sqrt_le_sqrt hMap_2
      _ = 3 ^ c₀ := Real.sqrt_sq (by positivity)
  have hHasStrictFDerivAtEqBy : DifferentiableOn ℂ F (ball 0 (1 / k)) := finiteDimensionalInProof_43.mono (ball_subset_ball hk1')
  have hmapImpl : Set.MapsTo F (ball 0 (1 / k)) (closedBall (F 0) (2 * 3 ^ c₀)) := by
    intro b hb
    rw [mem_closedBall, dist_eq_norm]
    have h0 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) (1 / k) := mem_ball_self hk0Impl
    calc ‖F b - F 0‖ ≤ ‖F b‖ + ‖F 0‖ := norm_sub_le _ _
      _ ≤ 3 ^ c₀ + 3 ^ c₀ := add_le_add (modelInProof_49 b hb) (modelInProof_49 0 h0)
      _ = 2 * 3 ^ c₀ := by ring
  have hByIdentity_234 : a₀ ∈ ball (0 : Fin d → ℂ) (1 / k) := by
    rw [mem_ball, dist_zero_right, lt_div_iff₀ hkInProof]
    calc ‖a₀‖ * k ≤ c₁ * r * k := mul_le_mul_of_nonneg_right hNormEqBy_26 hkInProof.le
      _ = c₁ * k * r := by ring
      _ < 1 := hMulEqBy_64
  have hDistLeDivMulDistOfMapsToBall := dist_le_div_mul_dist_of_mapsTo_ball hHasStrictFDerivAtEqBy hmapImpl hByIdentity_234
  rw [dist_zero_right, dist_eq_norm, div_div_eq_mul_div, div_one] at hDistLeDivMulDistOfMapsToBall
  have hxv : idealEqLog D k f x = ‖F a₀‖ * √(matrixZMod D x y ^ k) := by rw [← hxa]; exact hMatrixZModIdentity_5 a₀ ha₀
  have hMatrixZModIdentity_7 : matrixZMod D y y = 1 := by
    show AutomorphicForms.cardEqT D y * AutomorphicForms.cardEqT D y / ‖D.castGt (kroneckerMapEqTrace D y) y‖ ^ 2 = 1
    have e : AutomorphicForms.cardEqT D y = ‖D.castGt (kroneckerMapEqTrace D y) y‖ := rfl
    rw [← e]; field_simp
  have hyv : idealEqLog D k f y = ‖F 0‖ := by
    rw [← hValueEqZero_20, hMatrixZModIdentity_5 0 hMemBallSelfIdentity_2, hValueEqZero_20, hMatrixZModIdentity_7, one_pow, Real.sqrt_one, mul_one]
  obtain ⟨kInProof, algebraMapInProof_148, algebraMapInProof_151, -⟩ := hN D hDn x hAddLeX y distInProof_15
  have hMatrixZModEqBy : matrixZMod D x y ≤ 1 := by
    have : 0 ≤ derivLogDeriv D y x / c₀ := div_nonneg hDistBound_15 (Nat.cast_nonneg _)
    calc matrixZMod D x y = matrixZMod D x y * 1 := (mul_one _).symm
      _ ≤ matrixZMod D x y * (1 + derivLogDeriv D y x / c₀) := mul_le_mul_of_nonneg_left (by linarith) kInProof.le
      _ ≤ 1 := algebraMapInProof_148
  set P := √(matrixZMod D x y ^ k) with hP
  have hu0 : 0 ≤ matrixZMod D x y ^ k := pow_nonneg kInProof.le k
  have hu1 : matrixZMod D x y ^ k ≤ 1 := pow_le_one₀ kInProof.le hMatrixZModEqBy
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hP1 : P ≤ 1 := Real.sqrt_le_one.2 hu1
  have hAsIdealIff : matrixZMod D x y ^ k ≤ P := by
    have := Real.mul_self_sqrt hu0
    rw [← hP] at this
    calc matrixZMod D x y ^ k = P * P := this.symm
      _ ≤ P * 1 := mul_le_mul_of_nonneg_left hP1 hP0
      _ = P := mul_one P
  have hlowImpl : 1 / (1 + derivLogDeriv D y x) ^ (c₀ * k) ≤ matrixZMod D x y ^ k := by
    have h1 : (1 : ℝ) ≤ matrixZMod D x y ^ k * (1 + derivLogDeriv D y x) ^ (c₀ * k) := by
      calc (1 : ℝ) ≤ (matrixZMod D x y * (1 + derivLogDeriv D y x) ^ c₀) ^ k := one_le_pow₀ algebraMapInProof_151
        _ = matrixZMod D x y ^ k * (1 + derivLogDeriv D y x) ^ (c₀ * k) := by rw [mul_pow, ← pow_mul]
    rw [div_le_iff₀ (by positivity)]
    exact h1
  have hLamEqBy_7 := mulLePow_84 (c₀ * k) hDistBound_15
  push_cast at hLamEqBy_7
  have h1P : 1 - P ≤ c₀ * k * r := by
    have : (c₀ : ℝ) * k * derivLogDeriv D y x ≤ c₀ * k * r := by
      have : derivLogDeriv D y x ≤ r := le_trans hDLtQ hrr1
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hF0 : ‖F 0‖ ≤ 1 := by rw [← hyv]; exact hny
  have hNormEqNormNonneg : 0 ≤ ‖F 0‖ := norm_nonneg _
  have hw := abs_norm_sub_norm_le (F a₀) (F 0)
  rw [abs_le] at hw
  rw [hxv, hyv]
  have hw0 : 0 ≤ ‖F a₀ - F 0‖ := norm_nonneg _
  have hfin : ‖F a₀ - F 0‖ ≤ 2 * 3 ^ c₀ * c₁ * k * r := by
    calc ‖F a₀ - F 0‖ ≤ 2 * 3 ^ c₀ * k * ‖a₀‖ := hDistLeDivMulDistOfMapsToBall
      _ ≤ 2 * 3 ^ c₀ * k * (c₁ * r) := by gcongr
      _ = 2 * 3 ^ c₀ * c₁ * k * r := by ring
  have hMulNonneg : 0 ≤ (k : ℝ) * r := by positivity
  rw [abs_le]
  have hMulEqMulNonneg_49 : (0 : ℝ) ≤ c₁ * (k * r) := mul_nonneg (Nat.cast_nonneg _) hMulNonneg
  have hMulEqMulNonneg_41 : (0 : ℝ) ≤ c₀ * (k * r) := mul_nonneg (Nat.cast_nonneg _) hMulNonneg
  constructor
  · linarith [hMulEqMulNonneg_49, hMulEqMulNonneg_41, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - ‖F 0‖) (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg (by linarith : (0:ℝ) ≤ ‖F a₀ - F 0‖ + (‖F a₀‖ - ‖F 0‖)) hP0,
      mul_nonneg hNormEqNormNonneg (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - P)]
  · linarith [hMulEqMulNonneg_49, hMulEqMulNonneg_41, mul_nonneg (by linarith : (0:ℝ) ≤ ‖F a₀ - F 0‖ - (‖F a₀‖ - ‖F 0‖)) hP0,
      mul_nonneg hNormEqNormNonneg (by linarith : (0:ℝ) ≤ 1 - P), mul_nonneg hw0 (by linarith : (0:ℝ) ≤ 1 - P)]

end PureShimura.InvariantKernel
