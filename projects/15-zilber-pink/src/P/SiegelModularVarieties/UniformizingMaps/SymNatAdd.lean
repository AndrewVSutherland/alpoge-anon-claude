import P.SiegelModularVarieties.UniformizingMaps.SymIdentity
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def MatrixMulApplyCondition {m n : Type} (b : ℝ) (A : Matrix m n ℝ) : Prop := ∀ i j, |A i j| ≤ b
theorem MatrixMulApplyCondition.mul {m n : Type} {a b : ℝ} {A : Matrix m (Fin g) ℝ} {B : Matrix (Fin g) n ℝ} (h : MatrixMulApplyCondition a A) (h' : MatrixMulApplyCondition b B) :
    MatrixMulApplyCondition (g * (a * b)) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun k _ => ?_).trans (by simp))
  rw [abs_mul]
  exact mul_le_mul (h i k) (h' k j) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
theorem mulBoundInProof_424 {δ : ℝ} {B : Matrix (Fin g) (Fin g) ℝ} (h : MatrixMulApplyCondition δ B) (m : Fin g → ℝ) :
    -(g * δ * (m ⬝ᵥ m)) ≤ m ⬝ᵥ B *ᵥ m := by
  have h1 : ∑ i, ∑ j, -(δ / 2 * (m i * m i + m j * m j)) ≤ m ⬝ᵥ B *ᵥ m := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    obtain ⟨a, b⟩ := abs_le.1 (h i j)
    nlinarith [mul_nonneg (show 0 ≤ δ + B i j by linarith) (sq_nonneg (m i + m j)),
      mul_nonneg (show 0 ≤ δ - B i j by linarith) (sq_nonneg (m i - m j))]
  refine le_trans (le_of_eq ?_) h1
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, dotProduct]
  rw [Finset.sum_congr rfl fun x _ => mul_left_comm (m x) (g : ℝ) (m x),
    ← Finset.mul_sum Finset.univ (fun x => m x * m x) (g : ℝ)]
  ring
theorem mulSumSumLeSum {X : ℝ} (hX : 1 ≤ X) {Y : Matrix (Fin g) (Fin g) ℝ} {A : Matrix (Fin g) (Fin r) ℝ}
    (hY : ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ Y *ᵥ m)) (hZImpl : MatrixMulApplyCondition X (Y * A)) : MatrixMulApplyCondition ((g + 1) * X ^ 2) A := fun k i => by
  have h1 : ∑ l, A l i * A l i ≤ X * ∑ l, A l i * (Y * A) l i := hY fun l => A l i
  have h2 : X * ∑ l, A l i * (Y * A) l i ≤ ∑ l, (A l i * A l i / 2 + X ^ 4 / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have h3 := mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hZImpl l i)).1 (abs_le.1 (hZImpl l i)).2) (sq_nonneg X)
    nlinarith [sq_nonneg (A l i - X * (Y * A) l i)]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h2
  have h4 := Finset.single_le_sum (f := fun l => A l i * A l i) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k)
  have h5 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have h6Impl : 0 ≤ ((g : ℝ) ^ 2 + g + 1) * X ^ 4 := by positivity
  nlinarith

theorem submatrixIdentity_40 {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) : ∃ A : Matrix (Fin g) (Fin r) ℝ,
    (zzImpl T).map im = (rankLeMinpoly T).map im * A ∧
      (ssImpl T).map im = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map im - Aᵀ * ((rankLeMinpoly T).map im * A) := by
  have hτ : rankLeMinpoly T ∈ pNeEval g := hT.2
  have h1 : (zzImpl T).map im = (rankLeMinpoly T).map im * (((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im) :=
    (Matrix.mul_nonsing_inv_cancel_left _ _ hτ.2.det_pos.ne'.isUnit).symm
  refine ⟨_, h1, ?_⟩
  rw [ssImpl, morGt, toRows₂_fromRows]
  generalize ((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im = A at h1
  have h2 : ((zzImpl T).map im)ᵀ * A = Aᵀ * (zzImpl T).map im := by
    rw [h1, transpose_mul, (hτ.1.map im).eq, Matrix.mul_assoc]
  rw [← h1]
  ext i j
  have h3 := congrFun (congrFun h2 i) j
  simp only [Matrix.mul_apply, transpose_apply, map_apply] at h3
  simp [Matrix.mul_apply, matrixInProof_12, im_sum, h3]
  ring

theorem symLeMin {G : ℕ} {v : submoduleInProof_9 G} {X : ℝ} (h : ∀ p, ‖v p‖ ≤ X) (i j : Fin G) : ‖sym v i j‖ ≤ X := by
  by_cases e : i ≤ j
  · simp only [sym, of_apply, dif_pos e, h]
  · simp only [sym, of_apply, dif_neg e, h]
theorem symIdentity_57 (v : submoduleInProof_9 (g + r)) : sym (isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym v))) = rankLeMinpoly (sym v) := symIdentity_2 ((symIdentity_12 v).submatrix _)

theorem addMembership_42 {v z : submoduleInProof_9 (g + r)} {X : ℝ} (hvImpl : v ∈ submoduleZModIdentity g r) (hX : 1 ≤ X) (h : SymExpCondition v X)
    (hz : ‖z‖ * ((1 + 4 * g * (g + 1)) ^ 2 * X ^ 4) ≤ 1) : v + z ∈ submoduleZModIdentity g r ∧ SymExpCondition (v + z) (3 * X) := by
  obtain ⟨⟨-, h1⟩, h2, h3⟩ := h
  rw [symIdentity_57] at h1
  have g0Impl : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have z0 := norm_nonneg z
  have x2Impl : X ≤ X ^ 2 := le_self_pow₀ hX two_ne_zero
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (g + 1) * (2 * X) ^ 2 := ⟨_, rfl⟩
  have b1Impl : 2 * X ≤ β := by rw [hβ]; nlinarith [mul_nonneg g0Impl (sq_nonneg (2 * X))]
  have b2Impl : ‖z‖ * (1 + g * β) ^ 2 ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ z0) hz
    rw [show X ^ 4 = (X ^ 2) ^ 2 by ring, ← mul_pow]
    exact pow_le_pow_left₀ (by rw [hβ]; positivity) (by rw [hβ]; nlinarith) 2
  have b3Impl : 0 ≤ ‖z‖ * (g * β) := mul_nonneg z0 (mul_nonneg g0Impl (by linarith))
  have b4Impl : 0 ≤ ‖z‖ * (g * β) ^ 2 := by positivity
  have pointSubmoduleLePow : ‖z‖ ≤ 1 := by nlinarith
  have phiInProof : 2 * X * (g * ‖z‖) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left b1Impl (mul_nonneg z0 g0Impl)
    nlinarith
  have e : sym (v + z) = sym v + sym z := by simpa only [one_smul] using symIdentity_32 v z 1
  have d : ∀ i j, |(sym z i j).im| ≤ ‖z‖ := fun i j => (abs_im_le_norm _).trans (symLeMin (norm_le_pi_norm z) i j)
  have p2 : ∀ p, ‖(v + z) p‖ ≤ 2 * X := fun p =>
    (norm_add_le (v p) (z p)).trans (by linarith [h2 p, norm_le_pi_norm z p])
  have mvPolynomialInProof_12 : (rankLeMinpoly (sym (v + z))).map im = (rankLeMinpoly (sym v)).map im + (rankLeMinpoly (sym z)).map im := by rw [e]; rfl
  have eZ : (zzImpl (sym (v + z))).map im = (zzImpl (sym v)).map im + (zzImpl (sym z)).map im := by rw [e]; rfl
  have detLaw : MatrixMulApplyCondition ‖z‖ ((rankLeMinpoly (sym z)).map im) := fun i j => d _ _
  have derivationInProof_3 : MatrixMulApplyCondition ‖z‖ ((zzImpl (sym z)).map im) := fun i j => d _ _
  have m0 : ∀ m : Fin g → ℝ, 0 ≤ m ⬝ᵥ m := fun m => Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)
  have up : ∀ {a b q s : ℝ}, 0 ≤ s → 0 < a → a ≤ b → s ≤ a * q → s ≤ b * q := fun s0 a0 differentiableOnIdentity k =>
    k.trans (mul_le_mul_of_nonneg_right differentiableOnIdentity (nonneg_of_mul_nonneg_right (s0.trans k) a0))
  have p1 : ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ 2 * X * (m ⬝ᵥ (rankLeMinpoly (sym (v + z))).map im *ᵥ m) := fun m => by
    have k1Impl := mul_le_mul_of_nonneg_left (mulBoundInProof_424 detLaw m) (show 0 ≤ 2 * X by linarith)
    have k2Impl := mul_le_mul_of_nonneg_right phiInProof (m0 m)
    rw [mvPolynomialInProof_12, add_mulVec, dotProduct_add]
    linarith [h1 m]
  have subIsSymm : (rankLeMinpoly (sym (v + z))).IsSymm := (symIdentity_12 _).submatrix _
  have hv' : v + z ∈ submoduleZModIdentity g r := ⟨symIdentity_12 _, subIsSymm, PosDef.of_dotProduct_mulVec_pos (subIsSymm.map im) fun m hm =>
    pos_of_mul_pos_right ((lt_of_le_of_ne (m0 m) fun k => hm (dotProduct_self_eq_zero.1 k.symm)).trans_le (p1 m))
      (by linarith)⟩
  refine ⟨hv', ⟨fun p => (symLeMin p2 _ _).trans (by linarith), fun m => ?_⟩, fun p => (p2 p).trans (by linarith),
    fun i j => ?_⟩
  · rw [symIdentity_57]
    exact up (m0 m) (by linarith) (by linarith) (p1 m)
  obtain ⟨A, a1, a2⟩ := submatrixIdentity_40 hvImpl
  obtain ⟨A', hSumLeSumIdentity, a2'⟩ := submatrixIdentity_40 hv'
  have c1 : MatrixMulApplyCondition β A := hβ ▸ mulSumSumLeSum (by linarith) (fun m => up (m0 m) (by linarith) (by linarith) (h1 m))
    (a1 ▸ fun i j => ((abs_im_le_norm _).trans (symLeMin h2 _ _)).trans (by linarith))
  have c2 : MatrixMulApplyCondition β A'ᵀ := fun i j => (hβ ▸ mulSumSumLeSum (by linarith) p1
    (hSumLeSumIdentity ▸ fun i j => (abs_im_le_norm _).trans (symLeMin p2 _ _)) : MatrixMulApplyCondition β A') j i
  have s1 : ((rankLeMinpoly (sym v)).map im)ᵀ = (rankLeMinpoly (sym v)).map im := (((symIdentity_12 v).submatrix _).map im).eq
  have s2 := (subIsSymm.map im).eq
  have id : A'ᵀ * ((rankLeMinpoly (sym (v + z))).map im * A') - Aᵀ * ((rankLeMinpoly (sym v)).map im * A) =
      A'ᵀ * (zzImpl (sym z)).map im + ((zzImpl (sym z)).map im)ᵀ * A - A'ᵀ * ((rankLeMinpoly (sym z)).map im * A) := by
    rw [eq_sub_of_add_eq' eZ.symm, eq_sub_of_add_eq' mvPolynomialInProof_12.symm, a1, hSumLeSumIdentity]
    simp only [Matrix.mul_sub, Matrix.sub_mul, transpose_sub, transpose_mul, s1, s2, Matrix.mul_assoc]
    abel
  have f1 := abs_le.1 (c2.mul derivationInProof_3 i j)
  have f2 := abs_le.1 (MatrixMulApplyCondition.mul (A := ((zzImpl (sym z)).map im)ᵀ) (fun i j => derivationInProof_3 j i) c1 i j)
  have f3Impl := abs_le.1 (c2.mul (detLaw.mul c1) i j)
  have f4 := abs_le.1 (d (Fin.natAdd g i) (Fin.natAdd g j))
  have f5 := congrFun (congrFun id i) j
  have pairIdentity_2 := congrFun (congrFun a2 i) j
  have valueEqZero_24 := congrFun (congrFun a2' i) j
  have subgroupRelFderivIdentity : (sym (v + z) (Fin.natAdd g i) (Fin.natAdd g j)).im = (sym v (Fin.natAdd g i) (Fin.natAdd g j)).im +
      (sym z (Fin.natAdd g i) (Fin.natAdd g j)).im := by rw [e]; rfl
  simp only [Matrix.sub_apply, Matrix.add_apply, map_apply, submatrix_apply] at f5 pairIdentity_2 valueEqZero_24
  have subgroupRelFderivIdentity_2 : |(ssImpl (sym (v + z)) i j).im - (ssImpl (sym v) i j).im| ≤ 1 :=
    abs_le.2 ⟨by linarith [f1.2, f2.2, f3Impl.1, f4.1], by linarith [f1.1, f2.1, f3Impl.2, f4.2]⟩
  refine (Real.exp_le_exp.2 (show _ ≤ 1 + |(ssImpl (sym v) i j).im| by
    linarith [abs_sub_abs_le_abs_sub (ssImpl (sym (v + z)) i j).im (ssImpl (sym v) i j).im])).trans ?_
  rw [Real.exp_add]
  exact mul_le_mul (by linarith [Real.exp_one_lt_d9]) (h3 i j) (Real.exp_pos _).le (by norm_num)

theorem expIdentity_10 (t : ℂ) : ‖ex t‖ = Real.exp (-(2 * Real.pi * t.im)) := by
  rw [ex, norm_exp]; simp
theorem intermediateFieldLePow (g : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : Pt g) (X : ℝ) (y : idealMvPowerSeries_2 g → ℝ), 1 ≤ X →
    (∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ τ.map im *ᵥ m)) → ‖intermediateFieldInProof_9 τ y‖ ≤ (C * X) ^ g := by
  have hs := (Real.summable_one_div_int_add_rpow (1 / 2) 2).2 one_lt_two
  refine ⟨5 * ∑' m : ℤ, 1 / |(m : ℝ) + 1 / 2| ^ (2 : ℝ), mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity),
    fun τ X y hX hY => ?_⟩
  have one : ∀ (a : ℝ) (s : Finset ℤ), ∑ m ∈ s, Real.exp (-(((m : ℝ) - a) ^ 2 / X)) ≤
      (5 * ∑' m : ℤ, 1 / |(m : ℝ) + 1 / 2| ^ (2 : ℝ)) * X := fun a s => by
    have h1 := ((Equiv.subRight ⌊a⌋).summable_iff.2 hs).sum_le_tsum s fun _ _ => by
      rw [Function.comp_apply]; positivity
    rw [← (Equiv.subRight ⌊a⌋).tsum_eq, mul_right_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have h2 : ((m - ⌊a⌋ : ℤ) : ℝ) + 1 / 2 ≠ 0 := fun e => by
      have : ((2 * (m - ⌊a⌋) + 1 : ℤ) : ℝ) = 0 := by push_cast at e ⊢; linarith
      have := Int.cast_eq_zero.1 this
      omega
    have h3 := Real.add_one_le_exp (((m : ℝ) - a) ^ 2 / X)
    have h4 := Int.floor_le a
    have h5 := Int.lt_floor_add_one a
    rw [Function.comp_apply, Equiv.subRight_apply, Real.rpow_two, sq_abs, mul_one_div, Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
    rw [mul_add, mul_assoc 5 X, mul_div_cancel₀ _ (by positivity)]
    push_cast
    nlinarith [sq_nonneg ((m : ℝ) - a - (a - ⌊a⌋ + 1 / 2)), sq_nonneg ((m : ℝ) - a)]
  obtain ⟨f, hf⟩ : ∃ f : (Fin g → ℤ) → ℝ, ∀ n, f n = ∏ j, Real.exp (-(((n j : ℝ) - y (.inr j)) ^ 2 / X)) :=
    ⟨_, fun _ => rfl⟩
  have pairIdentity : ∀ n, 0 ≤ f n := fun n => by rw [hf]; positivity
  have f1 : ∀ u : Finset (Fin g → ℤ), ∑ n ∈ u, f n ≤ ((5 * ∑' m : ℤ, 1 / |(m : ℝ) + 1 / 2| ^ (2 : ℝ)) * X) ^ g := by
    intro u
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => u.image (· i))
      (fun n hn => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hn) fun n _ _ => pairIdentity n).trans ?_
    simp only [hf]
    rw [← Finset.prod_univ_sum (fun i => u.image (· i)) fun j (m : ℤ) => Real.exp (-(((m : ℝ) - y (.inr j)) ^ 2 / X))]
    refine (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      fun j _ => one _ _).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have f2 := summable_of_sum_le pairIdentity f1
  refine (tsum_of_norm_bounded f2.hasSum fun n => ?_).trans (f2.tsum_le_of_sum_le f1)
  have h1 := hY fun j => (n j : ℝ) - y (.inr j)
  have h2 : 0 ≤ (fun j => (n j : ℝ) - y (.inr j)) ⬝ᵥ τ.map im *ᵥ fun j => (n j : ℝ) - y (.inr j) :=
    nonneg_of_mul_nonneg_right (le_trans (Finset.sum_nonneg fun i _ => mul_self_nonneg _) h1) (by linarith)
  rw [hf, ← Real.exp_sum]
  refine (expIdentity_10 _).trans_le (Real.exp_le_exp.2 ?_)
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_le_neg_iff, div_le_iff₀ (by linarith)]
  refine le_trans (le_of_eq (by simp only [sq]; rfl)) (h1.trans ?_)
  rw [mul_comm X]
  refine mul_le_mul_of_nonneg_right (le_trans (le_mul_of_one_le_left h2 (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi))
    (le_of_eq ?_)) (by linarith)
  simp [dotProduct, mulVec, im_sum, sub_eq_add_neg]
  ring

theorem normLePow_64 {F : submoduleInProof_9 (g + r) → ℂ} (hF : AnalyticOnNhdCondition_2 F) : ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧
    ∀ v ∈ submoduleZModIdentity g r, ∀ X : ℝ, 1 ≤ X → SymExpCondition v X → ‖F v‖ ≤ C * X ^ n :=
  let ⟨C, n, h⟩ := hF.2
  ⟨|C|, n, abs_nonneg C, fun v hvImpl X hX hs =>
    (h v hvImpl X hX hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩
def subalgebraSubmodule_5 (g r : ℕ) : Subalgebra ℂ (submoduleInProof_9 (g + r) → ℂ) where
  carrier := {F | AnalyticOnNhdCondition_2 F}
  mul_mem' hF hG := by
    obtain ⟨C, n, c0, h⟩ := normLePow_64 hF
    obtain ⟨D, k, -, h'⟩ := normLePow_64 hG
    refine ⟨hF.1.mul hG.1, C * D, n + k, fun v hvImpl X hX hs => ?_⟩
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h v hvImpl X hX hs) (h' v hvImpl X hX hs) (norm_nonneg _) (by positivity)
  add_mem' hF hG := by
    obtain ⟨C, n, c0, h⟩ := normLePow_64 hF
    obtain ⟨D, k, d0, h'⟩ := normLePow_64 hG
    refine ⟨hF.1.add hG.1, C + D, n + k, fun v hvImpl X hX hs => (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add
      ((h v hvImpl X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (Nat.le_add_right _ _)) c0))
      ((h' v hvImpl X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (Nat.le_add_left _ _)) d0))
  algebraMap_mem' c := ⟨analyticOnNhd_const, ‖c‖, 0, fun _ _ _ _ _ => (mul_one _).ge.trans_eq (by rw [pow_zero]; rfl)⟩

theorem fderivGt_8 {F : submoduleInProof_9 (g + r) → ℂ} (hF : AnalyticOnNhdCondition_2 F) (z : submoduleInProof_9 (g + r)) : AnalyticOnNhdCondition_2 fun v => fderiv ℂ F v z := by
  obtain ⟨C, n, -, h⟩ := normLePow_64 hF
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ‖z‖ * (1 + 4 * g * (g + 1)) ^ 2 := ⟨_, rfl⟩
  have mvPolynomialInProof : 0 ≤ K := by rw [hK]; positivity
  refine ⟨fun v hvImpl => ((ContinuousLinearMap.apply ℂ ℂ z).analyticAt _).comp (hF.1 v hvImpl).fderiv,
    C * 3 ^ n * (K + 1), n + 4, fun v hvImpl X hX hs => ?_⟩
  have x0 : 0 < X := by linarith
  have hρ : 0 < ((K + 1) * X ^ 4)⁻¹ := by positivity
  have hm : ∀ t ∈ closedBall (0 : ℂ) ((K + 1) * X ^ 4)⁻¹, v + t • z ∈ submoduleZModIdentity g r ∧ SymExpCondition (v + t • z) (3 * X) := by
    intro t ht
    rw [mem_closedBall_zero_iff, inv_eq_one_div, le_div_iff₀ (by positivity)] at ht
    refine addMembership_42 hvImpl hX hs (le_trans ?_ ht)
    rw [norm_smul, mul_assoc, ← mul_assoc ‖z‖, ← hK]
    gcongr
    linarith
  have hd : DifferentiableOn ℂ (fun t : ℂ => F (v + t • z)) (closure (ball 0 ((K + 1) * X ^ 4)⁻¹)) := fun t ht =>
    ((hF.1 _ (hm t (closure_ball_subset_closedBall ht)).1).differentiableAt.comp t
      ((differentiableAt_id.smul_const z).const_add v)).differentiableWithinAt
  have h1 := norm_deriv_le_of_forall_mem_sphere_norm_le hρ hd.diffContOnCl fun t ht =>
    h _ (hm t (sphere_subset_closedBall ht)).1 _ (by linarith) (hm t (sphere_subset_closedBall ht)).2
  have h2 : HasDerivAt (fun t : ℂ => F (v + t • z)) (fderiv ℂ F v ((1 : ℂ) • z)) 0 :=
    (hF.1 v hvImpl).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
      (((hasDerivAt_id (0 : ℂ)).smul_const z).const_add v) (by simp)
  rw [h2.deriv, one_smul, div_inv_eq_mul] at h1
  exact h1.trans (le_of_eq (by ring))

theorem analyticAtGtSym_6 {G : ℕ} (v : submoduleInProof_9 G) (i j : Fin G) : AnalyticAt ℂ (fun x : submoduleInProof_9 G => sym x i j) v := by
  by_cases e : i ≤ j
  · simp only [sym, of_apply, dif_pos e]; exact analyticAt_pi_iff.1 analyticAt_id _
  · simp only [sym, of_apply, dif_neg e]; exact analyticAt_pi_iff.1 analyticAt_id _

theorem ofAddIdentity : IdealConditionValuationCondition := by
  intro hValuationSubringGtPowerSeries b1Impl g r
  have analyticAtGtPolynomial : ∀ v : submoduleInProof_9 (g + r), AnalyticAt ℂ (fun x : submoduleInProof_9 (g + r) => isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym x))) v := fun v =>
    analyticAt_pi_iff.2 fun p => analyticAtGtSym_6 v _ _
  have hx : ∀ v : submoduleInProof_9 (g + r), v ∈ submoduleZModIdentity g r ↔ isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym v)) ∈ submoduleInProof_11 g := fun v => by
    change _ ↔ sym _ ∈ pNeEval g
    rw [symIdentity_57]
    exact ⟨fun h => h.2, fun h => ⟨symIdentity_12 v, h⟩⟩
  refine ⟨?_, convex_iff_forall_pos.2 fun v hvImpl w hw a b ha hb _ => ⟨symIdentity_12 _, (symIdentity_12 _).submatrix _, ?_⟩,
    subalgebraSubmodule_5 g r, fun _ => Iff.rfl, fun p => ⟨fun v _ => analyticAt_pi_iff.1 analyticAt_id p, 1, 1,
      fun _ _ X _ hs => by simpa using hs.2.1 p⟩, fun F hF z => fderivGt_8 hF z, fun M k => ⟨fun v hvImpl => ?_, ?_⟩,
    fun F ⟨h1, C, n, h2⟩ => ⟨fun v hvImpl => AnalyticAt.comp (f := fun x => isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym x))) (h1 _ ((hx v).1 hvImpl)) (analyticAtGtPolynomial v),
      C, n,
      fun v hvImpl X hX hs => h2 _ ((hx v).1 hvImpl) X hX hs.1⟩⟩
  · rw [show submoduleZModIdentity g r = (fun x => isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym x))) ⁻¹' submoduleInProof_11 g from Set.ext hx]
    exact (hValuationSubringGtPowerSeries g).1.preimage (continuous_iff_continuousAt.2 fun v => (analyticAtGtPolynomial v).continuousAt)
  · convert (hvImpl.2.2.smul ha).add (hw.2.2.smul hb) using 1
    ext i j
    by_cases e : Fin.castAdd r i ≤ Fin.castAdd r j
    · simp only [sym, of_apply, map_apply, submatrix_apply, Matrix.add_apply, Matrix.smul_apply, dif_pos e]; simp
    · simp only [sym, of_apply, map_apply, submatrix_apply, Matrix.add_apply, Matrix.smul_apply, dif_neg e]; simp
  · exact AnalyticAt.comp (f := fun (x : submoduleInProof_9 (g + r)) i j => sym x i j) (((b1Impl g r).1 _ hvImpl).2.2.1 _)
      (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => analyticAtGtSym_6 v i j)
  obtain ⟨C, c0, hC⟩ := intermediateFieldLePow g
  refine ⟨C ^ g, g + r * r * 4, fun v hvImpl X hX ⟨⟨_, h1⟩, _, h3⟩ => ?_⟩
  rw [symIdentity_57] at h1
  beta_reduce
  rw [(((b1Impl g r).1 _ hvImpl).2.2.2 M k).1, ringHomBound, valuationStrictBound_2, norm_mul, norm_mul, expIdentity_10, expIdentity_10, pow_add, ← mul_assoc (C ^ g),
    ← mul_pow, div_ofNat_im, neg_im, ofReal_im, neg_zero, zero_div, mul_zero, neg_zero, Real.exp_zero, one_mul]
  refine mul_le_mul (hC _ X _ hX h1) ?_ (Real.exp_pos _).le (by positivity)
  have h4 : Real.exp (∑ p : Fin r × Fin r, |(ssImpl (sym v) p.1 p.2).im|) ≤ X ^ (r * r) := by
    rw [Real.exp_sum]
    refine (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun p _ => h3 p.1 p.2).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h4 4)
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h5 : ∀ j, inlIdentity k.1 j = 0 ∨ inlIdentity k.1 j = 1 := fun j => by
    rcases k with ⟨_ | p, c⟩
    · exact .inl rfl
    · exact (ite_eq_or_eq _ _ _).symm
  have h6Impl : -((fun j => (inlIdentity k.1 j : ℂ)) ⬝ᵥ ssImpl (sym v) *ᵥ fun j => (inlIdentity k.1 j : ℂ)).im ≤
      ∑ p : Fin r × Fin r, |(ssImpl (sym v) p.1 p.2).im| := by
    simp only [dotProduct, mulVec, Finset.mul_sum, im_sum, ← Finset.sum_neg_distrib, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rcases h5 i with a | a <;> rcases h5 j with b | b <;> simp [a, b, neg_le_abs]
  have h7 : 0 ≤ ∑ p : Fin r × Fin r, |(ssImpl (sym v) p.1 p.2).im| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [div_ofNat_im]
  push_cast
  nlinarith [Real.pi_le_four, Real.pi_pos]

end OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
