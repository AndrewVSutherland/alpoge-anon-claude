module
public import P.ThetaIntegralModels.ThetaConstants.ArithmeticAbelianHeights2
public import P.ThetaIntegralModels.ThetaConstants.Matrix4
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

private theorem detEqProd_3 {m R : Type} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m R) (b : m → Fin 4) (h : ∀ i j, i ≠ j → b j ≤ b i → M i j = 0) :
    M.det = ∏ i, M i i := by
  have hM : M.BlockTriangular b := fun i j hij =>
    h i j (fun e => by subst e; exact lt_irrefl _ hij) hij.le
  have hd : ∀ k, M.toSquareBlock b k = diagonal fun i : {a // b a = k} => M i i := by
    intro k
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [toSquareBlock_def]
    · rw [diagonal_apply_ne _ hij, toSquareBlock_def, of_apply]
      exact h _ _ (fun e => hij (Subtype.ext e)) (by rw [i.2, j.2])
  rw [hM.det_fintype]
  simp_rw [hd, det_diagonal]
  exact Fintype.prod_fiberwise b fun i => M i i

private theorem matrixIdentity_939 (x : arithmeticAbelianHeights_4 g → ℂ) (t : ℂ) (p : arithmeticAbelianHeights g) :
    matrixInProof_68 (x + t • Pi.single (some p) 1) = matrixInProof_68 x + t • matrixInProof_67 p := by
  simp only [matrixInProof_68, matrixInProof_117, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem matrixIdentity_1333 (x : arithmeticAbelianHeights_4 g → ℂ) (t : ℂ) :
    matrixInProof_68 (x + t • Pi.single none 1) = matrixInProof_68 x := by
  simp [matrixInProof_68]

private theorem addIdentity_1038 (p : arithmeticAbelianHeights g) (a c : Fin g) :
    matrixInProof_67 p a c =
      (if p.1.1 = a ∧ p.1.2 = c then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = c then 1 else 0) := by
  simp [matrixInProof_67, Matrix.single_apply]

private theorem addIdentity_1063 (τ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ)
    (p : arithmeticAbelianHeights g) {a c : Fin g} (h : ¬(p.1.1 = a ∧ p.1.2 = c)) (h' : ¬(p.1.2 = a ∧ p.1.1 = c)) :
    (τ + t • matrixInProof_67 p) a c = τ a c := by
  simp [addIdentity_1038, h, h']

private theorem mulIdentity_1272 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (p : arithmeticAbelianHeights (g + 1)) :
    arithmeticAbelianHeights_19 (matrixInProof_116 τ) p =
      if p.1.1 = 0 then (if p.1.2 = 0 then -1 / τ 0 0 / 2 else τ 0 p.1.2 / τ 0 0)
      else if p.1.1 = p.1.2 then (τ p.1.1 p.1.2 - τ p.1.1 0 * τ 0 p.1.2 / τ 0 0) / 2
      else τ p.1.1 p.1.2 - τ p.1.1 0 * τ 0 p.1.2 / τ 0 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have hij' : i ≤ j := hij
  simp only [arithmeticAbelianHeights_19, matrixInProof_116, of_apply]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij') (Fin.zero_le _))
    by_cases e : i = j
    · subst e
      simp [hi]
    · simp [hi, hj, e]

private theorem mulIdentityEq_9 {σ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ}
    (p : arithmeticAbelianHeights (g + 1)) (h00Impl : σ 0 0 = τ 0 0) (h10Impl : σ p.1.1 0 = τ p.1.1 0)
    (h01Impl : σ 0 p.1.2 = τ 0 p.1.2) (h11Impl : σ p.1.1 p.1.2 = τ p.1.1 p.1.2) :
    arithmeticAbelianHeights_19 (matrixInProof_116 σ) p = arithmeticAbelianHeights_19 (matrixInProof_116 τ) p := by
  rw [mulIdentity_1272, mulIdentity_1272, h00Impl, h10Impl, h01Impl, h11Impl]

private theorem matrixNeZero_92 {y : arithmeticAbelianHeights_4 (g + 1) → ℂ} (hy : SiegelImpl (matrixInProof_68 y)) :
    matrixInProof_68 y 0 0 ≠ 0 := by
  intro h
  have := hy.2.diag_pos (i := 0)
  simp [h] at this

private theorem matrixMemSlitPlane {y : arithmeticAbelianHeights_4 (g + 1) → ℂ} (hy : SiegelImpl (matrixInProof_68 y)) :
    -I * matrixInProof_68 y 0 0 ∈ slitPlane := by
  have := hy.2.diag_pos (i := 0)
  rw [mem_slitPlane_iff]
  left
  simpa using this

private theorem matrixGt_87 (i j : Fin g) :
    ContDiff ℂ ∞ (fun y : arithmeticAbelianHeights_4 g → ℂ => matrixInProof_68 y i j) := by
  simp only [matrixInProof_68, matrixInProof_117, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem contDiffOnInProof_6 :
    ContDiffOn ℂ ∞ (elimFactor (g := g + 1) matrixInProof_116 arithmeticAbelianHeights_34) (opensInProof (g + 1)) := by
  have hE : ∀ i j : Fin (g + 1), ContDiffOn ℂ ∞ (fun y : arithmeticAbelianHeights_4 (g + 1) → ℂ => matrixInProof_68 y i j)
      (opensInProof (g + 1)) := fun i j => (matrixGt_87 i j).contDiffOn
  have h0 : ∀ y ∈ (opensInProof (g + 1) : Set (arithmeticAbelianHeights_4 (g + 1) → ℂ)), matrixInProof_68 y 0 0 ≠ 0 :=
    fun y hy => matrixNeZero_92 hy
  refine contDiffOn_pi.2 fun o => ?_
  cases o with
  | none =>
    have hc : ContDiffOn ℂ ∞ (fun u : ℂ => u ^ (-(1 / 2 : ℂ))) slitPlane :=
      (DifferentiableOn.cpow_const differentiableOn_id fun u hu => hu).contDiffOn isOpen_slitPlane
    have hf := hc.comp ((contDiffOn_const (c := -I)).mul (hE 0 0)) fun y hy => matrixMemSlitPlane hy
    exact (contDiff_apply ℂ ℂ (none : arithmeticAbelianHeights_4 (g + 1))).contDiffOn.mul hf
  | some p =>
    simp only [elimFactor, Option.elim_some, mulIdentity_1272]
    split_ifs
    · exact (contDiffOn_const.div (hE 0 0) h0).div_const 2
    · exact (hE 0 _).div (hE 0 0) h0
    · exact ((hE _ _).sub (((hE _ 0).mul (hE 0 _)).div (hE 0 0) h0)).div_const 2
    · exact (hE _ _).sub (((hE _ 0).mul (hE 0 _)).div (hE 0 0) h0)


private def arithmeticAbelianHeights_238 : arithmeticAbelianHeights_4 (g + 1) → Fin 4
  | none => 2
  | some p => if p.1.1 = 0 then (if p.1.2 = 0 then 3 else 1) else 0

private def arithmeticAbelianHeights_331 (p : arithmeticAbelianHeights (g + 1)) : ℕ :=
  if p.1.1 = 0 then (if p.1.2 = 0 then 2 else 1) else 0

private theorem sumEqAdd_18 : ∑ p : arithmeticAbelianHeights (g + 1), arithmeticAbelianHeights_331 p = g + 2 := by
  have h := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun q : Fin (g + 1) × Fin (g + 1) => q.1 ≤ q.2)
    (p := fun q : Fin (g + 1) × Fin (g + 1) => q.1 ≤ q.2) (by simp)
    (fun q : Fin (g + 1) × Fin (g + 1) => if q.1 = 0 then (if q.2 = 0 then 2 else 1) else 0)
  rw [show ∑ p : arithmeticAbelianHeights (g + 1), arithmeticAbelianHeights_331 p = ∑ p : arithmeticAbelianHeights (g + 1),
    (fun q : Fin (g + 1) × Fin (g + 1) => if q.1 = 0 then (if q.2 = 0 then 2 else 1) else 0) p.1 from rfl,
    ← h, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, Fin.succ_ne_zero]
  omega

private theorem fderivEqDeriv_7 {F : (arithmeticAbelianHeights_4 (g + 1) → ℂ) → arithmeticAbelianHeights_4 (g + 1) → ℂ}
    {x : arithmeticAbelianHeights_4 (g + 1) → ℂ} (hF : DifferentiableAt ℂ F x) (q o : arithmeticAbelianHeights_4 (g + 1)) :
    fderiv ℂ F x (Pi.single q 1) o = deriv (fun t : ℂ => F (x + t • Pi.single q 1) o) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • (Pi.single q 1 : arithmeticAbelianHeights_4 (g + 1) → ℂ)) (Pi.single q 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single q 1 : arithmeticAbelianHeights_4 (g + 1) → ℂ)).const_add x
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact ((hasDerivAt_pi.1 h) o).deriv.symm

theorem linearMapDet_3 (x : opensInProof (g + 1)) :
    LinearMap.det (fderiv ℂ (elimFactor (g := g + 1) matrixInProof_116 arithmeticAbelianHeights_34) x.1 :
        (arithmeticAbelianHeights_4 (g + 1) → ℂ) →ₗ[ℂ] arithmeticAbelianHeights_4 (g + 1) → ℂ) =
      (-I) ^ (g + 2) * arithmeticAbelianHeights_34 (matrixInProof_68 x.1) ^ (2 * (g + 1) + 3) := by
  have hx : SiegelImpl (matrixInProof_68 x.1) := x.2
  have hF : DifferentiableAt ℂ (elimFactor (g := g + 1) matrixInProof_116 arithmeticAbelianHeights_34) x.1 :=
    (contDiffOnInProof_6.contDiffAt ((opensInProof (g + 1)).isOpen.mem_nhds x.2)).differentiableAt
      (by simp)
  have h0 : matrixInProof_68 x.1 0 0 ≠ 0 := matrixNeZero_92 hx
  have hnone : ∀ t : ℂ, elimFactor (g := g + 1) matrixInProof_116 arithmeticAbelianHeights_34 (x.1 + t • Pi.single none 1) none =
      (x.1 none + t) * arithmeticAbelianHeights_34 (matrixInProof_68 x.1) := by
    intro t
    simp [elimFactor, matrixIdentity_1333]
  have hsome : ∀ (t : ℂ) (p q : arithmeticAbelianHeights (g + 1)),
      elimFactor (g := g + 1) matrixInProof_116 arithmeticAbelianHeights_34 (x.1 + t • Pi.single (some q) 1) (some p) =
        arithmeticAbelianHeights_19 (matrixInProof_116 (matrixInProof_68 x.1 + t • matrixInProof_67 q)) p := by
    intro t p q
    simp [elimFactor, matrixIdentity_939]
  rw [← LinearMap.det_toMatrix']
  rw [detEqProd_3 _ arithmeticAbelianHeights_238 ?_]
  · simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, fderivEqDeriv_7 hF]
    rw [Fintype.prod_option]
    have hκ : deriv (fun t : ℂ => elimFactor (g := g + 1) matrixInProof_116 arithmeticAbelianHeights_34
        (x.1 + t • Pi.single none 1) none) 0 = arithmeticAbelianHeights_34 (matrixInProof_68 x.1) := by
      simp only [hnone]
      have h := (hasDerivAt_id' (0 : ℂ)).const_add (x.1 none) |>.mul_const (arithmeticAbelianHeights_34 (matrixInProof_68 x.1))
      exact h.deriv.trans (one_mul _)
    have hp : ∀ p : arithmeticAbelianHeights (g + 1), deriv (fun t : ℂ => elimFactor (g := g + 1) matrixInProof_116
        arithmeticAbelianHeights_34 (x.1 + t • Pi.single (some p) 1) (some p)) 0 =
          (matrixInProof_68 x.1 0 0)⁻¹ ^ arithmeticAbelianHeights_331 p := by
      intro p
      simp only [hsome]
      obtain ⟨⟨i, j⟩, hij⟩ := p
      have hij' : i ≤ j := hij
      simp only [arithmeticAbelianHeights_331]
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj
          simp only [↓reduceIte]
          have h1 : HasDerivAt (fun t : ℂ => matrixInProof_68 x.1 0 0 + 2 * t) 2 0 := by
            simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_add (matrixInProof_68 x.1 0 0)
          have h2 := (h1.inv (by simpa using h0)).neg.div_const 2
          have h3 : HasDerivAt (fun t : ℂ => -(matrixInProof_68 x.1 0 0 + 2 * t)⁻¹ / 2)
              ((matrixInProof_68 x.1 0 0)⁻¹ ^ 2) 0 := by
            convert h2 using 1
            rw [mul_zero, add_zero, inv_pow]
            field_simp
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [mulIdentity_1272, addIdentity_1038]
          ring
        · simp only [hj, ↓reduceIte]
          have h3 : HasDerivAt (fun t : ℂ => (matrixInProof_68 x.1 0 j + t) / matrixInProof_68 x.1 0 0)
              ((matrixInProof_68 x.1 0 0)⁻¹ ^ 1) 0 := by
            convert ((hasDerivAt_id' (0 : ℂ)).const_add (matrixInProof_68 x.1 0 j)).div_const (matrixInProof_68 x.1 0 0) using 1
            simp
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [mulIdentity_1272, addIdentity_1038, hj, Ne.symm hj]
      · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij') (Fin.zero_le _))
        simp only [hi, ↓reduceIte, pow_zero]
        by_cases e : i = j
        · subst e
          have h3 : HasDerivAt (fun t : ℂ =>
              (matrixInProof_68 x.1 i i + 2 * t - matrixInProof_68 x.1 i 0 * matrixInProof_68 x.1 0 i / matrixInProof_68 x.1 0 0) / 2)
              1 0 := by
            convert ((((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_add (matrixInProof_68 x.1 i i)).sub_const
              (matrixInProof_68 x.1 i 0 * matrixInProof_68 x.1 0 i / matrixInProof_68 x.1 0 0)).div_const 2 using 1
            ring
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [mulIdentity_1272, addIdentity_1038, hi]
          ring
        · have h3 : HasDerivAt (fun t : ℂ =>
              matrixInProof_68 x.1 i j + t - matrixInProof_68 x.1 i 0 * matrixInProof_68 x.1 0 j / matrixInProof_68 x.1 0 0) 1 0 :=
            ((hasDerivAt_id' (0 : ℂ)).const_add (matrixInProof_68 x.1 i j)).sub_const _
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [mulIdentity_1272, addIdentity_1038, hi, hj, e, Ne.symm e]
    rw [hκ, Finset.prod_congr rfl fun p _ => hp p, Finset.prod_pow_eq_pow_sum, sumEqAdd_18]
    have hf2 : arithmeticAbelianHeights_34 (matrixInProof_68 x.1) ^ 2 = (-I * matrixInProof_68 x.1 0 0)⁻¹ := by
      rw [arithmeticAbelianHeights_34, ← cpow_nat_mul, show ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 by push_cast; ring,
        cpow_neg_one]
    rw [show arithmeticAbelianHeights_34 (matrixInProof_68 x.1) ^ (2 * (g + 1) + 3) =
      arithmeticAbelianHeights_34 (matrixInProof_68 x.1) * (arithmeticAbelianHeights_34 (matrixInProof_68 x.1) ^ 2) ^ (g + 2) by ring, hf2, mul_inv,
      mul_pow]
    have hI : (-I) ^ (g + 2) * (-I)⁻¹ ^ (g + 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (neg_ne_zero.2 I_ne_zero), one_pow]
    linear_combination (-(arithmeticAbelianHeights_34 (matrixInProof_68 x.1) * (matrixInProof_68 x.1 0 0)⁻¹ ^ (g + 2))) * hI
  · intro o q hLogEqMulNonneg_5 hb
    rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, fderivEqDeriv_7 hF]
    suffices h : (fun t : ℂ => elimFactor (g := g + 1) matrixInProof_116 arithmeticAbelianHeights_34
        (x.1 + t • Pi.single q 1) o) = fun _ => elimFactor (g := g + 1) matrixInProof_116 arithmeticAbelianHeights_34 x.1 o by
      rw [h, deriv_const]
    funext t
    cases q with
    | none =>
      cases o with
      | none => exact absurd rfl hLogEqMulNonneg_5
      | some p => simp [elimFactor, matrixIdentity_1333]
    | some q =>
      obtain ⟨⟨a, c⟩, hac⟩ := q
      have hAddLeA : a ≤ c := hac
      cases o with
      | none =>
        simp only [arithmeticAbelianHeights_238] at hb
        have hq : ¬(a = 0 ∧ c = 0) := by
          rintro ⟨rfl, rfl⟩
          simp at hb
        have h00Impl : (matrixInProof_68 x.1 + t • matrixInProof_67 ⟨(a, c), hac⟩) 0 0 = matrixInProof_68 x.1 0 0 :=
          addIdentity_1063 _ _ _ hq fun h => hq ⟨h.2, h.1⟩
        simp [elimFactor, matrixIdentity_939, arithmeticAbelianHeights_34, h00Impl]
      | some p =>
        obtain ⟨⟨i, j⟩, hij⟩ := p
        have hij' : i ≤ j := hij
        have hNeInProof : ¬(a = i ∧ c = j) := by
          rintro ⟨rfl, rfl⟩
          exact hLogEqMulNonneg_5 rfl
        simp only [arithmeticAbelianHeights_238] at hb
        rw [hsome, show elimFactor (g := g + 1) matrixInProof_116 arithmeticAbelianHeights_34 x.1 (some ⟨(i, j), hij⟩) =
          arithmeticAbelianHeights_19 (matrixInProof_116 (matrixInProof_68 x.1)) ⟨(i, j), hij⟩ from rfl]
        apply mulIdentityEq_9 <;>
          apply addIdentity_1063 <;>
          simp only [Fin.ext_iff, Fin.le_def, Fin.val_zero] at hb hNeInProof hAddLeA hij' ⊢ <;>
          split_ifs at hb <;> omega

end Arithmetic.AbelianHeights
