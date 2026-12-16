import P.ExplicitAbelianVarieties.ThetaHeightBounds.Trace
import P.ExplicitAbelianVarieties.GoodReduction.ExistsMatrixCard

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open MvPolynomial Matrix

variable {g k N q q' r : ℕ} {ι : Type} {X : SubgroupRingAutMatrixActionData g k ⊤} {ψ : ι → FinInProof (Fin g) →
    ℂ} {E : FinInProof (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem differentiableAtGtAdd {t : ℝ} (h : DifferentiableExpCondition Ω t E)
    (a v : FinInProof (Fin g)) :
    DifferentiableAt ℝ (fun s : ℝ => E (a + s • v)) 0 := by
  obtain ⟨f, hf, e⟩ := h
  have d : Differentiable ℂ fun s : ℂ =>
      expInProof_3 (t * ((explicitBounds_5 a.1 + s • explicitBounds_5 v.1) ⬝ᵥ
        (explicitBounds_3 Ω a + s • explicitBounds_3 Ω v))) * f (explicitBounds_3 Ω a + s • explicitBounds_3 Ω v) :=
    (differentiableExp.comp (by unfold dotProduct; fun_prop)).mul (hf.comp (by fun_prop))
  simpa only [e, addIdentity_79, smulFstSmulSndEq_2, Prod.fst_add, Prod.smul_fst, explicitBoundsIdentity_6,
    explicitBoundsIdentity_4] using
    (d ((0 : ℝ) : ℂ)).hasDerivAt.comp_ofReal.differentiableAt

private theorem matrixGtIdentity_7 {T T' : Matrix ι (Option (Fin g)) ℂ} {α β : ℂ} {γ : Fin g → ℂ}
    (h₀ : ∀ l, T' l none = α * T l none) (h₁ : ∀ l i,
      T' l (some i) = β * T l (some i) + γ i * T l none) :
    matrixGt T' = (α * β ^ g) • matrixGt T := by
  funext I
  have e₁ : T'.submatrix I id = of fun r j => j.elim α (fun _ => 1) *
      (of fun r j => j.elim (T (I r) none) fun i => T' (I r) (some i)) r j := by
    ext r (_ | i) <;> simp [h₀]
  have e₂ : (of fun r (j : Option (Fin g)) => j.elim (T (I r) none) fun i =>
    T' (I r) (some i)).det =
      (of fun r (j : Option (Fin g)) => j.elim 1 (fun _ => β) * T.submatrix I id r j).det := by
    refine (det_transpose _).symm.trans
      ((det_eq_of_forall_row_eq_smul_add_const (fun j => j.elim 0 γ) none rfl ?_).trans
        (det_transpose _))
    rintro (_ | i) r <;> simp [h₁]
  rw [matrixGt, e₁, det_mul_row, e₂, det_mul_row]
  simp [matrixGt, mul_assoc]

theorem evalEqZero_39 [Fintype ι] (h : ∀ l, DifferentiableExpCondition Ω q (ψ l))
    {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ a, eval (ψ · a) Q = 0) (a j) :
      ∑ l, eval (ψ · a) (pderiv l Q) * matrixInProof_216 ψ a l j = 0 := by
  obtain _ | i := j
  · have e := congrArg (eval (ψ · a)) hQ.sum_X_mul_pderiv
    simpa [matrixInProof_216, zero, mul_comm] using e
  · have e := hasDerivAtGtMvPolynomial (x := fun (s : ℝ) l => ψ l (a + s • (0, Pi.single i 1)))
      (fun l => (differentiableAtGtAdd (h l) a _).hasDerivAt) Q
    simp only [zero, zero_smul, add_zero] at e
    exact e.unique (hasDerivAt_const _ _)

theorem matrixIdentity_239 {α : Type} [Fintype α] {φ : α → ι → FinInProof (Fin g) → ℂ} (h : ∀ u l,
    DifferentiableExpCondition Ω q (φ u l)) (w : α → ι → ℂ)
    (a l j) : matrixInProof_216 (fun l x => ∑ u, w u l * φ u l x) a l j = ∑ u,
      w u l * matrixInProof_216 (φ u) a l j := by
  obtain _ | i := j
  · rfl
  · exact (HasDerivAt.fun_sum fun u _ => (differentiableAtGtAdd (h u l) a _).hasDerivAt.const_mul
      (w u l)).deriv

theorem matrixGtIdentity (h : ∀ l, DifferentiableExpCondition Ω q (ψ l))
    (hE : DifferentiableExpCondition Ω q' E) (a) :
    matrixGt (matrixInProof_216 (fun l x => ψ l x * E x) a) = E a ^ (g + 1) • matrixGt (matrixInProof_216 ψ a) := by
  rw [pow_succ']
  refine matrixGtIdentity_7 (γ := fun i => deriv (fun s : ℝ => E (a + s • (0, Pi.single i 1))) 0)
    (fun l => mul_comm _ _) fun l i => ?_
  refine ((differentiableAtGtAdd (h l) a _).hasDerivAt.fun_mul
    (differentiableAtGtAdd hE a _).hasDerivAt).deriv.trans ?_
  simp only [matrixInProof_216, of_apply, Option.elim, zero_smul, add_zero]
  ring

private theorem hasDerivAtGtValuationIdentity (h : IsSymmPosDefCondition Ω) (a : FinInProof (Fin g)) (i : Fin g)
    (b : FactorialCarrier (Fin g) N) :
    HasDerivAt (fun s : ℝ => valuationIdentity_4 N Ω (a + (0, Pi.single i s)) b)
      (2 * Real.pi * Complex.I * fieldIdentity N Ω a b (some i) +
      -(Real.pi * Complex.I * a.1 i) * fieldIdentity N Ω a b none) 0 := by
  have d := (hasDerivAtGtExp (((hasDerivAt_id (0 : ℂ)).const_mul (-(a.1 i : ℂ))).const_add
    (explicitBounds (explicitBounds_4 b) a : ℂ))).fun_mul
    (addGt_20 h (a + explicitBounds_4 b) i)
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal using 1
  · funext s
    have e : explicitBounds_5 (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [explicitBounds_5, Pi.single_apply]
      split_ifs <;> simp
    simp only [valuationIdentity_4, fieldIdentity, of_apply, elimInProof_18, Option.elim, one_mul, ← tsum_mul_left,
      ← expIdentity_4]
    refine tsum_congr fun l => congrArg expInProof_3 ?_
    simp only [explicitBounds, Prod.fst_add, Prod.snd_add, add_zero, explicitBoundsIdentity_6, e,
      dotProduct_add, dotProduct_single,
      Pi.add_apply, id]
    push_cast
    ring
  · simp only [fieldIdentity, of_apply, id, Complex.ofReal_zero, mul_zero, add_zero]
    rw [elimInProof_18, elimInProof_18]
    simp only [Option.elim, one_mul]
    ring

theorem cNeMatrixGt (h : IsSymmPosDefCondition Ω) (N₀ : N ≠ 0) (a) : ∃ c : ℂ, c ≠ 0 ∧
    matrixGt (matrixInProof_216 (fun b x => valuationIdentity_4 N Ω ((N : ℝ) • x) b) a) = c • tangentImpl N Ω
      ((N : ℝ) • a) := by
  refine ⟨1 * (N * (2 * Real.pi * Complex.I)) ^ g,
    mul_ne_zero one_ne_zero
      (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 N₀) Complex.two_pi_I_ne_zero)),
    matrixGtIdentity_7 (T := fieldIdentity N Ω ((N : ℝ) • a)) (γ := fun i =>
      N * -(Real.pi * Complex.I * ((N : ℝ) • a).1 i))
      (fun b => (one_mul _).symm) fun b i => ?_⟩
  have d := HasDerivAt.scomp (0 : ℝ) (h := fun s : ℝ => (N : ℝ) * s)
    (by simpa only [mul_zero] using hasDerivAtGtValuationIdentity h ((N : ℝ) • a) i b)
      ((hasDerivAt_id (0 : ℝ)).const_mul (N : ℝ))
  have e (s : ℝ) :
    (N : ℝ) • (a + s • (0, Pi.single i 1)) = (N : ℝ) • a + (0, Pi.single i (N * s)) := by
    ext u <;> simp [Pi.single_apply]
  simp only [matrixInProof_216, of_apply, Option.elim, e]
  refine d.deriv.trans ?_
  rw [Complex.real_smul]
  push_cast
  ring

private theorem existsTwoDvdPosOfNeZero (N₀ : N ≠ 0) (hN : Even N) :
    ∃ e : FactorialCarrier (Fin g) 2 → FactorialCarrier (Fin g) N, ∀ b,
    explicitBounds_4 (e b) = explicitBounds_4 b := by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀.ne'
  refine ⟨fun b => (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
    fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩), fun b => ?_⟩
  ext i <;> simp only [explicitBounds_4, Nat.cast_mul, mul_div_mul_right _ _ m₁]

theorem fieldIdentityDet (N₀ : N ≠ 0) (hN : Even N) : MatrixTangentCondition g N := by
  intro Ω h a zero
  obtain ⟨e, he⟩ := existsTwoDvdPosOfNeZero (g := g) N₀ hN
  refine fieldIdentity_3 g Ω h a (funext fun I => Eq.trans (congrArg det ?_) (congrFun zero (e ∘ I)))
  ext r j
  simp only [fieldIdentity, submatrix_apply, of_apply, Function.comp_apply, he]

theorem aEqAdd_6 (h : IsSymmPosDefCondition Ω) (N₀ : N ≠ 0) (hN : Even N)
    {a a' : FinInProof (Fin g)} {c : ℂ}
    (e : valuationIdentity_4 N Ω a = c • valuationIdentity_4 N Ω a') : ∃ l, a = a' + explicitBounds_2 l := by
  obtain ⟨f, hf⟩ := existsTwoDvdPosOfNeZero (g := g) N₀ hN
  have key (x : FinInProof (Fin g)) (b) :
    subalgebraOpens_2 2 Ω ((2 : ℝ)⁻¹ • x) b = valuationIdentity_4 N Ω x (f b) := by
    rw [valuationIdentityIdentity_8 h, hf, subalgebraOpens_2, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  obtain ⟨l, hl⟩ := h.aEqAdd_2 (a := (2 : ℝ)⁻¹ • a) (a' :=
    (2 : ℝ)⁻¹ • a') (c := c) (funext fun b => by
    rw [Pi.smul_apply, key, key, e, Pi.smul_apply])
  refine ⟨(2 : ℤ) • l, ?_⟩
  rw [explicitBoundsEq, Int.cast_ofNat, ← smul_inv_smul₀ (two_ne_zero (α := ℝ)) a, hl, smul_add,
    smul_inv_smul₀ two_ne_zero]

end ExplicitAbelianVarieties
