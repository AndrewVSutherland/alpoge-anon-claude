module
public import P.ThetaIntegralModels.ThetaConstants.AddEqCexp
public import P.ThetaIntegralModels.ThetaConstants.DerivExpEqProdCexp
public import P.ThetaIntegralModels.ThetaConstants.ProdCexpEqExp
public import P.ThetaIntegralModels.ThetaConstants.MultisetMatrix
public import P.ThetaIntegralModels.ThetaConstants.Preimage

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def equivPerm_25 (M : ℕ) [NeZero M] : Equiv.Perm (CharZeroDerivationRankGermData (g + 1) M) where
  toFun c := (Function.update c.1 0 (-c.2 0), Function.update c.2 0 (c.1 0))
  invFun c := (Function.update c.1 0 (c.2 0), Function.update c.2 0 (-c.1 0))
  left_inv c := by simp
  right_inv c := by simp

private lemma zMOD_5 {M : ℕ} [NeZero M] (x : Fin M) :
    (((-x : Fin M) : ℕ) : ℤ) ≡ -((x : ℕ) : ℤ) [ZMOD M] := by
  rw [Fin.val_neg', Int.natCast_mod]
  have hx : (x : ℕ) ≤ M := x.isLt.le
  refine (Int.mod_modEq _ _).trans ((Int.modEq_iff_dvd).2 ⟨-1, ?_⟩)
  push_cast [hx]
  ring

private lemma xEqY_82 {M : ℕ} {x y : Fin M} (h : ((x : ℕ) : ℤ) ≡ ((y : ℕ) : ℤ) [ZMOD M]) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold Int.ModEq at h
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact Fin.ext (by exact_mod_cast h)

private lemma xIdentity_206 (x : Fin 2) : -x = x := by
  fin_cases x <;> rfl

private lemma mulIdentity_1140 {M x y s : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hs : s < 2)
    (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) (hy : y % (M / 2) = s * (M / 4)) : x % (M / 2) = s * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have h2 : 4 * m / 2 = 2 * m := by omega
  have h4Impl : 4 * m / 4 = m := by omega
  rw [h2, h4Impl] at hy ⊢
  have hm : 0 < m := by omega
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD (2 * m : ℕ)] :=
    Int.ModEq.of_dvd ⟨2, by push_cast; ring⟩ hxy
  have hy2 : (y : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := by
    rw [← hy]
    exact (Int.mod_modEq _ _).symm.trans (by rw [Int.natCast_mod])
  have hneg : -((s * m : ℕ) : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] :=
    (Int.modEq_iff_dvd).2 ⟨s, by push_cast; ring⟩
  have hx : (x : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := hx2.trans (hy2.neg.trans hneg)
  have hlt : s * m < 2 * m := by nlinarith
  have := hx
  unfold Int.ModEq at this
  rw [Int.emod_eq_of_lt (a := ((s * m : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hlt),
    ← Int.natCast_mod] at this
  exact_mod_cast this

private lemma zMODModEqEq {M x y : ℕ} (h2 : 2 ∣ M) (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) :
    x % 2 = y % 2 := by
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD 2] := Int.ModEq.of_dvd (by exact_mod_cast h2) hxy
  have hneg : -(y : ℤ) ≡ (y : ℤ) [ZMOD 2] := (Int.modEq_iff_dvd).2 ⟨y, by ring⟩
  have := hx2.trans hneg
  unfold Int.ModEq at this
  omega

theorem equivPerm_32 {M : ℕ} [NeZero M] (h4 : 4 ∣ M) {c : CharZeroDerivationRankGermData (g + 1) M}
    {s : CharZeroDerivationRankGermData (g + 1) 2} (h : ArithmeticAbelianHeightsCondition_47 c s) : ArithmeticAbelianHeightsCondition_47 (equivPerm_25 M c) (equivPerm_25 2 s) := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [equivPerm_25, Equiv.coe_fn_mk, Function.update_self, xIdentity_206]
      exact mulIdentity_1140 (NeZero.pos M) h4 (s.2 0).isLt (zMOD_5 _) (h 0).2
    · simpa [equivPerm_25] using (h 0).1
  · simpa [equivPerm_25, Function.update_of_ne hj] using h j

theorem equivPerm_24 {M : ℕ} [NeZero M] (h2 : 2 ∣ M) {c c' : CharZeroDerivationRankGermData (g + 1) M}
    (h : ArithmeticAbelianHeightsCondition_16 c c') : ArithmeticAbelianHeightsCondition_16 (equivPerm_25 M c) (equivPerm_25 M c') := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [equivPerm_25, Equiv.coe_fn_mk, Function.update_self]
      rw [zMODModEqEq h2 (zMOD_5 _), zMODModEqEq h2 (zMOD_5 _)]
      exact (h 0).2
    · simpa [equivPerm_25] using (h 0).1
  · simpa [equivPerm_25, Function.update_of_ne hj] using h j

private lemma powEqCexp (M a b k : ℕ) [NeZero M] :
    expInProof_7 M ^ (8 * a * b + 8 * M * k) =
      cexp (2 * Real.pi * I * (((a : ℝ) / M : ℝ) : ℂ) * (((b : ℝ) / M : ℝ) : ℂ)) * cexp (2 * Real.pi * I / M) ^ k := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [expInProof_7, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma smulApplySmulEqMulEq_13 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (t : ℂ) (v : Fin (g + 1) → ℂ) :
    arithmeticAbelianHeights_94 τ (t • v) = t • arithmeticAbelianHeights_94 τ v := by
  funext i
  simp only [arithmeticAbelianHeights_94, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private def updateInProof_13 {M : ℕ} (c : CharZeroDerivationRankGermData (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.1 j : ℕ) : ℤ)) 0 (-((c.2 0 : ℕ) : ℤ))

private def updateInProof_16 {M : ℕ} (c : CharZeroDerivationRankGermData (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.2 j : ℕ) : ℤ)) 0 ((c.1 0 : ℕ) : ℤ)

private lemma prodCexpEqCexp_2 {M : ℕ} [NeZero M]
    {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : SiegelImpl τ) (c : CharZeroDerivationRankGermData (g + 1) M)
    (ζ : Fin (g + 1) → ℂ) :
    prodCexp_2 0 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) =
      arithmeticAbelianHeights_34 τ * cexp (-Real.pi * I * ζ 0 ^ 2 / τ 0 0) *
        cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
        prodCexp_2 0 (matrixInProof_116 τ) (fun j => (updateInProof_13 c j : ℝ) / M)
          (fun j => arithmeticAbelianHeights_94 τ ζ j + (updateInProof_16 c j : ℂ) / M) := by
  have h := addEqCexp hτ (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => ((c.2 j : ℕ) : ℝ) / M) ζ
  have e1 : (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) = fun j => ζ j + ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    funext j
    push_cast
    ring
  have e2 : Function.update (fun j => ((c.1 j : ℕ) : ℝ) / M) 0 (-(((c.2 0 : ℕ) : ℝ) / M)) =
      fun j => (updateInProof_13 c j : ℝ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [updateInProof_13, neg_div]
    · simp [updateInProof_13, Function.update_of_ne hj]
  have e3Impl : (fun j => arithmeticAbelianHeights_94 τ ζ j +
      ((Function.update (fun j => ((c.2 j : ℕ) : ℝ) / M) 0 (((c.1 0 : ℕ) : ℝ) / M) j : ℝ) : ℂ)) =
      fun j => arithmeticAbelianHeights_94 τ ζ j + (updateInProof_16 c j : ℂ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [updateInProof_16]
    · simp [updateInProof_16, Function.update_of_ne hj]
  rw [e1, h, e2, e3Impl]

private lemma equivPermIdentity_26 {M : ℕ} [NeZero M] (c : CharZeroDerivationRankGermData (g + 1) M)
    (c' : CharZeroDerivationRankGermData (g + 1) M)
    (h : ∀ j, ((c'.1 j : ℕ) : ℤ) ≡ updateInProof_13 c j [ZMOD M] ∧ ((c'.2 j : ℕ) : ℤ) ≡ updateInProof_16 c j [ZMOD M]) :
    c' = equivPerm_25 M c := by
  refine Prod.ext (funext fun j => xEqY_82 ?_) (funext fun j => xEqY_82 ?_)
  · refine (h j).1.trans ?_
    by_cases hj : j = 0
    · subst hj
      simpa [updateInProof_13, equivPerm_25] using (zMOD_5 (c.2 0)).symm
    · simp [updateInProof_13, equivPerm_25, Function.update_of_ne hj]
  · refine (h j).2.trans ?_
    by_cases hj : j = 0
    · subst hj
      simp [updateInProof_16, equivPerm_25]
    · simp [updateInProof_16, equivPerm_25, Function.update_of_ne hj]

private lemma siegel {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : SiegelImpl τ) :
    SiegelImpl (matrixInProof_116 τ) := by
  have inlInProof_57 : τ 0 0 ≠ 0 := by
    intro h0
    have := hτ.2.diag_pos (i := 0)
    simp [h0] at this
  rw [← matrixIdentity_229 inlInProof_57]
  exact siegelMatrix_3 matrixMemSymplecticGroup hτ

private lemma hasDerivAtGtCexp_2 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (v : Fin (g + 1) → ℂ) :
    HasDerivAt (fun t : ℂ => cexp (-Real.pi * I * (t • v) 0 ^ 2 / τ 0 0)) 0 0 := by
  have h := ((((hasDerivAt_id (0 : ℂ)).mul_const (v 0)).pow 2).const_mul (-Real.pi * I)).div_const (τ 0 0) |>.cexp
  convert h using 1
  · funext t
    simp [mul_assoc]
  · simp

theorem prodCexpIdentity_4 {M : ℕ} [NeZero M] :
    ∃ e : CharZeroDerivationRankGermData (g + 1) M → ℕ, ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, SiegelImpl τ → ∀ c,
      prodCexp 0 M τ 0 c =
        expInProof_7 M ^ e c * arithmeticAbelianHeights_34 τ * prodCexp 0 M (matrixInProof_116 τ) 0 (equivPerm_25 M c) ∧
      ∀ j, prodCexp {j} M τ 0 c = expInProof_7 M ^ e c * arithmeticAbelianHeights_34 τ *
        ∑ k, arithmeticAbelianHeights_94 τ (Pi.single j 1) k * prodCexp {k} M (matrixInProof_116 τ) 0 (equivPerm_25 M c) := by
  have hx := fun c : CharZeroDerivationRankGermData (g + 1) M =>
    prodCexpEqExp (NeZero.pos M) (updateInProof_13 c) (updateInProof_16 c)
  choose c' k hcong heq using hx
  have hc' : ∀ c, c' c = equivPerm_25 M c := fun c => equivPermIdentity_26 c (c' c) (hcong c)
  refine ⟨fun c => 8 * (c.1 0 : ℕ) * (c.2 0 : ℕ) + 8 * M * k c, fun τ hτ c => ⟨?_, fun j => ?_⟩⟩
  · have h := prodCexpEqCexp_2 hτ c 0
    have hvImpl : arithmeticAbelianHeights_94 τ 0 = 0 := by
      funext i
      simp [arithmeticAbelianHeights_94]
    rw [hvImpl, heq c 0 (matrixInProof_116 τ) 0, hc'] at h
    rw [prodCexp, h, powEqCexp, prodCexp]
    simp
    ring
  · have hτ' := siegel hτ
    have hf := hasDerivAtGtSum 0 hτ (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    have hH := hasDerivAtGtSum 0 hτ' (fun i => (updateInProof_13 c i : ℝ) / M)
      (fun i => (updateInProof_16 c i : ℂ) / M) (arithmeticAbelianHeights_94 τ (Pi.single j 1)) 0
    have hh := ((hasDerivAtGtCexp_2 τ (Pi.single j 1)).mul hH).const_mul (arithmeticAbelianHeights_34 τ *
      cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)))
    have hfunImpl : (fun t : ℂ => prodCexp_2 0 τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        ((fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1)) = fun t => arithmeticAbelianHeights_34 τ *
          cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
          (cexp (-Real.pi * I * (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) 0 ^ 2 / τ 0 0) *
            prodCexp_2 0 (matrixInProof_116 τ) (fun i => (updateInProof_13 c i : ℝ) / M)
              ((fun i => (updateInProof_16 c i : ℂ) / M) + t • arithmeticAbelianHeights_94 τ (Pi.single j 1))) := by
      funext t
      have h := prodCexpEqCexp_2 hτ c (t • Pi.single j 1)
      have e1 : (fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1 =
          fun i => (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) i + ((c.2 i : ℕ) : ℂ) / M := by
        funext i
        simp only [Pi.add_apply]
        ring
      have e2 : (fun i => (updateInProof_16 c i : ℂ) / M) + t • arithmeticAbelianHeights_94 τ (Pi.single j 1) =
          fun i => arithmeticAbelianHeights_94 τ (t • Pi.single j 1) i + (updateInProof_16 c i : ℂ) / M := by
        funext i
        rw [smulApplySmulEqMulEq_13]
        simp only [Pi.add_apply]
        ring
      rw [e1, e2, h]
      ring
    rw [hfunImpl] at hf
    have hd := hf.unique hh
    simp only [smul_eq_mul, zero_mul, Pi.smul_apply, zero_smul, add_zero, Multiset.cons_zero, Pi.single_apply,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_pow two_ne_zero, neg_mul, zero_div,
      mul_zero, Complex.exp_zero] at hd
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hs : ∀ (a : ℂ) (u v : Fin (g + 1) → ℂ), ∑ x, u x * (a * v x) = a * ∑ x, u x * v x := fun a u v => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hk : ∀ x, prodCexp_2 {x} (matrixInProof_116 τ) (fun i => (updateInProof_13 c i : ℝ) / M)
        (fun i => (updateInProof_16 c i : ℂ) / M) =
          cexp (2 * Real.pi * I / M) ^ k c * prodCexp {x} M (matrixInProof_116 τ) 0 (equivPerm_25 M c) :=
      fun x => by
        rw [← hc', ← heq]
        simp
    have hl : prodCexp {j} M τ 0 c = prodCexp_2 {j} τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        (fun i => ((c.2 i : ℕ) : ℂ) / M) := by
      simp [prodCexp]
    rw [zero_add, mul_left_comm] at hd
    rw [hl, mul_left_cancel₀ h2 hd]
    simp only [hk, hs]
    rw [powEqCexp]
    push_cast
    ring

end Arithmetic.AbelianHeights
