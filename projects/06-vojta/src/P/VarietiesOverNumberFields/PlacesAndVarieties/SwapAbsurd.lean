module
public import P.VarietiesOverNumberFields.RegularFunctions.OneLeBound2
public import P.VarietiesOverNumberFields.RegularFunctions.OneLeBound

@[expose] public section
namespace Arithmetic.CompleteVarieties
open Variety Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties.ArithmeticCondition_33

variable {k : Type} [Field k] {V : Variety k}

private theorem hDEqn {D : V.Divisor} {U : V.X.affineOpens} {f : V.K} (hf : D.EqnCondition_3 U f)
    {x : V.X} (hx : x ∈ U.1) (hD : x ∉ D.supportIdentity_2) : IsUnitAt x f := by
  have hD' : IsUnitAt x (D.eqn x) := by
    by_contra h
    exact hD h
  have h := (hf x hx).mul hD'
  rwa [div_mul_cancel₀ f (D.eqnNeZero x)] at h

private theorem algebraMapPresheaf_2 {D : V.Divisor} {y : V.X} {f g : V.K} (hf : IsUnitAt y (f / D.eqn y))
    (hg : IsUnitAt y (g / D.eqn y)) : IsUnitAt y (f / g) := by
  have h := hf.mul hg.fderivIdentity
  rwa [inv_div, div_mul_div_cancel₀ (D.eqnNeZero y)] at h

private theorem valueEqAeval_3 {F : Type} [Field F] [Algebra k F] (P : V.Point F) {u v : V.K} (hu : IsUnitAt P.pt u)
    (hvImpl : IsUnitAt P.pt v) : P.value (u / v) = P.value u * (P.value v)⁻¹ := by
  rw [div_eq_mul_inv, P.mulDistinct hu.2.1 hvImpl.2.2, P.valueIdentity_6 hvImpl]

private theorem logNormInProof_2 (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) {l : ℝ}
    {u v : F} (hu : u ≠ 0) (hvImpl : v ≠ 0) {A B C : ℕ+} (hA : |l + Real.log (w.norm v)| ≤ Real.log (w.bound A))
    (hB : w.norm (u * v⁻¹) ≤ w.bound B) (hC : w.norm (v * u⁻¹) ≤ w.bound C) :
    |l + Real.log (w.norm u)| ≤ Real.log (w.bound (A * B * C)) := by
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (Ne.symm fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h))
  have hquot : ∀ x y : F, x ≠ 0 → y ≠ 0 →
      Real.log (w.norm (x * y⁻¹)) = Real.log (w.norm x) - Real.log (w.norm y) := fun x y hx hy => by
    rw [((hL F).1 w x y⁻¹).1, ((hL F).1 w y y).2.1, Real.log_mul (hpos x hx).ne' (inv_pos.2 (hpos y hy)).ne',
      Real.log_inv, sub_eq_add_neg]
  have hbound : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N N).1
  have hB' := Real.log_le_log (hpos _ (mul_ne_zero hu (inv_ne_zero hvImpl))) hB
  have hC' := Real.log_le_log (hpos _ (mul_ne_zero hvImpl (inv_ne_zero hu))) hC
  rw [hquot u v hu hvImpl] at hB'
  rw [hquot v u hvImpl hu] at hC'
  have hBallEqMemBallSelf := Real.log_nonneg (hbound B)
  have muInProof := Real.log_nonneg (hbound C)
  have hNeInProof : ∀ N : ℕ+, w.bound N ≠ 0 := fun N => (one_pos.trans_le (hbound N)).ne'
  rw [((hL F).2.1 w (A * B) C).2.1, ((hL F).2.1 w A B).2.1, Real.log_mul (mul_ne_zero (hNeInProof A) (hNeInProof B)) (hNeInProof C),
    Real.log_mul (hNeInProof A) (hNeInProof B)]
  rw [abs_le] at hA ⊢
  constructor <;> linarith [hA.1, hA.2]

theorem swapAbsurd : ArithmeticCondition_33 := by
  intro hL hB hC k _ _ V D l U f s t hW hf ht N
  by_cases hNeInProof : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ hNeInProof⟩
  choose ExpSymMatrixCondition_2 fx mvPolynomialBound_2 matrixAddBoundGt hxU hfx htx isIntegralInProof_183 using hW
  obtain ⟨n, xa, g, c, hreg, hsum, hpowImpl⟩ := hC k V U (fun x => (ExpSymMatrixCondition_2 x).1) hNeInProof hxU
  obtain ⟨M, hM⟩ := oneLeBound_2 hL hB ht g c (fun a y hy => (hreg a y hy).1)
    (fun a y hy => (hreg a y hy).2.1) hsum N
  have hRegAtEqSubsetAdjoin : ∀ x (j : Fin (mvPolynomialBound_2 x)), ∀ y ∈ (ExpSymMatrixCondition_2 x).1, RegAt y (matrixAddBoundGt x j) := fun x j =>
    (htx x (matrixAddBoundGt x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hquot : ∀ x, ∀ y ∈ U.1, y ∈ (ExpSymMatrixCondition_2 x).1 → IsUnitAt y (f / fx x) := fun x y hy hyx =>
    algebraMapPresheaf_2 (hf y hy) (hfx x y hyx)
  have hQuotOfSizeEqHquot : ∀ x, ∀ y ∈ U.1, y ∈ (ExpSymMatrixCondition_2 x).1 → IsUnitAt y (fx x / f) := fun x y hy hyx => by
    rw [← inv_div]
    exact (hquot x y hy hyx).fderivIdentity
  have iteratedPreimage : ∀ (a : Fin n) (h : V.K), (∀ y ∈ U.1, y ∈ (ExpSymMatrixCondition_2 (xa a)).1 → RegAt y h) → ∃ N' : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F), P.pt ∈ U.1 →
        RegAt P.pt h → (∀ j, w.norm (P.value (t j)) ≤ w.bound N) → 1 ≤ w.bound M * w.norm (P.value (g a)) →
          w.norm (P.value h) ≤ w.bound N' := by
    intro a h hh
    obtain ⟨e, he⟩ := hpowImpl a h hh
    exact oneLeBound_3 hL hB ht (fun y hy => (hreg a y hy).1) he N M
  choose NT cardInProof_125 using fun a (j : Fin (mvPolynomialBound_2 (xa a))) => iteratedPreimage a (matrixAddBoundGt (xa a) j) fun y _ hy => hRegAtEqSubsetAdjoin _ j y hy
  choose MvPolynomialAlgebraicNumbers_2 idealAbsNorm_17 using fun a => iteratedPreimage a (f / fx (xa a)) fun y hy hyx => (hquot _ y hy hyx).2.1
  choose subringInProof_45 realInProof_33 using fun a => iteratedPreimage a (fx (xa a) / f) fun y hy hyx => (hQuotOfSizeEqHquot _ y hy hyx).2.1
  choose submonoidInProof_7 hNW using fun a => isIntegralInProof_183 (xa a) (∏ j, NT a j)
  refine ⟨∏ a, submonoidInProof_7 a * MvPolynomialAlgebraicNumbers_2 a * subringInProof_45 a, fun F _ _ _ P w hPU hdInProof hEvalGtElim => ?_⟩
  obtain ⟨a, ha⟩ := hM F P w hPU hEvalGtElim
  have hga : IsUnitAt P.pt (g a) := by
    refine P.valueIff.1 fun h0 => ?_
    rw [h0, (((hL F).1 w 0 0).2.2.2.1).2 rfl, mul_zero] at ha
    exact absurd ha (by norm_num)
  have hPx : P.pt ∈ (ExpSymMatrixCondition_2 (xa a)).1 := (hreg a P.pt hPU).2.2 hga
  have hfP : IsUnitAt P.pt f := hDEqn hf hPU hdInProof
  have hHDEqnIdentity : IsUnitAt P.pt (fx (xa a)) := hDEqn (hfx _) hPx hdInProof
  have hWa := hNW a F P w hPx hdInProof fun j =>
    (cardInProof_125 a j F P w hPU (hRegAtEqSubsetAdjoin _ j _ hPx) hEvalGtElim ha).trans (boundBound_3 hL w (NT a) j)
  have hQa := idealAbsNorm_17 a F P w hPU (hquot _ _ hPU hPx).2.1 hEvalGtElim ha
  have hRLeA := realInProof_33 a F P w hPU (hQuotOfSizeEqHquot _ _ hPU hPx).2.1 hEvalGtElim ha
  rw [valueEqAeval_3 P hfP hHDEqnIdentity] at hQa
  rw [valueEqAeval_3 P hHDEqnIdentity hfP] at hRLeA
  have honeImpl : 1 ≤ w.bound (submonoidInProof_7 a * MvPolynomialAlgebraicNumbers_2 a * subringInProof_45 a) := ((hL F).2.1 w _ 1).1
  exact (logNormInProof_2 hL w (P.valueIff.2 hfP) (P.valueIff.2 hHDEqnIdentity) hWa hQa hRLeA).trans
    (Real.log_le_log (one_pos.trans_le honeImpl) (boundBound_3 hL w (fun a => submonoidInProof_7 a * MvPolynomialAlgebraicNumbers_2 a * subringInProof_45 a) a))

end Arithmetic.CompleteVarieties
