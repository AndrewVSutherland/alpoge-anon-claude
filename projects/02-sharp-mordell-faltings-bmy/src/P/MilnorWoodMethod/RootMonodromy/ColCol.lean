import P.MilnorWoodMethod.RootMonodromy.BirationalData
import P.MilnorWoodMethod.RootMonodromy.GEqOne
import P.MilnorWoodMethod.RootMonodromy.ColIff
import P.MilnorWoodMethod.RootMonodromy.StrictMonoEqUniv

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic.MilnorWood.RootMonodromy
open Order TranspositionSystems Complex

private theorem mulIdentity_1493 (hH : TopologicalSpaceContinuousCondition) {d : ℕ} (R : LamCountableCondition d) (x : ℝ × ℝ → SubmoduleColIdentityCondition d) (hx : Continuous x)
    (h₁ : Function.Periodic x (2 * Real.pi, 0)) (h₂ : Function.Periodic x (0, 2 * Real.pi))
    (g : MulAut (Order.DualNumberInProof d)) (hg : OpensDifferentiableAtToMulData R.K (fun θ => x (θ, θ)) g) :
    ∃ g₁ g₂, OpensDifferentiableAtToMulData R.K (fun θ => x (θ, 0)) g₁ ∧ OpensDifferentiableAtToMulData R.K (fun θ => x (0, θ)) g₂ ∧ g = g₂ * g₁ := by
  have H := hH (SubmoduleColIdentityCondition d) (MulAut (Order.DualNumberInProof d)) R.K R.cocycle
  obtain ⟨g₁, hg₁⟩ := (H.1 (fun θ => x (θ, 0)) (hx.comp (by fun_prop))).1.exists
  obtain ⟨g₂, hg₂⟩ := (H.1 (fun θ => x (0, θ)) (hx.comp (by fun_prop))).1.exists
  refine ⟨g₁, g₂, hg₁, hg₂, ?_⟩
  have hd := (H.2 x g₁ g₂ hx h₁ h₂ hg₁ hg₂).2
  exact (H.1 (fun θ => x (θ, θ)) (hx.comp (by fun_prop))).1.unique hg hd

private theorem continuousEqProd (hN : MonicNatDegreeCondition) {E : Type} [TopologicalSpace E] {d : ℕ}
    (Z : E → Fin d → ℂ) (hZImpl : Continuous Z) (hinj : ∀ t, Function.Injective (Z t)) :
    ∃ x : E → SubmoduleColIdentityCondition d, Continuous x ∧ ∀ t, orderEqLeadingCoeff (x t).1 = ∏ i, (X - C (Z t i)) := by
  obtain ⟨-, -, ⟨v, hvImpl, hmonImpl⟩, -, -⟩ := hN d 0
  refine ⟨fun t => ⟨v (Z t), ?_⟩, ?_, fun t => hmonImpl (Z t)⟩
  · show (orderEqLeadingCoeff (v (Z t))).Separable
    rw [hmonImpl]
    exact separable_prod_X_sub_C_iff.mpr (hinj t)
  · exact ((continuousOn_univ.mp hvImpl.continuousOn).comp hZImpl).subtype_mk _

private theorem expIdentity_157 (m : ℕ) (a : ℝ) :
    exp (m * ((a + 2 * Real.pi : ℝ) : ℂ) * I) = exp (m * (a : ℂ) * I) := by
  have : (m : ℂ) * ((a + 2 * Real.pi : ℝ) : ℂ) * I = m * (a : ℂ) * I + (m : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [this, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

theorem monoInProof_14 : ArithmeticCondition_469 := by
  intro hH hN hC hB d R y hy hinj hreImpl
  obtain ⟨ω, hω⟩ := FslopeCosAddTheory.strictMonoEqUniv y hy hinj hreImpl
  refine ⟨ω, hω.mono fun r hr => ?_⟩
  obtain ⟨L, H, ρ, hL, expInProof_149, hHL, hY⟩ := hr
  intro m x g hmonImpl t2SpaceInProof_4
  obtain ⟨Y, hY0Impl, hYLeS, hLocGt, hYLeP, logInProof_161⟩ := hY m
  have hmi : ∀ a b : SubmoduleColIdentityCondition d, orderEqLeadingCoeff a.1 = orderEqLeadingCoeff b.1 → a = b :=
    fun a b h => Subtype.ext ((hN d b.1).2.2.2.1 a.1 h)
  have hProdIdentity_12 : ∀ l < L, ∀ x' : ℝ → SubmoduleColIdentityCondition d, (∀ θ, orderEqLeadingCoeff (x' θ).1 = ∏ i, (X - C (Y l θ i))) →
      ∀ g', OpensDifferentiableAtToMulData R.K x' g' → ∃ (g₁ g₂ : MulAut (Order.DualNumberInProof d)) (x₂ : ℝ → SubmoduleColIdentityCondition d), Continuous x₂ ∧
        (∀ θ, orderEqLeadingCoeff (x₂ θ).1 = ∏ i, (X - C (Y (l + 1) θ i))) ∧ OpensDifferentiableAtToMulData R.K x₂ g₂ ∧ g' = g₂ * g₁ ∧
        ∃ col : Fin d → ℕ, Monotone col ∧ GenColCondition col m g₁ ∧ ∀ p q i j, R.y (x' 0) p = Y l 0 i →
          R.y (x' 0) q = Y l 0 j → (col p = col q ↔ H (l + 1) i = H (l + 1) j) := by
    intro l hl x' hr' g' hg'
    have hAlgebraMapEqLL : l ≤ L := hl.le
    set T : ℝ × ℝ → Fin d → ℂ := fun θ =>
      H (l + 1) + exp (m * ((θ.1 - θ.2 : ℝ) : ℂ) * I) • (Y l θ.2 - H (l + 1)) with hT
    have isPreconnectedInProof_12 : Continuous T := by
      have := hLocGt l
      fun_prop
    have hTn : ∀ θ i, ‖T θ i - H (l + 1) i‖ ≤ ρ l i := by
      intro θ i
      have h1 := ((logInProof_161 l hAlgebraMapEqLL θ.2).2 i).1
      simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left, norm_mul]
      rw [show (m : ℂ) * ((θ.1 - θ.2 : ℝ) : ℂ) * I = ((m * (θ.1 - θ.2) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact h1
    have hTi : ∀ θ, Function.Injective (T θ) := by
      intro θ i j hij
      by_contra hNeInProof
      by_cases hh : H (l + 1) i = H (l + 1) j
      · apply hNeInProof
        apply (logInProof_161 l hAlgebraMapEqLL θ.2).1
        have := hij
        simp only [hT, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hh, add_right_inj] at this
        have he := Complex.exp_ne_zero (m * ((θ.1 - θ.2 : ℝ) : ℂ) * I)
        have := mul_left_cancel₀ he this
        linear_combination this
      · have hs := ((logInProof_161 l hAlgebraMapEqLL θ.2).2 i).2 j hh
        have hi := hTn θ i
        have hj := hTn θ j
        have relIndexNeZero := (Complex.abs_re_le_norm (T θ i - H (l + 1) i))
        have rj := (Complex.abs_re_le_norm (T θ j - H (l + 1) j))
        rw [Complex.sub_re] at relIndexNeZero rj
        rw [hij] at relIndexNeZero hi
        rcases hs with hs | hs <;> · rw [abs_le] at relIndexNeZero rj; linarith
    obtain ⟨sqrtInProof_3, hxTImpl, realInProof_70⟩ := continuousEqProd hN T isPreconnectedInProof_12 hTi
    have hdiag : x' = fun θ => sqrtInProof_3 (θ, θ) := by
      funext θ
      apply hmi
      rw [hr', realInProof_70]
      simp [hT]
    have hper : ∀ a b : ℝ, sqrtInProof_3 (a + 2 * Real.pi, b) = sqrtInProof_3 (a, b) ∧ sqrtInProof_3 (a, b + 2 * Real.pi) = sqrtInProof_3 (a, b) := by
      intro a b
      constructor <;> apply hmi <;> rw [realInProof_70, realInProof_70]
      · have : T (a + 2 * Real.pi, b) = T (a, b) := by
          simp only [hT]
          rw [show a + 2 * Real.pi - b = (a - b) + 2 * Real.pi by ring, expIdentity_157]
        rw [this]
      · have : T (a, b + 2 * Real.pi) = T (a, b) := by
          simp only [hT]
          rw [hYLeP l b, ← expIdentity_157 m (a - (b + 2 * Real.pi)),
            show a - (b + 2 * Real.pi) + 2 * Real.pi = a - b by ring]
        rw [this]
    obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := mulIdentity_1493 hH R sqrtInProof_3 hxTImpl
      (fun ⟨a, b⟩ => by simpa [Prod.mk_add_mk] using (hper a b).1)
      (fun ⟨a, b⟩ => by simpa [Prod.mk_add_mk] using (hper a b).2) g' (hdiag ▸ hg')
    refine ⟨g₁, g₂, fun θ => sqrtInProof_3 (0, θ), hxTImpl.comp (by fun_prop), fun θ => ?_, hg₂, rfl, ?_⟩
    · rw [realInProof_70, hYLeS]
      congr 1; funext i; congr 2
      simp only [hT]
      congr 3
      push_cast; ring
    · have hsep : ∀ i j, H (l + 1) i ≠ H (l + 1) j →
          (H (l + 1) i).re + ‖Y l 0 i - H (l + 1) i‖ < (H (l + 1) j).re - ‖Y l 0 j - H (l + 1) j‖ ∨
          (H (l + 1) j).re + ‖Y l 0 j - H (l + 1) j‖ < (H (l + 1) i).re - ‖Y l 0 i - H (l + 1) i‖ := by
        intro i j hij
        have hs := ((logInProof_161 l hAlgebraMapEqLL 0).2 i).2 j hij
        have hi := ((logInProof_161 l hAlgebraMapEqLL 0).2 i).1
        have hj := ((logInProof_161 l hAlgebraMapEqLL 0).2 j).1
        rcases hs with hs | hs
        · left; linarith
        · right; linarith
      have matrixZMod_46 : ∀ θ : ℝ, orderEqLeadingCoeff (sqrtInProof_3 (θ, 0)).1 =
          ∏ i, (X - C (H (l + 1) i + exp (m * θ * I) * (Y l 0 i - H (l + 1) i))) := by
        intro θ
        rw [realInProof_70]
        congr 1; funext i; congr 2
        simp [hT]
      obtain ⟨col, hcol, htwImpl, hrel⟩ := ProdBijectiveSortedTheory.colIff hB R (fun θ => sqrtInProof_3 (θ, 0)) (Y l 0) (H (l + 1)) m g₁
        (hxTImpl.comp (by fun_prop)) (logInProof_161 l hAlgebraMapEqLL 0).1 hsep matrixZMod_46 hg₁
      refine ⟨col, hcol, htwImpl, fun p q i j hp hq => ?_⟩
      have h00Impl : x' 0 = sqrtInProof_3 (0, 0) := by rw [hdiag]
      rw [h00Impl] at hp hq
      exact hrel p q i j hp hq
  have hContinuous_4 : ∀ k, k ≤ L → ∀ x' : ℝ → SubmoduleColIdentityCondition d, Continuous x' →
      (∀ θ, orderEqLeadingCoeff (x' θ).1 = ∏ i, (X - C (Y (L - k) θ i))) → ∀ g', OpensDifferentiableAtToMulData R.K x' g' →
      ∃ mvPolynomialEqRange : List (MulAut (Order.DualNumberInProof d)), (∀ ψ ∈ mvPolynomialEqRange, ∃ col', Monotone col' ∧ GenColCondition col' m ψ) ∧
        g' = mvPolynomialEqRange.prod := by
    intro k
    induction k with
    | zero =>
      intro _ x' hx' hr' g' hg'
      refine ⟨[], by simp, ?_⟩
      simp only [List.prod_nil]
      exact ToLexLeToLexHppTheory.gEqOne_3 hC R x' (Y L) (H (L + 1)) (ρ L) g' hx' (by simpa using hr')
        (fun θ i => ((logInProof_161 L le_rfl θ).2 i).1)
        (fun i j hij => ((logInProof_161 L le_rfl 0).2 i).2 j (hHL.ne hij)) hg'
    | succ k ih =>
      intro hk x' _ hr' g' hg'
      obtain ⟨g₁, g₂, x₂, hx₂, hr₂, hg₂, rfl, col, hcol, htwImpl, -⟩ := hProdIdentity_12 (L - (k + 1)) (by omega) x' hr' g' hg'
      obtain ⟨mvPolynomialEqRange, hCol_10, rfl⟩ := ih (by omega) x₂ hx₂
        (by rw [show L - k = L - (k + 1) + 1 by omega]; exact hr₂) g₂ hg₂
      refine ⟨mvPolynomialEqRange ++ [g₁], fun ψ hψ => ?_, by simp [List.prod_append]⟩
      rcases List.mem_append.1 hψ with h | h
      · exact hCol_10 ψ h
      · rw [List.mem_singleton.1 h]; exact ⟨col, hcol, htwImpl⟩
  have hr0 : ∀ θ, orderEqLeadingCoeff (x θ).1 = ∏ i, (X - C (Y 0 θ i)) := fun θ => by rw [hY0Impl]; exact hmonImpl θ
  obtain ⟨g₁, g₂, x₂, hx₂, hr₂, hg₂, rfl, col, hcol, htwImpl, hrel⟩ := hProdIdentity_12 0 hL x hr0 g t2SpaceInProof_4
  obtain ⟨mvPolynomialEqRange, hCol_10, rfl⟩ := hContinuous_4 (L - 1) (by omega) x₂ hx₂
    (by rw [show L - (L - 1) = 0 + 1 by omega]; exact hr₂) g₂ hg₂
  refine ⟨col, g₁, mvPolynomialEqRange, rfl, hcol, htwImpl, hCol_10, fun p q i j hp hq => ?_⟩
  have hz : Y 0 0 = y (circleMap 0 r ω) := by rw [hY0Impl]; simp
  rw [← hz] at hp hq
  rw [hrel p q i j hp hq, expInProof_149]

end Arithmetic.MilnorWood.RootMonodromy
