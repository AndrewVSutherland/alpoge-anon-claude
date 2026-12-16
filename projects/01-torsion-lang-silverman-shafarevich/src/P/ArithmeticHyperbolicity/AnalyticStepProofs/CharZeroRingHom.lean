import P.ArithmeticHyperbolicity.ModelsAndBlowups.HyperbolicFiniteCondition

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic

namespace NeTopCharZeroIffTheory

theorem mvPolynomialEqAeval_11 {k : Type} [Field k] [Algebra k ℂ] {N : ℕ} (y : Space N)
    (p : MvPolynomial (Fin N) k) : eval y (map (algebraMap k ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def]

theorem charZeroInProof_7 (k : Type) [Field k] [Algebra k ℂ] : CharZero k :=
  (RingHom.charZero_iff (algebraMap k ℂ).injective).mpr inferInstance

theorem functionFieldInProof_16 (hclosedInProof_6 : ModelFunctionFieldCondition) (smoothModel : SmoothModelInProof)
    (hclosedInProof_3 : ModelHasTrdegCondition) (birationalInProof_70 : BirationalImpl) (hclosedInProof_11 : ModelConeCondition)
    (k : Type) [Field k] [Algebra k ℂ] (V : ProjVariety k) (n g : ℕ)
    (G : MvPolynomial (Fin (V.M + 1)) k) (hn : 0 < n) (htrImpl : HasTrdeg k V.functionFieldInProof n)
    (hG : G.IsHomogeneous g) (hGNotMemIdeal : G ∉ V.ideal)
    (iSupConstZero_2 : ∀ (Y : Model k V.functionFieldInProof) (C : Cone (Y.M + 1) n) (e e' : ℕ)
      (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k),
      IsClosedInsertCondition {y : Space (V.M + 1) | V.IsPointInProof y} → 0 < e →
      (∀ i, (b i).IsHomogeneous e) → (∀ i, (a i).IsHomogeneous e') →
      (∀ y ∈ C.pts, (fun i => aeval y (a i)) ∈ insert 0 {y : Space (V.M + 1) | V.IsPointInProof y} ∧
        ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l) →
      ∀ y ∈ C.pts, aeval y h ≠ 0 → aeval (fun i => aeval y (a i)) G ≠ 0 →
        ∃ D, ∀ᶠ x in nhds y, C.DerivCondition x D) :
    HasTrdegPluriFormCondition k V.functionFieldInProof n := by
  have := charZeroInProof_7 k
  obtain ⟨Y₀⟩ := hclosedInProof_6 k V
  obtain ⟨Y, hY⟩ := smoothModel k V.functionFieldInProof ⟨Y₀⟩
  obtain ⟨C, hC⟩ := hclosedInProof_3 k V.functionFieldInProof n Y htrImpl hY
  obtain ⟨hclosed, e, e', a, b, h, he, hb, ha, hNeInProof, hpts⟩ := birationalInProof_70 k V Y C.pts G g hC hG hGNotMemIdeal
  refine hclosedInProof_11 k V.functionFieldInProof n Y C (h * aeval a G) hn htrImpl hC hNeInProof ?_
  intro y hy hy0
  rw [map_mul] at hy0
  have hh : aeval y h ≠ 0 := left_ne_zero_of_mul hy0
  have polynomialEval_19 : aeval (fun i => aeval y (a i)) G ≠ 0 := by
    have := right_ne_zero_of_mul hy0
    rwa [aeval_eq_bind₁, aeval_bind₁] at this
  exact iSupConstZero_2 Y C e e' a b h hclosed he hb ha hpts y hy hh polynomialEval_19

end NeTopCharZeroIffTheory

open NeTopCharZeroIffTheory in
theorem functionFieldIsHomogeneousOne : SmoothModelBirationalCondition_2 := by
  intro hclosedInProof_6 smoothModel hclosedInProof_3 birationalInProof_70 iSupConstZero_2 hclosedInProof_11 k _ _ V n hn htrImpl hNo
  refine functionFieldInProof_16 hclosedInProof_6 smoothModel hclosedInProof_3 birationalInProof_70 hclosedInProof_11 k V n 0 1 hn htrImpl
    (isHomogeneous_one _ _) (Ideal.IsPrime.ne_top' ∘ (Ideal.eq_top_iff_one _).mpr) ?_
  intro Y C e _ a b h hclosed he hb _ hpts y hy hh _
  refine iSupConstZero_2 (Y.M + 1) n (V.M + 1) e C {y : Space (V.M + 1) | V.IsPointInProof y}
    (fun i => map (algebraMap k ℂ) (a i)) (fun l => map (algebraMap k ℂ) (b l))
    (map (algebraMap k ℂ) h) hclosed hNo he (fun i => (hb i).map _) ?_ y hy ?_
  · intro z hz
    simp only [mvPolynomialEqAeval_11]
    exact hpts z hz
  · rwa [mvPolynomialEqAeval_11]

open NeTopCharZeroIffTheory in
theorem charZeroRingHom_2 : SmoothModelBirationalCondition := by
  intro hclosedInProof_6 smoothModel hclosedInProof_3 birationalInProof_70 iSupConstZero_2 hclosedInProof_11 k _ _ V n e G hn htrImpl hG hGNotMemIdeal hMod
  refine functionFieldInProof_16 hclosedInProof_6 smoothModel hclosedInProof_3 birationalInProof_70 hclosedInProof_11 k V n e G hn htrImpl hG hGNotMemIdeal ?_
  intro Y C e₁ e₂ a b h hclosed he hb ha hpts y hy hh polynomialEval_19
  refine iSupConstZero_2 (Y.M + 1) n (V.M + 1) e₁ e₂ C {y : Space (V.M + 1) | V.IsPointInProof y}
    {z | aeval z G = 0} (fun i => map (algebraMap k ℂ) (a i)) (fun l => map (algebraMap k ℂ) (b l))
    (map (algebraMap k ℂ) h) hclosed hMod he (fun i => (hb i).map _) (fun i => (ha i).map _) ?_ y hy
    ?_ ?_
  · intro z hz
    simp only [mvPolynomialEqAeval_11]
    exact hpts z hz
  · rwa [mvPolynomialEqAeval_11]
  · simpa only [mvPolynomialEqAeval_11, Set.mem_ofPred_eq] using polynomialEval_19

end Arithmetic.Hyperbolic
