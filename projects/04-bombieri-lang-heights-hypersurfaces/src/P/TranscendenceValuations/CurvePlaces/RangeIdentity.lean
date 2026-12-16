import P.TranscendenceValuations.CurvePlaces.ArithmeticProjectiveHeightsCondition
import P.TranscendenceValuations.CurvePlaces.Bound

set_option autoImplicit false
noncomputable section
namespace UniformPoints.AckMonoRightAckTheory.Y
open MvPolynomial IntermediateField Set GT UniformBounds Module NumberField Arithmetic.HeightTransfer
theorem effectiveFormLeAdd (vEqZero : MatrixIsHomogeneousCondition) (uniformBounds : UpdateSubringCondition) (sub : GeneralTypeIsAlgebraicCondition) (V : IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition) {G : ℕ → ℕ} (mono : Monotone G) (Lv : Arithmetic.ProjectiveHeights.LevelWith G)
    {g m M n : ℕ} (l : 2 ^ 2 ^ (g + 12) ≤ m) {K : Type} [Field K] [CharZero K] (AbsNatAbsMaxNoIndexClass : M ≤ g) (x : Fin M → K) (T : Fin n → Fin M)
    (top : adjoin ℚ (range x) = ⊤) (tb : IsTranscendenceBasis ℚ (x ∘ T)) (sz : ∀ b, EffectiveEliminationInputs.EffectiveForm.AlgOfSize g (x ∘ T) (x b)) (gt : GeneralType ℚ K)
    (F : Type) [Field F] [NumberField F] (y : Fin M → F) (dg : finrank ℚ F ≤ g) (morSubalgebraEndGt : (discr F).natAbs ≤ g) (sp : ValuationHeightToolkit.colLeSpan ℚ x ≤ ValuationHeightToolkit.colLeSpan ℚ y) :
    EffectiveEliminationInputs.EffectiveForm.Exceptional (G (m + (g + 1) + g) * (g + 1)) (y ∘ T) ∨ ∀ i, Height.logHeight₁ (y i) ≤ (G (m + (g + 1) + g) * (g + 1) : ℕ) := by
  have powBoundInProof_57 : n ≤ M := by simpa using Fintype.card_le_of_injective T tb.1.injective.of_comp
  have l' : 2 ^ 2 ^ (n + 12) ≤ m := (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right (powBoundInProof_57.trans AbsNatAbsMaxNoIndexClass) 12))).trans l
  have m0 : 0 < m := (Nat.two_pow_pos _).trans_le l
  obtain ⟨D, isHomogeneousIdentity, f, r, ind⟩ := regularGtSucc vEqZero sub V tb gt l'
  clear l l'
  obtain ⟨B, hB⟩ := existsBasisDerivation isHomogeneousIdentity
  let X : Site M :=
    { K := K, n := n, x := Fin.cons 1 x, T := fun i => (T i).succ, D := B, one := rfl
      top := top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)))
      basis := tb
      dual := fun i j => by rw [hB]; exact isHomogeneousIdentity.dual i j }
  have size : X.CardNatAbsCondition (m + (g + 1)) := fun b => by
    refine Fin.cases ?_ (fun b => ?_) b
    · exact effectiveFormExceptional (xLeMul_2 (x ∘ T)) (by omega)
    · exact effectiveFormExceptional (sz b) (by omega)
  have sec : ∀ i, X.WittVectorMvPolynomialCondition (fun _ : Fin 1 => 1) m 0 (f i) := fun i O b natDegreeBound _ _ => by
    obtain ⟨-, oneLtValuation, w, -, h⟩ := natDegreeBound
    obtain ⟨u, p, q, c⟩ := aevalDistinct_20 (r i).2 (r i).1 m0 (notForallTopLeIff uniformBounds gt.1 (r := n - 1) w tb (by omega) oneLtValuation h)
    have e : X.addLeCard u = ValuationHeightToolkit.aevalInProof_3 D u := (Matrix.det_transpose _).symm.trans (congrArg Matrix.det (Matrix.ext fun i j => by
      show B i (u j) / u j = D i (u j) / u j
      rw [hB]))
    refine ⟨u, e.trans_ne p, ?_, fun _ => c⟩
    rw [e, pow_zero, one_mul]
    exact q
  have c0 : count (fun _ : Fin 1 => 1) (fun _ => 0) (Fin.cons 1 y : Fin (M + 1) → F) = 0 := by
    unfold Arithmetic.HeightTransfer.count
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    refine subringInProof_8 fun h => ?_
    obtain ⟨b, h⟩ := h 0
    simp at h
  refine (Lv (m + (g + 1)) M 1 m (fun _ => 1) (fun _ => 0) X f ⟨by omega, fun _ => ⟨isHomogeneous_one _ _, matrixInProof_122 _⟩, fun i => i.elim0⟩ size m0
    (by omega) ⟨0, by rw [map_one]; exact one_ne_zero⟩ sec ind F (Fin.cons 1 y) fun P e => (pNeTotalDegree y P).symm.trans
      (RingHom.mem_ker.1 (sp (RingHom.mem_ker.2 ((pNeTotalDegree x P).trans e))))).imp (fun h => ?_) fun h i => maxLeFinitePlace morSubalgebraEndGt ((heightLogHeight y i).trans (h.trans ?_))
  · exact effectiveFormExceptional (t := y ∘ T) h ((mono (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ g.succ_pos))
  · rw [c0, mul_zero, zero_add]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mono (Nat.add_le_add_left dg _))) (add_nonneg zero_le_one ?_)
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
theorem rangeIdentity_27 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) : UniformPoints.Y.ArithmeticProjectiveHeightsCondition := fun V Lv =>
  ⟨fun g => ack 19 (2 ^ 2 ^ (g + 12) + (g + 1) + g + 5) * (g + 1), bound, fun _ _ _ _ _ AbsNatAbsMaxNoIndexClass _ x T top tb sz gt F _ _ y dg morSubalgebraEndGt sp =>
    effectiveFormLeAdd vEqZero uniformBounds sub V (G := fun g => ack 19 (g + 5)) (fun _ _ h => ack_mono_right 19 (Nat.add_le_add_right h 5)) Lv le_rfl AbsNatAbsMaxNoIndexClass x T top tb sz gt F y dg morSubalgebraEndGt sp⟩
end UniformPoints.AckMonoRightAckTheory.Y
