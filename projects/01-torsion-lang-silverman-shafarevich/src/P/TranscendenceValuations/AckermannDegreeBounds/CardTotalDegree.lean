import P.TranscendenceValuations.AckermannDegreeBounds.DerivIdealSheafIteratePowLe
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.K
open MvPolynomial Module Set
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

omit [Fintype ι] in
theorem aevalLeTotalDegree_8 {q : σ → MvPolynomial ι k} (hq : ∀ a, (q a).totalDegree ≤ T) (χ : MvPolynomial σ k) :
    (aeval q χ).totalDegree ≤ χ.totalDegree * T := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun a _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hq a))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (le_totalDegree hd)
omit [Fintype ι] in
theorem overIdentity [IsAlgClosed Ω] {y' : σ → Ω'} {y : σ → Ω} (h : colLeSpan k y' ≤ colLeSpan k y) : ∃ (O : ValuationSubring Ω') (r : Ω' → Ω),
    Over k O ∧ ValuationHeightToolkit.aLeCard.ResCondition k O r ∧ ∀ a, y' a ∈ O ∧ r (y' a) = y a := by
  classical
  let φ := (aeval y' : MvPolynomial σ k →ₐ[k] Ω').toRingHom
  obtain ⟨ξ, hξ⟩ : ∃ ξ : φ.range →+* Ω, ∀ P, ξ (φ.rangeRestrict P) = aeval y P :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨(aeval y : _ →ₐ[k] Ω).toRingHom, fun P hP =>
      h (aevalIff_15.2 (congrArg Subtype.val (RingHom.mem_ker.1 hP)))⟩, fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩
  obtain ⟨O, hle, ρ, h1, h2⟩ := ValuationHeightToolkit.valuationIff_8 φ.range ξ
  have e : ∀ (P : MvPolynomial σ k) {a} (_ : aeval y' P = a), ∃ ha : a ∈ O, ρ ⟨a, ha⟩ = aeval y P := by
    rintro P _ rfl
    exact ⟨hle ⟨P, rfl⟩, (h1 (φ.rangeRestrict P)).trans (hξ P)⟩
  exact ⟨O, fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0, fun c => (e _ (aeval_C _ c)).1, ValuationHeightToolkit.aLeCard.resCondition _ ρ
    (fun c => (e _ (aeval_C _ c)).2.trans (aeval_C _ c)) h2 fun a ha => dif_pos ha, fun a => ⟨(e _ (aeval_X _ a)).1,
      (dif_pos (e _ (aeval_X _ a)).1).trans ((e _ (aeval_X _ a)).2.trans (aeval_X _ a))⟩⟩
theorem aevalEqRange [CharZero k] [IsAlgClosed Ω] (hT : 2 ≤ T) (hS : TotalDegreeTopCondition S T) {z' : ι → Ω'} (hz : Top S z') {z : ι → Ω}
    (hn : ¬ colLeSpan k z' ≤ colLeSpan k z) : ∃ r ∈ colLeSpan k z', r ∉ colLeSpan k z ∧ r.totalDegree ≤ T ^ (2 * Fintype.card ι) := by
  obtain ⟨I, -, i1Impl, i2Impl⟩ := submoduleEqLinearMap (k := k) z' (J := ∅) algebraicIndependent_empty_type
  obtain ⟨c, hc⟩ := spanBound_3 (k := k) ((fun i : I => z' i) ∘ (Fintype.equivFin I).symm) z' fun i => by
    rw [AlgImpl, (Equiv.surjective _).range_comp]; exact i2Impl i
  obtain ⟨lin, l1, l2Impl, expLeNorm⟩ : ∃ lin : (ι → k) → MvPolynomial ι k, (∀ c, (lin c).totalDegree ≤ 1) ∧
      (∀ c (x : ι → Ω), aeval x (lin c) = ∑ i, c i • x i) ∧ ∀ c, ∑ i, c i • z' i = aeval z' (lin c) :=
    ⟨fun c => ∑ i, c i • X i, fun c => totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (totalDegree_X i).le,
      fun c x => by simp, fun c => by simp⟩
  simp only [expLeNorm] at hc
  have int : ∀ i, IsIntegral (Algebra.adjoin k (range fun a => aeval z' (lin (c a)))) (z' i) := fun i => isIntegralAdjoin_17 hc
    (isIntegral_algebraMap (x := (⟨z' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (range z'))))
  have valuationEqOne_8 : AlgebraicIndependent k fun a => aeval z' (lin (c a)) := aEqZero_3.2 ((Nat.cast_le.2 (Fintype.card_fin _).le).trans
    ((aEqZero_3.1 i1Impl).trans (finrankBound_2 (t := fun a => aeval z' (lin (c a))) fun i => (int i.1).isAlgebraic)))
  obtain ⟨d, hd⟩ := ValuationHeightToolkit.D.cardNeOne (k := k) _ ((finite_of_encard_le_coe (ValuationHeightToolkit.D.aevalEqEncard z' (fun a => lin (c a)) (subEqSubmoduleSystem valuationEqOne_8)
    int Ω fun a => aeval z (lin (c a)))).insert z)
  obtain ⟨Y, y0Impl, y1Impl, y2⟩ : ∃ Y : Option (Fin (Fintype.card I)) → MvPolynomial ι k, (∀ o, (Y o).totalDegree ≤ 1) ∧ Y none = lin d ∧
    ∀ a, lin (c a) = Y (some a) := ⟨fun o => lin (o.elim d c), fun _ => l1 _, rfl, fun _ => rfl⟩
  simp only [y2] at hc valuationEqOne_8 hd
  obtain ⟨R, -, r2, addBound⟩ := irreducibleIff (by omega) hS Y (fun o => (y0Impl o).trans (by omega)) hz valuationEqOne_8 fun i => by
    simp only [← y2]; exact (int i).isAlgebraic
  refine ⟨aeval Y R, aevalIff_15.2 ((comp_aeval_apply Y (aeval z') R).trans ((addBound R).2 dvd_rfl)), fun h => hn ?_,
    (aevalLeTotalDegree_8 y0Impl R).trans ((mul_one _).trans_le (r2.trans (derivIdealSheafIterate_pow_le hT _)))⟩
  obtain ⟨O, r, o, hr, e⟩ := overIdentity (k := k) (y' := fun o => aeval z' (Y o)) (y := fun o => aeval z (Y o)) fun P hP =>
    Ideal.mem_of_dvd _ ((addBound P).1 (aevalIff_15.1 hP)) (aevalIff_15.2 ((comp_aeval_apply Y (aeval z) R).symm.trans (aevalIff_15.1 h)))
  have ev := hr.aeval o (oMembership_18 (hc O o) fun a => (e (some a)).1)
  have le : colLeSpan k z' ≤ colLeSpan k (r ∘ z') := fun P hP =>
    aevalIff_15.2 (by rw [ev, aevalIff_15.1 hP, ← map_zero (aeval (R := k) z'), ← ev, map_zero])
  have e0 := (ev (Y none)).trans (e none).2
  rw [y1Impl, l2Impl, l2Impl] at e0
  rwa [hd (Or.inr ⟨le, fun a => (ev (Y (some a))).trans (e (some a)).2⟩) (Or.inl rfl) e0] at le
theorem cardTotalDegree : submonoidInProof := fun ι _ => ⟨2 * Fintype.card ι + 2 * Fintype.card ι, fun T S Ω _ _ z hT hS hz => by
  obtain ⟨s, r, s1, s2, s3Impl, s4Impl⟩ := existsMonicEvalEval (topIffIdeal.1 hz) (fun r => r.totalDegree ≤ T ^ (2 * Fintype.card ι)) fun Q hQ hn => by
    obtain ⟨L, _, _, _, z', rfl⟩ := ValuationHeightToolkit.D.valuationIdentity_4 hQ.1.1
    rw [← ValuationHeightToolkit.aLeCard.comapIdentity_7 (IsScalarTower.toAlgHom AlgebraicClosureCarrier Ω (AlgebraicClosure Ω)) z] at hn ⊢
    exact aevalEqRange hT hS (topIffIdeal.2 hQ) hn
  refine ⟨_, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ s2).trans ?_), mt aevalIff_15.2 s3Impl,
    fun a ha h => s4Impl _ (RingHom.ker_isPrime _) (Ideal.span_le.2 ha) (mt aevalIff_15.1 h)⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (cardBound_70 hT hS s s1)⟩

end
end ProjectiveDynamics.K
