import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.ReductionOfIdeals.FinitePlaceApplyNonneg
import P.ShafarevichVarieties.DerivationsAtValuations.RelativeInequalityAt2
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Height IntermediateField
namespace ProjectiveVarieties.D

namespace BinaryPolynomialImpl
variable {E K F ι : Type} [Field E] [CharZero E] [Field K] [CharZero K] [Field F]

theorem clear {x : ι → E} (t : adjoin ℚ (Set.range x) = ⊤) (T : Finset E) : ∃ (u : MvPolynomial ι ℚ) (n : E → MvPolynomial ι ℚ),
    aeval x u ≠ 0 ∧ ∀ g ∈ T, aeval x u * g = aeval x (n g) := by
  classical
  choose p q n e using EpsilonMemAdjoinRangeIffTheory.isHomogeneousEqEval t
  refine ⟨∏ w ∈ T, q w, fun w => (∏ w ∈ T.erase w, q w) * p w, by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun w _ => n w, fun w hw => ?_⟩
  rw [← Finset.prod_erase_mul T q hw, map_mul, map_mul, mul_assoc, e]

theorem lift {x : ι → E} {y : ι → K} {u : MvPolynomial ι ℚ} (s : InjInjectivePadicValNatData x y) (n : aeval y u ≠ 0) {B : Subalgebra ℚ K} {ev : K → F}
    (h : ProjectiveVarietiesCondition_53 B ev) (d : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0) : ∃ (A : Subalgebra ℚ E) (e : E → F), ProjectiveVarietiesCondition_53 A e ∧
      (∀ (g : E) (P : MvPolynomial ι ℚ) (v : K), aeval x u * g = aeval x P → aeval y P = aeval y u * v → v ∈ B → g ∈ A ∧ e g = ev v) ∧
      ∀ (g : E) (P P' : MvPolynomial ι ℚ), aeval x u * g = aeval x P → aeval x u * g⁻¹ = aeval x P' → g ∈ A ∨ g⁻¹ ∈ A ∧ e g⁻¹ = 0 := by
  have k : ∃ φ : EpsilonMemAdjoinRangeIffTheory.detLog x u →+* K, ∀ a : EpsilonMemAdjoinRangeIffTheory.detLog x u, EpsilonMemAdjoinRangeIffTheory.ev x y a = φ a := ⟨EpsilonMemAdjoinRangeIffTheory.hom s n, fun _ => rfl⟩
  obtain ⟨A, m, i⟩ := comp h k
  have l : ∀ (g : E) (P : MvPolynomial ι ℚ), aeval x u * g = aeval x P → g ∈ EpsilonMemAdjoinRangeIffTheory.detLog x u := fun g P e => ⟨P, 1, by rwa [pow_one]⟩
  refine ⟨A, _, i, fun g P v e f b => ?_, fun g P P' e e' => ?_⟩
  · have o : EpsilonMemAdjoinRangeIffTheory.ev x y g = v := EpsilonMemAdjoinRangeIffTheory.optionEquivLeftEqAeval s ⟨P, u, n, e, f.symm⟩
    exact ⟨(m g).2 ⟨l g P e, by rwa [o]⟩, congrArg ev o⟩
  · have o := mulEqOne_49 k (l g P e) (l _ P' e')
    exact (d (EpsilonMemAdjoinRangeIffTheory.ev x y g)).imp (fun b => (m g).2 ⟨l g P e, b⟩) fun b =>
      ⟨(m _).2 ⟨l _ P' e', by rw [o]; exact b.1⟩, (congrArg ev o).trans b.2⟩

end BinaryPolynomialImpl

open BinaryPolynomialImpl in
theorem isAlgebraicFieldIsAlgebraicMap : SmoothHypersurfacesBGtSummandData → CharZeroNumberFieldCondition → CharZeroIntermediateFieldCondition_18 → CharZeroMvPolynomialCondition_22 := by
  intro _ varLocalHeight no E ι _ _ _ s p x ψ τ t primrecGtUnpair_2 K _ _ T fg
  classical
  obtain ⟨r, q, b, tb, no⟩ := no K fg
  obtain ⟨T₀, T₁, c, l₀, primrecGtUnpair_2⟩ := primrecGtUnpair_2 r
  obtain ⟨T', c', s', τ', l', hValueNonneg_32, h'⟩ := varLocalHeight E p τ T₀ l₀
  obtain ⟨U, d, sU, -, -, d0, hU⟩ := varLocalHeight K q b T fun z _ => tb.isAlgebraic_field.isAlgebraic z
  obtain ⟨u, n, u0, hn⟩ := clear t (T' ∪ (T₁ ∪ T₁.image (·⁻¹)))
  obtain ⟨z, isHomogeneousDvdCastRingHom, idealEqTop, logDetEqMax⟩ : ∃ z : Fin p ⊕ Fin T'.card → E, (∀ a, z (.inl a) = τ a) ∧ (∀ i, z i ∈ T') ∧ ∀ g ∈ T', ∃ i, z i = g :=
    ⟨Sum.elim τ fun i => T'.equivFin.symm i, fun _ => rfl, Sum.rec τ' fun i => (T'.equivFin.symm i).2,
      fun g m => ⟨.inr (T'.equivFin ⟨g, m⟩), congrArg Subtype.val (T'.equivFin.symm_apply_apply ⟨g, m⟩)⟩⟩
  have instMaxInProof_2 : ∀ i, aeval x u * z i = aeval x (n (z i)) := fun i => hn _ (Finset.mem_union_left _ (idealEqTop i))
  refine ⟨T'.card, u, fun i => n (z i), u0, fun a => by rw [← instMaxInProof_2, isHomogeneousDvdCastRingHom], fun i => by
    rw [← instMaxInProof_2, mul_div_cancel_left₀ _ u0]; exact l' _ (idealEqTop i), ?_⟩
  refine Set.Finite.of_injOn (f := fun v => Sum.elim v (Subtype.val : U → K)) ?_
    (fun v _ v' _ e => funext fun i => congrFun e (.inl i)) (no ((Fin p ⊕ Fin T'.card) ⊕ U)
      (max (c' * (r + p * (|c| * (1 + T.card * (d * (r + 1)))))) (d * (r + 1))))
  intro v hvImpl F _ _ B ev fr lieLeNorm dec addBound_13 addMonoidEndInProof_9
  have supportEqUpdate : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0 := fun g => dec {g} g (Finset.mem_singleton_self g)
  have D0Impl := metricStrictBound (F := F)
  have S0 : 0 ≤ ∑ j, logHeight₁ (ev (b j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have P0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + ∑ j, logHeight₁ (ev (b j)) := by linarith
  have tendstoGtAtTop : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have fr' : (Module.finrank ℚ F : ℝ) ≤ r := Nat.cast_le.2 fr
  have UniformBoundsImpl : (U : Set K) ⊆ B := fun g m => addMonoidEndInProof_9 (.inr ⟨g, m⟩)
  have hU' := fun g (m : g ∈ U) => (hU F B ev UniformBoundsImpl lieLeNorm g m).trans (subMembershipLeAck d0 tendstoGtAtTop fr' D0Impl S0)
  obtain ⟨M, M0, valueEqZero_22, hM⟩ := den T ev
  have hLogEqBy_30 : Real.log M ≤ T.card * (d * (r + 1)) * (1 + Real.log |(discr F : ℝ)| + ∑ j, logHeight₁ (ev (b j))) := by
    refine valueEqZero_22.trans ((Finset.sum_le_card_nsmul _ _ _ fun g m => hU' g (sU m)).trans_eq ?_)
    rw [nsmul_eq_mul, ← mul_assoc]
  have L : ∀ y : ι → K, InjInjectivePadicValNatData x y → aeval y u ≠ 0 → (∀ i, aeval y (n (z i)) = aeval y u * v i) → ∃ (A : Subalgebra ℚ E) (e : E → F),
      ProjectiveVarietiesCondition_53 A e ∧ ProjectiveVarietiesCondition_5 A e T₁ ∧ (∀ i, z i ∈ A ∧ e (z i) = ev (v i)) ∧ ∀ i, y i ∈ B → x i ∈ A ∧ e (x i) = ev (y i) := fun y subIsSymm ny eyImpl => by
    obtain ⟨A, e, i, f, g⟩ := lift subIsSymm ny lieLeNorm supportEqUpdate
    exact ⟨A, e, i, fun a m => g a _ _ (hn _ (Finset.mem_union_right _ (Finset.mem_union_left _ m)))
      (hn _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)))),
      fun j => f _ _ _ (instMaxInProof_2 j) (eyImpl j) (addMonoidEndInProof_9 (.inl j)), fun j m => f _ (u * X j) _ (by rw [map_mul, aeval_X]) (by rw [map_mul, aeval_X]) m⟩
  obtain ⟨y₀, s₀, n₀, -, e₀⟩ := hvImpl ⊤ fun _ _ => ValuationSubring.mem_top _
  obtain ⟨A₀, hMap_304, i₀, -, z₀, -⟩ := L y₀ s₀ n₀ e₀
  have subalgebraExpSym : (T' : Set E) ⊆ A₀ := fun g m => by
    obtain ⟨i, rfl⟩ := logDetEqMax g m
    exact (z₀ i).1
  have hτ := primrecGtUnpair_2 F M A₀ hMap_304 fr M0 (fun g m => subalgebraExpSym (s' m)) i₀ fun w e => by
    obtain ⟨O, spanInProof_21, elimInr_5⟩ := ring lieLeNorm supportEqUpdate w
    obtain ⟨y, subIsSymm, ny, ⟨gy, l, existsCastSubmatrix⟩, eyImpl⟩ := hvImpl O fun g m => (spanInProof_21 g).2 ⟨UniformBoundsImpl (sU m), hM w e g m⟩
    obtain ⟨A, e, iA, dA, onePointSubfield, xA⟩ := L y subIsSymm ny eyImpl
    have ofApplyExtIffEq := fun i => (spanInProof_21 _).1 (gy i)
    refine ⟨A, e, iA, dA, fun g m => ?_, fun i => ⟨(xA i (ofApplyExtIffEq i).1).1, by rw [(xA i (ofApplyExtIffEq i).1).2]; exact (ofApplyExtIffEq i).2⟩, l, ?_⟩
    · obtain ⟨i, rfl⟩ := logDetEqMax g (s' m)
      exact ⟨(onePointSubfield i).1, (onePointSubfield i).2.trans (z₀ i).2.symm⟩
    · have o : e ∘ x = ev ∘ y := funext fun i => (xA i (ofApplyExtIffEq i).1).2
      rw [o, ← (mvPolynomialIdentity_35 lieLeNorm (fun i => (ofApplyExtIffEq i).1) _).2]
      exact elimInr_5 _ existsCastSubmatrix
  rintro (i | g)
  · refine ((congrArg logHeight₁ (z₀ i).2).ge.trans (h' F A₀ hMap_304 subalgebraExpSym i₀ _ (idealEqTop i))).trans
      ((normStrictBound_2 hValueNonneg_32 tendstoGtAtTop fr' D0Impl S0 ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) P0))
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => (hτ a).trans (logBound_20 (Real.log_natCast_nonneg M) D0Impl S0 hLogEqBy_30)).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  · exact (hU' g g.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) P0)

end ProjectiveVarieties.D
