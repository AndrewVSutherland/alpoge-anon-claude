import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.CharZeroAlgebraicIndependent
import P.TranscendenceValuations.BoundedComplexityLifts.ProveClosedDistanceConstraints
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace EffectiveElimination.B
open MvPolynomial EffectiveEliminationInputs.EffectiveForm EffectiveEliminationInputs.PolynomialElimination Z Set
open Fintype (card)
namespace Z
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem boundedDegree_10 (h : EffectiveEliminationInputs.EffectiveForm.Bounded g P) (l : g ≤ g' := by omega) : EffectiveEliminationInputs.EffectiveForm.Bounded g' P := (fromBlocksIdentity σ σ g g' P P).1 l h
theorem mvPolynomialBound_3 (i : σ) : EffectiveEliminationInputs.EffectiveForm.Bounded 1 (X i : MvPolynomial σ ℤ) := (fromBlocksIdentity σ σ 0 0 0 0).2.2.1 i
theorem boundedDegreeMvPolynomial_6 {m : ℤ} (h : m.natAbs ≤ 2 ^ g) : EffectiveEliminationInputs.EffectiveForm.Bounded g (C m : MvPolynomial σ ℤ) := (fromBlocksIdentity σ σ g 0 0 0).2.2.2.1 m h
theorem b0Impl : EffectiveEliminationInputs.EffectiveForm.Bounded g (0 : MvPolynomial σ ℤ) := (fromBlocksIdentity σ σ g 0 0 0).2.1
theorem b1Impl : EffectiveEliminationInputs.EffectiveForm.Bounded g (1 : MvPolynomial σ ℤ) := boundedDegreeMvPolynomial_6 Nat.one_le_two_pow
theorem boundedDegree_17 (h : EffectiveEliminationInputs.EffectiveForm.Bounded g P) (h' : EffectiveEliminationInputs.EffectiveForm.Bounded g Q) : EffectiveEliminationInputs.EffectiveForm.Bounded (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]; exact (fromBlocksIdentity σ σ g 0 P _).2.2.2.2.2.1 h ((fromBlocksIdentity σ σ g 0 Q 0).2.2.2.2.1 h')
theorem boundedDegree_11 (h : EffectiveEliminationInputs.EffectiveForm.Bounded g P) (h' : EffectiveEliminationInputs.EffectiveForm.Bounded g' Q) : EffectiveEliminationInputs.EffectiveForm.Bounded (g + g') (P * Q) := (fromBlocksIdentity σ σ g g' P Q).2.2.2.2.2.2.1 h h'
theorem boundedDegreeRename_3 (h : EffectiveEliminationInputs.EffectiveForm.Bounded g P) (f : σ → τ) : EffectiveEliminationInputs.EffectiveForm.Bounded g (rename f P) := (fromBlocksIdentity σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 h f
theorem boundedDegreeOptionEquivLeft_2 {R : MvPolynomial (Option σ) ℤ} (h : EffectiveEliminationInputs.EffectiveForm.Bounded g R) (j) : EffectiveEliminationInputs.EffectiveForm.Bounded g ((optionEquivLeft ℤ σ R).coeff j) :=
  ((fromBlocksIdentity σ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R h).2 j
variable {A : Type} [CommRing A] {t : τ → A}
theorem evalInProof_2 {f : σ → τ} (i : f.Injective) (h : Exceptional g (t ∘ f)) (l : g ≤ g') : Exceptional g' t :=
  let ⟨H, a, b, c⟩ := h; ⟨_, (map_ne_zero_iff _ (rename_injective f i)).2 a, boundedDegree_10 (boundedDegreeRename_3 b f), (aeval_rename _ _ _).trans c⟩
theorem exceptionalInProof_2 (h : Exceptional g t) (l : g ≤ g') : Exceptional g' t := let ⟨H, a, b, c⟩ := h; ⟨H, a, boundedDegree_10 b, c⟩
theorem quotOfSize_6 (i : τ) [Nontrivial A] (l : 1 ≤ g) : QuotOfSize g t (t i) := ⟨X i, 1, boundedDegree_10 (mvPolynomialBound_3 i), b1Impl, by simp, by simp⟩
theorem quotOfSize_7 (f : σ → τ) {a} (h : QuotOfSize g (t ∘ f) a) (l : g ≤ g') : QuotOfSize g' t a :=
  let ⟨p, q, a, b, c, d⟩ := h
  ⟨_, _, boundedDegree_10 (boundedDegreeRename_3 a f), boundedDegree_10 (boundedDegreeRename_3 b f), by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩
end Z

theorem rel : MvPolynomialCardCondition := by
  intro γ ι κ _ _ M g Y hM hY h
  obtain ⟨Ω₀, _, _, _, c₀, i⟩ := gen γ
  obtain ⟨μ, R, b, n, r, k⟩ := uNeFinrank γ ι κ Ω₀ M g Y c₀ hM hY
  refine ⟨μ, fun e => n (by rw [e, map_zero]), boundedDegree_10 b, ?_⟩
  rintro Ω _ _ c ⟨y, s⟩
  by_contra o
  obtain ⟨Ω', _, _, _, φ, -⟩ := existsAlgClosedCharZeroEmbedding Ω
  refine h Ω₀ c₀ ((k Ω' (φ ∘ c) ?_ fun q m => ?_).1 ⟨φ ∘ y, fun l => ?_⟩) (aEqZero_3.2 i)
  · rwa [← polynomialIdentity_3, map_ne_zero]
  · rw [algebraicIndependent_iff.1 i q (r q m).2, map_zero]
  · rw [← Sum.comp_elim, ← polynomialIdentity_3, s, map_zero]

variable {L τ κ σ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype σ] {g k M : ℕ} {y : τ → L} {w : κ → L} {u : σ → L}
theorem FamImpl.lNeCard (F : FamImpl g y w) (q : ∀ i, QuotOfSize k (Sum.elim y w) (u i)) (matrixValuationSubring : g ≤ k) (c : card τ < card σ)
    (hM : card τ + card κ + (card κ + card σ) ≤ M) : Exceptional (arithmeticInProof_13 M (k + 2)) u := by
  choose H H0 CoeffWeightedHomogeneousComponent expSym_6 using F.2.2
  choose a b ha hb n using q
  obtain ⟨μ, o, m, h⟩ := rel σ _ _ M (k + 2) (linearIndependentEqInl H a b) (by simpa only [Fintype.card_sum] using hM) (by
    rintro ((l | l) | i | i)
    · exact boundedDegree_10 (boundedDegreeRename_3 (CoeffWeightedHomogeneousComponent l) _)
    · exact boundedDegree_10 (boundedDegree_17 (boundedDegree_11 (boundedDegreeRename_3 (boundedDegreeOptionEquivLeft_2 (CoeffWeightedHomogeneousComponent l) _) _) (mvPolynomialBound_3 _)) b1Impl)
    · exact boundedDegree_17 (boundedDegree_11 (boundedDegreeRename_3 (hb i) _) (mvPolynomialBound_3 _)) (boundedDegree_10 (boundedDegreeRename_3 (ha i) _))
    · exact boundedDegree_17 (boundedDegree_11 (boundedDegreeRename_3 (hb i) _) (mvPolynomialBound_3 _)) b1Impl)
    fun Ω _ _ c' s i => c.not_ge (by simpa only [Nat.card_eq_fintype_card] using cardBound_121 s i)
  exact ⟨μ, o, m, h L u (aevalDistinct_13.2 ⟨y, w, fun l => ⟨expSym_6 l, lead F.1 (H0 l)⟩, n⟩)⟩
theorem FamImpl.mvPolynomialEqZero (F : FamImpl g y w) (q : ∀ i, QuotOfSize k w (u i)) (matrixValuationSubring : g < k) (c : card σ ≤ g) (h : ¬ AlgebraicIndependent ℤ u) :
    Exceptional (arithmeticInProof_13 (3 * g) (k + 2)) u := by
  classical
  obtain ⟨T, i, n⟩ := algebraicIndependentLtCard (aEqZero_3.1 F.1) h
  have := F.2.1
  have : card T ≤ card τ := Fintype.card_le_of_injective _ Subtype.val_injective
  obtain ⟨μ, o, b, e⟩ := F.lNeCard (u := Sum.elim (fun t : T => y t) u) (M := 3 * g) (by
    rintro (t | l)
    exacts [quotOfSize_6 (t := Sum.elim y w) (.inl t) (by omega), quotOfSize_7 (t := Sum.elim y w) .inr (q l) le_rfl]) matrixValuationSubring.le
    (by simpa only [Nat.card_eq_fintype_card] using n) (by rw [Fintype.card_sum]; omega)
  obtain ⟨a, m⟩ := ne_zero_iff.1 ((map_ne_zero_iff _ (sumAlgEquiv ℤ T σ).injective).2 o)
  exact ⟨_, m, (fromBlocksIdentity T σ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ b a, aevalEqZero_4 i e a⟩

theorem vanishingIdealIff : CharZeroFamCondition := by
  intro L τ κ _ _ _ _ g y w a F q
  have := F.2.1
  refine exceptionalInProof_2 (F.lNeCard (u := fun o : Option τ => o.elim a y) (k := g + 1) (M := 2 * g + 1) ?_ (by omega) (by simp) (by rw [Fintype.card_option]; omega)) ?_
  · rintro (_ | t)
    exacts [quotOfSize_7 (t := Sum.elim y w) .inr q (by omega), quotOfSize_6 (t := Sum.elim y w) (.inl t) (by omega)]
  · have x : ∀ {j}, Le j (T 0 g) g := .subInProof_2 (xBound_2 0 g)
    unfold arithmeticInProof_13
    exact cMFieldProperties 8 0 (.pow (.add (.add (.add (.add x .ackBound) .ackBound) (.add (.mul .ackBound x) .ackBound)) .ackBound)
      (.mul .ackBound (.pow (.add (.add (.mul .ackBound x) .ackBound) .ackBound) .ackBound)))

end EffectiveElimination.B
