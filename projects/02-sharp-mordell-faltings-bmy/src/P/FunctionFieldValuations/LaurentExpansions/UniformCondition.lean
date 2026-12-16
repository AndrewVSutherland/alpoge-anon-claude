import P.FunctionFieldValuations.LaurentExpansions.Points

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V Module IntermediateField Polynomial WithZero SmoothCurve SubringMapsCondition MilnorWood
open scoped Classical LaurentSeries

namespace MapAevalEqAevalMapDivisorTheory
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem pNeNatDegree (P : valuationSubringInProof K L) {t : L} {a : K} (h : P.1 (t - algebraMap K L a) < 1) {q : K[X]} (hq : P.1 (aeval t q) < 1) :
    q.eval a = 0 := by
  obtain ⟨r, e⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := q)
  refine aEqB_14 P (f := aeval t q) ?_ (by simpa using hq)
  have := congrArg (aeval t) e
  simp only [map_sub, map_mul, aeval_C, aeval_X] at this
  rw [this, map_mul]
  exact (mul_le_of_le_one_right' (aevalLeOne P (oneBound_38 P h) r)).trans_lt h

theorem aevalNeIdeal [IsAlgClosed K] [submoduleInProof_4 K L] {t : L} (ht : K⟮t⟯ = ⊤) {x : valuationSubringInProof K L} (hx : ¬ x.1 t ≤ 1) : x.valuationIdentity t = -1 ∧
    (∀ P ≠ x, P.1 t ≤ 1) ∧ ∀ P ≠ x, ∀ Q ≠ x, P.ev t = Q.ev t → P = Q := by
  obtain ⟨e, e1, e2⟩ := valuationIdentityEqAlgebraMap ht
  have s : ∀ a, (e (some a)).1 (t - algebraMap K L a) < 1 := fun a => by
    have : (e (some a)).valuationIdentity (t - algebraMap K L a) = 1 := by rw [← valuationIdentityIdentity_3, e2]; simp
    exact ((e (some a)).valuationIdentityPos fun c => by simp [c, valuationSubringInProof.valuationIdentity] at this).1 (by omega)
  obtain ⟨_ | a, rfl⟩ := e.surjective x
  swap
  · exact (hx (oneBound_38 _ (s a))).elim
  refine ⟨e1, fun P hP => ?_, fun P hP Q hQ h => ?_⟩
  · obtain ⟨_ | a, rfl⟩ := e.surjective P
    exacts [(hP rfl).elim, oneBound_38 _ (s a)]
  · obtain ⟨_ | a, rfl⟩ := e.surjective P
    · exact (hP rfl).elim
    obtain ⟨_ | b, rfl⟩ := e.surjective Q
    · exact (hQ rfl).elim
    rw [valuationSubringInProof.optionEquivLeftEqAeval _ (s a), valuationSubringInProof.optionEquivLeftEqAeval _ (s b)] at h
    rw [h]

end MapAevalEqAevalMapDivisorTheory
open MapAevalEqAevalMapDivisorTheory

theorem uniformCondition_2 (_h : ValuationSubringData_10) : LaurentExpansions.UniformCondition := by
  intro K L _ _ _ _ _ _ F _ _ _ _ P ι m x y u f G hf
  obtain ⟨w1Impl, w2Impl⟩ := (locInProof_2.topFilter F).1 P
  have ht : K⟮ι u⟯ = ⊤ := by
    rw [eq_top_iff, ← G.top, adjoin_le_iff]
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ F⟮u⟯ := hf.1 ▸ mem_top
    induction hz using adjoin_induction with
    | mem _ h => exact h ▸ mem_adjoin_simple_self K _
    | algebraMap c => exact G.const c ▸ IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ h h' => exact map_add ι _ _ ▸ add_mem h h'
    | inv _ _ h => exact map_inv₀ ι _ ▸ inv_mem h
    | mul _ _ _ _ h h' => exact map_mul ι _ _ ▸ mul_mem h h'
  obtain ⟨h1, h2, h3⟩ := aevalNeIdeal ht fun c => hf.2.1 ((G.point u).1 c)
  have ne : ∀ j, y j ≠ x := fun j e => G.matrixInProof_15.1 ⟨j, e⟩
  have inj : Function.Injective fun j => (y j).ev (ι u) := fun a b e => G.matrixInProof_15.2 (h3 _ (ne a) _ (ne b) e)
  have rtImpl : ∀ j, aeval ((y j).ev (ι u)) f = 0 := fun j => by
    rw [← eval_map_algebraMap]
    refine pNeNatDegree (y j) ((y j).specMapIdentity (h2 _ (ne j))) ?_
    rw [← map_aeval_eq_aeval_map (φ := algebraMap F K) (ψ := ι) (RingHom.ext fun c => (G.const c).symm)]
    exact G.divisor _ ((hf.2.2.2 f).1 dvd_rfl) j
  refine ⟨w1Impl.2 ⟨u, f, hf⟩, withZeroIff.2 fun Q => ?_, h1, inj, fun a => ⟨fun ha => ?_, fun ⟨j, e⟩ => e ▸ rtImpl j⟩⟩
  · rcases eq_or_ne Q x with rfl | c
    · rw [Q.subtypeIdentity fun c => by simp [c, valuationSubringInProof.valuationIdentity] at h1, h1]
      simp
    · simpa [c] using h2 Q c
  · have mem : ∀ b : K, b ∈ (f.aroots K).toFinset ↔ aeval b f = 0 := fun b => by
      simp [hf.2.2.1.ne_zero]
    have : Finset.univ.image (fun j => (y j).ev (ι u)) = (f.aroots K).toFinset := by
      refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
        exact (mem _).2 (rtImpl j)
      · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
        refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
        rw [natDegree_map, (w2Impl u f hf).2, G.degree]
    obtain ⟨j, -, e⟩ := Finset.mem_image.1 (this ▸ (mem a).2 ha)
    exact ⟨j, e.symm⟩

end Arithmetic.FunctionFieldValuations.LaurentExpansions
