import P.FunctionFieldValuations.GaussValuationExtensions.AddIdentity

noncomputable section
namespace Arithmetic.FunctionFieldValuations.WithZeroIsAlgClosedTheory_3
open AlgebraicFunctionFields.V AlgebraicFunctionFields.V.OfSubmoduleQuotientExpEqOneTheory IntermediateField Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [submoduleInProof_4 k F]

theorem valuationIdentityEqOne_7 (hH : FunctionFieldValuations.PairSpaceCondition_2) {x : F} (hx : Transcendental k x) : ∃ T : Finset k, ∀ a, a ∉ T →
    ∀ P : valuationSubringInProof k F, P.1 (x - algebraMap k F a) < 1 → P.valuationIdentity (x - algebraMap k F a) = 1 := by
  classical
  obtain ⟨T₀, hT⟩ := hH k F x hx
  refine ⟨insert 0 T₀, fun a ha => ?_⟩
  rw [Finset.mem_insert, not_or] at ha
  have x0 : x ≠ 0 := fun e => hx (e ▸ isAlgebraic_zero)
  have hTranscendentalEqLieSub : Transcendental k (x - algebraMap k F a) := (lieSub_5 (submonoidEnd.mk hx) a).tr
  have y0Impl : x - algebraMap k F a ≠ 0 := fun e => hTranscendentalEqLieSub (e ▸ isAlgebraic_zero)
  have fin : ∀ T : Finset k, {P : valuationSubringInProof k F | 1 < P.1 x ∨ P.ev x ∈ T}.Finite := fun T =>
    ((rangeStep_2 x0).subset fun P h => ne_of_gt h).union (heightOneSpectrumEqAsIdeal_2 hx T.finite_toSet)
  have hZ' : ∀ P : valuationSubringInProof k F, P.1 (x - algebraMap k F a) < 1 ↔ P.ev x = a := fun P => by
    refine ⟨P.optionEquivLeftEqAeval, fun e => ?_⟩
    have : P.1 x ≤ 1 := not_lt.1 fun c => ha.1 (e ▸ P.valueEqZero_124 c)
    simpa [e] using P.specMapIdentity this
  set Z := (natDegreeBound k (x - algebraMap k F a))⁺.support
  have hZImpl : ∀ P, P ∈ Z ↔ P.1 (x - algebraMap k F a) < 1 := fun P => by
    rw [Finsupp.mem_support_iff, posPart_def, Finsupp.sup_apply, valuationIdentityIdentity_3, Finsupp.zero_apply,
      ← P.valuationIdentityPos y0Impl]
    omega
  set A₀ := (fin T₀).toFinset
  set A₁ := (fin (insert a T₀)).toFinset
  have hA : A₁ = A₀ ∪ Z := by
    ext P
    simp only [A₀, A₁, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union, hZImpl, hZ',
      Finset.mem_insert]
    tauto
  have hd : Disjoint A₀ Z := Finset.disjoint_left.2 fun P h h' => by
    simp only [A₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    rw [hZImpl, hZ'] at h'
    rcases h with h | h
    · exact ha.1 (h' ▸ P.valueEqZero_124 h)
    · exact ha.2 (h' ▸ h)
  have e0 := (hT T₀ A₀ fun P => by simp [A₀]).2 le_rfl
  have e1 := (hT (insert a T₀) A₁ fun P => by simp [A₁]).2 (Finset.subset_insert _ _)
  have matrixInProof_81 : (Z.card : ℤ) = finrank k⟮x⟯ F := by
    rw [hA, Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem ha.2] at e1
    push_cast at e1
    linarith
  have sZ : ∑ P ∈ Z, P.valuationIdentity (x - algebraMap k F a) = finrank k⟮x⟯ F := by
    have m1 : x ∈ k⟮x - algebraMap k F a⟯ := by
      simpa using add_mem (mem_adjoin_simple_self k (x - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)
    have prodEqMul : x - algebraMap k F a ∈ k⟮x⟯ :=
      sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ a)
    rw [countableLeIntermediateField m1 prodEqMul, ← degreeEqFinrank_2 hTranscendentalEqLieSub]
    change _ = ∑ P ∈ Z, _
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [posPart_def, Finsupp.sup_apply, valuationIdentityIdentity_3, Finsupp.zero_apply]
    have := (P.valuationIdentityPos y0Impl).2 ((hZImpl P).1 hP)
    omega
  have h1 : ∑ P ∈ Z, (P.valuationIdentity (x - algebraMap k F a) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, sZ, Finset.sum_const, nsmul_eq_mul, mul_one, matrixInProof_81, sub_self]
  intro P hP
  have := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ => by
    have := (Q.valuationIdentityPos y0Impl).2 ((hZImpl Q).1 hQ); omega).1 h1 P ((hZImpl P).2 hP)
  omega

end Arithmetic.FunctionFieldValuations.WithZeroIsAlgClosedTheory_3
