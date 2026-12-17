import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W] [Module K W]
  [IsAlgClosed K] {o : monomialOrder σ} {G : Finset W} {e : Basis σ K W} {M : σ → IsPrimeTrdegCondition K} {E E' : IsPrimeTrdegCondition K} {i : σ}

variable (L Ω o G e M E i) in
def LeadingCoordDivisorWitness : Prop := ∃ H : Finset W, (∀ h ∈ H, (∀ j, FinsuppSingleCondition o i j → e.repr h j = 0) ∧ ∀ V, Over L Ω V →
  h ∈ zModIff V (logHeightLeFinrank_2 E V) (G : Set W)) ∧ rootsInProof (H.image (e.repr · i)) ∧ ReadCondition L Ω (isAlgClosedIsLocalRing K (H.image (e.repr · i))) (M i + E)

theorem LeadingCoordDivisorWitness.mul (h : LeadingCoordDivisorWitness L Ω o G e M E i) {R : Finset K} (nR : rootsInProof R) (s : ReadCondition L Ω E' (E + isAlgClosedIsLocalRing K R)) :
    LeadingCoordDivisorWitness L Ω o G e M E' i := by
  obtain ⟨H, h1, h2, h3⟩ := h
  have e1 : (R • H).image (e.repr · i) = R * H.image (e.repr · i) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_smul, Finset.mem_mul]
    constructor
    · rintro ⟨_, ⟨r, hr, h, hh, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨h, hh, rfl⟩, by simp⟩
    · rintro ⟨r, hr, _, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨_, ⟨r, hr, h, hh, rfl⟩, by simp⟩
  refine ⟨R • H, fun w hw => ?_, e1 ▸ nR.mul h2, fun V hV => ?_⟩
  · obtain ⟨r, hr, h, hh, rfl⟩ := Finset.mem_smul.mp hw
    refine ⟨fun j hj => by simp [(h1 h hh).1 j hj], fun V hV => smulIff r ?_ ((h1 h hh).2 V hV)⟩
    rw [s V hV, addBound_14, mul_comm]
    exact mul_le_mul' le_rfl (valuationBound_27 nR V hr)
  · rw [e1, mulIdentity_151 nR h2, h3 V hV, addBound_14, addBound_14, s V hV, addBound_14, mul_comm, mul_assoc]

theorem relativeInequalityAtBase (hc : MvPolynomialReflMoveIntegerCases L Ω o G e M) (i : σ) {G' : Finset W} {S : Finset K} (h : ∀ V γ w, w ∈ zModIff V γ (G' : Set W) ↔
    w ∈ Submodule.span K (e '' {j | ¬FinsuppSingleCondition o i j}) ∧ w ∈ zModIff V (γ * logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) V) (G : Set W)) :
    LeadingCoordDivisorWitness L Ω o G e M (isAlgClosedIsLocalRing K S) i := by
  have h1 : ∀ g ∈ G', (∀ j, FinsuppSingleCondition o i j → e.repr g j = 0) ∧ ∀ V, g ∈ zModIff V (logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) V) (G : Set W) := fun g hg =>
    ⟨fun j hj => by
      by_contra hn
      exact e.mem_span_image.mp ((h ⊤ 1 g).mp (gMembership_4 hg)).1 (Finsupp.mem_support_iff.mpr hn) hj,
    fun V => by simpa using ((h V 1 g).mp (gMembership_4 hg)).2⟩
  have ge : ∀ V, Over L Ω V → ∀ γ, (∀ g ∈ G', V.valuation (e.repr g i) ≤ γ) → logHeightLeFinrank_2 (M i + isAlgClosedIsLocalRing K S) V ≤ γ := by
    intro V hV γ hγ
    obtain ⟨a, -, ha⟩ := uNeValuation (M i) V
    obtain ⟨u, -, hu⟩ := uNeValuation (isAlgClosedIsLocalRing K S) V
    obtain ⟨z, hz, hm⟩ := ((hc i).2 V hV a).mpr ha.le
    have z0 : e.repr z i = 0 := by
      by_contra hn
      exact FinsuppSingleCondition.notLtIrrefl o i (e.mem_span_image.mp hz (Finsupp.mem_support_iff.mpr hn))
    have := (h V 1 (u • (a • e i + z))).mpr ⟨Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, FinsuppSingleCondition.notLtIrrefl o i, rfl⟩)) (Submodule.span_mono (Set.image_mono fun j hj h' =>
        FinsuppSingleCondition.notLtIrrefl o i (FinsuppSingleCondition.trans h' hj)) hz)), smulIff u (by simp [hu]) hm⟩
    have := valuationLeMul_3 (γ' := γ) (by rintro _ ⟨g, hg, rfl⟩; exact hγ g hg) (specIffTop (e.coord i) this)
    rw [addBound_14, ← ha, ← hu, mul_comm]
    simpa [z0] using this
  have n : rootsInProof (G'.image (e.repr · i)) := by
    by_contra hn
    refine (valuePos_32 _ _).not_ge (ge ⊤ overValuationSubring_2 0 fun g hg => ?_)
    by_contra h0
    exact hn ⟨_, Finset.mem_image_of_mem _ hg, fun e0 => h0 (by simp [e0])⟩
  refine ⟨G', fun g hg => ⟨(h1 g hg).1, fun V _ => (h1 g hg).2 V⟩, n, fun V hV => le_antisymm ?_
    (ge V hV _ fun g hg => valuationBound_27 n V (Finset.mem_image_of_mem _ hg))⟩
  obtain ⟨s, hs, mvPolynomialSubring⟩ := valuationIdentity_27 (K := K) n V
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨u, u0, hu⟩ := uNeValuation (isAlgClosedIsLocalRing K S) V
  have := ((hc i).2 V hV (u⁻¹ * e.repr g i)).mp ⟨u⁻¹ • (g - e.repr g i • e i), Submodule.smul_mem _ _
    (e.mem_span_image.mpr fun j hj => ?_), ?_⟩
  · rw [← mvPolynomialSubring, addBound_14, ← hu, mul_comm]
    rwa [map_mul, map_inv₀, inv_mul_le_iff₀ (hu ▸ valuePos_32 _ V)] at this
  · have hj := Finsupp.mem_support_iff.mp hj
    have ne : j ≠ i := by rintro rfl; simp at hj
    refine (FinsuppSingleCondition.disjointUnionImpl o ne).resolve_right fun hb => hj ?_
    simp [(h1 g hg).1 j hb, ne]
  · rw [mul_smul, ← smul_add, add_sub_cancel]
    exact smulIff _ (by rw [map_inv₀, hu, inv_mul_cancel₀ (valueNeZero_25 _ V)]) ((h1 g hg).2 V)

omit [IsAlgClosed K] in
theorem existsImageRepr (h : ∀ i, LeadingCoordDivisorWitness L Ω o G e M E i) : ∃ H : σ → Finset (σ →₀ K), ValuationValuationSubringIsLocalData L Ω o G e M E H := by
  choose H h1 h2 using h
  refine ⟨fun i => (H i).image e.repr, fun i => ⟨fun w hw => ?_, by rw [Finset.image_image]; exact h2 i⟩⟩
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨(h1 i g hg).1, fun V hV => ?_⟩
  have : (e.repr g).sum (fun j a => algebraMap K K a • e j) = g := e.linearCombination_repr g
  rw [this]
  exact (h1 i g hg).2 V hV

theorem readConditionMembership {J : Type} (q : J → List K) (h : ∀ j, AlgebraMapCondition_6 Ω (q j)) (s : Finset J) : ∃ l : List K, AlgebraMapCondition_6 Ω l ∧
    ∀ j ∈ s, ∃ Q : Finset K, rootsInProof Q ∧ ReadCondition L Ω (sumInProof_7 K l) (sumInProof_7 K (q j) + isAlgClosedIsLocalRing K Q) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp [AlgebraMapCondition_6], by simp⟩
  | insert k s _ ih =>
    obtain ⟨l, h1, h2⟩ := ih
    refine ⟨q k ++ l, fun u hu => (List.mem_append.mp hu).elim (h k u) (h1 u), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · obtain ⟨Q, n, s⟩ := existsReadCondition_2 (L := L) (Ω := Ω) (K := K) l
      exact ⟨Q, n, fun V hV => by rw [sumIdentity_101, addBound_14, addBound_14, s V hV]⟩
    · obtain ⟨Q, n, s⟩ := existsReadCondition_2 (L := L) (Ω := Ω) (K := K) (q k)
      obtain ⟨Q', n', s'⟩ := h2 j hj
      exact ⟨Q * Q', n.mul n', fun V hV => by
        rw [sumIdentity_101, addBound_14, addBound_14, s V hV, s' V hV, addBound_14, mulIdentity_151 n n', mul_left_comm]⟩

end

theorem specCoordBlowupChartRing : LiftConeConditionCondition := by
  intro formHeightImpl symplecticGroupInProof_20 hRootInProof_3 hSub L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc' X
  have := hx.closed
  have := Module.Finite.of_basis e
  have hF := formHeightImpl L Ω K t x ht hx B hB
  have one : ∀ (o : monomialOrder σ) M, MvPolynomialReflMoveIntegerCases L Ω o G e M → ∀ i, ∃ q : List K, AlgebraMapCondition_6 Ω q ∧ ∀ (l : List K) (Q : Finset K), rootsInProof Q →
      ReadCondition L Ω (sumInProof_7 K l) (sumInProof_7 K q + isAlgClosedIsLocalRing K Q) → LeadingCoordDivisorWitness L Ω o G e M (X + sumInProof_7 K (x :: l)) i ∧
        0 < B (ringHomBound K t) (M i + (X + sumInProof_7 K (x :: l))) := fun o M hc i => by
    obtain ⟨G', S, -, h⟩ := hSub L Ω K t x ht hx W G (.span K (e '' {j | ¬FinsuppSingleCondition o i j}))
    obtain ⟨P, T, instProperSpaceMatrix, tNotMem, s⟩ := hRootInProof_3 L Ω K t x ht hx (X - isAlgClosedIsLocalRing K S)
    obtain ⟨q, R, h1, nR, s'⟩ := symplecticGroupInProof_20 L Ω K t x ht hx K x rfl T tNotMem
    refine ⟨q, h1, fun l Q hMulLeQ s'' => ?_⟩
    have a : LeadingCoordDivisorWitness L Ω o G e M (X + sumInProof_7 K l) i := (relativeInequalityAtBase hc i h).mul ((instProperSpaceMatrix.mul nR).mul hMulLeQ) fun V hV => by
      have := s V hV
      rw [subIdentity_14, subIdentity_14, div_eq_div_iff (valueNeZero_25 _ V) (valueNeZero_25 _ V)] at this
      rw [addBound_14, s'' V hV, addBound_14, s' V hV, addBound_14, addBound_14, mulIdentity_151 (instProperSpaceMatrix.mul nR) hMulLeQ, mulIdentity_151 instProperSpaceMatrix nR, ← mul_assoc,
        ← mul_assoc, this]
      ac_rfl
    have e1 : X + sumInProof_7 K (x :: l) = X + sumInProof_7 K l + isAlgClosedIsLocalRing K ({1, x} : Finset K) := by rw [sumIdentity_94]; abel
    refine ⟨a.mul (oneNeZeroInProof_2 x) fun V _ => by rw [e1], ?_⟩
    obtain ⟨H, -, n, s⟩ := a
    have := hF.2.2.2.2 _ (s.natDegreeNeEval.symm.effectiveForm_2 (effectiveForm_6 n))
    rw [e1, ← add_assoc, map_add, hF.2.2.1]
    linarith
  choose q q1Impl q2Impl using one o M hc
  choose q' hIdealSpanIdentity hMulIdentity_31 using one o' M' hc'
  obtain ⟨l, h1, h2⟩ := readConditionMembership (L := L) (Sum.elim q q') (by rintro (j | j); exacts [q1Impl j, hIdealSpanIdentity j]) Finset.univ
  have a := fun i => (h2 (.inl i) (Finset.mem_univ _)).elim fun Q h => q2Impl i l Q h.1 h.2
  have a' := fun i => (h2 (.inr i) (Finset.mem_univ _)).elim fun Q h => hMulIdentity_31 i l Q h.1 h.2
  obtain ⟨H, hH⟩ := existsImageRepr fun i => (a i).1
  obtain ⟨H', hHImpl⟩ := existsImageRepr fun i => (a' i).1
  exact ⟨x :: l, H, H', fun u hu => (List.mem_cons.mp hu).elim
    (fun h => memSingletonAlgebraMapApply (F := K) hx rfl u (by simp [h])) (h1 u), hH, hHImpl, fun i => ⟨(a i).2, (a' i).2⟩⟩

theorem hcClosed : BaseLiftCondition_2 := by
  intro ⟨hC, _⟩ submonoidCondition_6 liftInProof_39 L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc' X
  have := hx.closed
  obtain ⟨l, H, H', matrixIdentity_5, hH, hHImpl, hd⟩ := liftInProof_39 L Ω K t x ht hx B hB W σ o G e M hc o' M' hc' X
  obtain ⟨F₀, hF, hxF, hS⟩ := submonoidCondition_6 L Ω K t x ht hx (l.toFinset ∪ Finset.univ.biUnion fun i =>
    (H i ∪ H' i).biUnion fun h => Finset.univ.image h)
  obtain ⟨F, _, _, _, _, _, d, d0, hd'⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K)
      (_ : IsScalarTower Ω F K) (_ : IrreducibleSubmoduleCondition Ω F) (d : K → F), d 0 = 0 ∧ ∀ a ∈ F₀, algebraMap F K (d a) = a :=
    ⟨F₀, _, _, _, inferInstance, hF, fun a => if h : a ∈ F₀ then ⟨a, h⟩ else 0, by simp; rfl, fun a h => by simp [h]⟩
  have hl : ∀ u ∈ l, u ∈ F₀ := fun u hu => hS u (by simp [hu])
  have sp : ∀ V, logHeightLeFinrank_2 (X + sumInProof_7 K (l.map d)) V = logHeightLeFinrank_2 (X + sumInProof_7 K l) V := fun V => by
    rw [addBound_14, addBound_14]
    congr 1
    clear hS hd hH hHImpl matrixIdentity_5
    induction l with
    | nil => rfl
    | cons u l ih =>
      rw [List.map_cons, sumIdentity_94, sumIdentity_94, addBound_14, addBound_14, maxIdentity_8, maxIdentity_8, hd' u (hl u (by simp)),
        ih fun v hvImpl => hl v (by simp [hvImpl])]
      rfl
  have key : ∀ (o : monomialOrder σ) M (H : σ → Finset (σ →₀ K)), ValuationValuationSubringIsLocalData L Ω o G e M (X + sumInProof_7 K l) H →
      (∀ i, ∀ h ∈ H i, ∀ j, h j ∈ F₀) → (∀ i, 0 < B (ringHomBound K t) (M i + (X + sumInProof_7 K l))) →
      ∃ H₁ : σ → Finset (σ →₀ F), ValuationValuationSubringIsLocalData L Ω o G e M (X + sumInProof_7 K (l.map d)) H₁ ∧
        ∀ i, 0 < (natDegreeBound Ω ((H₁ i).image (· i))).asIdealEqP := fun o M H hH hm hd => by
    have n : ∀ i, rootsInProof (((H i).image (Finsupp.mapRange d d0)).image (· i)) := fun i => by
      obtain ⟨_, hs, h0⟩ := (hH i).2.1
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hh), fun e0 => h0 ?_⟩
      rw [← hd' _ (hm i h hh i), show d (h i) = 0 from e0, map_zero]
    have s : ∀ i, ReadCondition L Ω (isAlgClosedIsLocalRing K (((H i).image (Finsupp.mapRange d d0)).image (· i))) (M i + (X + sumInProof_7 K l)) :=
      fun i V hV => by
        rw [← (hH i).2.2 V hV, supIdentity_11 (n i), supIdentity_11 (hH i).2.1, Finset.sup_image, Finset.sup_image, Finset.sup_image]
        exact Finset.sup_congr rfl fun h hh => congrArg V.valuation (hd' _ (hm i h hh i))
    refine ⟨fun i => (H i).image (Finsupp.mapRange d d0), fun i => ⟨fun w hw => ?_, n i, fun V hV => by
      rw [s i V hV, addBound_14, addBound_14 (M i), sp]⟩, fun i => ?_⟩
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨fun j hj => by simp [((hH i).1 h hh).1 j hj, d0], fun V hV => ?_⟩
      rw [Finsupp.sum_mapRange_index (by simp), sp, Finsupp.sum_congr (g2 := fun j a => algebraMap K K a • e j)
        fun j _ => by rw [hd' _ (hm i h hh j)]; rfl]
      exact ((hH i).1 h hh).2 V hV
    · have f := (hB.aevalEqAlgebraMap F (d x) (hd' x hxF) _ _ (n i).evalIffFilter).fibre
      have p := mul_pos (one_pos.trans_le (finrankBound_5 hC hx (hd' x hxF))) (hd i)
      rw [← (s i).natDegreeNeEval.right hB, isAlgClosedIsLocalRing, f] at p
      exact_mod_cast p
  obtain ⟨H₁, a1, a2⟩ := key o M H hH (fun i h hh j => hS _ (by simp; exact .inr ⟨i, h, .inl hh, j, rfl⟩))
    fun i => (hd i).1
  obtain ⟨H₂, b1Impl, b2Impl⟩ := key o' M' H' hHImpl (fun i h hh j => hS _ (by simp; exact .inr ⟨i, h, .inr hh, j, rfl⟩))
    fun i => (hd i).2
  refine ⟨F, _, _, _, inferInstance, inferInstance, d x, l.map d, H₁, H₂, hd' x hxF, fun u hu c e0 => ?_, a1, b1Impl, fun i => ⟨a2 i, b2Impl i⟩⟩
  obtain ⟨v, hvImpl, rfl⟩ := List.mem_map.mp hu
  exact matrixIdentity_5 v hvImpl c (by rw [← hd' v (hl v hvImpl), e0, ← IsScalarTower.algebraMap_apply])

end Arithmetic.Parshin.LatticeChernInequality
