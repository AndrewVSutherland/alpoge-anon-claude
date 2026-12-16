import P.CanonicalClassInequality.LatticeChernInequality.Closed
import P.CanonicalClassInequality.LatticeChernInequality.HgoodHrank
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem hclHmult : FilterConditionCondition := by
  intro ⟨hC, hA⟩ symplecticGroupInProof_20 ihInProof_3 iSupConstZero_2 liftInProof_39 hStepIdentity_2 withTopInProof_4 hTop hTopInProof_4 hUp L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M
    hc hσ o' M' hc'
  have := hx.closed
  obtain ⟨F, _, _, _, _, _, y, l, H, H', hy, -, hH, hHImpl, hd⟩ := liftInProof_39 L Ω K t x ht hx B hB W σ o G e M hc o' M' hc' 0
  generalize 0 + sumInProof_7 K l = E at hH hHImpl
  obtain ⟨E', l', hL⟩ := iSupConstZero_2 L Ω K t x ht hx B hB F y hy
  choose q R q1Impl nR matrixInProof_54 using fun i => symplecticGroupInProof_20 L Ω K t x ht hx F y hy _ (hHImpl i).2.1
  have my := memSingletonAlgebraMapApply hx hy
  obtain ⟨S₀, hW⟩ := hStepIdentity_2 Ω F (σ ⊕ σ ⊕ σ) (Sum.elim (fun i => (H i).image (· i))
      (Sum.elim (fun i => (H' i).image (· i)) fun i => {1, y} * R i)) (by
    rintro (i | i | i)
    · exact ⟨(hH i).2.1, (hd i).1⟩
    · exact ⟨(hHImpl i).2.1, (hd i).2⟩
    · have n := (oneNeZeroInProof_2 y).mul (nR i)
      have := (hL.add _ _ (isAlgClosedIsLocalRing K ({1, y} * R i)) (submoduleInProof_139 (oneNeZeroInProof_2 y)) (submoduleInProof_139 (nR i)) fun V _ => by
        rw [addBound_14, ← mulIdentity_151 (oneNeZeroInProof_2 y) (nR i)]).1
      rw [(hL.cl _ n).1, (hL.cl _ (nR i)).1, (hL.cl _ (oneNeZeroInProof_2 y)).1] at this
      refine ⟨n, ?_⟩
      change 0 < (natDegreeBound Ω ({1, y} * R i)).asIdealEqP
      have h1 := ((ihInProof_3 Ω F).1 _ (nR i)).2.1
      have h2 := ((ihInProof_3 Ω F).2.2 y my).2
      rw [this, EqnLocallyOpensToBaseData.mLeAdd]
      omega)
  have w1Impl : ∀ i, SubringOrderExponentTestData Ω S₀ ((H i).image (· i)) := fun i => hW (.inl i)
  have w2Impl : ∀ i, SubringOrderExponentTestData Ω S₀ ((H' i).image (· i)) := fun i => hW (.inr (.inl i))
  obtain ⟨C₁, hT⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o G e M hc hσ _ H hH S₀ w1Impl
  obtain ⟨_, hT'⟩ := hTop L Ω K t x ht hx B hB F y hy W σ o' G e M' hc' hσ _ H' hHImpl S₀ w2Impl
  obtain ⟨C₂, hU⟩ := hUp L Ω K t x ht hx B hB F y hy σ S₀ _ (fun i => {1, y} * R i) fun i =>
    ⟨w2Impl i, hW (.inr (.inr i)), y :: q i, fun u hu => (List.mem_cons.mp hu).elim (fun h => my u (by simp [h])) (q1Impl i u),
      fun V hV => by rw [sumIdentity_94, addBound_14, matrixInProof_54 i V hV, addBound_14, addBound_14, mulIdentity_151 (oneNeZeroInProof_2 y) (nR i), mul_left_comm]⟩
  refine ⟨E, isAlgClosedIsLocalRing K S₀, 2 * |C₁ + C₂|, fun m I hI => ?_⟩
  have low : ∀ o : monomialOrder σ, NumberFieldAddSubmonoidCondition o m I := fun o α h => ⟨(hI α).mp h, fun β hβ _ => (hI β).mpr hβ⟩
  obtain ⟨ν, U, a1, a2, a3⟩ := hT m I (low o)
  obtain ⟨ν', U', b1Impl, b2Impl, -⟩ := hT' m I (low o')
  obtain ⟨_, p, hp⟩ := (withTopInProof_4 L Ω K t x ht hx F W σ o G e M hc m I).1.submoduleIdentity
  obtain ⟨_, _, -, -, -, k⟩ := hTopInProof_4 L Ω K t x ht hx B hB F y hy _ I _ p _ ν' U' (hp _) b1Impl
  have le := (k fun α => (subMembership_16 ihInProof_3 hL w1Impl hσ.some α.1).statement_eq_proof_type hB (readConditionGtImage hH S₀ ((hI α).mp α.2))).1
  clear k hp p
  obtain ⟨_, p, hp⟩ := (withTopInProof_4 L Ω K t x ht hx F W σ o' G e M' hc' m I).1.submoduleIdentity
  obtain ⟨ν₁, U₁, -, e2, k1Impl, k⟩ := hTopInProof_4 L Ω K t x ht hx B hB F y hy _ I _ p _ ν U (hp _) a1
  have s' := fun α : I => readConditionGtImage hHImpl S₀ ((hI α).mp α.2)
  obtain ⟨le', full⟩ := k fun α => (subMembership_16 ihInProof_3 hL w2Impl hσ.some α.1).statement_eq_proof_type hB (s' α)
  have k2Impl : integralIdentity_2 ν U ≤ ∑ α : I, (inlIdentity_2 Ω y B (mono M' α + (isAlgClosedIsLocalRing K S₀ + (m : ℚ) • E))
      (mono M' α + (isAlgClosedIsLocalRing K S₀ + (m : ℚ) • E)) / 2 + C₂ * (m + 1)) := by
    rw [e2]
    refine Finset.sum_le_sum fun α _ => ?_
    have := hU α.1 _ _ ((k1Impl α).1.statement_eq_proof_type (s' α)) ((full (by linarith) α).trans ((s' α).natDegreeNeEval.rangeInclusion hB))
    rw [(s' α).natDegreeNeEval.inlIdentity_2 hB (s' α).natDegreeNeEval, ← (hI α).mp α.2]
    push_cast
    exact this
  have matrixInProof_52 : ∀ (M : σ → IsPrimeTrdegCondition K), ∑ α ∈ I, B (mono (fun i => M i + E) α + isAlgClosedIsLocalRing K S₀) (mono (fun i => M i + E) α + isAlgClosedIsLocalRing K S₀) =
      ∑ α : I, B (mono M α + (isAlgClosedIsLocalRing K S₀ + (m : ℚ) • E)) (mono M α + (isAlgClosedIsLocalRing K S₀ + (m : ℚ) • E)) := fun M => by
    rw [← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun α _ => by rw [monoIdentity_2, (hI α).mp α.2, add_assoc, add_comm (isAlgClosedIsLocalRing K S₀)]
  rw [matrixInProof_52, matrixInProof_52]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at k2Impl
  simp only [inlIdentity_2] at a3 k2Impl
  rw [← Finset.sum_div, ← Finset.mul_sum] at a3 k2Impl
  have d1 := finrankBound_5 hC hx hy
  have a4Impl : (C₁ + C₂) * (m + 1) * I.card ≤ |C₁ + C₂| * (m + 1) * I.card := by gcongr; exact le_abs_self _
  have ackBound_2 : 0 ≤ |C₁ + C₂| * (m + 1) * I.card := by positivity
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le d1)
  nlinarith [mul_le_mul_of_nonneg_right d1 ackBound_2]

theorem monoEqSum_2 {K σ : Type} [Field K] [Fintype σ] (B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ) (M : σ → IsPrimeTrdegCondition K) (α : σ →₀ ℕ) :
    B (mono M α) (mono M α) = ∑ i, ∑ j, α i * α j * B (M i) (M j) := by
  rw [mono, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [Nat.cast_smul_eq_nsmul]; ring

theorem hCompHc : CardConditionCondition_28 := by
  intro skelInProof_2 hCellsIdentity hComp L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc'
  have := hx.closed
  rcases isEmpty_or_nonempty σ with _ | hσ
  · simp
  obtain ⟨E, D, C, h⟩ := hComp L Ω K t x ht hx B hB W σ o G e M hc hσ o' M' hc'
  have s := (skelInProof_2 L Ω K t x ht hx W σ o G e M hc o' M' hc').natDegreeNeEval
  obtain ⟨c, c0, hb⟩ := monoNonneg (B D) fun i => M i + E
  obtain ⟨c', hValueNonneg_32, hb'⟩ := monoNonneg (B D) fun i => M' i + E
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Fintype.card σ := ⟨_, rfl⟩
  have realInProof_37 : 1 ≤ ρ := by rw [hρ]; exact_mod_cast Fintype.card_pos
  have e1 : ∑ i, ∑ j, B (M i + E) (M j + E) = ∑ i, ∑ j, B (M' i + E) (M' j + E) := by
    have := s.add (ProjectiveVarietiesCondition_3.rfl (D := ∑ _i : σ, E))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at this
    have := this.both hB this
    rw [LinearMap.map_sum₂, LinearMap.map_sum₂] at this
    simpa only [map_sum] using this
  have e2 : ∀ M : σ → IsPrimeTrdegCondition K, ∑ i, B (M i + E) (M i + E) = ∑ i, B (M i) (M i) + 2 * B E (∑ i, M i) + ∑ _i : σ, B E E :=
    fun M => by
      rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [map_add, LinearMap.add_apply, hB.symm (M i) E]; ring
  by_contra hn
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ∑ i, B (M i) (M i) - ∑ i, B (M' i) (M' i) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (ρ * (ρ + 1) * (|C| + 2 * c + 2 * c') / δ)
  rw [div_lt_iff₀ δ0] at hm
  obtain ⟨I, hI⟩ : ∃ I : Finset (σ →₀ ℕ), ∀ α, α ∈ I ↔ ∑ i, α i = m :=
    ⟨Finset.finsuppAntidiag Finset.univ m, fun α => by simp⟩
  have expSymElim : (0 : ℝ) < I.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨Finsupp.single hσ.some m, (hI _).mpr (by simp [Finsupp.single_apply])⟩
  have k : ∑ α ∈ I, B (mono (fun i => M i + E) α) (mono (fun i => M i + E) α) ≤
      ∑ α ∈ I, B (mono (fun i => M' i + E) α) (mono (fun i => M' i + E) α) + (|C| + 2 * c + 2 * c') * (m + 1) * I.card := by
    have h1 := h m I hI
    simp only [map_add, LinearMap.add_apply, hB.symm _ D, Finset.sum_add_distrib] at h1
    have a1 := Finset.card_nsmul_le_sum I (fun α => B D (mono (fun i => M i + E) α)) (-(c * m)) fun α hα => by
      rw [← (hI α).mp hα]; exact (abs_le.mp (hb α)).1
    have a2 := Finset.sum_le_card_nsmul I (fun α => B D (mono (fun i => M' i + E) α)) (c' * m) fun α hα => by
      rw [← (hI α).mp hα]; exact (abs_le.mp (hb' α)).2
    have a3 : C * (m + 1) * I.card ≤ |C| * (m + 1) * I.card := by gcongr; exact le_abs_self _
    rw [nsmul_eq_mul] at a1 a2
    nlinarith [mul_nonneg c0 expSymElim.le, mul_nonneg hValueNonneg_32 expSymElim.le]
  simp only [monoEqSum_2] at k
  have k' := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ ρ * (ρ + 1))
  rw [mul_add (ρ * (ρ + 1)), hCellsIdentity σ m I hI _ ρ hρ, hCellsIdentity σ m I hI _ ρ hρ, e1, e2, e2, s.right hB] at k'
  have m0 : (0 : ℝ) ≤ m := by positivity
  have k2Impl : I.card * (m * (m + ρ) * δ) ≤ I.card * (ρ * (ρ + 1) * (|C| + 2 * c + 2 * c') * (m + 1)) := by
    rw [hδ]; linarith
  have k3 := le_of_mul_le_mul_left k2Impl expSymElim
  nlinarith [mul_lt_mul_of_pos_right hm (by positivity : (0 : ℝ) < m + 1), mul_nonneg (mul_nonneg m0 δ0.le) (sub_nonneg.mpr realInProof_37)]

end Arithmetic.Parshin.LatticeChernInequality
