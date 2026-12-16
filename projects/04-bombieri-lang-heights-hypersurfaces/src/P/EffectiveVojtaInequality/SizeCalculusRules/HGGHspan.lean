module
public import P.EffectiveVojtaInequality.SizeCalculusRules.GenEqAeval

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial SumAlgEquivComapDomainInlSumElimTheory

theorem hGGHspan : FactorialConditionMonicCondition := by
  intro G G' hGG' phiInProof_4 toSInProof integralNormalizationInProof hCr hSA quotInProof_4 E g γ ι _ _ c z x hc hz hx hspanImpl
  classical
  have hG := hGG'.1
  obtain ⟨Y₂, J, hHJsub_2, hJsubImpl, hHJsub_3, hAlgebraicIndependentIdentity, hHJsub⟩ := existsRangeAlgebraicIndependent_2 E.y c
  have hFiniteRangeIdentity_5 : Y₂.Finite := (Set.finite_range E.y).subset hHJsub_2
  have hFiniteRangeIdentity_2 : J.Finite := ((Set.finite_range c).union hFiniteRangeIdentity_5).subset hJsubImpl
  let : Fintype Y₂ := hFiniteRangeIdentity_5.fintype
  let : Fintype J := hFiniteRangeIdentity_2.fintype
  let E' : FieldCharZeroCharZeroQuotData := { K := E.K, τ := J, y := Subtype.val, indep := hAlgebraicIndependentIdentity }
  have hsq := powBoundInProof_49 hG g
  have hG1Impl := mulLePow_3 hG g
  have h2g : 2 * g + 1 ≤ G g := by nlinarith
  have hG2Impl := mulLePow_3 hG (G g)
  have hCardEqBy_158 : Fintype.card Y₂ ≤ g := by
    refine le_trans ?_ hc.1
    calc Fintype.card Y₂ = Y₂.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image E.y).card := Finset.card_le_card fun a ha => by
          obtain ⟨i, rfl⟩ := hHJsub_2 (Set.mem_toFinset.mp ha)
          simp
      _ ≤ _ := Finset.card_image_le
  have hCardEqRamificationIdx : Fintype.card J ≤ 2 * g := by
    have hcimg : (Finset.univ.image c).card ≤ g := Finset.card_image_le.trans hc.2.1
    calc Fintype.card J = J.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image c ∪ Y₂.toFinset).card := Finset.card_le_card fun a ha => by
          rcases hJsubImpl (Set.mem_toFinset.mp ha) with ⟨i, rfl⟩ | h <;> simp [*]
      _ ≤ _ := (Finset.card_union_le _ _).trans (by rw [Set.toFinset_card]; omega)
  have hyi : ∀ i, AlgOfSize (G g) E.y (E.y i) := (phiInProof_4 E g x x hx hx).2.2.2.2.1
  have hAlgOfSizeIdentity_48 : ∀ a : J, AlgOfSize (G g) E.y (a : E.K) := fun a => by
    rcases hJsubImpl a.2 with ⟨i, hi⟩ | h
    · rw [← hi]
      exact algOfSize hG1Impl (hc.2.2 i)
    · obtain ⟨i, hi⟩ := hHJsub_2 h
      rw [← hi]
      exact hyi i
  have hoverImpl : ∀ v, AlgOfSize (G g) E.y v → AlgOfSize (G (G g)) E'.y v := fun v hvImpl =>
    integralNormalizationInProof E (G g) (Option J) (fun o => o.elim v Subtype.val)
      ⟨hc.1.trans hG1Impl, by rw [Fintype.card_option]; omega, fun o => by
        cases o
        exacts [hvImpl, hAlgOfSizeIdentity_48 _]⟩
      (algebraicIndependentGtElim (by
        rw [Subtype.range_coe]
        exact hHJsub v (isAlgebraicIntermediateField E.indep hvImpl)))
  have finsuppSingle_53 : ∀ v, AlgOfSize g E.y v → AlgOfSize (G (G g)) E'.y v := fun v hvImpl =>
    hoverImpl v (algOfSize hG1Impl hvImpl)
  set w : Y₂ ⊕ γ → E.K := Sum.elim Subtype.val c with hw
  have withZeroInProof : ∀ l, w l ∈ gen w := fun l => IntermediateField.subset_adjoin ℚ _ ⟨l, rfl⟩
  have hLF : gen c ≤ gen w := IntermediateField.adjoin.mono ℚ _ _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inr i, rfl⟩)
  have withTopInProof_7 : ∀ i, E'.y i ∈ gen w := fun i => by
    rcases hJsubImpl i.2 with ⟨j, hj⟩ | h
    · change (i : E.K) ∈ gen w
      rw [← hj]
      exact withZeroInProof (Sum.inr j)
    · exact withZeroInProof (Sum.inl ⟨_, h⟩)
  obtain ⟨B, hunitInProof_5, hExistsLinearIndependentGen, hAlgebraicIndependentMatroidIsBasis⟩ := exists_linearIndependent (gen w) (Set.range z)
  have hCardinalIdentity : B.Finite := (Set.finite_range z).subset hunitInProof_5
  let : Fintype B := hCardinalIdentity.fintype
  have hBcard : Fintype.card B ≤ g := by
    refine le_trans ?_ hz.2.1
    calc Fintype.card B = B.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image z).card := Finset.card_le_card fun a ha => by
          obtain ⟨i, rfl⟩ := hunitInProof_5 (Set.mem_toFinset.mp ha)
          simp
      _ ≤ _ := Finset.card_image_le
  have hAlgOfSizeIdentity_69 : ∀ b : B, AlgOfSize g E.y (b : E.K) := fun b => by
    obtain ⟨j, hj⟩ := hunitInProof_5 b.2
    rw [← hj]
    exact hz.2.2 j
  let v : Option ι → E.K := fun k => k.elim x z
  have hAlgOfSizeIdentity_4 : ∀ k, AlgOfSize g E.y (v k) := fun k => by
    cases k
    exacts [hx, hz.2.2 _]
  have hByIdentity_323 : ∀ k, v k ∈ Submodule.span (gen w) (Set.range (Subtype.val : B → E.K)) := by
    intro k
    rw [Subtype.range_coe, hExistsLinearIndependentGen]
    cases k
    · exact yMemSubmodule_6 hLF hspanImpl
    · exact Submodule.subset_span ⟨_, rfl⟩
  choose β hβ hRangeInclusionIdentity using fun k => hSA E' (G (G g)) (gen w) B Subtype.val (v k) withTopInProof_7
    ⟨by change Fintype.card J ≤ _; omega, by omega, fun b => finsuppSingle_53 _ (hAlgOfSizeIdentity_69 b)⟩
    (finsuppSingle_53 _ (hAlgOfSizeIdentity_4 k)) (hByIdentity_323 k)
  have hG3 := mulLePow_3 hG (G (G g))
  have hAlgOfSizeEqHsize : ∀ l, AlgOfSize (G (G (G g))) E'.y (w l) := fun l => by
    cases l with
    | inl a =>
      obtain ⟨i, hi⟩ := hHJsub_2 a.2
      have ha : AlgOfSize (G g) E.y (a : E.K) := hi ▸ hyi i
      exact algOfSize hG3 (hoverImpl _ ha)
    | inr i => exact algOfSize hG3 (finsuppSingle_53 _ (hc.2.2 i))
  choose P Q hP hQ hAevalGtElim hPQ using fun k b => quotInProof_4 E' (G (G (G g))) (Y₂ ⊕ γ) w (β k b)
    ⟨by change Fintype.card J ≤ _; omega, by rw [Fintype.card_sum]; have := hc.2.1; omega,
      hAlgOfSizeEqHsize⟩
    (hβ k b).2 (hβ k b).1
  set e := G (G (G (G g)))
  have he : g ≤ e := hG1Impl.trans (hG2Impl.trans (hG3.trans (mulLePow_3 hG _)))
  let R : Option ι → B → MvPolynomial (Y₂ ⊕ γ) ℤ := fun k b =>
    P k b * ∏ k' ∈ Finset.univ.erase k, Q k' b
  have hR : ∀ k b, Bounded (G e) (R k b) := fun k b => by
    refine boundedDegree ?_ (boundedDegree_3 (hP k b) (boundedDegreeMembership_3 _ _ fun k' _ => hQ k' b))
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_option,
      Nat.add_sub_cancel]
    have := powBoundInProof_49 hG e
    have := hz.2.1
    nlinarith
  have hD : ∀ k b, aeval w (∏ k', Q k' b) * β k b = aeval w (R k b) := fun k b => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), map_mul, mul_right_comm, hPQ,
      ← map_mul]
  have hD0 : ∀ b, aeval w (∏ k', Q k' b) ≠ 0 := fun b => by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => hAevalGtElim k b
  have hCombIdentity : ∀ a : ι → E.K, ∑ j, a j * z j = ∑ b : B, (∑ j, a j * β (some j) b) * b := by
    intro a
    calc ∑ j, a j * z j = ∑ j, a j * ∑ b : B, β (some j) b * b :=
          Finset.sum_congr rfl fun j _ => congrArg (a j * ·) (hRangeInclusionIdentity (some j))
      _ = _ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
  have hrel : ∀ a : ι → E.K, (∀ j, a j ∈ gen w) →
      (x = ∑ j, a j * z j ↔ ∀ b, β none b = ∑ j, a j * β (some j) b) := by
    intro a ha
    have hx' : x = ∑ b : B, β none b * b := hRangeInclusionIdentity none
    rw [hCombIdentity]
    constructor
    · intro h b
      have hmem : ∀ b, β none b - ∑ j, a j * β (some j) b ∈ gen w := fun b =>
        sub_mem (hβ none b).1 (sum_mem fun j _ => mul_mem (ha j) (hβ (some j) b).1)
      have h0 := Fintype.linearIndependent_iff.mp hAlgebraicIndependentMatroidIsBasis (fun b => ⟨_, hmem b⟩) (by
        simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [← hx', ← h, sub_self]) b
      simpa [sub_eq_zero] using congrArg Subtype.val h0
    · intro h
      rw [hx']
      exact Finset.sum_congr rfl fun b _ => by rw [h b]
  have aevalEqEvalEval : ∀ a : ι → E.K, (∀ j, a j ∈ gen w) →
      (x = ∑ j, a j * z j ↔ ∀ b, aeval w (R none b) = ∑ j, a j * aeval w (R (some j) b)) := by
    intro a ha
    rw [hrel a ha]
    refine forall_congr' fun b => ?_
    simp_rw [← hD, mul_left_comm _ (aeval w (∏ k', Q k' b)), ← Finset.mul_sum]
    exact (mul_right_inj' (hD0 b)).symm
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (gen c)).mp hspanImpl
  have hxa : x = ∑ j, (a j : E.K) * z j := by
    rw [← ha]
    simp [Algebra.smul_def]
  have logSc := he.trans (mulLePow_3 hG e)
  obtain ⟨a', hHbasis_2, hToFinsetCard⟩ := genEqAeval_2 hG toSInProof hCr E c hc.2.2 logSc
    (hz.2.1.trans logSc) (Subtype.val : Y₂ → E.K) hHJsub_3 R hR (fun j => a j) (fun j => (a j).2)
    ((aevalEqEvalEval _ fun j => hLF (a j).2).mp hxa)
  refine ⟨a', fun j => ⟨(hHbasis_2 j).1, algOfSize ?_ (hHbasis_2 j).2⟩,
    (aevalEqEvalEval a' fun j => hLF (hHbasis_2 j).1).mpr hToFinsetCard⟩
  exact (powBoundInProof_173 hG (by norm_num : 7 ≤ 99) g).trans (hGG'.2 g)

end Arithmetic.V.EffectiveForm.SizeCalculus
