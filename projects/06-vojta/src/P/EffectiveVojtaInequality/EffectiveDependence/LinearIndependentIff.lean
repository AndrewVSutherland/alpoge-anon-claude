module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

private theorem boundedDegree {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : Bounded e P) :
    Bounded e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : AlgOfSize e y x) : AlgOfSize e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree hee hb, hz⟩

private theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b := by
  have hpowImpl : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
  have hgood := hG.2 b
  omega

private theorem addBound_613 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  have hsq : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hgood := hG.2 b
  nlinarith

private theorem leRflSuccLe_3 {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G (G b) ≤ G' b := by
  have hn : ∀ n, G^[2] b ≤ G^[n + 2] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Function.iterate_succ_apply' G (n + 2)]
      exact ih.trans (mulLePow_3 h.1 _)
  exact (hn 97).trans (h.2 b)

private theorem sumAlgEquivEqCoeff {α β : Type} (R : MvPolynomial (α ⊕ β) ℤ) (a : α →₀ ℕ) (b : β →₀ ℕ) :
    ((sumAlgEquiv ℤ α β R).coeff a).coeff b = R.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private theorem finsuppEqSum_25 {α β : Type} (a : α →₀ ℕ) (b : β →₀ ℕ) :
    ((Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)).sum fun _ e => e) =
      (a.sum fun _ e => e) + (b.sum fun _ e => e) := by
  simp [Finsupp.sumFinsuppAddEquivProdFinsupp, Finsupp.sum_sumElim]
  rfl

private theorem boundedDegreeSumAlgEquiv {α β : Type} {e : ℕ} {R : MvPolynomial (α ⊕ β) ℤ} (hR : Bounded e R)
    (a : α →₀ ℕ) : Bounded e ((sumAlgEquiv ℤ α β R).coeff a) := by
  classical
  have hj : Function.Injective fun b : β →₀ ℕ => Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) := by
    intro b b' h
    have := congrArg (fun m => (Finsupp.sumFinsuppAddEquivProdFinsupp m).2) h
    simpa using this
  have hsupp : ∀ b ∈ ((sumAlgEquiv ℤ α β R).coeff a).support,
      Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) ∈ R.support := by
    intro b hb
    rw [mem_support_iff] at hb ⊢
    rwa [← sumAlgEquivEqCoeff]
  refine ⟨Finset.sup_le fun b hb => ?_, ?_⟩
  · have h1 := (le_totalDegree (hsupp b hb)).trans hR.1
    rw [finsuppEqSum_25] at h1
    omega
  · calc ∑ b ∈ ((sumAlgEquiv ℤ α β R).coeff a).support, (((sumAlgEquiv ℤ α β R).coeff a).coeff b).natAbs
          = ∑ m ∈ ((sumAlgEquiv ℤ α β R).coeff a).support.image
              (fun b => Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)), (R.coeff m).natAbs := by
          rw [Finset.sum_image hj.injOn]
          simp only [sumAlgEquivEqCoeff]
      _ ≤ ∑ m ∈ R.support, (R.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
          intro m hm
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hm
          exact hsupp b hb
      _ ≤ 2 ^ e := hR.2

private theorem boundedDegreeRename {σ τ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded e P) {f : σ → τ}
    (hf : Function.Injective f) : Bounded e (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem algebraicIndepOnNotMem {ι K : Type} [Fintype ι] [Field K] [CharZero K] (z : ι → K)
    (hz : ¬ AlgebraicIndependent ℚ z) : ∃ (S : Finset ι) (i₀ : ι), i₀ ∉ S ∧ AlgebraicIndepOn ℚ z S ∧
      IsAlgebraic (Algebra.adjoin ℚ (z '' S)) (z i₀) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset ι => AlgebraicIndepOn ℚ z S) Finset.card
    ⟨∅, by simpa [AlgebraicIndepOn] using (algebraMap ℚ K).injective⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hz (hS.comp (fun i => ⟨i, h i⟩) fun i j hij => congrArg Subtype.val hij)
  refine ⟨S, i₀, hi₀, hS, ?_⟩
  by_contra htrImpl
  have hinsImpl : AlgebraicIndepOn ℚ z (insert i₀ S : Finset ι) := by
    rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi₀)]
    exact ⟨hS, htrImpl⟩
  have := hmax _ hinsImpl
  rw [Finset.card_insert_of_notMem hi₀] at this
  omega

theorem linearIndependentIff_2 : LiftCountCondition_3 := by
  intro G G' hL phiInProof_4 hC E g ι _ z hz hDepPos_3
  classical
  obtain ⟨S, i₀, hi₀, hS, halg⟩ := algebraicIndepOnNotMem z hDepPos_3
  set M := AlgebraicIndependent.matroid ℚ E.K
  set I : Set E.K := z '' S
  have hIndepEqAlgebraicIndependent_2 : M.Indep I := AlgebraicIndependent.matroid_indep_iff.2 hS.image
  obtain ⟨J, hJImpl, hIJ⟩ := hIndepEqAlgebraicIndependent_2.subset_isBasis_of_subset (Set.subset_union_left (t := Set.range E.y))
  set Q : Set E.K := J \ I
  have complexInProof_11 : ∀ q ∈ Q, q ∈ Set.range E.y := fun q hq =>
    (hJImpl.subset hq.1).resolve_left hq.2
  have : Fintype Q := ((Set.finite_range E.y).subset complexInProof_11).fintype
  have hAlgebraicIndependentIdentity_6 : M.Indep (Set.range E.y) :=
    AlgebraicIndependent.matroid_indep_iff.2 E.indep.to_subtype_range
  have hAddEqZero_10 : (Set.range E.y).encard ≤ J.encard :=
    (hAlgebraicIndependentIdentity_6.encard_le_eRk_of_subset (Set.subset_union_right.trans hJImpl.subset_closure)).trans
      ((M.eRk_closure_eq J).le.trans (M.eRk_le_encard J))
  have hRangeEqCard : (Set.range E.y).encard = Fintype.card E.τ := by
    rw [← Set.image_univ, E.indep.injective.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  have hEncardEqBy_3 : I.encard ≤ S.card := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_image_le _ _
  have hEncardEqCard : Q.encard = Fintype.card Q := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  have hEncardEqBy_5 : J.encard ≤ I.encard + Q.encard := by
    calc J.encard ≤ (I ∪ Q).encard := Set.encard_le_encard fun x hx => by
          by_cases h : x ∈ I
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
      _ ≤ I.encard + Q.encard := Set.encard_union_le _ _
  have hcard : Fintype.card E.τ ≤ S.card + Fintype.card Q := by
    have h : (Fintype.card E.τ : ℕ∞) ≤ S.card + Fintype.card Q := by
      calc (Fintype.card E.τ : ℕ∞) = (Set.range E.y).encard := hRangeEqCard.symm
        _ ≤ J.encard := hAddEqZero_10
        _ ≤ I.encard + Q.encard := hEncardEqBy_5
        _ ≤ S.card + Fintype.card Q := by rw [hEncardEqCard]; exact add_le_add hEncardEqBy_3 le_rfl
    exact_mod_cast h
  have hMultisetEqNatDegree_2 : Fintype.card Q ≤ Fintype.card E.τ := by
    have h : (Fintype.card Q : ℕ∞) ≤ Fintype.card E.τ := by
      rw [← hEncardEqCard, ← hRangeEqCard]
      exact Set.encard_le_encard complexInProof_11
    exact_mod_cast h
  have hAlgebraicIndependentIdentity : AlgebraicIndepOn ℚ id J := AlgebraicIndependent.matroid_indep_iff.1 hJImpl.indep
  have hMvPolynomialIdentity_15 : AlgebraicIndependent ℚ (Sum.elim (fun q : Q => (q : E.K)) fun i : I => (i : E.K)) := by
    have hinj : Function.Injective
        (Sum.elim (fun q : Q => (⟨q, q.2.1⟩ : J)) fun i : I => (⟨i, hIJ i.2⟩ : J)) := by
      refine Function.Injective.sumElim ?_ ?_ ?_
      · intro a b h
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h
      · intro a b h
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h
      · intro q i h
        have h' : (q : E.K) = i := congrArg Subtype.val h
        exact q.2.2 (h' ▸ i.2)
    convert hAlgebraicIndependentIdentity.comp _ hinj using 1
    funext x
    cases x <;> rfl
  set R₀ := Algebra.adjoin ℚ (Set.range fun i : I => (i : E.K))
  set aevalIdentityEqArithmeticAction := Subalgebra.algebraicClosure R₀ E.K
  have hAlgebraicIndependentIdentity_23 : AlgebraicIndependent aevalIdentityEqArithmeticAction (fun q : Q => (q : E.K)) :=
    (AlgebraicIndependent.sumElim_iff.1 hMvPolynomialIdentity_15).2.subalgebraAlgebraicClosure
  set v : Option S → E.K := fun o => o.elim (z i₀) fun s => z s
  set w : Q ⊕ Option S → E.K := Sum.elim (fun q => (q : E.K)) v
  have hPowEqAeval : ∀ t, AlgOfSize (G g) E.y (E.y t) := (phiInProof_4 E g (z i₀) (z i₀) (hz.2.2 i₀) (hz.2.2 i₀)).2.2.2.2.1
  have hDerivativeIdentity_2 : g ≤ G g := mulLePow_3 hL.1 g
  have hSc : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have cardExpIdentity : Fintype.card E.τ < Fintype.card (Q ⊕ Option S) := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    omega
  have hCardEqBy_43 : Fintype.card (Q ⊕ Option S) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    have := addBound_613 hL.1 g
    have := hz.1
    have := hz.2.1
    omega
  have finInfLeD : E.FamImpl (G g) w := by
    refine ⟨hz.1.trans hDerivativeIdentity_2, hCardEqBy_43, ?_⟩
    rintro (q | _ | s)
    · obtain ⟨t, ht⟩ := complexInProof_11 q q.2
      change AlgOfSize (G g) E.y (q : E.K)
      rw [← ht]
      exact hPowEqAeval t
    · exact algOfSize hDerivativeIdentity_2 (hz.2.2 i₀)
    · exact algOfSize hDerivativeIdentity_2 (hz.2.2 s)
  obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := hC E (G g) (Q ⊕ Option S) w finInfLeD cardExpIdentity
  have hValuePos_6 : sumAlgEquiv ℤ Q (Option S) H ≠ 0 :=
    (map_ne_zero_iff _ (sumAlgEquiv ℤ Q (Option S)).injective).2 hH0
  obtain ⟨a, ha⟩ := ne_zero_iff.1 hValuePos_6
  have hcb : Bounded (G (G g)) ((sumAlgEquiv ℤ Q (Option S) H).coeff a) := boundedDegreeSumAlgEquiv boundedDegree_138 a
  have hByIdentity_588 : ∀ o, v o ∈ aevalIdentityEqArithmeticAction := by
    rintro (_ | s)
    · refine (Subalgebra.mem_algebraicClosure _ _).2 ?_
      change IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : I => (i : E.K))) (z i₀)
      rw [Subtype.range_coe]
      exact halg
    · exact (Subalgebra.mem_algebraicClosure _ _).2
        (isAlgebraic_algebraMap (⟨z s, Algebra.subset_adjoin ⟨⟨z s, Set.mem_image_of_mem z s.2⟩, rfl⟩⟩ : R₀))
  set φ : MvPolynomial (Option S) ℤ →ₐ[ℤ] aevalIdentityEqArithmeticAction := aeval fun o => ⟨v o, hByIdentity_588 o⟩
  have hφ : ∀ p, (φ p : E.K) = aeval v p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp [φ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p o hp => simp [hp, φ]
  have key : ∀ P : MvPolynomial (Q ⊕ Option S) ℤ,
      aeval (fun q : Q => (q : E.K)) (map (φ : MvPolynomial (Option S) ℤ →+* aevalIdentityEqArithmeticAction) (sumAlgEquiv ℤ Q (Option S) P)) =
        aeval w P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rcases i with q | o
      · simp [hp, w]
      · simp [hp, w, φ]
  have hmapImpl : map (φ : MvPolynomial (Option S) ℤ →+* aevalIdentityEqArithmeticAction) (sumAlgEquiv ℤ Q (Option S) H) = 0 :=
    hAlgebraicIndependentIdentity_23.eq_zero_of_aeval_eq_zero _ (by rw [key]; exact cardFinset)
  have hvc : aeval v ((sumAlgEquiv ℤ Q (Option S) H).coeff a) = 0 := by
    have h := congrArg (fun P : MvPolynomial Q aevalIdentityEqArithmeticAction => P.coeff a) hmapImpl
    simp only [coeff_map] at h
    have h0 : φ ((sumAlgEquiv ℤ Q (Option S) H).coeff a) = 0 := by simpa using h
    rw [← hφ, h0, ZeroMemClass.coe_zero]
  set f : Option S → ι := fun o => o.elim i₀ Subtype.val
  have hf : Function.Injective f := by
    rintro (_ | ⟨s, hs⟩) (_ | ⟨s', hs'⟩) h
    · rfl
    · simp only [f, Option.elim_none, Option.elim_some] at h
      exact absurd (h ▸ hs') hi₀
    · simp only [f, Option.elim_none, Option.elim_some] at h
      exact absurd (h ▸ hs) hi₀
    · simp only [f, Option.elim_some] at h
      subst h
      rfl
  have hzf : z ∘ f = v := by
    funext o
    cases o <;> rfl
  refine ⟨rename f ((sumAlgEquiv ℤ Q (Option S) H).coeff a), ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (rename_injective f hf)).2 ha
  · exact boundedDegree (leRflSuccLe_3 hL g) (boundedDegreeRename hcb hf)
  · rw [aeval_rename, hzf]
    exact hvc

end Arithmetic.V.EffectiveForm.SizeCalculus
