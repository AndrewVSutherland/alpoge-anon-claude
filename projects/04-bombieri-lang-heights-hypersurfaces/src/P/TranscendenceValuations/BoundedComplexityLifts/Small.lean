import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.GroundNumberFieldCondition
import P.PureShimuraBounds.ZariskiClosureBounds.Small
import P.PureShimuraBounds.ZariskiClosureBounds.WIdentity
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.K.IsComplToBilinCondition.GrpElimTheory
open MvPolynomial Matrix Set Function
open scoped Classical
abbrev ElimCardValuationSubringCondition (F : Type) [Field F] {α : Type} [LstSubgroupCondition F α] (R : ℕ) (S : α → Prop) : Prop := EqvAddSubmonoidCondition (BoundedComplexity.intermediateFieldInProof_43 F) R fun _ => S
variable {F : Type} [Field F] {α β σ ι : Type} [LstSubgroupCondition F α] [LstSubgroupCondition F β] {R R' d : ℕ} {S S' : α → Prop}
theorem subringMono {z : F} (l : R ≤ R') (h : IsAlgebraicSubringCondition R z) : IsAlgebraicSubringCondition R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem polynomialXSubCNeZero {n : ℕ} (l : n ≤ R) (p : 1 ≤ R) : IsAlgebraicSubringCondition R (n : F) := by
  refine ⟨Polynomial.X - Polynomial.C (n : ℤ), Polynomial.X_sub_C_ne_zero (n : ℤ), by rwa [Polynomial.natDegree_X_sub_C], fun i => ?_, by simp⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, abs_le]
  split_ifs <;> omega
theorem matrixMonomial {κ : Type} [Fintype κ] (m : κ → ι →₀ ℕ) (c : Fintype.card κ ≤ R) (p : 1 ≤ R) (t : ∀ μ, (m μ).sum (fun _ e => e) ≤ R) :
    matrixInProof_9 R (∑ μ, monomial (m μ) (1 : F)) := ⟨totalDegree_finsetSum_le fun μ _ => (totalDegree_monomial_le _ _).trans (t μ), fun n => by
  simp only [coeff_sum, coeff_monomial, Finset.sum_boole]
  exact polynomialXSubCNeZero ((Finset.card_filter_le _ _).trans c) p⟩
theorem matrixMvPolynomial_2 (p : 1 ≤ R) (i : ι) : matrixInProof_9 R (X i : MvPolynomial ι F) := by
  simpa [X] using matrixMonomial (fun _ : Unit => Finsupp.single i 1) p p fun _ => by simpa
theorem matrixMvPolynomial_17 (p : 1 ≤ R) : matrixInProof_9 R (0 : MvPolynomial ι F) := by simpa using matrixMonomial (ι := ι) Empty.elim (Nat.zero_le R) p nofun
theorem matrixMvPolynomial_19 (p : 1 ≤ R) : matrixInProof_9 R (1 : MvPolynomial ι F) := by simpa using matrixMonomial (fun _ : Unit => (0 : ι →₀ ℕ)) p p fun _ => by simp
theorem subringMono_3 (l : R ≤ R') (h : ElimCardValuationSubringCondition F R S) : ElimCardValuationSubringCondition F R' S := fun w a w' a' e => h w a w' a' fun P Q p q =>
  e P Q ⟨p.1.trans l, fun m => subringMono l (p.2 m)⟩ ⟨q.1.trans l, fun m => subringMono l (q.2 m)⟩
theorem impGt_3 (h : ElimCardValuationSubringCondition F R S) (h' : ElimCardValuationSubringCondition F R S') : ElimCardValuationSubringCondition F R fun a => S a → S' a := fun w a w' a' e u v =>
  h' w a w' a' e (u (h w' a' w a (fun P Q p q => (e P Q p q).symm) v))
theorem impGt_4 (h : ElimCardValuationSubringCondition F R S) (h' : ElimCardValuationSubringCondition F R S') : ElimCardValuationSubringCondition F R fun a => S a ∧ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem impMatrixGt (h : ElimCardValuationSubringCondition F R S) (h' : ElimCardValuationSubringCondition F R S') : ElimCardValuationSubringCondition F R fun a => S a ∨ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem matrixGt_54 {ι : Sort _} {S : ι → α → Prop} (h : ∀ i, ElimCardValuationSubringCondition F R (S i)) : ElimCardValuationSubringCondition F R fun a => ∀ i, S i a := fun w a w' a' e u i => h i w a w' a' e (u i)
theorem injectiveGt_16 {P Q} (p : matrixInProof_9 R P) (q : matrixInProof_9 R Q) {f g : α → F} (a : ∀ x, ev x P = f x) (b : ∀ x, ev x Q = g x) : ElimCardValuationSubringCondition F R fun x => f x = g x :=
  fun _ x _ x' e u => (a x').symm.trans (((e P Q p q).1 ((a x).trans (u.trans (b x).symm))).trans (b x'))
theorem matrixRenameGt (p : 1 ≤ R) (h : ElimCardValuationSubringCondition F R S) (f : β → α) {j : LstSubgroupCondition.ι F α → LstSubgroupCondition.ι F β} (i : Injective j) (c : ∀ b, LstSubgroupCondition.e b ∘ j = LstSubgroupCondition.e (f b)) :
    ElimCardValuationSubringCondition F R fun b => S (f b) := fun w b w' b' e => h w _ w' _ fun P Q u v => by
  have r : ∀ P, matrixInProof_9 R P → matrixInProof_9 R (rename j P : MvPolynomial _ F) := fun P u => ⟨(totalDegree_rename_le _ _).trans u.1, fun m => by
    by_cases z : (rename j P).coeff m = 0
    · exact z ▸ (matrixMvPolynomial_17 p).2 m
    obtain ⟨n, rfl, -⟩ := coeff_rename_ne_zero j P m z
    exact (coeff_rename_mapDomain j i P n).symm ▸ u.2 n⟩
  simpa only [ev, eval_rename, c] using e _ _ (r P u) (r Q v)
theorem impContainsSpecialLinearGt (coeffEqSign : SubringEqvCondition (BoundedComplexity.intermediateFieldInProof_43 F)) (b : ContainsSpecialLinearImpl R) (p : contDiffAtEqFderiv F α ≤ R) (q : contDiffAtEqFderiv F β ≤ R) {S : α × β → Prop} (h : ElimCardValuationSubringCondition F R S) :
    ElimCardValuationSubringCondition F (A 1 R) fun a => ∃ b, S (a, b) := fun w a w' a' e ⟨x, u⟩ => (coeffEqSign α β R b p q w a w' a' e x).imp fun _ v => h _ _ _ _ v u
theorem elimCardSumGt (coeffEqSign : SubringEqvCondition (BoundedComplexity.intermediateFieldInProof_43 F)) (b : ContainsSpecialLinearImpl R) (p : contDiffAtEqFderiv F α ≤ R) (q : contDiffAtEqFderiv F β ≤ R) {S : α × β → Prop} (h : ElimCardValuationSubringCondition F R S) :
    ElimCardValuationSubringCondition F (A 1 R) fun a => ∀ b, S (a, b) := fun w a w' a' e u x => (coeffEqSign α β R b p q w' a' w a (fun P Q p q => (e P Q p q).symm) x).elim
  fun y v => h _ _ _ _ (fun P Q p q => (v P Q p q).symm) (u y)
theorem addIdentity_415 : contDiffAtEqFderiv F (α × β) = contDiffAtEqFderiv F α + contDiffAtEqFderiv F β := Fintype.card_sum
theorem cardIdentity_102 [Fintype σ] : contDiffAtEqFderiv F (σ → F) = Fintype.card σ := (Fintype.card_prod σ Unit).trans (mul_one _)
variable [Fintype σ]
theorem injectiveGtInrGt (p : 1 ≤ R) (j : σ) {Q} (q : matrixInProof_9 R Q) {g : α × (σ → F) → F} (b : ∀ x, ev x Q = g x) : ElimCardValuationSubringCondition F R fun t => t.2 j = g t :=
  injectiveGt_16 (α := α × (σ → F)) (P := (X (Sum.inr (j, ())) : MvPolynomial (LstSubgroupCondition.ι F α ⊕ σ × Unit) F)) (matrixMvPolynomial_2 p _) q (fun _ => by exact eval_X _) b
theorem inlInrGt (p : 1 ≤ R) (j : σ) : ElimCardValuationSubringCondition F R fun t : (α × (σ → F)) × (σ → F) => t.2 j = t.1.2 j :=
  injectiveGtInrGt (α := α × (σ → F)) p j (Q := (X (Sum.inl (Sum.inr (j, ()))) : MvPolynomial ((LstSubgroupCondition.ι F α ⊕ σ × Unit) ⊕ σ × Unit) F)) (matrixMvPolynomial_2 p _)
    fun _ => by exact eval_X _
theorem aevalEqZero_48 (c : Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) :
    ElimCardValuationSubringCondition F R fun u : ((σ → Fin (d + 1)) → F) × (σ → F) => aeval u.2 (mNePolynomial d u.1) = 0 :=
  injectiveGt_16 (matrixMonomial (ι := ((σ → Fin (d + 1)) × Unit) ⊕ σ × Unit) (fun μ => .single (.inl (μ, ())) 1 + (ex μ).mapDomain fun i => .inr (i, ())) c
    (le_of_add_le_left t) fun μ => by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
      exact (add_le_add le_rfl (sumLeCard μ)).trans t) (matrixMvPolynomial_17 (le_of_add_le_left t)) (fun x => (map_sum _ _ _).trans ((Finset.sum_congr rfl
        fun μ _ => by
          rw [eval_monomial, map_smul, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _,
            map_one, one_mul, one_mul]
          exact congrArg₂ (· * ·) ((Finsupp.prod_single_index (by exact pow_zero _)).trans (pow_one _))
            (Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _)).trans (map_sum (aeval x.2) _ _).symm)) fun _ => map_zero _
theorem small [IsAlgClosed F] (coeffEqSign : SubringEqvCondition (BoundedComplexity.intermediateFieldInProof_43 F)) (wt : SubringCountableCondition (BoundedComplexity.intermediateFieldInProof_43 F)) (b : ContainsSpecialLinearImpl R) {S : α × (σ → F) → Prop} (h : ElimCardValuationSubringCondition F R S) (s : Fintype.card σ ≤ R)
    (c : contDiffAtEqFderiv F α + Fintype.card (σ → Fin (d + 1)) + Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) {a : α}
    (g : (σ → Fin (d + 1)) → F) {i Z v} {U : Set ((σ → Fin (d + 1)) → F)}
    (e : ∀ v, mNePolynomial d g * mNePolynomial d v ∈ vanishingIdeal F {x | S (a, x)} ↔ v ∈ U) (u : AnalyticOnNhdBallMapsToKroneckerData U i Z v ∧ ∀ c', AnalyticOnNhdBallMapsToKroneckerData U i Z c' → c' = v) :
    SubmoduleMatrixCondition F (A 5 R) a v := by
  have p := le_of_add_le_left t
  have z := aevalEqZero_48 (F := F) (le_of_add_le_right c) t
  have c1 : contDiffAtEqFderiv F ((σ → Fin (d + 1)) → F) ≤ R := cardIdentity_102.trans_le (le_of_add_le_right c)
  have c2 : contDiffAtEqFderiv F (α × ((σ → Fin (d + 1)) → F)) ≤ R := by rw [addIdentity_415, cardIdentity_102]; exact le_of_add_le_left c
  have c3Impl : contDiffAtEqFderiv F ((α × ((σ → Fin (d + 1)) → F)) × ((σ → Fin (d + 1)) → F)) ≤ R := by rwa [addIdentity_415, addIdentity_415, cardIdentity_102]
  have l := fun j {x} (h : x ≤ R) => h.trans (rBound_3 j R)
  have h1 : ElimCardValuationSubringCondition F (A 1 R) fun t : (α × _) × _ => AnalyticOnNhdBallMapsToKroneckerData {v | mNePolynomial d t.1.2 * mNePolynomial d v ∈ vanishingIdeal F {x | S (t.1.1, x)}} i Z t.2 := by
    simp only [AnalyticOnNhdBallMapsToKroneckerData, mem_setOf, mem_vanishingIdeal_iff, map_mul, mul_eq_zero]
    exact impGt_4 (elimCardSumGt coeffEqSign b c3Impl (cardIdentity_102.trans_le s) (impGt_3 (matrixRenameGt p h (fun t => (t.1.1.1, t.2)) ((Sum.inl_injective.comp
      Sum.inl_injective).sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (impMatrixGt (matrixRenameGt p z (fun t => (t.1.1.2, t.2))
        ((Sum.inl_injective.comp Sum.inr_injective).sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (matrixRenameGt p z
          (fun t => (t.1.2, t.2)) (Sum.inr_injective.sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)))))
      (impGt_4 (injectiveGtInrGt (l 1 p) i (matrixMvPolynomial_19 (l 1 p)) fun _ => map_one _) (matrixGt_54 fun j => matrixGt_54 fun _ =>
        injectiveGtInrGt (l 1 p) j (matrixMvPolynomial_17 (l 1 p)) fun _ => map_zero _))
  have h2 := impGt_4 (subringMono_3 (rBound_3 1 _) h1) (elimCardSumGt coeffEqSign (l 1 b) (l 1 c3Impl) (l 1 c1) (impGt_3 (matrixRenameGt (l 1 p) h1 (fun t : (_ × _) × _ => (t.1.1, t.2))
    (Sum.inl_injective.sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (matrixGt_54 (inlInrGt (l 1 p)))))
  rw [addIdentity_45] at h2
  have h3 := impContainsSpecialLinearGt coeffEqSign (l 2 b) (l 2 c2) (l 2 c1) (matrixRenameGt (l 2 p) h2 (fun t : (_ × _) × _ => ((t.1.1, t.2), t.1.2)) injectiveElim fun _ =>
    funext (by rintro ((_ | _) | _) <;> rfl))
  rw [addIdentity_45] at h3
  have c0 : contDiffAtEqFderiv F α ≤ R := le_of_add_le_left (le_of_add_le_left c)
  obtain rfl : {v | mNePolynomial d g * mNePolynomial d v ∈ vanishingIdeal F {x | S (a, x)}} = U := Set.ext e
  have r := ((wt _ _ _ (l 3 b) (l 3 c0) (l 3 c1) _ h3 () a v ⟨g, u.1, fun c' w => congrFun (u.2 c' w)⟩).2
    (((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal F {x | S (a, x)})).finite_subsets.countable.biUnion
      (t := fun 𝒮 _ => {v | AnalyticOnNhdBallMapsToKroneckerData {v | mNePolynomial d v ∈ sInf 𝒮} i Z v ∧ ∀ c', AnalyticOnNhdBallMapsToKroneckerData {v | mNePolynomial d v ∈ sInf 𝒮} i Z c' → ∀ j, c' j = v j}) fun _ _ =>
        Set.Subsingleton.countable fun x p y q => funext (q.2 x p.1)).mono fun v ⟨g, w⟩ => mem_biUnion (sep_subset _ (mNePolynomial d g ∉ ·)) (by
          simp only [scalarColumnImage] at w; exact w))).1
  rw [addIdentity_45] at r
  exact r
def subringInProof_27 (R : ℕ) (x : F) : Prop := ∃ P : MvPolynomial (LstSubgroupCondition.ι F (Unit × F)) F, matrixInProof_9 R P ∧ ev ((), x) P = 0 ∧ ∃ t : F, ev ((), t) P ≠ 0
theorem sMemEval [IsAlgClosed F] [CharZero F] (b : ContainsSpecialLinearImpl R) (s : Fintype.card σ ≤ R) {S : Set (σ → F)} {𝓕 : Finset (MvPolynomial σ F)}
    (p1 : ∀ x ∈ S, ∀ x', (∀ f ∈ 𝓕, aeval x f = 0 ↔ aeval x' f = 0) → x' ∈ S) (p2 : ∀ f ∈ 𝓕, f.totalDegree ≤ R) (p3Impl : 𝓕.card ≤ R) :
    (vanishingIdeal F S).minimalPrimes.ncard ≤ A 4 R ∧ ∀ q ∈ insert (vanishingIdeal F S) (vanishingIdeal F S).minimalPrimes, q = idealMvPolynomial_2 q (A 4 R) ∧
      (SubringEqvCondition (BoundedComplexity.intermediateFieldInProof_43 F) → SubringCountableCondition (BoundedComplexity.intermediateFieldInProof_43 F) → ElimCardValuationSubringCondition F R (fun t : Unit × (σ → F) => t.2 ∈ S) →
        q ≤ Ideal.span {f ∈ q | f.totalDegree ≤ A 8 R ∧ ∀ m, f.coeff m = 0 ∨ subringInProof_27 (A 8 R) (f.coeff m)}) := by
  have K : ∀ x, R ≤ x → ContDiffPosOutBoundedContinuousData F x (ack 6 x) := fun x l σ μ ν _ _ M p q r => (PureShimuraBounds.expSym_6.wIdentity_2 F σ μ ν x M (b.trans l) p q r).1
  have c : contDiffAtEqFderiv F Unit ≤ R := (Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R)
  unfold ContainsSpecialLinearImpl at b
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ack 6 (E 5 R) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ack 6 (E 8 Y) := ⟨_, rfl⟩
  have y0Impl : E 5 R ≤ Y := hY ▸ (lt_ack_right 6 _).le
  have y1Impl : R ≤ Y := (analyticAtInProof le_rfl).trans y0Impl
  have b0Impl : E 8 Y ≤ B := hB ▸ (lt_ack_right 6 _).le
  have b1Impl : R ≤ B := y1Impl.trans ((analyticAtInProof le_rfl).trans b0Impl)
  have e1 : E 2 R ≤ Y := (aLeAdd_4 le_rfl 3).trans y0Impl
  have d1 : Y + E 2 R ≤ E 1 Y := andMono_3 (j := 0) le_rfl e1
  obtain ⟨n, q⟩ := vanishingIdealIff (S := S) (𝓕 := 𝓕) (d := R) (e := E 2 R) (N := E 6 Y) p1 p2 (by omega) (hY ▸ K (E 5 R) (analyticAtInProof le_rfl)) (hB ▸ K (E 8 Y) (analyticAtInProof y1Impl))
    (powLeAdd_4 (analyticAtInProof le_rfl) (powLeAdd_4 (j := 0) (analyticAtInProof (by omega)) s)) (mulLeAdd_7 (powLeAdd_4 (analyticAtInProof (by omega)) (analyticAtInProof (p3Impl.trans y1Impl))) (analyticAtInProof e1)) (analyticAtInProof s) (mulLeAdd_7 (aLeAdd_4 le_rfl 2) (andMono_3 (andMono_3 le_rfl le_rfl) (aLeAdd_4 le_rfl 1)))
    (analyticAtInProof (s.trans y1Impl)) (aLeAdd_4 (mulLeAdd_7 (analyticAtInProof (s.trans y1Impl)) d1) 6) (andMono_3 (mulLeAdd_7 le_rfl (aLeAdd_4 (powLeAdd_4 (andMono_3 d1 (analyticAtInProof (by omega))) (analyticAtInProof (s.trans y1Impl))) 3))
      (analyticAtInProof (by omega))) ((aLeAdd_4 d1 7).trans b0Impl) ((aLeAdd_4 (mulLeAdd_7 le_rfl (aLeAdd_4 d1 5)) 1).trans b0Impl)
  have t : E 4 B ≤ A 3 R := hB ▸ (ackBound_16 4 _).trans (ack_mono_right 6 ((andMono_3 le_rfl (analyticAtInProof (by omega))).trans (hY ▸ (ackBound_16 9 _).trans
    (ack_mono_right 6 ((andMono_3 le_rfl (analyticAtInProof (by omega))).trans (ackBound_10 (by omega)))))))
  have univPiFinset : B ≤ A 4 R := ((analyticAtInProof le_rfl).trans t).trans (addIdentity_45 1 3 R ▸ rBound_3 1 _)
  refine ⟨n.trans (((aLeAdd_4 le_rfl 2).trans b0Impl).trans univPiFinset), fun p u => ⟨((q p u).1.trans_le (idealSpanMonoLe le_rfl univPiFinset)).antisymm castDiv, fun coeffEqSign wt h =>
    (qLeSpan (q p u).1 (matrixInProof_247 _)).trans (Ideal.span_mono ?_)⟩⟩
  rintro _ ⟨v, ⟨i, Z, w⟩, rfl⟩
  obtain ⟨g, g1, g2⟩ := (q p u).2
  have k : Fintype.card (σ → Fin (B + 1)) ≤ E 2 B := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact powLeAdd_4 (andMono_3 (j := 0) le_rfl (analyticAtInProof (by omega))) (analyticAtInProof (s.trans b1Impl))
  have m := (aLeAdd_4 (andMono_3 (analyticAtInProof (show 1 ≤ B by omega)) (mulLeAdd_7 (j := 0) (s.trans b1Impl) le_rfl)) 2).trans t
  have := small coeffEqSign wt (b.trans (rBound_3 3 R)) (subringMono_3 (rBound_3 3 R) h) (s.trans (rBound_3 3 R)) ((andMono_3 (andMono_3 (analyticAtInProof (c.trans b1Impl)) k) (aLeAdd_4 k 1)).trans t) m
    (a := ()) _ (fun v => by rw [coeffEqF_3 g1]; exact g2 _) w
  rw [addIdentity_45] at this
  replace m := m.trans (addIdentity_45 5 3 R ▸ rBound_3 5 _)
  exact ⟨w.1.1, (totalDegreeLeCard_2 v).trans (le_of_add_le_right m), fun n => (coeffImpRight v n).elim (fun ⟨μ, e⟩ => .inr (e ▸ (coeffIdentity_114 v μ).symm ▸ this (μ, ())))
    fun z => .inl z.2⟩

end PureShimuraBounds.K.IsComplToBilinCondition.GrpElimTheory
