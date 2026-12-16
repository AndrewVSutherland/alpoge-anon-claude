import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.PureShimuraBounds.ZariskiClosureBounds.ScalarColumnImage

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.K.IsComplToBilinCondition
open MvPolynomial Matrix Set Function
open scoped Classical
variable {α β σ ι : Type} [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℂ β] {R R' d : ℕ} {S S' : α → Prop}

theorem subringMono {z : ℂ} (l : R ≤ R') (h : IsAlgebraicSubringCondition R z) : IsAlgebraicSubringCondition R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem polynomialXSubCNeZero {n : ℕ} (l : n ≤ R) (p : 1 ≤ R) : IsAlgebraicSubringCondition R (n : ℂ) := by
  refine ⟨Polynomial.X - Polynomial.C (n : ℤ), Polynomial.X_sub_C_ne_zero (n : ℤ), by rwa [Polynomial.natDegree_X_sub_C], fun i => ?_, by simp⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, abs_le]
  split_ifs <;> omega
theorem matrixMonomial {κ : Type} [Fintype κ] (m : κ → ι →₀ ℕ) (c : Fintype.card κ ≤ R) (p : 1 ≤ R) (t : ∀ μ, (m μ).sum (fun _ e => e) ≤ R) :
    matrixInProof_9 R (∑ μ, monomial (m μ) (1 : ℂ)) := ⟨totalDegree_finsetSum_le fun μ _ => (totalDegree_monomial_le _ _).trans (t μ), fun n => by
  simp only [coeff_sum, coeff_monomial, Finset.sum_boole]
  exact polynomialXSubCNeZero ((Finset.card_filter_le _ _).trans c) p⟩
theorem matrixMvPolynomial_2 (p : 1 ≤ R) (i : ι) : matrixInProof_9 R (X i : MvPolynomial ι ℂ) := by
  simpa [X] using matrixMonomial (fun _ : Unit => Finsupp.single i 1) p p fun _ => by simpa
theorem matrixMvPolynomial_17 (p : 1 ≤ R) : matrixInProof_9 R (0 : MvPolynomial ι ℂ) := by simpa using matrixMonomial (ι := ι) Empty.elim (Nat.zero_le R) p nofun
theorem matrixMvPolynomial_19 (p : 1 ≤ R) : matrixInProof_9 R (1 : MvPolynomial ι ℂ) := by simpa using matrixMonomial (fun _ : Unit => (0 : ι →₀ ℕ)) p p fun _ => by simp
theorem subringMono_3 (l : R ≤ R') (h : ElimCardValuationSubringCondition R S) : ElimCardValuationSubringCondition R' S := fun w a w' a' e => h w a w' a' fun P Q p q =>
  e P Q ⟨p.1.trans l, fun m => subringMono l (p.2 m)⟩ ⟨q.1.trans l, fun m => subringMono l (q.2 m)⟩
theorem impGt_3 (h : ElimCardValuationSubringCondition R S) (h' : ElimCardValuationSubringCondition R S') : ElimCardValuationSubringCondition R fun a => S a → S' a := fun w a w' a' e u v =>
  h' w a w' a' e (u (h w' a' w a (fun P Q p q => (e P Q p q).symm) v))
theorem impGt_4 (h : ElimCardValuationSubringCondition R S) (h' : ElimCardValuationSubringCondition R S') : ElimCardValuationSubringCondition R fun a => S a ∧ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem impMatrixGt (h : ElimCardValuationSubringCondition R S) (h' : ElimCardValuationSubringCondition R S') : ElimCardValuationSubringCondition R fun a => S a ∨ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem matrixGt_54 {ι : Sort _} {S : ι → α → Prop} (h : ∀ i, ElimCardValuationSubringCondition R (S i)) : ElimCardValuationSubringCondition R fun a => ∀ i, S i a := fun w a w' a' e u i => h i w a w' a' e (u i)
theorem injectiveGt_16 {P Q} (p : matrixInProof_9 R P) (q : matrixInProof_9 R Q) {f g : α → ℂ} (a : ∀ x, ev x P = f x) (b : ∀ x, ev x Q = g x) : ElimCardValuationSubringCondition R fun x => f x = g x :=
  fun _ x _ x' e u => (a x').symm.trans (((e P Q p q).1 ((a x).trans (u.trans (b x).symm))).trans (b x'))
theorem matrixRenameGt (p : 1 ≤ R) (h : ElimCardValuationSubringCondition R S) (f : β → α) {j : LstSubgroupCondition.ι ℂ α → LstSubgroupCondition.ι ℂ β} (i : Injective j) (c : ∀ b, LstSubgroupCondition.e b ∘ j = LstSubgroupCondition.e (f b)) :
    ElimCardValuationSubringCondition R fun b => S (f b) := fun w b w' b' e => h w _ w' _ fun P Q u v => by
  have r : ∀ P, matrixInProof_9 R P → matrixInProof_9 R (rename j P : MvPolynomial _ ℂ) := fun P u => ⟨(totalDegree_rename_le _ _).trans u.1, fun m => by
    by_cases z : (rename j P).coeff m = 0
    · exact z ▸ (matrixMvPolynomial_17 p).2 m
    obtain ⟨n, rfl, -⟩ := coeff_rename_ne_zero j P m z
    exact (coeff_rename_mapDomain j i P n).symm ▸ u.2 n⟩
  simpa only [ev, eval_rename, c] using e _ _ (r P u) (r Q v)
theorem impContainsSpecialLinearGt (coeffEqSign : SubringAddSubmonoidCondition) (b : ContainsSpecialLinearImpl R) (p : contDiffAtEqFderiv ℂ α ≤ R) (q : contDiffAtEqFderiv ℂ β ≤ R) {S : α × β → Prop} (h : ElimCardValuationSubringCondition R S) :
    ElimCardValuationSubringCondition (A 1 R) fun a => ∃ b, S (a, b) := fun w a w' a' e ⟨x, u⟩ => (coeffEqSign α β R b p q w a w' a' e x).imp fun _ v => h _ _ _ _ v u
theorem elimCardSumGt (coeffEqSign : SubringAddSubmonoidCondition) (b : ContainsSpecialLinearImpl R) (p : contDiffAtEqFderiv ℂ α ≤ R) (q : contDiffAtEqFderiv ℂ β ≤ R) {S : α × β → Prop} (h : ElimCardValuationSubringCondition R S) :
    ElimCardValuationSubringCondition (A 1 R) fun a => ∀ b, S (a, b) := fun w a w' a' e u x => (coeffEqSign α β R b p q w' a' w a (fun P Q p q => (e P Q p q).symm) x).elim
  fun y v => h _ _ _ _ (fun P Q p q => (v P Q p q).symm) (u y)
theorem addIdentity_415 : contDiffAtEqFderiv ℂ (α × β) = contDiffAtEqFderiv ℂ α + contDiffAtEqFderiv ℂ β := Fintype.card_sum
theorem cardIdentity_102 [Fintype σ] : contDiffAtEqFderiv ℂ (σ → ℂ) = Fintype.card σ := (Fintype.card_prod σ Unit).trans (mul_one _)
theorem rBound_3 (j R : ℕ) : R ≤ A j R := id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R
theorem addIdentity_45 (i j R : ℕ) : A i (A j R) = A (i + j) R := (iterate_add_apply _ i j R).symm
theorem injectiveElim {a b c : Type} : Injective (Sum.elim (Sum.map .inl id) (.inl ∘ .inr) : (a ⊕ b) ⊕ c → (a ⊕ c) ⊕ b) := by
  rintro ((_ | _) | _) ((_ | _) | _) <;> simp
variable [Fintype σ]
theorem injectiveGtInrGt (p : 1 ≤ R) (j : σ) {Q} (q : matrixInProof_9 R Q) {g : α × (σ → ℂ) → ℂ} (b : ∀ x, ev x Q = g x) : ElimCardValuationSubringCondition R fun t => t.2 j = g t :=
  injectiveGt_16 (α := α × (σ → ℂ)) (P := (X (Sum.inr (j, ())) : MvPolynomial (LstSubgroupCondition.ι ℂ α ⊕ σ × Unit) ℂ)) (matrixMvPolynomial_2 p _) q (fun _ => by exact eval_X _) b
theorem inlInrGt (p : 1 ≤ R) (j : σ) : ElimCardValuationSubringCondition R fun t : (α × (σ → ℂ)) × (σ → ℂ) => t.2 j = t.1.2 j :=
  injectiveGtInrGt (α := α × (σ → ℂ)) p j (Q := (X (Sum.inl (Sum.inr (j, ()))) : MvPolynomial ((LstSubgroupCondition.ι ℂ α ⊕ σ × Unit) ⊕ σ × Unit) ℂ)) (matrixMvPolynomial_2 p _)
    fun _ => by exact eval_X _
theorem aevalEqZero_48 (c : Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) :
    ElimCardValuationSubringCondition R fun u : ((σ → Fin (d + 1)) → ℂ) × (σ → ℂ) => aeval u.2 (mNePolynomial d u.1) = 0 :=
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
theorem small (coeffEqSign : SubringAddSubmonoidCondition) (wt : ContainsSpecialLinearElimCard) (rtImpl : SubringContainsSpecialLinear_6) (b : ContainsSpecialLinearImpl R) {S : α × (σ → ℂ) → Prop} (h : ElimCardValuationSubringCondition R S) (s : Fintype.card σ ≤ R)
    (c : contDiffAtEqFderiv ℂ α + Fintype.card (σ → Fin (d + 1)) + Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) {a : α}
    (al : MvPolynomialMatrixCondition ℂ R a) (g : (σ → Fin (d + 1)) → ℂ) {i Z v} {U : Set ((σ → Fin (d + 1)) → ℂ)}
    (e : ∀ v, mNePolynomial d g * mNePolynomial d v ∈ vanishingIdeal ℂ {x | S (a, x)} ↔ v ∈ U) (u : AnalyticOnNhdBallMapsToKroneckerData U i Z v ∧ ∀ c', AnalyticOnNhdBallMapsToKroneckerData U i Z c' → c' = v) (μ) :
    IsAlgebraicSubringCondition (A 6 R) (v μ) := by
  have p := le_of_add_le_left t
  have z := aevalEqZero_48 (le_of_add_le_right c) t
  have c1 : contDiffAtEqFderiv ℂ ((σ → Fin (d + 1)) → ℂ) ≤ R := cardIdentity_102.trans_le (le_of_add_le_right c)
  have c2 : contDiffAtEqFderiv ℂ (α × ((σ → Fin (d + 1)) → ℂ)) ≤ R := by rw [addIdentity_415, cardIdentity_102]; exact le_of_add_le_left c
  have c3Impl : contDiffAtEqFderiv ℂ ((α × ((σ → Fin (d + 1)) → ℂ)) × ((σ → Fin (d + 1)) → ℂ)) ≤ R := by rwa [addIdentity_415, addIdentity_415, cardIdentity_102]
  have l := fun j {x} (h : x ≤ R) => h.trans (rBound_3 j R)
  have h1 : ElimCardValuationSubringCondition (A 1 R) fun t : (α × _) × _ => AnalyticOnNhdBallMapsToKroneckerData {v | mNePolynomial d t.1.2 * mNePolynomial d v ∈ vanishingIdeal ℂ {x | S (t.1.1, x)}} i Z t.2 := by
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
  have c0 : contDiffAtEqFderiv ℂ α ≤ R := le_of_add_le_left (le_of_add_le_left c)
  obtain rfl : {v | mNePolynomial d g * mNePolynomial d v ∈ vanishingIdeal ℂ {x | S (a, x)}} = U := Set.ext e
  have r := ((wt _ _ _ (l 3 b) (l 3 c0) (l 3 c1) _ h3 () a v ⟨g, u.1, fun c' w => congrFun (u.2 c' w)⟩).2
    (((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal ℂ {x | S (a, x)})).finite_subsets.countable.biUnion
      (t := fun 𝒮 _ => {v | AnalyticOnNhdBallMapsToKroneckerData {v | mNePolynomial d v ∈ sInf 𝒮} i Z v ∧ ∀ c', AnalyticOnNhdBallMapsToKroneckerData {v | mNePolynomial d v ∈ sInf 𝒮} i Z c' → ∀ j, c' j = v j}) fun _ _ =>
        Set.Subsingleton.countable fun x p y q => funext (q.2 x p.1)).mono fun v ⟨g, w⟩ => mem_biUnion (sep_subset _ (mNePolynomial d g ∉ ·)) (by
          simp only [scalarColumnImage] at w; exact w))).1
  rw [addIdentity_45] at r
  exact addIdentity_45 1 5 R ▸ rtImpl.1 _ _ _ (l 5 b) (l 5 c0) (l 5 c1) a v (fun j => subringMono (rBound_3 5 R) (al j)) r (μ, ())
theorem colLeSpan (he : MatrixMvPolynomialCondition_9) (fl : ContainsSpecialLinearNcardCondition) (rtImpl : SubringContainsSpecialLinear_6) (coeffEqSign : SubringAddSubmonoidCondition) (wt : ContainsSpecialLinearElimCard) : ContainsSpecialLinearCardCondition := fun α σ _ _ R S a b c s h => by
  have K : ∀ x, R ≤ x → ContDiffPosOutBoundedContinuousData ℂ x (ack 6 x) := fun x l σ μ ν _ _ M p q r => (he ℂ σ μ ν x M (b.trans l) p q r).1
  obtain ⟨f1, f2, -⟩ := fl R {z | IsAlgebraicSubringCondition R z} b fun _ => id
  obtain ⟨𝒯, p1, p2, p3Impl⟩ : ∃ 𝒯 : Finset (MvPolynomial (LstSubgroupCondition.ι ℂ (α × (σ → ℂ))) ℂ), (∀ P, matrixInProof_9 R P → P ∈ 𝒯) ∧ (∀ P ∈ 𝒯, P.totalDegree ≤ R) ∧
      𝒯.card ≤ ack 6 R ^ (R + 1) ^ (contDiffAtEqFderiv ℂ α + Fintype.card σ) := ⟨((Fintype.piFinset fun _ => f1.toFinset).image
      (mNePolynomial (σ := LstSubgroupCondition.ι ℂ (α × (σ → ℂ))) R)).filter (·.totalDegree ≤ R),
    fun P u => Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun _ => f1.mem_toFinset.2 (u.2 _), coeffEqF_3 u.1⟩, u.1⟩,
      fun P u => (Finset.mem_filter.1 u).2, (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← ncard_eq_toFinset_card _ f1,
          ← cardIdentity_102 (σ := σ), ← addIdentity_415]
        exact Nat.pow_le_pow_left f2 _))⟩
  obtain ⟨φ, q1Impl, q2Impl⟩ : ∃ φ : MvPolynomial (LstSubgroupCondition.ι ℂ (α × (σ → ℂ))) ℂ → MvPolynomial σ ℂ, (∀ P, (φ P).totalDegree ≤ P.totalDegree) ∧
      ∀ x P, aeval x (φ P) = ev (a, x) P := ⟨aeval (Sum.elim (fun i => C (LstSubgroupCondition.e a i)) fun t : σ × Unit => X t.1), aevalLeTotalDegree_3 (by
    rintro (_ | _)
    exacts [(totalDegree_C _).trans_le zero_le_one, (totalDegree_X _).le]), fun x P => (comp_aeval_apply _ (aeval x) P).trans
      (congrArg (eval · P) (funext (by
        rintro (_ | _)
        exacts [aeval_C _ _, aeval_X _ _])))⟩
  unfold ContainsSpecialLinearImpl at b
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ack 6 (E 5 R) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ack 6 (E 8 Y) := ⟨_, rfl⟩
  have y0Impl : E 5 R ≤ Y := hY ▸ (lt_ack_right 6 _).le
  have y1Impl : R ≤ Y := (analyticAtInProof le_rfl).trans y0Impl
  have b0Impl : E 8 Y ≤ B := hB ▸ (lt_ack_right 6 _).le
  have b1Impl : R ≤ B := y1Impl.trans ((analyticAtInProof le_rfl).trans b0Impl)
  have e1 : E 2 R ≤ Y := (aLeAdd_4 le_rfl 3).trans y0Impl
  have d1 : Y + E 2 R ≤ E 1 Y := andMono_3 (j := 0) le_rfl e1
  replace p3Impl : 𝒯.card ≤ E 3 Y := p3Impl.trans (powLeAdd_4 (analyticAtInProof (hY ▸ ack_mono_right 6 (analyticAtInProof le_rfl))) (powLeAdd_4 (andMono_3 (j := 0) y1Impl (analyticAtInProof (by omega)))
    (andMono_3 (j := 0) (c.trans y1Impl) (s.trans y1Impl))))
  obtain ⟨n, q⟩ := vanishingIdealIff (S := {x | S (a, x)}) (𝓕 := (𝒯 ×ˢ 𝒯).image fun t => φ t.1 - φ t.2) (d := R) (e := E 2 R) (N := E 6 Y) (fun x u x' v =>
    h () _ () _ (fun P Q p q => by simpa only [map_sub, q2Impl, sub_eq_zero, intermediateFieldInProof_2] using v _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product
      (p1 P p) (p1 Q q)))) u) (Finset.forall_mem_image.2 fun t u => totalDegreeLeD_5 ((q1Impl _).trans (p2 _ (Finset.mem_product.1 u).1))
        ((q1Impl _).trans (p2 _ (Finset.mem_product.1 u).2))) (by omega) (hY ▸ K (E 5 R) (analyticAtInProof le_rfl)) (hB ▸ K (E 8 Y) (analyticAtInProof y1Impl))
    (powLeAdd_4 (analyticAtInProof le_rfl) (powLeAdd_4 (j := 0) (analyticAtInProof (by omega)) s)) (mulLeAdd_7 (powLeAdd_4 (analyticAtInProof (by omega)) (Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (mulLeAdd_7 p3Impl p3Impl)))) (analyticAtInProof e1)) (analyticAtInProof s) (mulLeAdd_7 (aLeAdd_4 le_rfl 2) (andMono_3 (andMono_3 le_rfl le_rfl) (aLeAdd_4 le_rfl 1)))
    (analyticAtInProof (s.trans y1Impl)) (aLeAdd_4 (mulLeAdd_7 (analyticAtInProof (s.trans y1Impl)) d1) 6) (andMono_3 (mulLeAdd_7 le_rfl (aLeAdd_4 (powLeAdd_4 (andMono_3 d1 (analyticAtInProof (by omega))) (analyticAtInProof (s.trans y1Impl))) 3))
      (analyticAtInProof (by omega))) ((aLeAdd_4 d1 7).trans b0Impl) ((aLeAdd_4 (mulLeAdd_7 le_rfl (aLeAdd_4 d1 5)) 1).trans b0Impl)
  have t : E 4 B ≤ A 3 R := hB ▸ (ackBound_16 4 _).trans (ack_mono_right 6 ((andMono_3 le_rfl (analyticAtInProof (by omega))).trans (hY ▸ (ackBound_16 9 _).trans
    (ack_mono_right 6 ((andMono_3 le_rfl (analyticAtInProof (by omega))).trans (ackBound_10 (by omega)))))))
  have univPiFinset : B ≤ A 4 R := ((analyticAtInProof le_rfl).trans t).trans (addIdentity_45 1 3 R ▸ rBound_3 1 _)
  refine ⟨n.trans (((aLeAdd_4 le_rfl 2).trans b0Impl).trans univPiFinset), fun p u => ⟨((q p u).1.trans_le (idealSpanMonoLe le_rfl univPiFinset)).antisymm castDiv, fun al =>
    ((qLeSpan (q p u).1 (matrixInProof_247 _)).trans (Ideal.span_mono ?_)).antisymm (Ideal.span_le.2 fun _ => And.left)⟩⟩
  rintro _ ⟨v, ⟨i, Z, w⟩, rfl⟩
  obtain ⟨g, g1, g2⟩ := (q p u).2
  have k : Fintype.card (σ → Fin (B + 1)) ≤ E 2 B := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact powLeAdd_4 (andMono_3 (j := 0) le_rfl (analyticAtInProof (by omega))) (analyticAtInProof (s.trans b1Impl))
  have m := (aLeAdd_4 (andMono_3 (analyticAtInProof (show 1 ≤ B by omega)) (mulLeAdd_7 (j := 0) (s.trans b1Impl) le_rfl)) 2).trans t
  have := small coeffEqSign wt rtImpl (b.trans (rBound_3 3 R)) (subringMono_3 (rBound_3 3 R) h) (s.trans (rBound_3 3 R)) ((andMono_3 (andMono_3 (analyticAtInProof (c.trans b1Impl)) k) (aLeAdd_4 k 1)).trans t) m
    (fun j => subringMono (rBound_3 3 R) (al j)) _ (fun v => by rw [coeffEqF_3 g1]; exact g2 _) w
  rw [addIdentity_45] at this
  replace m := m.trans (addIdentity_45 6 3 R ▸ rBound_3 6 _)
  exact ⟨w.1.1, (totalDegreeLeCard_2 v).trans (le_of_add_le_right m), fun n => (coeffImpRight v n).elim (fun ⟨μ, e⟩ => e ▸ (coeffIdentity_114 v μ).symm ▸ this μ)
    fun z => z.2.symm ▸ (matrixMvPolynomial_17 (le_of_add_le_left m)).2 n⟩

end PureShimuraBounds.K.IsComplToBilinCondition
