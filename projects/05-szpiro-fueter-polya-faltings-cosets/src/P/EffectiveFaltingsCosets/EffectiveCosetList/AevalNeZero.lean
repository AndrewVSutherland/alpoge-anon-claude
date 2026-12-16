module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GConditionCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem boundedDegree_15 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

private theorem boundedDegreeRename_7 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (f : σ → τ) :
    Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem algOfSize {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hx
  exact ⟨H, hH0, boundedDegree_15 h boundedDegree_138, hAevalIdentity_5⟩

private theorem aevalIdentity_629 {σ K₁ K₂ : Type} [CommRing K₁] [CommRing K₂] (f : K₁ →+* K₂)
    (u : σ → K₁) (H : MvPolynomial σ ℤ) : aeval (f ∘ u) H = f (aeval u H) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem algOfSizeGtAlgebraMap {σ τ K₁ K₂ : Type} [CommRing K₁] [CommRing K₂] (f : K₁ →+* K₂)
    (e : σ → τ) (he : Function.Injective e) {g : ℕ} {v : σ → K₁} {w : τ → K₂}
    (hw : ∀ i, w (e i) = f (v i)) {x : K₁}
    (h : AlgOfSize g v x) : AlgOfSize g w (f x) := by
  obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := h
  refine ⟨rename (Option.map e) H, ?_, boundedDegreeRename_7 boundedDegree_138 _, ?_⟩
  · exact (rename_injective _ (Option.map_injective he)).ne_iff.2 hH0
  · rw [aeval_rename]
    have : (fun o : Option τ => o.elim (f x) w) ∘ Option.map e = f ∘ fun o : Option σ => o.elim x v := by
      funext o; cases o <;> simp [hw]
    rw [this, aevalIdentity_629, hAevalIdentity_5, map_zero]

private theorem algOfSize_3 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : AlgOfSize 2 y (y i) := by
  refine ⟨X none - X (some i), sub_ne_zero.2 ((X_injective (R := ℤ)).ne (by simp)), ?_, by simp⟩
  have h1 := (boundedDegree_2 (Option τ) (Option τ) 1 1 (X none) (X none)).2.2.1 none
  have h2 := (boundedDegree_2 (Option τ) (Option τ) 1 1 (X none) (X none)).2.2.1 (some i)
  have h3 := (boundedDegree_2 (Option τ) (Option τ) 1 1 (X (some i)) (X none)).2.2.2.2.1 h2
  simpa [sub_eq_add_neg] using (boundedDegree_2 (Option τ) (Option τ) 1 1 (X none) (-X (some i))).2.2.2.2.2.1 h1 h3

private theorem aevalEqOptionEquivLeft_2 {σ A : Type} [CommRing A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim a v) P = (optionEquivLeft ℤ σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem evalLeTotalDegree_2 {R S σ τ : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* MvPolynomial τ S) (hf : ∀ r, (f r).totalDegree = 0) (v : σ → MvPolynomial τ S)
    (hvImpl : ∀ i, (v i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (eval₂Hom f v p).totalDegree ≤ p.totalDegree := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  calc _ ≤ (f (p.coeff a)).totalDegree + (∏ i ∈ a.support, v i ^ a i).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ a.support, a i := by
        rw [hf]
        refine Nat.add_le_add_left ((totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (a i) (hvImpl i))
    _ ≤ p.totalDegree := by simpa [Finsupp.sum] using le_totalDegree ha

private theorem aevalNeZero_55 {E K n : Type} [Field E] [Field K] [Algebra E K] (ζ : n → K) (T : Finset n)
    (P : MvPolynomial n E) (L : MvPolynomial T E) (W : Polynomial (MvPolynomial T E))
    (oneLeExpExp : W.eval₂ (aeval fun t : T => ζ t).toRingHom (aeval (fun t : T => ζ t) L * aeval ζ P) = 0)
    (hx : aeval (fun t : T => ζ t) L * aeval ζ P ≠ 0) (L' : Type) [Field L'] [Algebra E L'] (y : n → L')
    (hy : MvPolynomialAevalCondition_3 E ζ y) (hH : aeval (fun t : T => y t) W.trailingCoeff ≠ 0) : aeval y P ≠ 0 := by
  intro hP
  obtain ⟨m, hm⟩ : ∃ m, m = W.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : Polynomial.X ^ m ∣ W :=
    Polynomial.X_pow_dvd_iff.2 fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hm ▸ hd)
  have hq0Impl : q.coeff 0 = W.trailingCoeff := by
    rw [Polynomial.trailingCoeff, ← hm, hq]
    simp [Polynomial.coeff_X_pow_mul']
  have evalDerivative_2 : q.eval₂ (aeval fun t : T => ζ t).toRingHom (aeval (fun t : T => ζ t) L * aeval ζ P) = 0 := by
    rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at oneLeExpExp
    exact (mul_eq_zero.1 oneLeExpExp).resolve_left (pow_ne_zero _ hx)
  have key : ∀ {A : Type} [CommRing A] [Algebra E A] (v : n → A),
      aeval v ((q.map (rename (Subtype.val : T → n)).toRingHom).eval (rename Subtype.val L * P)) =
        q.eval₂ (aeval fun t : T => v t).toRingHom (aeval v (rename Subtype.val L * P)) := by
    intro A _ _ v
    rw [Polynomial.eval, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    congr 1
    exact MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
  have h1 := key ζ
  rw [map_mul, aeval_rename] at h1
  have h2 := hy _ (h1.trans evalDerivative_2)
  rw [key, map_mul, hP, mul_zero, Polynomial.eval₂_at_zero, hq0Impl] at h2
  exact hH h2

private theorem sumBound_19 {n : Type} (s : n →₀ ℕ) (l : n) : s l ≤ s.sum fun _ e => e := by
  by_cases h : l ∈ s.support
  · exact Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.1 h]

private theorem supportLeTotalDegree {E n : Type} [CommSemiring E] [Fintype n] (P : MvPolynomial n E) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hd : P.totalDegree ≤ d) : Fintype.card P.support ≤ (d + 1) ^ g := by
  classical
  have hle : ∀ (s : P.support) (l : n), (s : n →₀ ℕ) l < d + 1 := fun s l =>
    Nat.lt_succ_of_le (((sumBound_19 _ l).trans (le_totalDegree s.2)).trans hd)
  have hinj : Function.Injective fun s : P.support => fun l : n =>
      (⟨(s : n →₀ ℕ) l, hle s l⟩ : Fin (d + 1)) :=
    fun s s' h => Subtype.ext (Finsupp.ext fun l => by simpa using congrArg Fin.val (congrFun h l))
  calc Fintype.card P.support ≤ Fintype.card (n → Fin (d + 1)) := Fintype.card_le_of_injective _ hinj
    _ = (d + 1) ^ Fintype.card n := by simp
    _ ≤ (d + 1) ^ g := Nat.pow_le_pow_right (by omega) hn

private theorem monicNeEval {G : ℕ → ℕ} (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) {E K n : Type} [Field E]
    [CharZero E] [Field K] [Algebra E K] [Fintype n] (ζ : n → K) (T : Finset n) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hind : AlgebraicIndependent E fun t : T => ζ t)
    (hsize : ∀ l, AlgOfSize g (fun t : T => ζ t) (ζ l)) (P : MvPolynomial n E) (hd : P.totalDegree ≤ d)
    [CharZero K] :
    ∃ (W : Polynomial (MvPolynomial (P.support ⊕ T) ℚ)) (L : MvPolynomial T ℤ), W.Monic ∧
      (∀ k, (W.coeff k).totalDegree ≤ G^[5] (g + d + 1)) ∧ aeval (fun t : T => ζ t) L ≠ 0 ∧
      W.eval₂ (eval₂Hom ((C : K →+* MvPolynomial P.support K).comp (algebraMap ℚ K))
          (Sum.elim X fun t : T => C (ζ t)))
        (C (aeval (fun t : T => ζ t) L) *
          ∑ s : P.support, X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))) = 0 := by
  classical
  set b := g + d + 1
  have hgb : g ≤ b := by omega
  have hAlgebraicIndependentEqRestrict : AlgebraicIndependent ℚ fun t : T => ζ t := hind.restrictScalars (algebraMap ℚ E).injective
  have hAlgebraicIndependentEqRestrict_3 : AlgebraicIndependent ℤ fun t : T => ζ t := hind.restrictScalars (algebraMap ℤ E).injective_int
  have hrel : ∀ l, ∃ R : MvPolynomial (Option T) ℤ, R ≠ 0 ∧ Bounded g R ∧
      aeval (fun o : Option T => o.elim (ζ l) fun t : T => ζ t) R = 0 := hsize
  choose R hR0Impl hRb castAddInProof_7 using hrel
  set c : n → MvPolynomial T ℤ := fun l => (optionEquivLeft ℤ T (R l)).leadingCoeff with hc
  have hc0 : ∀ l, aeval (fun t : T => ζ t) (c l) ≠ 0 := by
    intro l h
    have hNeInProof : c l ≠ 0 := by
      simp only [hc, ne_eq, Polynomial.leadingCoeff_eq_zero]
      exact fun h => hR0Impl l ((optionEquivLeft ℤ T).injective (h.trans (map_zero _).symm))
    exact hNeInProof ((injective_iff_map_eq_zero _).1 hAlgebraicIndependentEqRestrict_3 _ h)
  have hcb : ∀ l, Bounded g (c l) := fun l =>
    ((boundedDegree_2 T T g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (R l) (hRb l)).2 _
  set laurentSeries : MvPolynomial T ℤ := (∏ l, c l) ^ d with hLz
  have hAevalDistinct_29 : aeval (fun t : T => ζ t) laurentSeries ≠ 0 := by
    simp only [hLz, map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hc0 l)
  let A := MvPolynomial P.support K
  obtain ⟨K', _, ι, hι⟩ : ∃ (K' : Type) (_ : Field K'), ∃ ι : A →+* K', Function.Injective ι :=
    ⟨FractionRing A, inferInstance, algebraMap A (FractionRing A), IsFractionRing.injective _ _⟩
  haveI : CharZero K' := (RingHom.charZero_iff hι).1 inferInstance
  let y : P.support ⊕ T → K' := Sum.elim (fun s => ι (X s)) fun t => ι (C (ζ t))
  have hy : AlgebraicIndependent ℚ y := by
    have h1 := AlgebraicIndependent.sumElim_comp hAlgebraicIndependentEqRestrict (MvPolynomial.algebraicIndependent_X P.support K)
    have key : ∀ p : MvPolynomial (P.support ⊕ T) ℚ,
        aeval y p = ι (aeval (Sum.elim X (algebraMap K A ∘ fun t : T => ζ t)) p) := by
      intro p
      rw [aeval_def, aeval_def, eval₂_comp_left]
      congr 1
      · exact RingHom.ext_rat _ _
      · funext i
        cases i <;> rfl
    show Function.Injective (aeval y)
    intro p q hpq
    exact h1 (hι (by rw [← key, ← key]; exact hpq))
  let MatrixMulApplyCondition : FieldCharZeroCharZeroQuotData := { K := K', τ := P.support ⊕ T, y := y, indep := hy }
  let w : n ⊕ P.support → K' := Sum.elim (fun l => ι (C (ζ l))) fun s => ι (X s)
  have hNeInProof_9 : 2 ≤ G^[3] b := le_trans (by norm_num) ((hG.powBoundInProof_7 b).trans (hG.powLeSize (by norm_num) le_rfl))
  have hw : ∀ i, AlgOfSize (G^[3] b) MatrixMulApplyCondition.y (w i) := by
    rintro (l | s)
    · exact algOfSize (hgb.trans (hG.bLePow 3 b))
        (algOfSizeGtAlgebraMap (ι.comp C) Sum.inr Sum.inr_injective (fun _ => rfl) (hsize l))
    · exact algOfSize hNeInProof_9 (algOfSize_3 y (Sum.inl s))
  set xA : A := C (aeval (fun t : T => ζ t) laurentSeries) *
    ∑ s : P.support, X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))
    with hxA
  let a : MvPolynomial (n ⊕ P.support) ℤ := rename (fun t : T => (Sum.inl t.1 : n ⊕ P.support)) laurentSeries *
    ∑ s : P.support, X (Sum.inr s) * rename Sum.inl (monomial (s : n →₀ ℕ) (1 : ℤ))
  have haw : aeval w a = ι xA := by
    have e1 : aeval w (rename (fun t : T => (Sum.inl t.1 : n ⊕ P.support)) laurentSeries) =
        ι (C (aeval (fun t : T => ζ t) laurentSeries)) := by
      rw [aeval_rename]
      exact aevalIdentity_629 (ι.comp C) (fun t : T => ζ t) laurentSeries
    have e2 : ∀ s : P.support, aeval w (X (Sum.inr s) * rename Sum.inl (monomial (s : n →₀ ℕ) (1 : ℤ))) =
        ι (X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))) := by
      intro s
      rw [map_mul, aeval_X, aeval_rename, map_mul]
      congr 1
      rw [show w ∘ Sum.inl = (ι.comp C) ∘ ζ from rfl, aevalIdentity_629]
      simp [aeval_monomial]
    simp only [a, hxA, map_mul, map_sum, e1, e2]
  have hS := supportLeTotalDegree P hn hd
  have hab : Bounded (G^[3] b) a := by
    have hprodImpl := ((boundedDegree_2 T n g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ c fun l _ => hcb l).2
    have hpowImpl := (boundedDegree_2 T T (Finset.univ.card * g) 0 (∏ l, c l) 0).2.2.2.2.2.2.2.1 hprodImpl d
    have hAevalIdentity_4 := boundedDegreeRename_7 hpowImpl fun t : T => (Sum.inl t.1 : n ⊕ P.support)
    have htermImpl : ∀ s : P.support, Bounded (1 + d)
        (X (Sum.inr s) * rename Sum.inl (monomial (s : n →₀ ℕ) (1 : ℤ)) :
          MvPolynomial (n ⊕ P.support) ℤ) := by
      intro s
      have hm : Bounded d (monomial (s : n →₀ ℕ) (1 : ℤ)) :=
        ⟨by rw [totalDegree_monomial _ one_ne_zero]; exact (le_totalDegree s.2).trans hd,
          by simp [support_monomial, Nat.one_le_two_pow]⟩
      exact (boundedDegree_2 (n ⊕ P.support) n 1 d _ _).2.2.2.2.2.2.1
        ((boundedDegree_2 (n ⊕ P.support) n 1 1 0 0).2.2.1 _) (boundedDegreeRename_7 hm Sum.inl)
    have hsum := ((boundedDegree_2 (n ⊕ P.support) P.support (1 + d) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
      fun s _ => htermImpl s).1
    have hmul := (boundedDegree_2 (n ⊕ P.support) n _ _ _ _).2.2.2.2.2.2.1 hAevalIdentity_4 hsum
    refine boundedDegree_15 ?_ hmul
    simp only [Finset.card_univ]
    have h1 : Fintype.card n * g ≤ G^[1] b := hG.mulLeMax (i := 0) (hn.trans hgb) hgb
    have h2 : d * (Fintype.card n * g) ≤ G^[2] b := hG.mulLeMax (hG.up (i := 0) (by omega : d ≤ b) (by norm_num)) h1
    have h3 : Fintype.card P.support ≤ G^[1] b := hS.trans (hG.derivIdealSheafIterate_pow_le (i := 0) (by omega : d + 1 ≤ b) hgb)
    have h4 : 1 + d + Fintype.card P.support ≤ G^[2] b :=
      hG.add_memInProof (hG.up (i := 0) (by omega : 1 + d ≤ b) (by norm_num)) h3
    exact hG.add_memInProof h2 h4
  have hq : QuotOfSize (G^[3] b) w (ι xA) :=
    ⟨a, 1, hab, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp [haw]⟩
  have hx := (hL.2.1 MatrixMulApplyCondition (G^[3] b) (n ⊕ P.support)).1 w (ι xA) hw hq
  rw [← Function.iterate_succ_apply' G 3 b] at hx
  let c₀ : Empty → K' := fun i => i.elim
  have hcard : Fintype.card (P.support ⊕ T) ≤ G^[4] b := by
    rw [Fintype.card_sum]
    have hT : Fintype.card T ≤ G^[1] b :=
      ((Fintype.card_subtype_le _).trans (hn.trans hgb)).trans (hG.bLePow 1 b)
    exact hG.up (hG.add_memInProof (hS.trans (hG.derivIdealSheafIterate_pow_le (i := 0) (by omega : d + 1 ≤ b) hgb)) hT) (by norm_num)
  have hfam : MatrixMulApplyCondition.FamImpl (G^[4] b) y :=
    ⟨hcard, hcard, fun i => algOfSize (hNeInProof_9.trans (hG.powLeSize (by norm_num) le_rfl)) (algOfSize_3 y i)⟩
  have hFamEqHcard : MatrixMulApplyCondition.FamImpl (G^[4] b) c₀ := ⟨hcard, by simp, fun i => i.elim⟩
  have hint : IsIntegral (Algebra.adjoin (gen c₀) (Set.range y)) (ι xA) := by
    set ValuationSubringOverCondition := Algebra.adjoin (gen c₀) (Set.range y)
    let θ : MvPolynomial T ℤ →+* ValuationSubringOverCondition :=
      eval₂Hom (Int.castRingHom ValuationSubringOverCondition) fun t => ⟨y (Sum.inr t), Algebra.subset_adjoin ⟨_, rfl⟩⟩
    have hθ : ∀ p, ((θ p : ValuationSubringOverCondition) : K') = ι (C (aeval (fun t : T => ζ t) p)) := by
      intro p
      have e : (ValuationSubringOverCondition.val.toRingHom.comp θ) = (ι.comp C).comp (aeval fun t : T => ζ t).toRingHom :=
        MvPolynomial.ringHom_ext (fun r => by simp [θ]) fun t => by simp [θ, y]
      exact RingHom.congr_fun e p
    have hζ : ∀ l, IsIntegral ValuationSubringOverCondition ((θ (c l) : K') * ι (C (ζ l))) := by
      intro l
      have hNeInProof : θ (c l) ≠ 0 := fun h => hc0 l (C_injective P.support K (hι
        (show ι (C (aeval (fun t : T => ζ t) (c l))) = ι (C 0) by rw [← hθ, h]; simp)))
      have logHeightLeFinrank : ((optionEquivLeft ℤ T (R l)).map θ).eval₂ (algebraMap ValuationSubringOverCondition K') (ι (C (ζ l))) = 0 := by
        rw [Polynomial.eval₂_map]
        have e : (algebraMap ValuationSubringOverCondition K').comp θ = (ι.comp C).comp (aeval fun t : T => ζ t).toRingHom :=
          RingHom.ext hθ
        rw [e, show ι (C (ζ l)) = (ι.comp C) (ζ l) from rfl, ← Polynomial.hom_eval₂, ← aevalEqOptionEquivLeft_2,
          castAddInProof_7 l, map_zero]
      have h := (algebraMap ValuationSubringOverCondition K').isIntegralElem_leadingCoeff_mul _ _ logHeightLeFinrank
      rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero θ (p := optionEquivLeft ℤ T (R l)) hNeInProof] at h
      exact h
    have hℓ : ∀ l, IsIntegral ValuationSubringOverCondition ((∏ l', (θ (c l') : K')) * ι (C (ζ l))) := by
      intro l
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), mul_comm (θ (c l) : K'), mul_assoc]
      exact (IsIntegral.prod _ fun l' _ => isIntegral_algebraMap (R := ValuationSubringOverCondition) (x := θ (c l'))).mul (hζ l)
    have hxA' : ι xA = ∑ s : P.support, ι (X s) *
        ((∏ l, (θ (c l) : K')) ^ (d - (s : n →₀ ℕ).sum fun _ e => e) *
        ∏ l ∈ (s : n →₀ ℕ).support, ((∏ l', (θ (c l') : K')) * ι (C (ζ l))) ^ (s : n →₀ ℕ) l) := by
      have hAevalEqProd : ι (C (aeval (fun t : T => ζ t) laurentSeries)) = (∏ l, (θ (c l) : K')) ^ d := by
        simp only [hLz, map_pow, map_prod, hθ]
      rw [hxA, map_mul, hAevalEqProd, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, mul_left_comm]
      congr 1
      have hs : ((s : n →₀ ℕ).sum fun _ e => e) ≤ d := (le_totalDegree s.2).trans hd
      rw [Finset.prod_congr rfl fun l _ => mul_pow _ _ _, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← mul_assoc, ← pow_add]
      have hs' : d - ((s : n →₀ ℕ).sum fun _ e => e) +
          ∑ l ∈ (s : n →₀ ℕ).support, (s : n →₀ ℕ) l = d := by
        rw [show (∑ l ∈ (s : n →₀ ℕ).support, (s : n →₀ ℕ) l) = (s : n →₀ ℕ).sum fun _ e => e
          from rfl]
        omega
      rw [hs']
      congr 1
      simp [aeval_monomial, Finsupp.prod, map_prod]
    rw [hxA']
    refine IsIntegral.sum _ fun s _ => ?_
    refine (isIntegral_algebraMap (R := ValuationSubringOverCondition)
      (x := (⟨ι (X s), Algebra.subset_adjoin ⟨Sum.inl s, rfl⟩⟩ : ValuationSubringOverCondition))).mul ?_
    exact ((IsIntegral.prod _ fun l _ => isIntegral_algebraMap (R := ValuationSubringOverCondition) (x := θ (c l))).pow _).mul
      (IsIntegral.prod _ fun l _ => (hℓ l).pow _)
  obtain ⟨W₀, hSpec_4, -, hTrailingCoeff_3, hTrailingCoeff_4⟩ :=
    hL.2.2.2.2.2.2.2.2.2.2.1 MatrixMulApplyCondition (G^[4] b) Empty (P.support ⊕ T) c₀ y (ι xA) hFamEqHcard hfam hx hint
  have hbot : gen c₀ ≤ ⊥ := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, _⟩; exact i.elim)
  let ρ : gen c₀ →+* ℚ :=
    (IntermediateField.botEquiv ℚ K').toRingHom.comp (IntermediateField.inclusion hbot).toRingHom
  have hρ : ∀ r : gen c₀, (r : K') = algebraMap ℚ K' (ρ r) := by
    intro r
    have e := (IntermediateField.botEquiv ℚ K').symm_apply_apply (IntermediateField.inclusion hbot r)
    rw [IntermediateField.botEquiv_symm] at e
    have e' := congrArg (fun z : (⊥ : IntermediateField ℚ K') => (z : K')) e
    simpa [ρ] using e'.symm
  refine ⟨W₀.map (MvPolynomial.map ρ), laurentSeries, hSpec_4.map _, fun k => ?_, hAevalDistinct_29, ?_⟩
  · have hmapImpl : (MvPolynomial.map ρ : MvPolynomial (P.support ⊕ T) (gen c₀) →+* _) =
        eval₂Hom (C.comp ρ) X := MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
    rw [Polynomial.coeff_map, hmapImpl]
    have h5 : G (G^[4] b) = G^[5] b := (Function.iterate_succ_apply' G 4 b).symm
    exact (evalLeTotalDegree_2 (C.comp ρ) (fun r => by simp) X (fun i => by simp) _).trans
      (h5 ▸ (hTrailingCoeff_3 k).1)
  · apply hι
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    convert hTrailingCoeff_4 using 2
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · simp only [RingHom.comp_apply, MvPolynomial.map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_C]
      rw [IntermediateField.algebraMap_apply, hρ r]
      exact RingHom.congr_fun (RingHom.ext_rat ((ι.comp C).comp (algebraMap ℚ K)) (algebraMap ℚ K')) (ρ r)
    · cases i <;> simp [y, MatrixMulApplyCondition]

theorem aevalNeZero_32 {G : ℕ → ℕ} (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) {E K n : Type} [Field E] [CharZero E]
    [Field K] [Algebra E K] [Fintype n] (ζ : n → K) (T : Finset n) {g d : ℕ} (hn : Fintype.card n ≤ g)
    (hind : AlgebraicIndependent E fun t : T => ζ t) (hsize : ∀ l, AlgOfSize g (fun t : T => ζ t) (ζ l))
    (P : MvPolynomial n E) (hd : P.totalDegree ≤ d) (hP : aeval ζ P ≠ 0) :
    ∃ H : MvPolynomial T E, H ≠ 0 ∧ H.totalDegree ≤ G^[20] (g + d + 1) ∧
      ∀ (L : Type) [Field L] [Algebra E L] (y : n → L), MvPolynomialAevalCondition_3 E ζ y →
        aeval (fun t : T => y t) H ≠ 0 → aeval y P ≠ 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨W, L, hW, hNatDegreeIdentity, hL0Impl, hWx⟩ := monicNeEval hG hL ζ T hn hind hsize P hd
  let φ : MvPolynomial (P.support ⊕ T) ℚ →+* MvPolynomial T E :=
    eval₂Hom ((C : E →+* MvPolynomial T E).comp (algebraMap ℚ E)) (Sum.elim (fun s => C (P.coeff s)) X)
  let L₁ : MvPolynomial T E := MvPolynomial.map (algebraMap ℤ E) L
  have hL₁ : aeval (fun t : T => ζ t) L₁ = aeval (fun t : T => ζ t) L := aeval_map_algebraMap E _ L
  refine ⟨(W.map φ).trailingCoeff, mt Polynomial.trailingCoeff_eq_zero.1 (hW.map φ).ne_zero, ?_, ?_⟩
  · rw [Polynomial.trailingCoeff, Polynomial.coeff_map]
    refine (evalLeTotalDegree_2 _ (fun r => by simp) _ (by rintro (_ | _) <;> simp) _).trans ?_
    exact (hNatDegreeIdentity _).trans (hG.powLeSize (by norm_num) le_rfl)
  · intro L' _ _ y hy hH
    refine aevalNeZero_55 ζ T P L₁ (W.map φ) ?_ (by rw [hL₁]; exact mul_ne_zero hL0Impl hP) L' y hy hH
    let ev : MvPolynomial P.support K →+* K := (aeval fun s : P.support => algebraMap E K (P.coeff s)).toRingHom
    have logHeightLeFinrank := congrArg ev hWx
    rw [map_zero, Polynomial.hom_eval₂] at logHeightLeFinrank
    have hcomp : ev.comp (eval₂Hom ((C : K →+* MvPolynomial P.support K).comp (algebraMap ℚ K))
        (Sum.elim X fun t : T => C (ζ t))) = (aeval fun t : T => ζ t).toRingHom.comp φ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [ev, φ]
      · cases i <;> simp [ev, φ]
    have hvalImpl : ev (C (aeval (fun t : T => ζ t) L) *
        ∑ s : P.support, X s * C (aeval ζ (monomial (s : n →₀ ℕ) (1 : E)))) =
          aeval (fun t : T => ζ t) L₁ * aeval ζ P := by
      simp only [ev, hL₁, map_mul, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_X]
      congr 1
      conv_rhs => rw [P.as_sum, map_sum, ← Finset.sum_coe_sort P.support]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [aeval_monomial, mul_comm]
    rw [Polynomial.eval₂_map, ← hcomp, ← hvalImpl]
    exact logHeightLeFinrank

end Corollaries.LogCotangent.GConditionCondition_2
