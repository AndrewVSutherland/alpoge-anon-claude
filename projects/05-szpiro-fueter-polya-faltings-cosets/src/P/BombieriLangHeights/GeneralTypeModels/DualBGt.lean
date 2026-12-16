module

public import P.BombieriLangHeights.GeneralTypeModels.BigDivisorial

@[expose] public section

noncomputable section

namespace Arithmetic.V.SchemeSetting

open MvPolynomial Arithmetic.V.EffectiveForm

private theorem boundedDegree_18 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P)
    (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem algOfSize_6 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, h0⟩ := h
  exact ⟨H, hH, boundedDegree_18 hb hg, h0⟩

private theorem quotOfSize_27 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : QuotOfSize g w x) (hg : g ≤ g') : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, h0, h1⟩ := h
  exact ⟨a, b, boundedDegree_18 ha hg, boundedDegree_18 hb hg, h0, h1⟩

private theorem algOfSize_3 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    AlgOfSize 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

private theorem isAlgebraicIntermediateField {τ K : Type} [Field K] [CharZero K] {e : ℕ} {y : τ → K}
    {x : K} (hy : AlgebraicIndependent ℚ y) (h : AlgOfSize e y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  by_contra hx
  have hind : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    (hy.option_iff_transcendental x).mpr hx
  have hZImpl : AlgebraicIndependent ℤ fun o : Option τ => o.elim x y :=
    hind.restrictScalars (K := ℚ) (algebraMap ℤ ℚ).injective_int
  obtain ⟨H, hH, -, h0⟩ := h
  exact hH (hZImpl (h0.trans (map_zero _).symm))

private theorem eval₂_mem {σ K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (v : σ → K) (hvImpl : ∀ i, v i ∈ L) (q : MvPolynomial σ ℤ) :
    eval₂Hom (Int.castRingHom K) v q ∈ L := by
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (hvImpl i)

private theorem prodIdentity_12 {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ) (p : SearchProcedure) :
    SearchProcedure.val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + SearchProcedure.val x p := by
  simp [SearchProcedure.val]

private theorem searchProcedureIdentity_2 {R : Type} [CommRing R] (x : ℕ → R) (p q : SearchProcedure) :
    SearchProcedure.val x (p ++ q) = SearchProcedure.val x p + SearchProcedure.val x q := by
  simp [SearchProcedure.val]

private theorem mvPolynomialEqSum_6 {R α : Type} [CommRing R] (x : ℕ → R) (l : List α) (f : α → SearchProcedure) :
    SearchProcedure.val x (l.flatMap f) = (l.map fun a => SearchProcedure.val x (f a)).sum := by
  induction l with
  | nil => simp [SearchProcedure.val]
  | cons a l ih => rw [List.flatMap_cons, searchProcedureIdentity_2, ih, List.map_cons, List.sum_cons]

private theorem searchProcedureIdentity {R : Type} [CommRing R] (x : ℕ → R) (N k : ℕ) (p : SearchProcedure)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, i < N) :
    SearchProcedure.val x (p.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate k N)) =
      SearchProcedure.val x p * x N ^ k := by
  induction p with
  | nil => simp [SearchProcedure.val]
  | cons m p ih =>
    rw [List.map_cons, prodIdentity_12, prodIdentity_12, ih fun m' hm' => hp m' (List.mem_cons_of_mem _ hm'),
      add_mul]
    have hf : m.2.filter (· < N) = m.2 :=
      List.filter_eq_self.2 fun i hi => by simpa using hp m (List.mem_cons_self ..) i hi
    simp only [hf, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    ring

private theorem searchProcedureEqZipIdx {R : Type} [CommRing R] (x : ℕ → R) (N : ℕ) (w : List SearchProcedure)
    (hw : ∀ p ∈ w, ∀ m ∈ p, ∀ i ∈ m.2, i < N) :
    SearchProcedure.val x (SearchProcedure.orderEqLeadingCoeff N w) =
      x N ^ w.length + (w.zipIdx.map fun c => SearchProcedure.val x c.1 * x N ^ c.2).sum := by
  rw [SearchProcedure.orderEqLeadingCoeff, prodIdentity_12, mvPolynomialEqSum_6]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, List.map_replicate, List.prod_replicate]
  congr 2
  refine List.map_congr_left fun c hc => ?_
  exact searchProcedureIdentity x N c.2 c.1 (hw c.1 (List.fst_mem_of_mem_zipIdx hc))

private theorem rangeIdentity_244 {M : Type} [AddCommMonoid M] (r : ℕ → SearchProcedure) (F : SearchProcedure → ℕ → M)
    (d : ℕ) : ((((List.range d).map r).zipIdx).map fun c => F c.1 c.2).sum =
      ∑ k ∈ Finset.range d, F (r k) k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

private theorem renameEqSupport_4 {σ τ : Type} (f : σ → τ) (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) :
    ∑ m ∈ (rename f p).support, ((rename f p).coeff m).natAbs =
      ∑ m ∈ p.support, (p.coeff m).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have hupImpl : ∀ m c, c ≤ G^[m] c := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih =>
      intro c
      rw [Function.iterate_succ_apply']
      exact (ih c).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 _) |>.trans' (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hupImpl k b)

theorem dualBGt : DualConditionLiftCondition_6 := by
  intro dual bGt h G G' hL hsize hS hmonic xEmb hcompleteHcomp_2 g K ι _ _ _ a n Y w hcard hY hw htop
  classical
  obtain ⟨hG, hGG'⟩ := hL
  let c : Empty → K := fun k => k.elim
  let e : Fin (a + n) ≃ Fin a ⊕ Fin n := finSumFinEquiv.symm
  let T : Fin (a + n) → K := Y ∘ e
  have hT : AlgebraicIndependent ℚ T := hY.comp e e.injective
  have hTY : Set.range T = Set.range Y := e.surjective.range_comp Y
  let w' : (Fin a ⊕ Fin n) ⊕ ι → K := Sum.elim Y w
  have hmem : ∀ z : K, z ∈ gen w' := fun z => by
    change z ∈ gen (Sum.elim Y w)
    rw [htop]
    exact IntermediateField.mem_top
  have hAlgOfSizeEqBy_37 : ∀ l, AlgOfSize g Y (w' l) := by
    rintro (j | l)
    · exact algOfSize_6 (algOfSize_3 Y j) (by rcases j with j | j <;> (have := j.pos; omega))
    · exact hw l
  have halg : ∀ z : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) z := by
    intro z
    have hz := hmem z
    rw [hTY]
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact isAlgebraicIntermediateField hY (hAlgOfSizeEqBy_37 l)
    | algebraMap q =>
      exact isAlgebraic_algebraMap (R := Algebra.adjoin ℚ (Set.range Y))
        (⟨algebraMap ℚ K q, Subalgebra.algebraMap_mem _ q⟩ : Algebra.adjoin ℚ (Set.range Y))
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact IsAlgebraic.inv_iff.mpr hx
    | mul x y _ _ hx hy => exact hx.mul hy
  have hIsTranscendenceBasisEqBy_6 : IsTranscendenceBasis ℚ T := by
    rw [hT.isTranscendenceBasis_iff_isAlgebraic]
    exact ⟨halg⟩
  have hbot : gen c = ⊥ := by
    change IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : Algebra.IsIntegral ℚ (gen c) := by rw [hbot]; infer_instance
  have hbasis : IsTranscendenceBasis (gen c) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (gen c)).1 hIsTranscendenceBasisEqBy_6
  obtain ⟨D, isLeftInProof_7, hSpanGtWithLp⟩ := dual K (gen c) (a + n) T hbasis
  have hfg : (⊤ : IntermediateField (gen c) K).FG := by
    refine ⟨(Set.finite_range w').toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro z _
    have h1 : IntermediateField.adjoin ℚ (Set.range w') ≤
        (IntermediateField.adjoin (gen c) (Set.range w')).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin (gen c) (Set.range w'))
    exact h1 (hmem z)
  let submoduleExpIdentity_4 : Arithmetic.V.FieldCharZeroCharZeroContractionData :=
    { K := K
      κ := gen c
      contractionInProof := ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
      fg := hfg
      s := a + n
      T := T
      basis := hbasis
      D := D
      vertical := isLeftInProof_7
      dual := hSpanGtWithLp }
  have hAevalIdentity_14 : Field.SizedImpl (3 * g + 1) submoduleExpIdentity_4 Y c w' := by
    refine ⟨hY, rfl, ?_, ?_, fun k => k.elim, fun l => algOfSize_6 (hAlgOfSizeEqBy_37 l) (by omega),
      fun i => algOfSize_6 (algOfSize_3 Y (e i)) (by omega)⟩
    · change IntermediateField.adjoin ℚ (Set.range (Sum.elim c w')) = ⊤
      rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
      exact htop
    · change Fintype.card (Fin a ⊕ Fin n) + Fintype.card Empty +
        Fintype.card ((Fin a ⊕ Fin n) ⊕ ι) + (a + n) ≤ 3 * g + 1
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
      omega
  obtain ⟨ϑ, W, hValuePos_4, hsizeInProof_2, maximalIdealValuation_2, oneLeExpExp, -, -, hrep⟩ := hmonic (3 * g + 1) submoduleExpIdentity_4 _ _ _ Y c w' hAevalIdentity_14
  let x : ℕ → K := fun k => if hk : k < a + n then T ⟨k, hk⟩ else if k = a + n then ϑ else 0
  have hxTImpl : ∀ i : Fin (a + n), x i = T i := fun i => by simp [x, i.isLt]
  have hxNImpl : x (a + n) = ϑ := by simp [x]
  let φ : Empty ⊕ Fin (a + n) → ℕ := Sum.elim (fun k => k.elim) fun i => (i : ℕ)
  have hφ : Function.Injective φ := by
    rintro (k | i) (k' | i') hii
    · exact k.elim
    · exact k.elim
    · exact k'.elim
    · exact congrArg Sum.inr (Fin.ext hii)
  have hxφ : x ∘ φ = Sum.elim c T := by
    funext k
    rcases k with k | i
    · exact k.elim
    · exact hxTImpl i
  have hBGtIdentity_13 := fun k => (bGt [] []).2.2.2.2.2.2 (rename φ (W.coeff k))
  choose r hr using hBGtIdentity_13
  let analyticAtEqDet : List SearchProcedure := (List.range W.natDegree).map r
  have hVarsSubsetUniv : ∀ p ∈ analyticAtEqDet, ∀ m ∈ p, ∀ i ∈ m.2, i < a + n := by
    intro p hp m hm i hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    have hsupp := (hr k).2.2 m hm
    have hvImpl : i ∈ (rename φ (W.coeff k)).vars := by
      rw [mem_vars_iff_mem_support]
      exact ⟨_, hsupp, by rw [Multiset.toFinsupp_support]; simpa using hi⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename φ _ hvImpl)
    rcases v with v | v
    · exact v.elim
    · exact v.isLt
  have hvalImpl : ∀ k, SearchProcedure.val x (r k) = derivationInProof_2 c T (W.coeff k) := by
    intro k
    rw [(bGt (r k) []).2.2.2.2.2.1 K x, (hr k).1, aeval_rename, hxφ]
    rfl
  have hW : (SearchProcedure.orderEqLeadingCoeff (a + n) analyticAtEqDet).val x = 0 := by
    rw [searchProcedureEqZipIdx x (a + n) analyticAtEqDet hVarsSubsetUniv, rangeIdentity_244 r (fun p k => SearchProcedure.val x p * x (a + n) ^ k)]
    simp only [analyticAtEqDet, List.length_map, List.length_range, hvalImpl, hxNImpl]
    have h1 : evalDerivation c T ϑ W = 0 := oneLeExpExp
    rw [evalDerivation, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, maximalIdealValuation_2.coeff_natDegree,
      map_one, one_mul] at h1
    rw [← h1, add_comm]
  have hind : AlgebraicIndependent ℚ fun i : Fin (a + n) => x i := by
    have : (fun i : Fin (a + n) => x i) = T := funext hxTImpl
    rw [this]
    exact hT
  let L : IntermediateField ℚ K := gen fun i : Fin (a + n + 1) => x i
  have hAddOrderOfEqN : ∀ i, T i ∈ L := fun i => by
    have h1 := IntermediateField.subset_adjoin ℚ (Set.range fun i : Fin (a + n + 1) => x i)
      ⟨Fin.castSucc i, rfl⟩
    simpa [hxTImpl] using h1
  have hLogEqMulNonneg_6 : ϑ ∈ L := by
    have h1 := IntermediateField.subset_adjoin ℚ (Set.range fun i : Fin (a + n + 1) => x i)
      ⟨Fin.last _, rfl⟩
    simpa [hxNImpl] using h1
  have hElimEqBy_9 : ∀ k, Sum.elim c T k ∈ L := by
    rintro (k | i)
    · exact k.elim
    · exact hAddOrderOfEqN i
  have hRenameInl : ∀ p : Polynomial (MvPolynomial (Empty ⊕ Fin (a + n)) ℤ), evalDerivation c T ϑ p ∈ L := by
    intro p
    rw [evalDerivation, Polynomial.eval₂_eq_sum_range]
    exact sum_mem fun k _ => mul_mem (eval₂_mem L _ hElimEqBy_9 _) (pow_mem hLogEqMulNonneg_6 _)
  have hgen : (gen fun i : Fin (a + n + 1) => x i) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    refine IntermediateField.adjoin_le_iff.mpr ?_ (hmem z)
    rintro _ ⟨j | l, rfl⟩
    · change Y j ∈ L
      have := hAddOrderOfEqN (e.symm j)
      simpa [T] using this
    · obtain ⟨q, p, -, -, hq0Impl, hqe⟩ := hrep (3 * g + 1) le_rfl (w l)
        (algOfSize_6 (hw l) (by omega))
      have hwl : w l = evalDerivation c T ϑ p / derivationInProof_2 c T q :=
        eq_div_of_mul_eq hq0Impl (by rw [mul_comm]; exact hqe)
      change w l ∈ L
      rw [hwl]
      exact div_mem (hRenameInl p) (eval₂_mem L _ hElimEqBy_9 q)
  have hNatDegreeIdentity : W.natDegree ≤ G (3 * g + 1) := hsizeInProof_2.1
  have hEncodableEqBy : Encodable.encode (a, n, analyticAtEqDet) ≤ G (g + G (3 * g + 1)) := by
    refine xEmb _ a n analyticAtEqDet ?_ ?_
    · simp only [analyticAtEqDet, List.length_map, List.length_range]
      omega
    · intro p hp
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
      refine ⟨?_, fun m hm => ⟨?_, fun i hi => ?_⟩⟩
      · rw [(hr k).2.1, renameEqSupport_4 φ hφ]
        exact (hsizeInProof_2.2 k).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      · have hsupp := (hr k).2.2 m hm
        have h1 := le_totalDegree hsupp
        have h2 := (totalDegree_rename_le φ (W.coeff k)).trans (hsizeInProof_2.2 k).1
        have h3 : (Multiset.toFinsupp (m.2 : Multiset ℕ)).sum (fun _ e => e) = m.2.length := by
          exact (Multiset.toFinsupp_sum_eq _).trans (by simp)
        omega
      · have := hVarsSubsetUniv _ hp m hm i hi
        omega
  set i₀ := Encodable.encode (a, n, analyticAtEqDet) with hi₀
  have hFindEqBy_2 : Nat.find (h i₀) ≤ G i₀ := by
    refine le_trans ?_ (hsize i₀)
    exact Finset.single_le_sum (f := fun i => Nat.find (h i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_self i₀))
  have hspec : decodeSearchProcedure i₀ (Nat.find (h i₀)) = true := Nat.find_spec (h i₀)
  generalize Nat.find (h i₀) = cn at hspec hFindEqBy_2
  simp only [decodeSearchProcedure, hi₀, Encodable.encodek, Option.all_some] at hspec
  obtain ⟨cl, hclImpl, hAevalDistinct_9⟩ := (Option.any_eq_true _ _).1 hspec
  have hcl' : Encodable.encode cl = cn := Encodable.mem_decode₂.1 (Option.mem_def.2 hclImpl)
  have key := hcompleteHcomp_2 a n analyticAtEqDet cl hAevalDistinct_9 K x hind hW hgen
  have hxa : (fun i : Fin a => x i) = Y ∘ Sum.inl := by
    funext i
    have h1 : ((i : ℕ)) < a + n := by omega
    have h2 : (⟨i, h1⟩ : Fin (a + n)) = Fin.castAdd n i := rfl
    simp only [x, h1, dite_true, T, Function.comp_apply, e, h2, finSumFinEquiv_symm_apply_castAdd]
  rw [hxa] at key
  obtain ⟨J, hJImpl, A, hcomp, hA⟩ := key
  have hupImpl : ∀ m b, b ≤ G^[m] b := fun m b => by
    simpa using powBoundInProof_6 hG (Nat.zero_le m) b
  have hMulLeAdd_2 : ∀ b, 3 * b + 1 ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 3 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
    exact (h2.trans h1).trans (hG.2 b)
  set g₂ := g + G (3 * g + 1) with hg₂
  have hPowEqBy_373 : g₂ ≤ G^[3] g := by
    have h1 : G (3 * g + 1) ≤ G (G g) := hG.1 (hMulLeAdd_2 g)
    have h2 : g ≤ G (G g) := hupImpl 2 g
    have h3 := hMulLeAdd_2 (G (G g))
    change g + G (3 * g + 1) ≤ G (G (G g))
    omega
  set B := G (G (G g₂)) with hB
  have hCardinalIdentity : ∀ z, z ≤ G B → z ≤ G' g := by
    intro z hz
    have h1 : G B ≤ G^[4] (G^[3] g) := (hG.1.iterate 4) hPowEqBy_373
    have h2 : G^[4] (G^[3] g) ≤ G^[99] g := by
      rw [← Function.iterate_add_apply]
      exact powBoundInProof_6 hG (by norm_num) g
    exact hz.trans (h1.trans (h2.trans (hGG' g)))
  have hCBound_2 : G (Encodable.encode cl) ≤ B := by
    rw [hcl']
    exact hG.1 (hFindEqBy_2.trans (hG.1 hEncodableEqBy))
  have hbasisApply : ∀ z, z ≤ B → z ≤ G' g := fun z hz => hCardinalIdentity z (hz.trans (hupImpl 1 B))
  have hAddEqBy_208 : G (3 * g + 1) ≤ B := by
    have h1 : G (3 * g + 1) ≤ g₂ := by omega
    exact h1.trans (hupImpl 3 g₂)
  let E : FieldCharZeroCharZeroQuotData := ⟨K, Fin a ⊕ Fin n, Y, hY⟩
  have hxB : ∀ i : Fin (a + n + 1), AlgOfSize B Y (x i) := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rw [Fin.val_castSucc, hxTImpl]
      exact algOfSize_6 (algOfSize_3 Y (e i)) (by have := hMulLeAdd_2 (3 * g + 1); omega)
    · rw [Fin.val_last, hxNImpl]
      exact algOfSize_6 hValuePos_4 hAddEqBy_208
  refine ⟨J, hJImpl.trans (hbasisApply _ hCBound_2), A, hcomp, fun j => ⟨hbasisApply _ ((hA j).1.trans hCBound_2),
    fun i => ?_, fun i => boundedDegree_18 ((hA j).2.2.1 i) (hbasisApply _ hCBound_2),
    boundedDegree_18 (hA j).2.2.2 (hbasisApply _ hCBound_2)⟩⟩
  have hq : QuotOfSize B (fun i : Fin (a + n + 1) => x i) ((A j).x i) :=
    quotOfSize_27 ((hA j).2.1 i) hCBound_2
  exact algOfSize_6 ((hS.2.1 E B (Fin (a + n + 1))).1 (fun i => x i) _ hxB hq) (hCardinalIdentity _ le_rfl)

end Arithmetic.V.SchemeSetting
