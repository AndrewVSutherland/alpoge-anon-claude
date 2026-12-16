import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.TacticMacroTactic3

set_option linter.unusedSectionVars false

namespace ComputableAlgebraicNumbers

open ComputableAlgebraicNumbers.K MvPolynomial

variable [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] {R : Type} [CommRing R] [Algebra R AlgebraicNumbers] [AlgebraicNumbersSurjSurjectiveClass R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {σ : Type} [Fintype σ] {S : A → Finset (MvPolynomial σ R)}
  {t : σ → A → ∀ i, (ι → Ω i) → Ω i}

section
omit [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass]

variable (σ) in
noncomputable def finsuppEquivFunOnFinite_18 (l : List ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => l.count (Fintype.equivFin σ k).1

theorem countIdentity_7 (l : List ℕ) (k : σ) : finsuppEquivFunOnFinite_18 σ l k = l.count (Fintype.equivFin σ k).1 := rfl

end

omit [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] [Algebra R AlgebraicNumbers] [AlgebraicNumbersSurjSurjectiveClass R] [Primcodable AlgebraicNumbers] in
theorem inrGtIdentity_3 (k : σ) : inrGt_3 R σ (Fintype.equivFin σ k) = X k := by simp [inrGt_3]

omit [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] [Algebra R AlgebraicNumbers] [AlgebraicNumbersSurjSurjectiveClass R] [Primcodable AlgebraicNumbers] in
theorem inrGtEqMonomial_2 (l : List ℕ) : (l.map (inrGt_3 R σ)).prod = monomial (finsuppEquivFunOnFinite_18 σ l) 1 := by
  induction l with
  | nil => rw [show finsuppEquivFunOnFinite_18 σ [] = 0 from Finsupp.ext fun _ => rfl]; rfl
  | cons n l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : n < Fintype.card σ
    · obtain ⟨k, rfl⟩ : ∃ k, (Fintype.equivFin σ k).1 = n :=
        ⟨(Fintype.equivFin σ).symm ⟨n, h⟩, by simp⟩
      rw [inrGtIdentity_3, X, monomial_mul_monomial, one_mul]
      congr 2
      ext j
      classical
      simp [countIdentity_7, List.count_cons, Finsupp.single_apply, Fin.val_inj, add_comm]
    · rw [inrGt_3, dif_neg h, one_mul]
      congr 2
      ext j
      rw [countIdentity_7, countIdentity_7, List.count_cons_of_ne]
      rintro rfl
      exact h (Fin.isLt _)

omit [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] in
theorem monomialIdentity_61 (m : idealInProof_3) :
    mNePolynomial R σ m = (m.map fun t => monomial (finsuppEquivFunOnFinite_18 σ t.1) (supportEqUpdate t.2 : R)).sum := by
  simp only [mNePolynomial, inrGtEqMonomial_2, C_mul_monomial, mul_one]

omit [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] in
theorem computableGtCount {l : A → List ℕ} (hl : Computable l) (n : ℕ) :
    Computable fun a => (l a).count n :=
  (affineHeightIdeal.computableGt_3 (affineHeightIdeal.computableGtFilter hl (h := fun _ b => decide (b = n))
    (affineHeightIdeal.computablePredIdentity Computable.snd (Computable.const n)).decide)).of_eq fun a => by
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    congr 2

omit [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] in
theorem computableGtSum_7 {f : σ → A → ℕ} (h : ∀ k, Computable (f k)) : Computable fun a => ∑ k, f k a := by
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => exact Computable.const 0
  | insert k s hk ih => exact (affineHeightIdeal.add (h k) ih).of_eq fun a => by rw [Finset.sum_insert hk]

attribute [local irreducible] matrixInProof_24 IsHomogeneousCondition

section
variable {R' : Type} [CommRing R'] [Algebra R' AlgebraicNumbers] [AlgebraicNumbersSurjSurjectiveClass R'] {f : ∀ i, R' →+* Ω i}

theorem evalGt_45 (hf : matrixInProof_24 e fun (n : ℕ) i (_ : ι → Ω i) => f i (supportEqUpdate n)) {m : A → idealInProof_3}
    (hm : Computable m) (ht : ∀ k, matrixInProof_24 e (t k)) :
    matrixInProof_24 e fun a i x => eval₂ (f i) (fun k => t k a i x) (mNePolynomial R' σ (m a)) :=
  (matrixInProof_24.instRangeSum (F := fun y : A × List ℕ × ℕ => fun i x => f i (supportEqUpdate y.2.2) *
      ∏ k, t k y.1 i x ^ y.2.1.count (Fintype.equivFin σ k).1)
    ((hf.comp (affineHeightIdeal.snd .snd)).mul (.matrixGtProd fun k => ((ht k).comp .fst).pow
      (computableGtCount (affineHeightIdeal.computableGt .snd) _))) hm).of_eqImpl fun a i x => by
    rw [monomialIdentity_61, ← coe_eval₂Hom, map_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    simp [eval₂_monomial, Finsupp.prod_fintype, countIdentity_7]

theorem evalEqZero_138 (hf : matrixInProof_24 e fun (n : ℕ) i (_ : ι → Ω i) => f i (supportEqUpdate n))
    {S : A → Finset (MvPolynomial σ R')} (h : CoeffSupportCondition S) (ht : ∀ k, matrixInProof_24 e (t k)) :
    IsHomogeneousCondition e fun a i x => ∀ m ∈ S a, eval₂ (f i) (fun k => t k a i x) m = 0 := by
  obtain ⟨L, hL, k⟩ := h
  have h0 := evalGt_45 (t := fun k (y : A × idealInProof_3) => t k y.1) (m := fun y => y.2) hf .snd
    fun k => (ht k).comp (g := fun y : A × idealInProof_3 => y.1) .fst
  have h1 := (h0.eq matrixInProof_24.aevalIff).foldrAndMem hL
  exact h1.congr fun a i x => by simp [k, aMembership_13]

theorem inrReindexGt {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
    (hf : matrixInProof_24 e fun (n : ℕ) i (_ : ι ⊕ J → Ω i) => f i (supportEqUpdate n))
    {S : A → Finset (MvPolynomial (Σ j, d j) R')} {t : A → ∀ i, (ι → Ω i) → ∀ j, d j → Ω i}
    (h : CoeffSupportCondition S) (ht : ∀ j k, matrixInProof_24 e fun a i x => t a i x j k) :
    IsHomogeneousCondition e fun a i x => EvalCondition_2 (f i) (S a) (t a i x) := by
  have h0 := evalEqZero_138 hf h fun y : Σ j, d j =>
    (matrixInProof_24.existsArithmeticAbelianHeights (Sum.inr y.1)).mul ((ht y.1 y.2).reindexImpl Sum.inl)
  exact IsHomogeneousCondition.all (P := fun a i x (c : J → Ω i) =>
    ∀ m ∈ S a, eval₂ (f i) (fun y => c y.1 * t a i x y.1 y.2) m = 0) h0

end

theorem matrixInProof_847 : matrixInProof_24 e fun (n : ℕ) i (_ : ι → Ω i) => e i (supportEqUpdate n) := .coeffEqSupport AlgebraicNumbersSurjSurjectiveClass.comp

theorem algebraMapGt_31 {e : ∀ i, AlgebraicNumbers →+* Ω i} :
    matrixInProof_24 e fun (n : ℕ) i (_ : ι → Ω i) => ((e i).comp (algebraMap R AlgebraicNumbers)) (supportEqUpdate n) :=
  matrixInProof_24.coeffEqSupport (c := fun n => algebraMap R AlgebraicNumbers (supportEqUpdate n)) AlgebraicNumbersSurjSurjectiveClass.comp

theorem getDGt {σ : Type} {t : σ → A → ∀ i, (ι → Ω i) → Ω i} (ht : ∀ k, matrixInProof_24 e (t k)) (l : List σ)
    {n : A → ℕ} (hn : Computable n) :
    matrixInProof_24 e fun a i x => (l.map fun k => t k a i x).getD (n a) 0 := by
  induction l generalizing n with
  | nil => exact matrixInProof_24.aevalIff.of_eqImpl fun _ _ _ => by simp
  | cons k l ih =>
    refine (matrixInProof_24.computableGt_2 (affineHeightIdeal.computablePredIdentity hn (.const 0)) (ht k) (ih (affineHeightIdeal.intermediateFieldGt hn (.const 1)))).of_eqImpl fun a i x => ?_
    cases n a <;> simp

theorem surjectiveInProof_48 : Function.Surjective (mNePolynomial R σ) := fun p => by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n, rfl⟩ := AlgebraicNumbersSurjSurjectiveClass.surj a
    exact ⟨[([], n)], by simp [mNePolynomial]⟩
  | add p q h k =>
    obtain ⟨m, rfl⟩ := h
    obtain ⟨m', rfl⟩ := k
    exact ⟨m ++ m', by simp [mNePolynomial]⟩
  | mul_X p k h =>
    obtain ⟨m, rfl⟩ := h
    refine ⟨m.map fun t => ((Fintype.equivFin σ k).1 :: t.1, t.2), ?_⟩
    rw [mNePolynomial, mNePolynomial, ← List.sum_map_mul_right, List.map_map]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    simp only [Function.comp_apply, List.map_cons, List.prod_cons, inrGtIdentity_3]
    ring

theorem surjectiveInProof_25 : Function.Surjective (aMembership_13 R σ) := fun S => by
  obtain ⟨L, hL⟩ := (surjectiveInProof_48 (R := R) (σ := σ)).list_map S.toList
  exact ⟨L, by ext; simp [aMembership_13, hL]⟩

theorem totalDegreeLeSum (m : idealInProof_3) : (mNePolynomial R σ m).totalDegree ≤ (m.map fun t => t.1.length).sum := by
  have := (algebraMap R AlgebraicNumbers).domain_nontrivial
  have h : ∀ l : List ℕ, (l.map (inrGt_3 R σ)).prod.totalDegree ≤ l.length := fun l => by
    induction l with
    | nil => simp
    | cons n l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
      unfold inrGt_3
      split_ifs <;> simp
  induction m with
  | nil => simp [mNePolynomial]
  | cons s m ih =>
    rw [mNePolynomial, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    refine (totalDegree_add _ _).trans (max_le (le_add_right ((totalDegree_mul _ _).trans ?_))
      (le_add_left ih))
    rw [totalDegree_C, zero_add]
    exact h _

theorem CoeffSupportCondition.idImpl : CoeffSupportCondition (aMembership_13 R σ) := ⟨_, Computable.id, fun _ => rfl⟩

theorem CoeffSupportCondition.const (S : Finset (MvPolynomial σ R)) : CoeffSupportCondition fun _ : A => S :=
  let ⟨L, h⟩ := surjectiveInProof_25 S
  ⟨_, Computable.const L, fun _ => h.symm⟩

theorem CoeffSupportCondition.comp (h : CoeffSupportCondition S) {g : B → A} (hg : Computable g) : CoeffSupportCondition fun b => S (g b) :=
  let ⟨_, hL, k⟩ := h
  ⟨_, hL.comp hg, fun _ => k _⟩

theorem matrixInProof_24.mNePolynomial {m : A → idealInProof_3} (hm : Computable m) (ht : ∀ k, matrixInProof_24 e (t k)) :
    matrixInProof_24 e fun a i x => eval₂ (e i) (fun k => t k a i x) (ComputableAlgebraicNumbers.mNePolynomial R σ (m a)) :=
  evalGt_45 matrixInProof_847 hm ht

theorem matrixInProof_24.evalGt_2 {m : A → idealInProof_3} (hm : Computable m) (ht : ∀ k, matrixInProof_24 e (t k)) (j : σ) :
    matrixInProof_24 e fun a i x => eval₂ (e i) (fun k => t k a i x) (MvPolynomial.pderiv j (ComputableAlgebraicNumbers.mNePolynomial R σ (m a))) := by
  classical
  refine (matrixInProof_24.instRangeSum (F := fun y : A × List ℕ × ℕ => fun i x => e i (supportEqUpdate y.2.2) *
      (y.2.1.count (Fintype.equivFin σ j).1 : ℕ) *
      ∏ k, t k y.1 i x ^ (y.2.1.count (Fintype.equivFin σ k).1 - Finsupp.single j 1 k))
    (((matrixInProof_847.comp (affineHeightIdeal.snd .snd)).mul (.contDiffAtEqFderiv_2 (computableGtCount (affineHeightIdeal.computableGt .snd) _))).mul
      (.matrixGtProd fun k => ((ht k).comp .fst).pow
      (affineHeightIdeal.intermediateFieldGt (computableGtCount (affineHeightIdeal.computableGt .snd) _) (.const _)))) hm).of_eqImpl fun a i x => ?_
  rw [monomialIdentity_61, map_list_sum, ← coe_eval₂Hom, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun s _ => ?_)
  simp [pderiv_monomial, eval₂_monomial, Finsupp.prod_fintype, countIdentity_7]

theorem matrixInProof_24.starRingEndEqPadicAlgCl {σ : Type} (p : MvPolynomial σ R) {t : σ → A → ∀ i, (ι → Ω i) → Ω i}
    (ht : ∀ k, matrixInProof_24 e (t k)) : matrixInProof_24 e fun a i x => eval₂ (e i) (fun k => t k a i x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact (matrixInProof_24.coeffEqSupport (c := fun _ => c) (.const _)).of_eqImpl fun _ _ _ => by simp
  | add p q h k => exact (h.add k).of_eqImpl fun _ _ _ => by simp
  | mul_X p n h => exact (h.mul (ht n)).of_eqImpl fun _ _ _ => by simp

theorem matrixInProof_24.evalGt_14 {e : ∀ i, AlgebraicNumbers →+* Ω i} {m : A → idealInProof_3} (hm : Computable m) (ht : ∀ k, matrixInProof_24 e (t k)) :
    matrixInProof_24 e fun a i x => eval₂ ((e i).comp (algebraMap R AlgebraicNumbers)) (fun k => t k a i x) (ComputableAlgebraicNumbers.mNePolynomial R σ (m a)) :=
  evalGt_45 algebraMapGt_31 hm ht

theorem IsHomogeneousCondition.degreeLeFinrank (h : CoeffSupportCondition S) (ht : ∀ k, matrixInProof_24 e (t k)) :
    IsHomogeneousCondition e fun a i x => ∀ m ∈ S a, eval₂ (e i) (fun k => t k a i x) m = 0 :=
  evalEqZero_138 matrixInProof_847 h ht

section
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
  {S : A → Finset (MvPolynomial (Σ j, d j) R)} {t : A → ∀ i, (ι → Ω i) → ∀ j, d j → Ω i}

theorem IsHomogeneousCondition.idealMvPolynomial (h : CoeffSupportCondition S) (ht : ∀ j k, matrixInProof_24 e fun a i x => t a i x j k) :
    IsHomogeneousCondition e fun a i x => EvalCondition_2 (e i) (S a) (t a i x) :=
  inrReindexGt matrixInProof_847 h ht

theorem IsHomogeneousCondition.algebraMapGt_11 {e : ∀ i, AlgebraicNumbers →+* Ω i} (h : CoeffSupportCondition S) (ht : ∀ j k, matrixInProof_24 e fun a i x => t a i x j k) :
    IsHomogeneousCondition e fun a i x => EvalCondition_2 ((e i).comp (algebraMap R AlgebraicNumbers)) (S a) (t a i x) :=
  inrReindexGt algebraMapGt_31 h ht

end

theorem computablePredGtIsWeighted {M : Type} [Fintype M] (w : σ → M → ℕ) : ComputablePred fun x : idealInProof_3 × List ℕ =>
    IsWeightedHomogeneous w (mNePolynomial R σ x.1) fun j => x.2.getD (Fintype.equivFin M j) 0 := by
  have h1 : Computable fun y : (idealInProof_3 × List ℕ) × List ℕ × ℕ => (y.1.1.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = y.2.1.count (Fintype.equivFin σ k).1 then
        algebraMap R AlgebraicNumbers (supportEqUpdate s.2) else 0).sum :=
    affineHeightIdeal.computableGtSum_3 (affineHeightIdeal.map (affineHeightIdeal.computableGt .fst) (affineHeightIdeal.computableGt_2 (affineHeightIdeal.computablePredGt_6 fun k => affineHeightIdeal.computablePredIdentity (computableGtCount (affineHeightIdeal.computableGt .snd) _)
      (computableGtCount (affineHeightIdeal.computableGt (affineHeightIdeal.snd .fst)) _)) (AlgebraicNumbersSurjSurjectiveClass.comp.comp (affineHeightIdeal.snd .snd)) (.const 0)))
  refine (affineHeightIdeal.computablePredGt_3 (r := fun (x : idealInProof_3 × List ℕ) (y : List ℕ × ℕ) => ¬ (x.1.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = y.1.count (Fintype.equivFin σ k).1 then
        algebraMap R AlgebraicNumbers (supportEqUpdate s.2) else 0).sum = 0 →
      ∀ j, ∑ k, y.1.count (Fintype.equivFin σ k).1 * w k j = x.2.getD (Fintype.equivFin M j) 0)
    (affineHeightIdeal.computablePredInProof (affineHeightIdeal.computablePredIdentity h1 (.const 0)).not (affineHeightIdeal.computablePredGt_6 fun j => affineHeightIdeal.computablePredIdentity
    (computableGtSum_7 fun k => affineHeightIdeal.mul (computableGtCount (affineHeightIdeal.computableGt .snd) (Fintype.equivFin σ k).1) (.const (w k j)))
    (affineHeightIdeal.computableGtGetD (affineHeightIdeal.snd .fst) (.const (Fintype.equivFin M j).1) (.const 0)))) .fst).of_eq
    fun ⟨m, v⟩ => ?_
  classical
  have c : ∀ d, (mNePolynomial R σ m).coeff d =
      (m.map fun s => if finsuppEquivFunOnFinite_18 σ s.1 = d then (supportEqUpdate s.2 : R) else 0).sum := fun d => by
    rw [monomialIdentity_61, ← lcoeff_apply (R := R), map_list_sum, List.map_map]
    exact congrArg _ (List.map_congr_left fun s _ => coeff_monomial _ _ _)
  have c' : ∀ l : List ℕ, (m.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = l.count (Fintype.equivFin σ k).1 then
        algebraMap R AlgebraicNumbers (supportEqUpdate s.2) else 0).sum = 0 ↔ (mNePolynomial R σ m).coeff (finsuppEquivFunOnFinite_18 σ l) = 0 := fun l => by
    rw [← map_eq_zero_iff _ (AlgebraicNumbersSurjSurjectiveClass.inj (R := R)), c, map_list_sum, List.map_map]
    refine Eq.congr_left (congrArg _ (List.map_congr_left fun s _ => ?_))
    simp only [Function.comp_apply, Finsupp.ext_iff, countIdentity_7]
    split_ifs <;> simp
  have wt : ∀ l : List ℕ, (∀ j, ∑ k, l.count (Fintype.equivFin σ k).1 * w k j =
      v.getD (Fintype.equivFin M j) 0) ↔
      Finsupp.weight w (finsuppEquivFunOnFinite_18 σ l) = fun j => v.getD (Fintype.equivFin M j) 0 := fun l => by
    simp [_root_.funext_iff, Finsupp.weight_apply, Finsupp.sum_fintype, countIdentity_7]
  simp only [c', wt]
  refine ⟨fun h d hd => ?_, fun h s _ k => h k⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ m, finsuppEquivFunOnFinite_18 σ s.1 = d := by
    by_contra k
    refine hd ((c d).trans (List.sum_eq_zero fun x hx => ?_))
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact if_neg fun e => k ⟨s, hs, e⟩
  exact h s hs hd

end ComputableAlgebraicNumbers
