import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.PadicAlgClComputable2
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.AlgebraMapIffPadicAlgCl

namespace ComputableAlgebraicNumbers

variable {A : Type} [Primcodable A]
  {P Q : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop}

def eNNRealIdentity {Ω : Type} (w : List Ω) (v : ℕ → Ω) (i : ℕ) : Ω := w.getD i (v (i - w.length))

theorem bIdentity_5 {Ω : Type} (v : ℕ → Ω) : eNNRealIdentity [] v = v := by
  funext i; simp [eNNRealIdentity]

theorem casesOnIdentity {Ω : Type} (x : Ω) (w : List Ω) (v : ℕ → Ω) :
    eNNRealIdentity (x :: w) v = fun i => Nat.casesOn i x (eNNRealIdentity w v) := by
  funext i; cases i <;> simp [eNNRealIdentity]

theorem computableEq {Ω : Type} {w : List Ω} (v : ℕ → Ω) {i : ℕ} (h : i < w.length) :
    eNNRealIdentity w v i = w[i] := by
  simp [eNNRealIdentity, h]

theorem addIdentity_51 {Ω : Type} {w : List Ω} {n : ℕ} (h : w.length = n) (v : ℕ → Ω) (i : ℕ) :
    eNNRealIdentity w v (n + i) = v i := by
  subst h; simp [eNNRealIdentity]

theorem ComputableEncodeBoundCondition.computableInProof_5 (h : ComputableEncodeBoundCondition P) (e : ∀ a p [Fact p.Prime] v, P a p v ↔ Q a p v) :
    ComputableEncodeBoundCondition Q := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem ComputableEncodeBoundCondition.negDotProduct (h : ComputableEncodeBoundCondition P) : ComputableEncodeBoundCondition fun a p _ v => ¬ P a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), affineHeightIdeal.computableGtPair (Computable.const 3) hφ,
    fun a p _ v => by simp only [h, BaseIntNotPairCases.IsSaturatedImpl]⟩

theorem ComputableEncodeBoundCondition.depGt (h : ComputableEncodeBoundCondition P) (h' : ComputableEncodeBoundCondition Q) :
    ComputableEncodeBoundCondition fun a p _ v => P a p v ∧ Q a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), affineHeightIdeal.computableGtPair (Computable.const 4) (affineHeightIdeal.computableGtPair hφ hψ),
    fun a p _ v => by simp only [h, h', BaseIntNotPairCases.IsSaturatedImpl]⟩

theorem ComputableEncodeBoundCondition.comp {B : Type} [Primcodable B] (h : ComputableEncodeBoundCondition P) {g : B → A}
    (hg : Computable g) {l : B → List ℕ} (hl : Computable l) :
    ComputableEncodeBoundCondition fun b p _ v => P (g b) p fun i => v ((l b).getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => .supportEqAlgebraMap (l b) (φ (g b)),
    affineHeightIdeal.computableGtPair (Computable.const 6) (affineHeightIdeal.computableGtPair (affineHeightIdeal.computableGtEncodable hl) (hφ.comp hg)),
    fun a p _ v => by simp only [h, BaseIntNotPairCases.IsSaturatedImpl]⟩

theorem ComputableEncodeBoundCondition.index {B : Type} [Primcodable B] (h : ComputableEncodeBoundCondition P) {g : B → A}
    (hg : Computable g) : ComputableEncodeBoundCondition fun b p _ v => P (g b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => φ (g b), hφ.comp hg, fun a p _ v => h _ p v⟩

theorem ComputableEncodeBoundCondition.const {q : A → Prop} (hq : ComputablePred q) :
    ComputableEncodeBoundCondition fun a _ _ _ => q a := by
  classical
  exact ((ComputableEncodeBoundCondition_2.computableGt_2 hq ComputableEncodeBoundCondition_2.aevalIff ComputableEncodeBoundCondition_2.ackMembership).eq ComputableEncodeBoundCondition_2.aevalIff).computableInProof_5 fun a p _ v => by
    by_cases h : q a <;> simp [h]

theorem isSaturatedIffPadicAlgCl (p : ℕ) [Fact p.Prime] (n : ℕ) (φ : BaseIntNotPairCases) (v : ℕ → PadicAlgCl p) :
    (BaseIntNotPairCases.ex^[n] φ).IsSaturatedImpl p v ↔ ∃ w : List (PadicAlgCl p), w.length = n ∧ φ.IsSaturatedImpl p (eNNRealIdentity w v) := by
  induction n generalizing φ with
  | zero => simp [bIdentity_5]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [casesOnIdentity]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [casesOnIdentity] at hx⟩

theorem ComputableEncodeBoundCondition.padicAlgClIdentity_2 (h : ComputableEncodeBoundCondition P) {n : A → ℕ} (hn : Computable n) :
    ComputableEncodeBoundCondition fun a p _ v => ∃ w : List (PadicAlgCl p), w.length = n a ∧ P a p (eNNRealIdentity w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => BaseIntNotPairCases.ex^[n a] (φ a), (affineHeightIdeal.iterate (h := fun _ c => Nat.pair 5 c)
    (affineHeightIdeal.computableGtPair (Computable.const 5) Computable.snd) hn hφ).of_eq fun a => ?_,
    fun a p _ v => by simp only [h, isSaturatedIffPadicAlgCl]⟩
  beta_reduce
  induction n a with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, BaseIntNotPairCases.encodeBound_2]

theorem ComputableEncodeBoundCondition.foldrAndMem {B : Type} [Primcodable B]
    {R : A × B → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop} (h : ComputableEncodeBoundCondition R)
    {l : A → List B} (hl : Computable l) :
    ComputableEncodeBoundCondition fun a p _ v => ∀ b ∈ l a, R (a, b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (affineHeightIdeal.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).encodeBound_2 s))
      (s := fun _ => (BaseIntNotPairCases.eq (.nat 0) (.nat 0)).encodeBound_2)
      (affineHeightIdeal.computableGtPair (Computable.const 4) (affineHeightIdeal.computableGtPair
        (hφ.comp (Computable.fst.pair (affineHeightIdeal.computableGt Computable.snd))) (affineHeightIdeal.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [BaseIntNotPairCases.IsSaturatedImpl]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem ComputableEncodeBoundCondition.instLogDetMax_2 (h : ComputableEncodeBoundCondition P) (h' : ComputableEncodeBoundCondition Q) :
    ComputableEncodeBoundCondition fun a p _ v => P a p v ∨ Q a p v :=
  (h.negDotProduct.depGt h'.negDotProduct).negDotProduct.computableInProof_5 fun _ _ _ _ => by tauto

theorem ComputableEncodeBoundCondition.instMaxInProof (h : ComputableEncodeBoundCondition P) (h' : ComputableEncodeBoundCondition Q) :
    ComputableEncodeBoundCondition fun a p _ v => P a p v → Q a p v :=
  (h.depGt h'.negDotProduct).negDotProduct.computableInProof_5 fun _ _ _ _ => by tauto

theorem ComputableEncodeBoundCondition.iff (h : ComputableEncodeBoundCondition P) (h' : ComputableEncodeBoundCondition Q) :
    ComputableEncodeBoundCondition fun a p _ v => P a p v ↔ Q a p v :=
  ((h.instMaxInProof h').depGt (h'.instMaxInProof h)).computableInProof_5 fun _ _ _ _ => by tauto

theorem ComputableEncodeBoundCondition.padicAlgCl_4 (h : ComputableEncodeBoundCondition P) {n : A → ℕ} (hn : Computable n) :
    ComputableEncodeBoundCondition fun a p _ v => ∀ w : List (PadicAlgCl p), w.length = n a → P a p (eNNRealIdentity w v) :=
  (h.negDotProduct.padicAlgClIdentity_2 hn).negDotProduct.computableInProof_5 fun _ _ _ _ => by simp

theorem ComputableEncodeBoundCondition.computableMem {B : Type} [Primcodable B] {R : primePadicAlgCl_3 (A × B)} (h : ComputableEncodeBoundCondition R)
    {l : A → List B} (hl : Computable l) : ComputableEncodeBoundCondition fun a p _ v => ∃ b ∈ l a, R (a, b) p v :=
  (h.negDotProduct.foldrAndMem hl).negDotProduct.computableInProof_5 fun _ _ _ _ => by simp

theorem ComputableEncodeBoundCondition.memRangeRangeLt {R : primePadicAlgCl_3 (A × ℕ)} (h : ComputableEncodeBoundCondition R) {n : A → ℕ} (hn : Computable n) :
    ComputableEncodeBoundCondition fun a p _ v => ∀ i < n a, R (a, i) p v :=
  (h.foldrAndMem (affineHeightIdeal.computableGtRange hn)).computableInProof_5 fun _ _ _ _ => by simp

theorem ComputableEncodeBoundCondition.computableLt {R : primePadicAlgCl_3 (A × ℕ)} (h : ComputableEncodeBoundCondition R) {n : A → ℕ} (hn : Computable n) :
    ComputableEncodeBoundCondition fun a p _ v => ∃ i < n a, R (a, i) p v :=
  (h.computableMem (affineHeightIdeal.computableGtRange hn)).computableInProof_5 fun _ _ _ _ => by simp

theorem ComputableEncodeBoundCondition.ofFiniteUnivGt {ι : Type} [Finite ι] {R : ι → primePadicAlgCl_3 A} (h : ∀ i, ComputableEncodeBoundCondition (R i)) :
    ComputableEncodeBoundCondition fun a p _ v => ∀ i, R i a p v := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ComputableEncodeBoundCondition fun a p _ v => ∀ i ∈ s, R i a p v from
    (this Finset.univ).computableInProof_5 fun _ _ _ _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (ComputableEncodeBoundCondition_2.aevalIff.eq ComputableEncodeBoundCondition_2.aevalIff).computableInProof_5 fun _ _ _ _ => by simp
  | insert i s _ ih => exact ((h i).depGt ih).computableInProof_5 fun _ _ _ _ => by simp

theorem ComputableEncodeBoundCondition.computableGt_201 {ι : Type} [Finite ι] {R : ι → primePadicAlgCl_3 A} (h : ∀ i, ComputableEncodeBoundCondition (R i)) :
    ComputableEncodeBoundCondition fun a p _ v => ∃ i, R i a p v :=
  (ComputableEncodeBoundCondition.ofFiniteUnivGt fun i => (h i).negDotProduct).negDotProduct.computableInProof_5 fun _ _ _ _ => by simp

section
open Polynomial

noncomputable def rangeInProof_105 {Ω : Type} [Field Ω] (n : ℕ) (u : ℕ → Ω) (z : Ω) : Ω :=
  ∑ i ∈ Finset.range n, u i * z ^ i

theorem rangeEqAeval_3 {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {n : ℕ} {u : ℕ → Ω} {g : F[X]}
    (hg : g.degree < n) (h : ∀ i < n, u i = algebraMap F Ω (g.coeff i)) :
    rangeInProof_105 n u = fun z => aeval z g := by
  funext z
  by_cases g0Impl : g = 0
  · subst g0Impl
    exact (Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.1 hi)]).trans
      (map_zero _).symm
  rw [aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt g0Impl).2 hg)]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi), Algebra.smul_def]

theorem ComputableEncodeBoundCondition_2.rangeInProof_105 {F : primePadicAlgCl A} (h : ComputableEncodeBoundCondition_2 F) {n : A → ℕ} (hn : Computable n) :
    ComputableEncodeBoundCondition_2 fun a p _ v => rangeInProof_105 (n a) v (F a p v) :=
  ComputableEncodeBoundCondition_2.submonoidGtRange ((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights Computable.snd).mul ((h.comp Computable.fst).pow Computable.snd)) hn

theorem ComputableEncodeBoundCondition.degreeGt_2 {n : A → ℕ} (hn : Computable n)
    {C : A → ∀ (p : ℕ) [Fact p.Prime], ℕ → PadicAlgCl p → Prop}
    {R : A → ∀ (p : ℕ) [Fact p.Prime], (PadicAlgCl p → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop}
    (hC : ComputableEncodeBoundCondition fun (x : A × ℕ) p _ v => C x.1 p x.2 (v x.2))
    (hR : ComputableEncodeBoundCondition fun a p _ v => R a p (rangeInProof_105 (n a) v) fun i => v (n a + i)) :
    ComputableEncodeBoundCondition fun a p _ v => ∃ g : ℚ_[p][X], g.degree < n a ∧
      (∀ i < n a, C a p i (algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i))) ∧
      R a p (fun z => aeval z g) v := by
  refine (((((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights Computable.snd).algebraMapIdentity.depGt hC).memRangeRangeLt hn).depGt hR).padicAlgClIdentity_2 hn).computableInProof_5
    fun a p _ v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, h1, h2⟩
    choose! c hc using fun i hi => (h1 i hi).1
    have hcoImpl : ∀ i < n a, eNNRealIdentity w v i = algebraMap ℚ_[p] (PadicAlgCl p)
        ((∑ i ∈ Finset.range (n a), monomial i (c i)).coeff i) := fun i hi => by
      simp [coeff_monomial, hi, hc i hi]
    have hd : (∑ i ∈ Finset.range (n a), monomial i (c i)).degree < n a :=
      (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
        simp [coeff_monomial, hm]
    refine ⟨_, hd, fun i hi => hcoImpl i hi ▸ (h1 i hi).2, ?_⟩
    simpa only [rangeEqAeval_3 hd hcoImpl, addIdentity_51 hw] using h2
  · rintro ⟨g, hg, h1, h2⟩
    have hw : ((List.range (n a)).map fun i =>
      algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i)).length = n a := by simp
    have hcoImpl : ∀ i < n a, eNNRealIdentity ((List.range (n a)).map fun i =>
        algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i)) v i =
        algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i) := fun i hi => by
      rw [computableEq _ (hw.symm ▸ hi)]; simp
    refine ⟨_, hw, fun i hi => ⟨⟨_, (hcoImpl i hi).symm⟩, (hcoImpl i hi).symm ▸ h1 i hi⟩, ?_⟩
    simpa only [rangeEqAeval_3 hg hcoImpl, addIdentity_51 hw] using h2

theorem ComputableEncodeBoundCondition.degreeGt {n : A → ℕ} (hn : Computable n)
    {R : A → ∀ (p : ℕ) [Fact p.Prime], (PadicAlgCl p → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop}
    (hR : ComputableEncodeBoundCondition fun a p _ v => R a p (rangeInProof_105 (n a) v) fun i => v (n a + i)) :
    ComputableEncodeBoundCondition fun a p _ v => ∃ g : ℚ_[p][X], g.degree < n a ∧ R a p (fun z => aeval z g) v :=
  (ComputableEncodeBoundCondition.degreeGt_2 hn (C := fun _ _ _ _ z => z = z)
    ((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights Computable.snd).eq (ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights Computable.snd)) hR).computableInProof_5 fun _ _ _ _ => by simp

end

theorem finrankIdentity_102 :
    ComputableEncodeBoundCondition fun (a : ℕ × List (ℕ × ℕ)) p _ v =>
      Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] {z | ∃ x ∈ a.2, z = v x.1}) ≤ a.1 ∧
      ∃ γ ∈ submoduleMatrix_2 (Set.range (algebraMap ℚ_[p] (PadicAlgCl p))), ∀ x ∈ a.2, γ (v x.1) = v x.2 := by
  have h1 := ComputableEncodeBoundCondition.degreeGt (A := ℕ × List (ℕ × ℕ)) Computable.fst
    (R := fun a _ _ f v => f (v 0) = v 0 ^ a.1)
    (((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (by fun_prop)).rangeInProof_105 Computable.fst).eq
      ((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (by fun_prop)).pow Computable.fst))
  have h2 := ComputableEncodeBoundCondition.degreeGt (A := ℕ × List (ℕ × ℕ)) (n := fun a => a.1 + 1) (by fun_prop)
    (R := fun a _ _ f v => f (v 0) = 0 ∧ f (v 1) ≠ 0)
    ((((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (by fun_prop)).rangeInProof_105 (by fun_prop)).eq ComputableEncodeBoundCondition_2.aevalIff).depGt
      (((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (by fun_prop)).rangeInProof_105 (by fun_prop)).eq ComputableEncodeBoundCondition_2.aevalIff).negDotProduct)
  have hn : Computable fun a : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => a.1.1 := affineHeightIdeal.computableGt Computable.fst
  have h3 := ComputableEncodeBoundCondition.degreeGt hn
    (R := fun a _ _ f v => f (v 0) = v (2 + a.2.1) ∧ f (v 1) = v (2 + a.2.2))
    ((((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (affineHeightIdeal.add hn (Computable.const 0))).rangeInProof_105 hn).eq
        (ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (affineHeightIdeal.add hn (affineHeightIdeal.add (Computable.const 2) (affineHeightIdeal.computableGt Computable.snd))))).depGt
      (((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (affineHeightIdeal.add hn (Computable.const 1))).rangeInProof_105 hn).eq
        (ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (affineHeightIdeal.add hn (affineHeightIdeal.add (Computable.const 2) (affineHeightIdeal.snd Computable.snd))))))
  refine ((h1.depGt (h2.negDotProduct.depGt (h3.foldrAndMem Computable.snd))).padicAlgClIdentity_2 (Computable.const 2)).computableInProof_5
    fun a p _ v => ?_
  rw [SpectralValueTermsSpectralValueTheory.finrankIffDegree a.2 (fun x => v x.1) (fun x => v x.2) a.1]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨eNNRealIdentity w v 0, eNNRealIdentity w v 1, by simpa only [addIdentity_51 hw] using h⟩
  · rintro ⟨θ, θ', h⟩
    exact ⟨[θ, θ'], rfl, by simp only [addIdentity_51 (w := [θ, θ']) (n := 2) rfl]; exact h⟩

theorem minpolyGt :
    ComputableEncodeBoundCondition fun (a : ℕ × ℕ) p _ v =>
      (minpoly ℚ_[p] (v 0)).natDegree ≤ a.1 ∧ ‖v 0‖ < ‖(2 : PadicAlgCl p)‖ ^ a.2 := by
  have h1 := ComputableEncodeBoundCondition.degreeGt_2 (A := (ℕ × ℕ) × ℕ) Computable.snd
    (C := fun a p _ i c => c = 0 ∨ ¬ ∃ z : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) z =
      2 ^ (a.1.2 * (a.2 - i)) / c)
    (R := fun a _ _ f v => f (v 0) = v 0 ^ a.2)
    (((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights Computable.snd).eq ComputableEncodeBoundCondition_2.aevalIff).instLogDetMax_2
      (((ComputableEncodeBoundCondition_2.ofNatGt 2).pow (affineHeightIdeal.mul (affineHeightIdeal.snd (affineHeightIdeal.computableGt Computable.fst))
        (affineHeightIdeal.intermediateFieldGt (affineHeightIdeal.snd Computable.fst) Computable.snd))).evalLePow (ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights Computable.snd)).algebraMapIdentity_167.negDotProduct)
    (((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (affineHeightIdeal.add Computable.snd (Computable.const 0))).rangeInProof_105 Computable.snd).eq
      ((ComputableEncodeBoundCondition_2.existsArithmeticAbelianHeights (affineHeightIdeal.add Computable.snd (Computable.const 0))).pow Computable.snd))
  refine (h1.computableLt (n := fun a => a.1 + 1) (by fun_prop)).computableInProof_5 fun a p _ v => ?_
  rw [SpectralValueTermsSpectralValueTheory.minpolyIffDegree _ _ (pow_pos (norm_pos_iff.2 two_ne_zero) _)]
  simp only [SpectralValueTermsSpectralValueTheory.algebraMapIffPadicAlgCl, ← pow_mul]

theorem ComputableEncodeBoundCondition.computablePredGtPrime_4 [Primcodable AlgebraicNumbers] {e : primeAlgebraicNumbers} (he : EffectiveFormImpl e) (h : ComputableEncodeBoundCondition P) :
    ComputablePred fun x : A × ℕ × List AlgebraicNumbers =>
      ∃ _ : Fact x.2.1.Prime, P x.1 x.2.1 fun i => e x.2.1 (x.2.2.getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine (affineHeightIdeal.computablePredGt he.sat (g := fun x : A × ℕ × List AlgebraicNumbers => ((x.2.1, (φ x.1).encodeBound_2), x.2.2))
    (((affineHeightIdeal.computableGt Computable.snd).pair (hφ.comp Computable.fst)).pair (affineHeightIdeal.snd Computable.snd))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h _ _ _).2 (BaseIntNotPairCases.injectiveEncodeBound e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h _ _ _).1 hs⟩

end ComputableAlgebraicNumbers
