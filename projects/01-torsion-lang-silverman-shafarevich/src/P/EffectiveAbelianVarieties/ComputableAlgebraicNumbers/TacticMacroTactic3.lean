import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.ComputableNat2

set_option linter.unusedSectionVars false

namespace ComputableAlgebraicNumbers

open ComputableAlgebraicNumbers.K MvPolynomial

variable [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] {R : Type} [CommRing R] [Algebra R AlgebraicNumbers] [AlgebraicNumbersSurjSurjectiveClass R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {F G : A → ∀ i, (ι → Ω i) → Ω i} {P Q : A → ∀ i, (ι → Ω i) → Prop}

theorem matrixInProof_24.existsArithmeticAbelianHeights (k : ι) : matrixInProof_24 e fun (_ : A) _ x => x k :=
  fun n => subringInProof_7.existsArithmeticAbelianHeights (Computable.const (n k))

theorem matrixInProof_24.of_eqImpl (h : matrixInProof_24 e F) (k : ∀ a i v, F a i v = G a i v) : matrixInProof_24 e G :=
  fun n => (h n).of_eqImpl fun _ _ _ => k _ _ _

theorem matrixInProof_24.comp (h : matrixInProof_24 e F) {g : B → A} (hg : Computable g) : matrixInProof_24 e fun b i v => F (g b) i v :=
  fun n => (h n).comp hg

theorem matrixInProof_24.coeffEqSupport {c : A → R} (h : Computable fun a => algebraMap R AlgebraicNumbers (c a)) :
    matrixInProof_24 e fun a i (_ : ι → Ω i) => e i (c a) :=
  fun _ => subringInProof_7.coeffEqSupport h

theorem matrixInProof_24.contDiffAtEqFderiv_2 {n : A → ℕ} (h : Computable n) : matrixInProof_24 e fun a i (_ : ι → Ω i) => (n a : Ω i) :=
  fun _ => subringInProof_7.contDiffAtEqFderiv_2 h

theorem matrixInProof_24.int {n : A → ℤ} (h : Computable n) : matrixInProof_24 e fun a i (_ : ι → Ω i) => (n a : Ω i) :=
  fun _ => subringInProof_7.int h

theorem matrixInProof_24.aevalIff : matrixInProof_24 e fun (_ : A) i (_ : ι → Ω i) => (0 : Ω i) :=
  fun _ => subringInProof_7.aevalIff

theorem matrixInProof_24.ackMembership : matrixInProof_24 e fun (_ : A) i (_ : ι → Ω i) => (1 : Ω i) :=
  fun _ => subringInProof_7.ackMembership

theorem matrixInProof_24.ofNatGt (n : ℕ) [n.AtLeastTwo] :
    matrixInProof_24 e fun (_ : A) i (_ : ι → Ω i) => (OfNat.ofNat n : Ω i) :=
  fun _ => subringInProof_7.ofNatGt _

theorem matrixInProof_24.add (h : matrixInProof_24 e F) (k : matrixInProof_24 e G) : matrixInProof_24 e fun a i v => F a i v + G a i v :=
  fun n => (h n).add (k n)

theorem matrixInProof_24.mul (h : matrixInProof_24 e F) (k : matrixInProof_24 e G) : matrixInProof_24 e fun a i v => F a i v * G a i v :=
  fun n => (h n).mul (k n)

theorem matrixInProof_24.intermediateFieldGt (h : matrixInProof_24 e F) (k : matrixInProof_24 e G) : matrixInProof_24 e fun a i v => F a i v - G a i v :=
  fun n => (h n).intermediateFieldGt (k n)

theorem matrixInProof_24.evalLePow (h : matrixInProof_24 e F) (k : matrixInProof_24 e G) : matrixInProof_24 e fun a i v => F a i v / G a i v :=
  fun n => (h n).evalLePow (k n)

theorem matrixInProof_24.existsCharZeroIsAlgClosed (h : matrixInProof_24 e F) : matrixInProof_24 e fun a i v => -F a i v :=
  fun n => (h n).existsCharZeroIsAlgClosed

theorem matrixInProof_24.fderivIdentity (h : matrixInProof_24 e F) : matrixInProof_24 e fun a i v => (F a i v)⁻¹ :=
  fun n => (h n).fderivIdentity

theorem matrixInProof_24.pow (h : matrixInProof_24 e F) {n : A → ℕ} (hn : Computable n) : matrixInProof_24 e fun a i v => F a i v ^ n a :=
  fun m => (h m).pow hn

theorem matrixInProof_24.computableGt_2 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : matrixInProof_24 e F) (k : matrixInProof_24 e G) :
    matrixInProof_24 e fun a i v => if q a then F a i v else G a i v :=
  fun n => subringInProof_7.computableGt_2 hq (h n) (k n)

theorem matrixInProof_24.instRangeSum {F : A × B → ∀ i, (ι → Ω i) → Ω i} (h : matrixInProof_24 e F) {l : A → List B}
    (hl : Computable l) : matrixInProof_24 e fun a i v => ((l a).map fun b => F (a, b) i v).sum :=
  fun n => (h n).instRangeSum hl

theorem matrixInProof_24.prodGt_6 {F : A × B → ∀ i, (ι → Ω i) → Ω i} (h : matrixInProof_24 e F) {l : A → List B}
    (hl : Computable l) : matrixInProof_24 e fun a i v => ((l a).map fun b => F (a, b) i v).prod :=
  fun n => (h n).prodGt_6 hl

theorem matrixInProof_24.submonoidGtRange {F : A × ℕ → ∀ i, (ι → Ω i) → Ω i} (h : matrixInProof_24 e F) {n : A → ℕ}
    (hn : Computable n) : matrixInProof_24 e fun a i v => ∑ k ∈ Finset.range (n a), F (a, k) i v :=
  fun m => (h m).submonoidGtRange hn

theorem matrixInProof_24.matrixGtRange {F : A × ℕ → ∀ i, (ι → Ω i) → Ω i} (h : matrixInProof_24 e F) {n : A → ℕ}
    (hn : Computable n) : matrixInProof_24 e fun a i v => ∏ k ∈ Finset.range (n a), F (a, k) i v :=
  fun m => (h m).matrixGtRange hn

theorem matrixInProof_24.submonoidGtSum [Fintype κ] {F : κ → A → ∀ i, (ι → Ω i) → Ω i} (h : ∀ k, matrixInProof_24 e (F k)) :
    matrixInProof_24 e fun a i v => ∑ k, F k a i v :=
  fun n => subringInProof_7.submonoidGtSum fun k => h k n

theorem matrixInProof_24.matrixGtProd [Fintype κ] {F : κ → A → ∀ i, (ι → Ω i) → Ω i} (h : ∀ k, matrixInProof_24 e (F k)) :
    matrixInProof_24 e fun a i v => ∏ k, F k a i v :=
  fun n => subringInProof_7.matrixGtProd fun k => h k n

theorem matrixInProof_24.eq (h : matrixInProof_24 e F) (k : matrixInProof_24 e G) : IsHomogeneousCondition e fun a i v => F a i v = G a i v :=
  fun n => (h n).eq (k n)

theorem IsHomogeneousCondition.congr (h : IsHomogeneousCondition e P) (k : ∀ a i v, P a i v ↔ Q a i v) : IsHomogeneousCondition e Q :=
  fun n => (h n).congr fun _ _ _ => k _ _ _

theorem IsHomogeneousCondition.comp (h : IsHomogeneousCondition e P) {g : B → A} (hg : Computable g) : IsHomogeneousCondition e fun b i v => P (g b) i v :=
  fun n => (h n).comp hg

theorem IsHomogeneousCondition.succAevalIff {q : A → Prop} (hq : ComputablePred q) : IsHomogeneousCondition e fun a i (_ : ι → Ω i) => q a :=
  fun _ => frameInProof.succAevalIff hq

theorem IsHomogeneousCondition.mulEqSubring (q : Prop) [Decidable q] : IsHomogeneousCondition e fun (_ : A) i (_ : ι → Ω i) => q :=
  fun _ => frameInProof.mulEqSubring q

theorem IsHomogeneousCondition.negDotProduct (h : IsHomogeneousCondition e P) : IsHomogeneousCondition e fun a i v => ¬ P a i v :=
  fun n => (h n).negDotProduct

theorem IsHomogeneousCondition.depGt (h : IsHomogeneousCondition e P) (k : IsHomogeneousCondition e Q) : IsHomogeneousCondition e fun a i v => P a i v ∧ Q a i v :=
  fun n => (h n).depGt (k n)

theorem IsHomogeneousCondition.instLogDetMax_2 (h : IsHomogeneousCondition e P) (k : IsHomogeneousCondition e Q) : IsHomogeneousCondition e fun a i v => P a i v ∨ Q a i v :=
  fun n => (h n).instLogDetMax_2 (k n)

theorem IsHomogeneousCondition.instMaxInProof (h : IsHomogeneousCondition e P) (k : IsHomogeneousCondition e Q) : IsHomogeneousCondition e fun a i v => P a i v → Q a i v :=
  fun n => (h n).instMaxInProof (k n)

theorem IsHomogeneousCondition.iff (h : IsHomogeneousCondition e P) (k : IsHomogeneousCondition e Q) : IsHomogeneousCondition e fun a i v => P a i v ↔ Q a i v :=
  fun n => (h n).iff (k n)

theorem IsHomogeneousCondition.foldrAndMem {P : A × B → ∀ i, (ι → Ω i) → Prop} (h : IsHomogeneousCondition e P) {l : A → List B}
    (hl : Computable l) : IsHomogeneousCondition e fun a i v => ∀ b ∈ l a, P (a, b) i v :=
  fun n => (h n).foldrAndMem hl

theorem IsHomogeneousCondition.computableMem {P : A × B → ∀ i, (ι → Ω i) → Prop} (h : IsHomogeneousCondition e P) {l : A → List B}
    (hl : Computable l) : IsHomogeneousCondition e fun a i v => ∃ b ∈ l a, P (a, b) i v :=
  fun n => (h n).computableMem hl

theorem IsHomogeneousCondition.memRangeRangeLt {P : A × ℕ → ∀ i, (ι → Ω i) → Prop} (h : IsHomogeneousCondition e P) {n : A → ℕ}
    (hn : Computable n) : IsHomogeneousCondition e fun a i v => ∀ k < n a, P (a, k) i v :=
  fun m => (h m).memRangeRangeLt hn

theorem IsHomogeneousCondition.computableLt {P : A × ℕ → ∀ i, (ι → Ω i) → Prop} (h : IsHomogeneousCondition e P) {n : A → ℕ}
    (hn : Computable n) : IsHomogeneousCondition e fun a i v => ∃ k < n a, P (a, k) i v :=
  fun m => (h m).computableLt hn

theorem IsHomogeneousCondition.frameGt_2 [Finite κ] {P : κ → A → ∀ i, (ι → Ω i) → Prop} (h : ∀ k, IsHomogeneousCondition e (P k)) :
    IsHomogeneousCondition e fun a i v => ∀ k, P k a i v :=
  fun n => frameInProof.frameGt_2 fun k => h k n

theorem IsHomogeneousCondition.frameGt_7 [Finite κ] {P : κ → A → ∀ i, (ι → Ω i) → Prop} (h : ∀ k, IsHomogeneousCondition e (P k)) :
    IsHomogeneousCondition e fun a i v => ∃ k, P k a i v :=
  fun n => frameInProof.frameGt_7 fun k => h k n

theorem IsHomogeneousCondition.algebraMapIdentity {e : ∀ i, AlgebraicNumbers →+* Ω i} (h : IsHomogeneousCondition (fun i => (e i).comp (algebraMap R AlgebraicNumbers)) P) : IsHomogeneousCondition e P :=
  fun n => (h n).algebraMapIdentity

theorem IsHomogeneousCondition.pull {J : Type 1} (h : IsHomogeneousCondition e P) (s : J → I) :
    IsHomogeneousCondition (Ω := fun j => Ω (s j)) (fun j => e (s j)) fun a j v => P a (s j) v :=
  fun n => (h n).pull s

theorem matrixInProof_24.reindexImpl (h : matrixInProof_24 e F) (s : ι → κ) : matrixInProof_24 e fun a i x => F a i fun k => x (s k) :=
  fun n => h fun k => n (s k)

theorem IsHomogeneousCondition.reindexImpl (h : IsHomogeneousCondition e P) (s : ι → κ) : IsHomogeneousCondition e fun a i x => P a i fun k => x (s k) :=
  fun n => h fun k => n (s k)

theorem IsHomogeneousCondition.finrankIdentity [Finite ι] (h : IsHomogeneousCondition e P) {n : A → ι → ℕ} (hn : ∀ k, Computable (n · k)) :
    frameInProof e fun a i v => P a i fun k => v (n a k) := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  refine ((h fun k => ε k).supportEqAlgebraMap (g := fun x => (List.ofFn fun j => n x.1 (ε.symm j)).getD x.2 0)
    (affineHeightIdeal.computableGtGetD (Computable.list_ofFn fun j => (hn _).comp Computable.fst) Computable.snd
      (Computable.const 0))).congr fun a i v => ?_
  simp

theorem frameGt_135 {r : ℕ} (ε : κ ≃ Fin r) {Q : A → ∀ i, (ℕ → Ω i) → (κ → Ω i) → Prop}
    (h : frameInProof e fun a i V => Q a i (fun j => V (r + j)) fun k => V (ε k)) :
    frameInProof e fun a i v => ∃ y, Q a i v y := by
  refine (h.padicAlgClIdentity_2 (Computable.const r)).congr fun a i v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, q⟩
    simp only [addIdentity_51 hw] at q
    exact ⟨_, q⟩
  · rintro ⟨y, q⟩
    have hw : (List.ofFn fun j => y (ε.symm j)).length = r := List.length_ofFn
    refine ⟨_, hw, ?_⟩
    simp only [addIdentity_51 hw]
    convert q using 2 with k
    rw [computableEq _ (hw.symm ▸ (ε k).2)]
    simp

theorem IsHomogeneousCondition.ex [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : IsHomogeneousCondition e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k)) :
    IsHomogeneousCondition e fun a i x => ∃ y, P a i x y := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  exact fun n => frameGt_135 ε (Q := fun a i v y => P a i (fun k => v (n k)) y)
    (h (Sum.elim (fun k => r + n k) fun k => ε k))

theorem IsHomogeneousCondition.all [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : IsHomogeneousCondition e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k)) :
    IsHomogeneousCondition e fun a i x => ∀ y, P a i x y :=
  (IsHomogeneousCondition.ex (P := fun a i x y => ¬ P a i x y) h.negDotProduct).negDotProduct.congr fun _ _ _ => by simp

theorem IsHomogeneousCondition.reindexElimGt {P : A → ∀ i, (ι → Ω i) → Ω i → Prop}
    (h : IsHomogeneousCondition e fun a i (x : Option ι → Ω i) => P a i (fun k => x (some k)) (x none)) :
    IsHomogeneousCondition e fun a i x => ∃ y, P a i x y :=
  (IsHomogeneousCondition.ex (κ := Unit) (P := fun a i x y => P a i x (y ()))
    (h.reindexImpl fun o => (o.elim (.inr ()) .inl : ι ⊕ Unit))).congr fun _ _ _ =>
      ⟨fun ⟨_, q⟩ => ⟨_, q⟩, fun ⟨y, q⟩ => ⟨fun _ => y, q⟩⟩

theorem IsHomogeneousCondition.computableGt_81 {P : A → ∀ i, (ι → Ω i) → Ω i → Prop}
    (h : IsHomogeneousCondition e fun a i (x : Option ι → Ω i) => P a i (fun k => x (some k)) (x none)) :
    IsHomogeneousCondition e fun a i x => ∀ y, P a i x y :=
  (IsHomogeneousCondition.reindexElimGt (P := fun a i x y => ¬ P a i x y) h.negDotProduct).negDotProduct.congr fun _ _ _ => by simp

theorem IsHomogeneousCondition.computableGt_16 {κ' : Type} [Finite κ] [Finite κ']
    {P : A → ∀ i, (ι → Ω i) → (κ → κ' → Ω i) → Prop}
    (h : IsHomogeneousCondition e fun a i (x : ι ⊕ κ × κ' → Ω i) => P a i (fun k => x (.inl k)) fun k l => x (.inr (k, l))) :
    IsHomogeneousCondition e fun a i x => ∃ y, P a i x y :=
  (IsHomogeneousCondition.ex (κ := κ × κ') (P := fun a i x y => P a i x fun k l => y (k, l)) h).congr fun _ _ _ =>
    ⟨fun ⟨_, q⟩ => ⟨_, q⟩, fun ⟨y, q⟩ => ⟨fun z => y z.1 z.2, q⟩⟩

theorem IsHomogeneousCondition.computableGtGt {κ' : Type} [Finite κ] [Finite κ']
    {P : A → ∀ i, (ι → Ω i) → (κ → κ' → Ω i) → Prop}
    (h : IsHomogeneousCondition e fun a i (x : ι ⊕ κ × κ' → Ω i) => P a i (fun k => x (.inl k)) fun k l => x (.inr (k, l))) :
    IsHomogeneousCondition e fun a i x => ∀ y, P a i x y :=
  (IsHomogeneousCondition.computableGt_16 (P := fun a i x y => ¬ P a i x y) h.negDotProduct).negDotProduct.congr fun _ _ _ => by simp

theorem IsHomogeneousCondition.subst [Finite ι] (h : IsHomogeneousCondition e P) {t : ι → A → ∀ i, (κ → Ω i) → Ω i} (ht : ∀ k, matrixInProof_24 e (t k)) :
    IsHomogeneousCondition e fun a i x => P a i fun k => t k a i x :=
  (IsHomogeneousCondition.ex (P := fun a i x y => (∀ k, y k = t k a i x) ∧ P a i y)
    ((IsHomogeneousCondition.frameGt_2 fun k => (matrixInProof_24.existsArithmeticAbelianHeights (Sum.inr k : κ ⊕ ι)).eq ((ht k).reindexImpl Sum.inl)).depGt
      (h.reindexImpl Sum.inr))).congr fun _ _ _ =>
    ⟨fun ⟨_, q, p⟩ => (funext q : _ = _) ▸ p, fun p => ⟨_, fun _ => rfl, p⟩⟩

theorem IsHomogeneousCondition.fun [Finite κ] {s t : A → ∀ i, (ι → Ω i) → κ → Ω i} (hs : ∀ k, matrixInProof_24 e fun a i x => s a i x k)
    (ht : ∀ k, matrixInProof_24 e fun a i x => t a i x k) : IsHomogeneousCondition e fun a i x => s a i x = t a i x :=
  (IsHomogeneousCondition.frameGt_2 fun k => (hs k).eq (ht k)).congr fun _ _ _ => funext_iff.symm

theorem IsHomogeneousCondition.inlIdentity [Finite κ] (s t : κ → ι) :
    IsHomogeneousCondition e fun (_ : A) _ x => (fun k => x (s k)) = fun k => x (t k) :=
  IsHomogeneousCondition.fun (fun k => matrixInProof_24.existsArithmeticAbelianHeights (s k)) fun k => matrixInProof_24.existsArithmeticAbelianHeights (t k)

theorem IsHomogeneousCondition.inlIdentityIffIntermediateField [Finite κ] (s : κ → ι) : IsHomogeneousCondition e fun (_ : A) _ x => (fun k => x (s k)) = 0 :=
  IsHomogeneousCondition.fun (t := fun _ _ _ => 0) (fun k => matrixInProof_24.existsArithmeticAbelianHeights (s k)) fun _ => matrixInProof_24.aevalIff

theorem IsHomogeneousCondition.diagonalEqZero [Finite κ] {s t : A → ∀ i, (ι → Ω i) → κ → Ω i}
    (hs : ∀ k, matrixInProof_24 e fun a i x => s a i x k) (ht : ∀ k, matrixInProof_24 e fun a i x => t a i x k) :
    IsHomogeneousCondition e fun a i x => ∃ c : Ω i, s a i x = c • t a i x :=
  IsHomogeneousCondition.reindexElimGt (P := fun a i x c => s a i x = c • t a i x)
    (IsHomogeneousCondition.fun (fun k => (hs k).reindexImpl some) fun k => (matrixInProof_24.existsArithmeticAbelianHeights none).mul ((ht k).reindexImpl some))

omit [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] in
theorem iffEncard {T : Type} (d : T) (S : Set T) (n : ℕ) :
    S.encard ≤ n ↔ ∃ W : ℕ → T, ∀ y ∈ S, ∃ j < n, y = W j := by
  constructor
  · intro h
    have f := Set.finite_of_encard_le_coe h
    rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, ← Finset.length_toList] at h
    refine ⟨fun j => f.toFinset.toList.getD j d, fun y hy => ?_⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 (f.mem_toFinset.2 hy))
    exact ⟨j, hj.trans_le h, e.symm.trans (List.getD_eq_getElem _ _ hj).symm⟩
  · rintro ⟨W, h⟩
    refine (Set.encard_le_encard (t := W '' (Finset.range n : Set ℕ)) fun y hy => ?_).trans
      ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]))
    obtain ⟨j, hj, e⟩ := h y hy
    exact ⟨j, by simpa using hj, e.symm⟩

theorem IsHomogeneousCondition.card [Finite ι] [Finite κ] {P : A → ∀ i, (ι → Ω i) → (κ → Ω i) → Prop}
    (h : IsHomogeneousCondition e fun a i (x : ι ⊕ κ → Ω i) => P a i (fun k => x (.inl k)) fun k => x (.inr k))
    {n : A → ℕ} (hn : Computable n) : IsHomogeneousCondition e fun a i x => {y | P a i x y}.encard ≤ n a := by
  obtain ⟨r, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  intro N
  have h1 : frameInProof e fun a i V => P a i (fun k => V (r + (n a * r + N k))) fun k => V (ε k) :=
    h.finrankIdentity (n := fun a => Sum.elim (fun k => r + (n a * r + N k)) fun k => ε k) (by
      rintro (k | k)
      · exact affineHeightIdeal.add (Computable.const _) (affineHeightIdeal.add (affineHeightIdeal.mul hn (Computable.const _))
          (Computable.const _))
      · exact Computable.const _)
  have h2 : frameInProof e fun a i V => ∃ j < n a, ∀ k, V (ε k) = V (r + (j * r + ε k)) :=
    frameInProof.computableLt (P := fun x i V => ∀ k, V (ε k) = V (r + (x.2 * r + ε k)))
      (frameInProof.frameGt_2 fun k => (subringInProof_7.existsArithmeticAbelianHeights (Computable.const _)).eq (subringInProof_7.existsArithmeticAbelianHeights (affineHeightIdeal.add (Computable.const _)
        (affineHeightIdeal.add (affineHeightIdeal.mul Computable.snd (Computable.const _)) (Computable.const _))))) hn
  have h3 := (frameGt_135 ε (Q := fun a i V y => ¬ (P a i (fun k => V (n a * r + N k)) y →
    ∃ j < n a, ∀ k, y k = V (j * r + ε k))) (h1.instMaxInProof h2).negDotProduct).negDotProduct
  refine (h3.padicAlgClIdentity_2 (affineHeightIdeal.mul hn (Computable.const r))).congr fun a i v => ?_
  refine Iff.trans ?_ (iffEncard 0 _ _).symm
  simp only [not_exists, not_not]
  constructor
  · rintro ⟨w, hw, q⟩
    simp only [addIdentity_51 hw] at q
    exact ⟨fun j k => eNNRealIdentity w v (j * r + ε k), fun y hy => (q y hy).imp fun j p => ⟨p.1, funext p.2⟩⟩
  · rintro ⟨W, q⟩
    let w := (List.range (n a * r)).map fun m =>
      if c : m % r < r then W (m / r) (ε.symm ⟨_, c⟩) else 0
    have hw : w.length = n a * r := by simp [w]
    refine ⟨w, hw, fun y hy => ?_⟩
    simp only [addIdentity_51 hw] at hy
    refine (q y hy).imp fun j p => ⟨p.1, fun k => ?_⟩
    have l := (ε k).2
    have m1 : (j * r + ε k) % r = ε k := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l]
    have prodEqMul : (j * r + ε k) / r = j := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt l, zero_add]
    rw [p.2, computableEq _ (by rw [hw]; nlinarith [p.1])]
    simp [w, m1, prodEqMul]

macro "tmn" : tactic => `(tactic| repeat' first
  | assumption | exact matrixInProof_24.existsArithmeticAbelianHeights _ | exact matrixInProof_24.aevalIff | exact matrixInProof_24.ackMembership | exact matrixInProof_24.ofNatGt _
  | refine matrixInProof_24.add ?_ ?_ | refine matrixInProof_24.intermediateFieldGt ?_ ?_ | refine matrixInProof_24.mul ?_ ?_ | refine matrixInProof_24.evalLePow ?_ ?_
  | refine matrixInProof_24.existsCharZeroIsAlgClosed ?_ | refine matrixInProof_24.fderivIdentity ?_ | refine matrixInProof_24.pow ?_ (Computable.const _)
  | refine matrixInProof_24.submonoidGtSum fun _ => ?_ | refine matrixInProof_24.matrixGtProd fun _ => ?_)

macro "macroTactic_3" : tactic => `(tactic| repeat' first
  | assumption | exact IsHomogeneousCondition.inlIdentity _ _ | exact IsHomogeneousCondition.inlIdentityIffIntermediateField _
  | refine IsHomogeneousCondition.negDotProduct ?_ | refine IsHomogeneousCondition.depGt ?_ ?_ | refine IsHomogeneousCondition.instLogDetMax_2 ?_ ?_ | refine IsHomogeneousCondition.iff ?_ ?_
  | refine IsHomogeneousCondition.instMaxInProof ?_ ?_ | refine IsHomogeneousCondition.computableGt_81 ?_ | refine IsHomogeneousCondition.reindexElimGt ?_ | refine IsHomogeneousCondition.computableGtGt ?_
  | refine IsHomogeneousCondition.computableGt_16 ?_ | refine IsHomogeneousCondition.all ?_ | refine IsHomogeneousCondition.ex ?_
  | refine IsHomogeneousCondition.frameGt_2 fun _ => ?_ | refine IsHomogeneousCondition.frameGt_7 fun _ => ?_ | exact IsHomogeneousCondition.mulEqSubring _)

example : IsHomogeneousCondition e fun (_ : A) i (x : Fin 2 → Ω i) => ∀ y : Fin 2 → Ω i, y ≠ 0 → ∃ z : Fin 2 → Ω i,
    ∀ k : Fin 3, z = y ∨ (fun j => x j) = z ∧ k = 0 := by
  macroTactic_3

end ComputableAlgebraicNumbers
