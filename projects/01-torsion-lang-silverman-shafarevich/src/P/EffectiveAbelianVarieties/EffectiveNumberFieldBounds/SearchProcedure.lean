import P.EffectiveAbelianVarieties.EffectiveNumberFieldBounds.ClassesTable

namespace ExplicitAbelianVarieties.ComputableConditionCondition

open ThetaCharacteristics.K GaloisIsCommMonObjOfIsProperOfTheory ComputableAlgebraicNumbers.affineHeightIdeal ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory IntermediateField

abbrev SearchProcedureImpl : Type := (ℕ × ℕ) × (List ℕ × List (List AlgebraicNumbers) × List AlgebraicNumbers) × List (List AlgebraicNumbers) × List AlgebraicNumbers × List (List AlgebraicNumbers)

noncomputable def classesTable_2 (g : ℕ) (x : SearchProcedureImpl) : SpacePtsConditionCondition g x.1.1 x.1.2 :=
  classesTable g x.1.1 x.1.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def searchProcedure_3 (g k m j T d : ℕ) (S : List AlgebraicNumbers) : List SearchProcedureImpl := [(k, m)] ×ˢ ((List.range (k ^ g * k ^ g)).sublists' ×ˢ
  flatMapInProof (flatMapInProof S ((16 * k) ^ g * (16 * k) ^ g)) T ×ˢ flatMapInProof S (8 ^ g * 8 ^ g)) ×ˢ
    flatMapInProof (flatMapInProof S T) m ×ˢ flatMapInProof S m ×ˢ flatMapInProof (flatMapInProof S (m ^ d)) j

noncomputable def algebraMapIff (d m : ℕ) (Q : List AlgebraicNumbers) : List (AlgebraicNumbers × List ℕ) :=
  (List.range (m ^ d)).map fun c => (Q.getD c 0, (List.range d).map (signType m c))

theorem coneInProof_13 {g n : ℕ} {x : SearchProcedureImpl} {K : snocLast} (l : x.2.2.2.1.length = x.1.2) (v : (classesTable_2 g x).IsAdmissibleImpl K n)
    (A : OverSpecGrpGaloisData K) (h : (classesTable_2 g x).DenMinpolyCondition A) :
    XIdentityGetCondition (x.2.2.2.1, x.2.2.2.2.map (algebraMapIff (denseInProof g (16 * x.1.1)) x.1.2)) A := by
  obtain ⟨⟨k, m⟩, c, V, O, F⟩ := x
  obtain rfl : O.length = m := l
  have o : O.get = fun i => O.getD i.1 0 := funext fun i => by simp
  obtain ⟨ch, p, q⟩ := h
  refine ⟨List.forall_mem_iff_get.2 (o ▸ v.mvPolynomialDistinct.1), List.forall_mem_map.2 fun Q m => List.forall_mem_map.2
    ((rangeIff_5 finFunctionFinEquiv).1 (List.forall_mem_map.1 v.mvPolynomialDistinct.2 Q m)), ch, o ▸ p, fun y =>
      (q y).trans (and_congr_right' (List.forall_mem_map.trans (Iff.symm (List.forall_mem_map.trans
        (forall₂_congr fun Q _ => Eq.congr_left (.symm ?_))))))⟩
  have s : ∀ t (f : ℕ → AlgebraicNumbers), ((List.range t).map f).sum = ∑ i : Fin t, f i := fun _ => Finset.sum_range
  have s' : ∀ t (f : ℕ → AlgebraicNumbers), ((List.range t).map f).prod = ∏ i : Fin t, f i := fun _ => Finset.prod_range
  simp only [algebraMapIff, List.map_map, s, s', Function.comp_apply]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by
    simp only [signTypeIdentity]
    simp [subInProof_8]

theorem encIdentity {g k m n : ℕ} {K : snocLast} {c : SpacePtsConditionCondition g k m} (v : c.IsAdmissibleImpl K n) {S : List AlgebraicNumbers}
    (h : ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨ (∃ Q ∈ c.formsImpl, ∃ μ, Q μ = z) → z ∈ S) :
    ∃ y, ((k, m), y) ∈ searchProcedure_3 g k m c.formsImpl.length ((16 * k * denseInProof_2 g k) ^ g * (16 * k * denseInProof_2 g k) ^ g)
      (denseInProof g (16 * k)) S ∧ classesTable_2 g ((k, m), y) = c := by
  classical
  have r {ι : Type} {t : ℕ} (e : ι ≃ Fin t) {w : ι → AlgebraicNumbers} (o : ∀ b, w b ∈ S) : ∃ u ∈ flatMapInProof S t, subInProof_8 e u = w :=
    pointsNeMvPolynomial e (ρ := id) 0 fun b => ⟨_, o b, rfl⟩
  have : NeZero (16 * k * denseInProof_2 g k) := ⟨by simp [denseInProof_2, denseInProof, v.ne_zero]⟩
  obtain ⟨z₁, z₂⟩ := v.zero 0 rfl
  have b {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, Nat.pos_of_ne_zero v.ne_zero]
  obtain ⟨W, w₁, w₂⟩ := pointsNeMvPolynomial (finFunctionFinEquivProdCongr _ _) [] fun l => r (finFunctionFinEquivProdCongr _ _) fun b => h _ (.inl ⟨l, b, rfl⟩)
  obtain ⟨ν, n₁, n₂⟩ := r (finFunctionFinEquivProdCongr g 8) fun a => h _ (.inl ⟨_, _, z₂ a (fun i => ⟨_, b (i := a.1 i)⟩,
    fun i => ⟨_, b (i := a.2 i)⟩) (by simp [SpanBoundArithmeticActionCondition.up, funext_iff])⟩)
  obtain ⟨V, v₁, v₂⟩ := pointsNeMvPolynomial (.refl _) [] fun i => r (finFunctionFinEquivProdCongr _ _) fun l => h _ (.inr (.inl ⟨i, l, rfl⟩))
  obtain ⟨O, o₁, o₂⟩ := r (.refl _) fun i => h _ (.inr (.inl ⟨i, _, z₁ i⟩))
  choose! f f₁ f₂ using fun Q (o : Q ∈ c.formsImpl) => r finFunctionFinEquiv fun μ => h _ (.inr (.inr ⟨Q, o, μ, rfl⟩))
  refine ⟨(((List.range (k ^ g * k ^ g)).filter fun x => ∃ a ∈ c.classes, (finFunctionFinEquivProdCongr g k a : ℕ) = x, W, ν), V, O,
    c.formsImpl.map f), ?_, ?_⟩
  · simp only [searchProcedure_3, List.mem_product, List.mem_singleton, List.mem_sublists', List.filter_sublist, w₁, n₁, v₁, o₁,
      true_and]
    exact flatMapIff.2 ⟨List.length_map _, List.forall_mem_map.2 f₁⟩
  · cases c
    rw [classesTable_2, classesTable, SpacePtsConditionCondition.mk.injEq]
    exact ⟨by simp [Fin.val_inj, -Prod.exists], w₂, n₂, v₂, o₂,
      List.map_map.trans ((List.map_congr_left f₂).trans (List.map_id' _))⟩

variable {α : Type} [Primcodable α]

theorem computableGt_19 {β γ : Type} [Primcodable β] [Primcodable γ] {l : α → List β} {l' : α → List γ}
    (h : Computable l) (h' : Computable l') : Computable fun a => l a ×ˢ l' a :=
  computableGtFlatMap h (h := fun a b => (l' a).map (Prod.mk b)) (by fun_prop)

variable [Primcodable AlgebraicNumbers] {g k m j T d : α → ℕ}

theorem computableGtSearchProcedure_2 {S : α → List AlgebraicNumbers} (hg : Computable g) (hk : Computable k) (hm : Computable m)
    (hj : Computable j) (hT : Computable T) (hd : Computable d) (hS : Computable S) :
    Computable fun a => searchProcedure_3 (g a) (k a) (m a) (j a) (T a) (d a) (S a) :=
  have N := pow (mul (const 16) hk) hg
  (computableGt_19 (logGtRec (const []) (evalEqZero hk hm)) (computableGt_19 (computableGt_19
    (computableGtSublists (computableGtRange_3 hg hk)) (computableGt_19 (computableGtFlatMap_3 (computableGtFlatMap_3 hS (mul N N)) hT)
      (computableGtFlatMap_3 hS (mul (pow (const 8) hg) (pow (const 8) hg))))) (computableGt_19
        (computableGtFlatMap_3 (computableGtFlatMap_3 hS hT) hm) (computableGt_19 (computableGtFlatMap_3 hS hm)
          (computableGtFlatMap_3 (computableGtFlatMap_3 hS (pow hm hd)) hj))))).of_eq fun _ => (searchProcedure_3.eq_1 ..).symm

theorem computableGt_33 {F : α → List (List AlgebraicNumbers)} (hd : Computable d) (hm : Computable m) (hF : Computable F) :
    Computable fun a => (F a).map (algebraMapIff (d a) (m a)) := by
  have := pow hm hd
  unfold algebraMapIff
  refine map hF (map (computableGtRange (this.comp .fst)) ?_)
  fun_prop

end ComputableConditionCondition

open ComputableConditionCondition GaloisIsCommMonObjOfIsProperOfTheory ComputableAlgebraicNumbers.affineHeightIdeal IntermediateField

theorem subalgebraMatrixComputable_2 (h : ∀ [Primcodable AlgebraicNumbers], ComputableAlgebraicNumbersCondition → PrimcodableAlgebraicNumbersTableData) : PrimcodableAlgebraicNumbersCondition_2 := by
  intro _ c
  classical
  have : PrimcodableAlgebraicNumbersClass := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := ComputableAlgebraicNumbers.AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIff
  have π : Computable fun x : ((AlgebraicNumbers × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := computableGt (snd .fst)
  have T := pow (mul (mul (const 16) (computableGt .snd)) (computableGt_10 π (computableGt .snd))) π
  have H := computableGtRange (add (snd (Computable.snd (α := AlgebraicNumbers × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computableGtFlatMap_2 (computableGt_19 H (computableGt_19 H H)) (computableGtSearchProcedure_2 π
    (computableGt .snd) (computableGt (snd .snd)) (snd (snd .snd)) (mul T T) (computableGtMul_3 π (computableGt .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : ((AlgebraicNumbers × ℕ) × ℕ × ℕ) × SearchProcedureImpl => x.2.2 := snd .snd
  have v : ComputablePred fun x : ((AlgebraicNumbers × ℕ) × ℕ × ℕ) × SearchProcedureImpl => (classesTable_2 x.1.2.1 x.2).IsAdmissibleImpl ℚ⟮x.1.1.1⟯ x.1.1.2 :=
    computablePredGtClassesTable (h c) (computableGt (snd .fst)) (computableGt (computableGt .snd)) (snd (computableGt .snd)) (snd (computableGt .fst)) (computableGt (computableGt x))
      (computableGt (snd (computableGt x))) (computableGt (snd x)) (snd (snd (snd x))) (snd (snd (computableGt x))) (computableGt (snd (snd x))) (computableGt (computableGt .fst))
  refine ⟨_, computableGt_12 (computableGtFilter_2 L (computablePredGt_2 v (computablePredIdentity (computableGt_3 (computableGt (snd (snd x)))) (snd (computableGt .snd)))))
    (evalEqZero (computableGt (snd (snd x))) (computableGt_33 (computableGtMul_3 (computableGt (snd .fst))
      (computableGt (computableGt .snd))) (snd (computableGt .snd)) (snd (snd (snd x))))), fun α n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c v o => ?_⟩
  · rintro _ ⟨y, ⟨-, v, l⟩, rfl⟩
    exact ⟨_, _, _, v, coneInProof_13 l v⟩
  · obtain ⟨y, p, rfl⟩ := encIdentity v fun z q => (s H z).2 (o.2 z q)
    have l := (ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory.flatMapIff.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩, v, l⟩,
      coneInProof_13 l v⟩

end ExplicitAbelianVarieties
