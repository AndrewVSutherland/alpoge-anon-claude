module

public import P.EffectiveFunctionFields.PlaceDeterminants.BoundConditionCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open Fintype (card)

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (0 : K) := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · simp [MvPolynomial.support_X]
    exact Nat.one_le_two_pow

private theorem leAddRightLeSelfPowLe {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g ≤ G' g ∧ G g ≤ G' g ∧ G (G g) ≤ G' g :=
  ⟨(hG.1.bLePow 99 g).trans (hG.2 g),
    (hG.1.powLeSize (i := 1) (by norm_num) le_rfl).trans (hG.2 g),
    (hG.1.powLeSize (i := 2) (by norm_num) le_rfl).trans (hG.2 g)⟩

private theorem sumIdentity_9 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (v : ι → Derivation ℚ K K) (x : K) : (∑ a ∈ s, c a • v a) x = ∑ a ∈ s, c a * v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

variable (X : EtaleCoordinates)

private abbrev indepInProof_4 (g : ℕ) (hS : X.CardNatAbsCondition g) : FieldCharZeroCharZeroQuotData :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }

private theorem dEqZero_24 (hV : CharZeroIntermediateFieldCondition_6) (d : Derivation ℚ X.K X.K)
    (hκ : ∀ x ∈ X.κ, d x = 0) (hT : ∀ i, d (X.T i) = 0) : d = 0 := by
  rw [hV X.K X.κ X.s X.T X.D X.basis ⟨fun i => X.vertical i, X.dual⟩ d hκ]
  simp [hT]

private theorem sumEqZero_33 (w : Fin X.s → X.K) : ∀ x ∈ X.κ, (∑ j, w j • X.D j) x = 0 := by
  intro x hx
  rw [sumIdentity_9]
  simp [X.vertical _ x hx]

private theorem sumIdentity_271 (w : Fin X.s → X.K) (i : Fin X.s) : (∑ j, w j • X.D j) (X.T i) = w i := by
  rw [sumIdentity_9]
  simp [X.dual]

private theorem coeffEqZero_2 (hV : CharZeroIntermediateFieldCondition_6) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (hvImpl : LinearIndependent X.K v) (c : κ → X.K)
    (hc : ∀ i, ∑ a, c a * v a (X.T i) = 0) : c = 0 := by
  have h0 : ∑ a, c a • v a = 0 := dEqZero_24 X hV _
    (fun x hx => by rw [sumIdentity_9]; simp [hκ _ x hx]) (fun i => by rw [sumIdentity_9]; exact hc i)
  funext a
  exact Fintype.linearIndependent_iff.1 hvImpl c h0 a

private theorem finrankLeNcard (hV : CharZeroIntermediateFieldCondition_6) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (hvImpl : LinearIndependent X.K v) : card κ ≤ X.s := by
  let L : Derivation ℚ X.K X.K →ₗ[X.K] (Fin X.s → X.K) :=
    { toFun := fun d i => d (X.T i)
      map_add' := fun d e => by ext i; simp
      map_smul' := fun c d => by ext i; simp }
  have hL : LinearIndependent X.K (L ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := coeffEqZero_2 X hV v hκ hvImpl c (fun i => by
      have := congrFun hc i
      simpa [L, Finset.sum_apply] using this)
    exact fun a => congrFun h a
  simpa using hL.fintype_card_le_finrank

private theorem algOfSize_13 {G : ℕ → ℕ} (hL : SizeCalculus.ModelCondition G) {g : ℕ} (hS : X.CardNatAbsCondition g) {κ : Type}
    (v : κ → Derivation ℚ X.K X.K) (transcendentalAlgebraMap_9 : X.LinearIndependentCondition g v) (a : κ) (f : X.K) (hf : AlgOfSize g X.y f) :
    AlgOfSize (G g) X.y (v a f) := by
  have hS' : Arithmetic.V.EffectiveForm.Field.SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w := hS
  have hcard := hS'.card_le
  have h1 : card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  refine hL.2.2.2.2.2.2.2.1 (indepInProof_4 X g hS) g (v a) f ⟨h1, h1, ?_⟩ hf
  rintro (k | i)
  · have hmem : X.c (X.j k) ∈ X.κ := by
      rw [hS'.base]
      exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
    show AlgOfSize g X.y (v a (X.c (X.j k)))
    rw [transcendentalAlgebraMap_9.1 a _ hmem]
    have : 0 < card (Fin X.m ⊕ Fin X.s) := Fintype.card_pos_iff.2 ⟨.inl k⟩
    exact algOfSize_2 _ (by omega)
  · exact transcendentalAlgebraMap_9.2.2 a i

private theorem algOfSizeCoeff {G : ℕ → ℕ} (hV : CharZeroIntermediateFieldCondition_6) (hC : SizeCalculus.MatrixMvPolynomialCondition_2 G) {g : ℕ} (hS : X.CardNatAbsCondition g)
    {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K) (transcendentalAlgebraMap_9 : X.LinearIndependentCondition g v) (c : κ → X.K)
    (hc : ∀ i, AlgOfSize g X.y ((∑ a, c a • v a) (X.T i))) (a : κ) : AlgOfSize (G g) X.y (c a) := by
  have hS' : Arithmetic.V.EffectiveForm.Field.SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w := hS
  have hsg : X.s ≤ g := by have := hS'.card_le; omega
  have hle : card κ ≤ g := (finrankLeNcard X hV v transcendentalAlgebraMap_9.1 transcendentalAlgebraMap_9.2.1).trans hsg
  obtain ⟨c', hc', heq⟩ := hC (indepInProof_4 X g hS) g ⊤ (Fin X.s) κ (fun i a => v a (X.T i))
    (fun i => (∑ a, c a • v a) (X.T i)) hle
    (fun i => ⟨⟨IntermediateField.mem_top, hc i⟩, fun a => ⟨IntermediateField.mem_top, transcendentalAlgebraMap_9.2.2 a i⟩⟩)
    ⟨c, fun i => by rw [sumIdentity_9]; simp only [mul_comm]⟩
  have h : c - c' = 0 := coeffEqZero_2 X hV v transcendentalAlgebraMap_9.1 transcendentalAlgebraMap_9.2.1 _ (fun i => by
    have h := heq i
    rw [sumIdentity_9] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h]
    simp only [mul_comm])
  rw [sub_eq_zero.1 h]
  exact (hc' a).2

private theorem xEqZero_33 {K μ : Type} [Field K] {s : ℕ} (A : μ → Fin s → K) :
    ∃ F : Finset (Fin s), (∀ t : Fin s → K, ∃ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) ∧
      ∀ f ∈ F, x f = t f) ∧
      ∀ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) → (∀ f ∈ F, x f = 0) → x = 0 := by
  classical
  let P : Finset (Fin s) → Prop := fun F => ∀ t : Fin s → K, ∃ x : Fin s → K,
    (∀ m, ∑ i, A m i * x i = 0) ∧ ∀ f ∈ F, x f = t f
  have hP0 : P ∅ := fun t => ⟨0, fun m => by simp, by simp⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have overInProof_24 : P F := (Finset.mem_filter.1 hF).2
  refine ⟨F, overInProof_24, fun x hx h0 => ?_⟩
  by_contra hNeInProof
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeInProof (funext h)
  have hIntegrableIdentity_3 : i ∉ F := fun h => hi (h0 i h)
  have hPi : P (insert i F) := by
    intro t
    obtain ⟨w, hw, withZeroInProof⟩ := overInProof_24 t
    refine ⟨w + ((t i - w i) / x i) • x, fun m => ?_, fun f hf => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hw m, zero_add]
      simp_rw [mul_left_comm (A m _)]
      rw [← Finset.mul_sum, hx m, mul_zero]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [withZeroInProof f hf, h0 f hf]
  have := hmax (insert i F) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
  rw [Finset.card_insert_of_notMem hIntegrableIdentity_3] at this
  omega

private theorem derivationIffSum {G G' : ℕ → ℕ} (hV : CharZeroIntermediateFieldCondition_6) (hG : Lift G G') (hL : SizeCalculus.ModelCondition G)
    (hC : SizeCalculus.MatrixMvPolynomialCondition_2 G) {g : ℕ} (hS : X.CardNatAbsCondition g) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (transcendentalAlgebraMap_9 : X.LinearIndependentCondition g v) (μ : Type) (A : μ → Fin X.s → X.K) (hA : ∀ m i, AlgOfSize g X.y (A m i))
    (algebraMapInProof_153 : ∀ m a, ∑ i, A m i * v a (X.T i) = 0) :
    ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.LinearIndependentCondition (G' g) (Sum.elim v u) ∧
      ∀ d : Derivation ℚ X.K X.K, d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔
        (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0 := by
  classical
  have hS' : Arithmetic.V.EffectiveForm.Field.SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w := hS
  have hsg : X.s ≤ g := by have := hS'.card_le; omega
  obtain ⟨hG1Impl, hG2Impl, hG3⟩ := leAddRightLeSelfPowLe hG g
  have hDerivativeIdentity_2 : g ≤ G g := (hG.1.valuationStrictBound_2 g).le
  obtain ⟨F, hsurj, hinj⟩ := xEqZero_33 A
  have hw : ∀ f : F, ∃ w : Fin X.s → X.K, (∀ j, AlgOfSize (G (G g)) X.y (w j)) ∧
      (∀ m, ∑ i, A m i * w i = 0) ∧ ∀ f' : F, w f' = if f' = f then 1 else 0 := by
    intro f
    have hT := hS'.size.2.2 (f : Fin X.s)
    have hint := (hL.1 (indepInProof_4 X g hS) g _ _ hT hT).2.2.2.2.2
    have h0 : AlgOfSize (G g) X.y (0 : X.K) := by simpa using hint 0 (by simp)
    have h1 : AlgOfSize (G g) X.y (1 : X.K) := by simpa using hint 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    obtain ⟨x, hx, hxF⟩ := hsurj (fun i => if i = (f : Fin X.s) then 1 else 0)
    obtain ⟨c, hc, hceq⟩ := hC (indepInProof_4 X g hS) (G g) ⊤ (μ ⊕ F) (Fin X.s)
      (Sum.elim A fun f' i => if i = (f' : Fin X.s) then 1 else 0)
      (Sum.elim 0 fun f' => if f' = f then 1 else 0)
      (by simp only [Fintype.card_fin]; omega)
      (by
        rintro (m | f')
        · exact ⟨⟨IntermediateField.mem_top, h0⟩,
            fun j => ⟨IntermediateField.mem_top, algOfSize hDerivativeIdentity_2 (hA m j)⟩⟩
        · refine ⟨⟨IntermediateField.mem_top, ?_⟩, fun j => ⟨IntermediateField.mem_top, ?_⟩⟩ <;>
            dsimp only [Sum.elim_inr] <;> split_ifs <;> assumption)
      ⟨x, by
        rintro (m | f')
        · simpa using hx m
        · simp [hxF _ f'.2]⟩
    exact ⟨c, fun j => (hc j).2, fun m => by simpa using hceq (.inl m),
      fun f' => by simpa using hceq (.inr f')⟩
  choose w hAlgOfSizeEqHsize hWBound withZeroInProof using hw
  let U : F → Derivation ℚ X.K X.K := fun f => ∑ j, w f j • X.D j
  have hLinearIndepOnIdRangeIff : ∀ f, ∀ x ∈ X.κ, U f x = 0 := fun f => sumEqZero_33 X (w f)
  have hUT : ∀ f i, U f (X.T i) = w f i := fun f => sumIdentity_271 X (w f)
  let Q : Submodule X.K (Derivation ℚ X.K X.K) :=
    { carrier := {d | (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0}
      add_mem' := by
        rintro d e ⟨hd1Impl, hd2Impl⟩ ⟨he1, he2Impl⟩
        refine ⟨fun x hx => by simp [hd1Impl x hx, he1 x hx], fun m => ?_⟩
        simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib, hd2Impl m, he2Impl m, add_zero]
      zero_mem' := ⟨fun x _ => by simp, fun m => by simp⟩
      smul_mem' := by
        rintro c d ⟨hd1Impl, hd2Impl⟩
        refine ⟨fun x hx => by simp [hd1Impl x hx], fun m => ?_⟩
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (A m _)]
        rw [← Finset.mul_sum, hd2Impl m, mul_zero] }
  let t₀ : Set (Derivation ℚ X.K X.K) := Set.range v ∪ Set.range U
  have hByIdentity_295 : t₀ ⊆ Q := by
    rintro d (⟨a, rfl⟩ | ⟨f, rfl⟩)
    · exact ⟨transcendentalAlgebraMap_9.1 a, fun m => algebraMapInProof_153 m a⟩
    · exact ⟨hLinearIndepOnIdRangeIff f, fun m => by simp only [hUT]; exact hWBound f m⟩
  have hDimEqBy_3 : ∀ d ∈ t₀, ∀ i, AlgOfSize (G' g) X.y (d (X.T i)) := by
    rintro d (⟨a, rfl⟩ | ⟨f, rfl⟩) i
    · exact algOfSize hG1Impl (transcendentalAlgebraMap_9.2.2 a i)
    · rw [hUT]
      exact algOfSize hG3 (hAlgOfSizeEqHsize f i)
  have hInjectiveIdentity_5 : Function.Injective v := transcendentalAlgebraMap_9.2.1.injective
  obtain ⟨b, hbt, hsbImpl, htbImpl, hb⟩ := exists_linearIndepOn_id_extension
    ((linearIndepOn_id_range_iff hInjectiveIdentity_5).2 transcendentalAlgebraMap_9.2.1) (Set.subset_union_left : Set.range v ⊆ t₀)
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range U)).subset (Set.sdiff_subset.trans hbt)
  let e := hfin.toFinset.equivFin.symm
  let u : Fin hfin.toFinset.card → Derivation ℚ X.K X.K := fun k => (e k : Derivation ℚ X.K X.K)
  have hu : ∀ k, u k ∈ b \ Set.range v := fun k => hfin.mem_toFinset.1 (e k).2
  have hInjectiveIdentity_31 : Function.Injective u := fun k l h => e.injective (Subtype.ext h)
  have hrange : Set.range (Sum.elim v u) = b := by
    rw [Set.Sum.elim_range]
    have : Set.range u = b \ Set.range v := by
      ext d
      constructor
      · rintro ⟨k, rfl⟩
        exact hu k
      · intro hd
        exact ⟨e.symm ⟨d, hfin.mem_toFinset.2 hd⟩, by simp [u]⟩
    rw [this, Set.union_sdiff_cancel hsbImpl]
  have hinjImpl : Function.Injective (Sum.elim v u) :=
    hInjectiveIdentity_5.sumElim hInjectiveIdentity_31 (fun a k h => (hu k).2 ⟨a, h⟩)
  have hli : LinearIndependent X.K (Sum.elim v u) := (linearIndepOn_id_range_iff hinjImpl).1 (by rw [hrange]; exact hb)
  have hspanImpl : Submodule.span X.K (Set.range (Sum.elim v u)) = Submodule.span X.K t₀ := by
    rw [hrange]
    exact le_antisymm (Submodule.span_mono hbt) (Submodule.span_le.2 htbImpl)
  have hmem : ∀ a, Sum.elim v u a ∈ t₀ := fun a => hbt (hrange.subset (Set.mem_range_self a))
  refine ⟨_, u, ⟨fun a x hx => (hByIdentity_295 (hmem a)).1 x hx, hli, fun a i => hDimEqBy_3 _ (hmem a) i⟩, fun d => ?_⟩
  rw [hspanImpl]
  constructor
  · intro hd
    exact Submodule.span_le.2 hByIdentity_295 hd
  · rintro ⟨hd1Impl, hd2Impl⟩
    have hexpImpl : d = ∑ f : F, d (X.T f) • U f := by
      rw [← sub_eq_zero]
      have hy := hinj (fun i => (d - ∑ f : F, d (X.T f) • U f) (X.T i)) (fun m => ?_) (fun f hf => ?_)
      · refine dEqZero_24 X hV _ (fun x hx => ?_) (fun i => congrFun hy i)
        simp [hd1Impl x hx, hLinearIndepOnIdRangeIff _ x hx]
      · simp only [Derivation.sub_apply, sumIdentity_9, hUT, mul_sub, Finset.sum_sub_distrib, hd2Impl m,
          zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum, mul_left_comm (A m _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hWBound _ m, mul_zero, Finset.sum_const_zero]
      · have h := fun f' : F => withZeroInProof f' ⟨f, hf⟩
        simp only at h
        simp [hUT, h]
    rw [hexpImpl]
    exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩))

theorem arithmeticInProof_213 : LiftLifCondition := by
  intro hV G G' hG hL hC X g κ _ v hS transcendentalAlgebraMap_9
  exact ⟨finrankLeNcard X hV v transcendentalAlgebraMap_9.1 transcendentalAlgebraMap_9.2.1,
    fun a f hf => algOfSize (leAddRightLeSelfPowLe hG g).2.1 (algOfSize_13 X hL hS v transcendentalAlgebraMap_9 a f hf),
    fun c hc a => algOfSize (leAddRightLeSelfPowLe hG g).2.1 (algOfSizeCoeff X hV hC hS v transcendentalAlgebraMap_9 c hc a),
    fun μ A hA algebraMapInProof_153 => derivationIffSum X hV hG hL hC hS v transcendentalAlgebraMap_9 μ A hA algebraMapInProof_153⟩

end Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
