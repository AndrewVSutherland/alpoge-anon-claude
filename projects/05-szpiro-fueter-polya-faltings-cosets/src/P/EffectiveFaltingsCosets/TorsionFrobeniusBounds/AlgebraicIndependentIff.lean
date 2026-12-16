module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero
open MvPolynomial Arithmetic.V.EffectiveForm

variable (S : UltrafilterTendstoTendstoCharZero) {L : Type} [Field L] [CharZero L] [Algebra S.k L] {τ : Type} [Fintype τ]

private theorem oneLeG_3 {σ : Type} {t : σ → L} {g : ℕ} (h : Exceptional g t) : 1 ≤ g := by
  obtain ⟨H, hH, hb, hz⟩ := h
  by_contra hg
  have h0 : H.totalDegree = 0 := by have := hb.1; omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at hz
  exact hH (by rw [h0, hz, map_zero])

theorem algOfSizeAlgebraMap {g : ℕ} {θ : S.k} (hS : S.GenCardCondition g θ) (y : τ → L) :
    AlgOfSize g y (algebraMap S.k L θ) := by
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨μ, hμ, hb, hz⟩ := hD.2.1
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, fun h => hμ ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap S.k L θ) y) ∘ fun _ : Unit => (none : Option τ)) =
        algebraMap S.k L ∘ fun _ => θ := rfl
    rw [this, aeval_algebraMap_apply, hz, map_zero]

theorem algOfSizeAeval_2 {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) {g : ℕ} {y : τ → L} (hy : AlgebraicIndependent ℚ y)
    {n : Type} (w : n → L) (hw : ∀ i, AlgOfSize g y (w i)) {a b : MvPolynomial n ℤ} (ha : Bounded g a)
    (hb : Bounded g b) (h0 : aeval w b ≠ 0) : AlgOfSize (G g) y (aeval w a / aeval w b) :=
  (hG { K := L, τ := τ, y := y, indep := hy } g n).1 w _ hw ⟨a, b, ha, hb, h0, mul_div_cancel₀ _ h0⟩

private theorem existsAevalConditionAlgOfSize_8 {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) {g : ℕ} {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {n : Type} (w : n → L) (hw : ∀ i, AlgOfSize g y (w i))
    (a : Fin (S.r + 1) → MvPolynomial n ℤ) (ha : ∀ l, Bounded g (a l)) {P : S.G.Point L}
    (hP : P.SrcCompatAevalIffTgtData fun l => aeval w (a l)) : ∃ o z, S.ω.AevalCondition o z ∧ P.SrcCompatAevalIffTgtData z ∧ ∀ l, AlgOfSize (G g) y (z l) := by
  obtain ⟨o, ho, h0⟩ := hP.interiorInProof
  have hP' := hP.smul (inv_ne_zero h0)
  refine ⟨o, (aeval w (a o))⁻¹ • fun l => aeval w (a l), ⟨ho, ?_, fun i => hP'.aevalIffEval S.homogeneous i⟩,
    hP', fun l => ?_⟩
  · simp [h0]
  · have := algOfSizeAeval_2 hG hy w hw (ha l) (ha o) h0
    simpa [div_eq_inv_mul] using this

theorem existsAevalConditionAlgOfSize_12 {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) {g : ℕ} {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {P : S.G.Point L} {x : Fin (S.r + 1) → L} (hx : P.SrcCompatAevalIffTgtData x)
    (hs : ∀ l, AlgOfSize g y (x l)) :
    ∃ o z, S.ω.AevalCondition o z ∧ P.SrcCompatAevalIffTgtData z ∧ ∀ l, AlgOfSize (G g) y (z l) := by
  have h1 : 1 ≤ g := oneLeG_3 (hs 0)
  exact existsAevalConditionAlgOfSize_8 S hG hy x hs (fun l => X l) (fun l => (boundedDegreeMvPolynomial l).mono h1) (by simpa using hx)

private theorem aevalIdentity_493 (θ : S.k) (x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → L)
    (q : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ) :
    aeval x (aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q :
        MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) =
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k L θ) x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem existsAevalConditionAlgOfSize_4 {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) {g m : ℕ} (hgm : g ≤ m) {θ : S.k}
    (hS : S.GenCardCondition g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.Point L}
    {x x' : Fin (S.r + 1) → L} (hx : P.SrcCompatAevalIffTgtData x) (hx' : Q.SrcCompatAevalIffTgtData x') (hs : ∀ l, AlgOfSize m y (x l))
    (hs' : ∀ l, AlgOfSize m y (x' l)) :
    ∃ o z, S.ω.AevalCondition o z ∧ (P - Q).SrcCompatAevalIffTgtData z ∧ ∀ l, AlgOfSize (G m) y (z l) := by
  obtain ⟨j, l₀, hj⟩ := S.G.complete L P Q x x' hx hx'
  obtain ⟨_, -, hframesInProof⟩ := id hS
  choose q hq hqe using hframesInProof j
  have hsub : (P - Q).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim x x') (S.G.law j l) := S.G.sound L P Q x x' hx hx' j l₀ hj
  have hsubImpl : (P - Q).SrcCompatAevalIffTgtData fun l =>
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k L θ) (Sum.elim x x')) (q l) := by
    convert hsub using 2 with l
    rw [← hqe l, aevalIdentity_493]
  refine existsAevalConditionAlgOfSize_8 S hG hy _ (fun o => ?_) q (fun l => (hq l).mono hgm) hsubImpl
  rcases o with _ | i | i
  · exact (algOfSizeAlgebraMap S hS y).mono hgm
  · exact hs i
  · exact hs' i

theorem existsAevalConditionAlgOfSize_3 {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) {g : ℕ} {θ : S.k} (hS : S.GenCardCondition g θ)
    {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.Point L} {x x' : Fin (S.r + 1) → L} (hx : P.SrcCompatAevalIffTgtData x)
    (hx' : Q.SrcCompatAevalIffTgtData x') (hs : ∀ l, AlgOfSize g y (x l)) (hs' : ∀ l, AlgOfSize g y (x' l)) :
    ∃ o z, S.ω.AevalCondition o z ∧ (P - Q).SrcCompatAevalIffTgtData z ∧ ∀ l, AlgOfSize (G g) y (z l) :=
  existsAevalConditionAlgOfSize_4 S hG le_rfl hS hy hx hx' hs hs'

private theorem existsAevalConditionAlgOfSize_9 {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (hG' : ValuationCondition G) {g m : ℕ} (hgm : g ≤ m)
    {θ : S.k} (hS : S.GenCardCondition g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P : S.G.Point L}
    {x : Fin (S.r + 1) → L} (hx : P.SrcCompatAevalIffTgtData x) (hs : ∀ l, AlgOfSize m y (x l)) :
    ∃ o z, S.ω.AevalCondition o z ∧ (-P).SrcCompatAevalIffTgtData z ∧ ∀ l, AlgOfSize (G^[2] m) y (z l) := by
  obtain ⟨-, z, -, hz, hzs⟩ := existsAevalConditionAlgOfSize_4 S hG hgm hS hy hx hx hs hs
  have hm : m ≤ G m := (hG'.valuationStrictBound_2 m).le
  obtain ⟨o, w, hw, hMvPolynomialEqZero_2, hws⟩ := existsAevalConditionAlgOfSize_4 S hG (hgm.trans hm) hS hy hz hx hzs fun l => (hs l).mono hm
  exact ⟨o, w, hw, by simpa using hMvPolynomialEqZero_2, hws⟩

private theorem existsAevalConditionAlgOfSize_7 {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (hG' : ValuationCondition G) {g m : ℕ} (hgm : g ≤ m)
    {θ : S.k} (hS : S.GenCardCondition g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.Point L}
    {x x' : Fin (S.r + 1) → L} (hx : P.SrcCompatAevalIffTgtData x) (hx' : Q.SrcCompatAevalIffTgtData x') (hs : ∀ l, AlgOfSize m y (x l))
    (hs' : ∀ l, AlgOfSize m y (x' l)) :
    ∃ o z, S.ω.AevalCondition o z ∧ (P + Q).SrcCompatAevalIffTgtData z ∧ ∀ l, AlgOfSize (G^[3] m) y (z l) := by
  obtain ⟨-, z, -, hz, hzs⟩ := existsAevalConditionAlgOfSize_9 S hG hG' hgm hS hy hx' hs'
  have hm : m ≤ G^[2] m := hG'.bLePow 2 m
  obtain ⟨o, w, hw, hMvPolynomialEqZero_2, hws⟩ := existsAevalConditionAlgOfSize_4 S hG (hgm.trans hm) hS hy hx hz (fun l => (hs l).mono hm) hzs
  exact ⟨o, w, hw, by simpa [sub_eq_add_neg] using hMvPolynomialEqZero_2, hws⟩

theorem existsAevalConditionAlgOfSize_6 {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (hG' : ValuationCondition G) {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P : S.G.Point L} {x : Fin (S.r + 1) → L}
    (hx : P.SrcCompatAevalIffTgtData x) (hs : ∀ l, AlgOfSize g y (x l)) :
    ∃ o z, S.ω.AevalCondition o z ∧ (-P).SrcCompatAevalIffTgtData z ∧ ∀ l, AlgOfSize (G^[2] g) y (z l) :=
  existsAevalConditionAlgOfSize_9 S hG hG' le_rfl hS hy hx hs

theorem existsAevalConditionAlgOfSize_2 {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (hG' : ValuationCondition G) {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {P Q : S.G.Point L}
    {x x' : Fin (S.r + 1) → L} (hx : P.SrcCompatAevalIffTgtData x) (hx' : Q.SrcCompatAevalIffTgtData x') (hs : ∀ l, AlgOfSize g y (x l))
    (hs' : ∀ l, AlgOfSize g y (x' l)) :
    ∃ o z, S.ω.AevalCondition o z ∧ (P + Q).SrcCompatAevalIffTgtData z ∧ ∀ l, AlgOfSize (G^[3] g) y (z l) :=
  existsAevalConditionAlgOfSize_7 S hG hG' le_rfl hS hy hx hx' hs hs'

private theorem existsAevalConditionAlgOfSize_11 {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (hG' : ValuationCondition G) {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) (n : ℕ)
    (P : Fin (n + 1) → S.G.Point L) (x : Fin (n + 1) → Fin (S.r + 1) → L) (hx : ∀ i, (P i).SrcCompatAevalIffTgtData (x i))
    (hs : ∀ i l, AlgOfSize g y (x i l)) :
    ∃ o z, S.ω.AevalCondition o z ∧ (∑ i, P i).SrcCompatAevalIffTgtData z ∧ ∀ l, AlgOfSize (G^[3 * (n + 1)] g) y (z l) := by
  induction n with
  | zero =>
    obtain ⟨o, z, hz, hPz, hzs⟩ := existsAevalConditionAlgOfSize_12 S hG hy (hx 0) (hs 0)
    refine ⟨o, z, hz, by simpa using hPz, fun l => (hzs l).mono ?_⟩
    exact hG'.powLeSize (i := 1) (by norm_num) le_rfl
  | succ n ih =>
    obtain ⟨-, z, -, hz, hzs⟩ := ih (fun i => P i.castSucc) (fun i => x i.castSucc) (fun i => hx _) fun i => hs _
    have hm : g ≤ G^[3 * (n + 1)] g := hG'.bLePow _ g
    obtain ⟨o, w, hw, hMvPolynomialEqZero_2, hws⟩ := existsAevalConditionAlgOfSize_7 S hG hG' hm hS hy hz (hx (Fin.last _)) hzs
      fun l => (hs _ l).mono hm
    refine ⟨o, w, hw, by rw [Fin.sum_univ_castSucc]; exact hMvPolynomialEqZero_2, fun l => ?_⟩
    have e : 3 * (n + 1 + 1) = 3 + 3 * (n + 1) := by ring
    rw [e, Function.iterate_add_apply]
    exact hws l

theorem existsAevalConditionAlgOfSize {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (hG' : ValuationCondition G) {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {n : ℕ} (hn : 0 < n)
    (P : Fin n → S.G.Point L) (x : Fin n → Fin (S.r + 1) → L) (hx : ∀ i, (P i).SrcCompatAevalIffTgtData (x i))
    (hs : ∀ i l, AlgOfSize g y (x i l)) :
    ∃ o z, S.ω.AevalCondition o z ∧ (∑ i, P i).SrcCompatAevalIffTgtData z ∧ ∀ l, AlgOfSize (G^[3 * n] g) y (z l) := by
  cases n with
  | zero => omega
  | succ n => exact existsAevalConditionAlgOfSize_11 S hG hG' hS hy n P x hx hs

theorem existsAevalConditionAlgOfSize_5 {G : ℕ → ℕ} (hG : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (hG' : ValuationCondition G) {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) {y : τ → L} (hy : AlgebraicIndependent ℚ y) {m : ℕ} (hm : 0 < m) {P : S.G.Point L}
    {x : Fin (S.r + 1) → L} (hx : P.SrcCompatAevalIffTgtData x) (hs : ∀ l, AlgOfSize g y (x l)) :
    ∃ o z, S.ω.AevalCondition o z ∧ (m • P).SrcCompatAevalIffTgtData z ∧ ∀ l, AlgOfSize (G^[3 * m] g) y (z l) := by
  obtain ⟨o, z, h1, h2, h3⟩ := existsAevalConditionAlgOfSize S hG hG' hS hy hm (fun _ => P) (fun _ => x) (fun _ => hx)
    fun _ => hs
  exact ⟨o, z, h1, by simpa using h2, h3⟩

theorem algebraicIndependentGtAlgOfSize {G : ℕ → ℕ} (hG : SizeCalculus.InrInlCarrier G) (hG' : ValuationCondition G) {g : ℕ} {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) (hτ : Fintype.card τ ≤ g) (x : Fin (S.r + 1) → L) (hr : S.r + 1 ≤ g)
    (hs : ∀ l, AlgOfSize g y (x l)) :
    ∃ T : Finset (Fin (S.r + 1)), AlgebraicIndependent ℚ (fun t : T => x t) ∧
      ∀ l, AlgOfSize (G g) (fun t : T => x t) (x l) := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun T : Finset (Fin (S.r + 1)) => AlgebraicIndepOn ℚ x (T : Set (Fin (S.r + 1))))
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty]; exact algebraicIndependent_empty_type⟩⟩
  have hTi : AlgebraicIndepOn ℚ x (T : Set (Fin (S.r + 1))) := (Finset.mem_filter.1 hT).2
  refine ⟨T, hTi, fun l => ?_⟩
  by_cases hl : l ∈ T
  · refine ⟨X none - X (some ⟨l, hl⟩), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp⟩
    exact ((boundedDegreeMvPolynomial _).intermediateFieldGt (boundedDegreeMvPolynomial _)).mono (hG'.addBound_4 g |>.trans' (by omega))
  · refine hG { K := L, τ := τ, y := y, indep := hy } g (Option T) _ ⟨hτ, ?_, fun o => ?_⟩ fun hind => ?_
    · have : T.card ≤ S.r := by
        have := Finset.card_le_card (Finset.subset_univ T)
        have h2 : T ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ T, fun h => hl (h ▸ Finset.mem_univ l)⟩
        have := Finset.card_lt_card h2
        simp at this
        omega
      simp
      omega
    · rcases o with _ | t
      · exact hs l
      · exact hs t
    · have htrImpl := (AlgebraicIndependent.option_iff.1 hind).2
      have hinsImpl : AlgebraicIndepOn ℚ x (insert l (T : Set (Fin (S.r + 1)))) :=
        hTi.insert (by rwa [Set.image_eq_range])
      have := hmax (insert l T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hinsImpl⟩)
      rw [Finset.card_insert_of_notMem hl] at this
      omega

theorem algebraicIndependentIff [Algebra S.E L] {n : Type} (x : n → L) :
    AlgebraicIndependent S.E x ↔ AlgebraicIndependent ℚ x := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  exact ⟨fun h => h.restrictScalars (algebraMap ℚ S.E).injective, fun h => h.extendScalars S.E⟩

end Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero
