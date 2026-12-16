import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

namespace hpreimageSubPlace

def univExistsMinImage {s : ℕ} (g : Fin s → ℝ) (i₀ : Fin s) : Fin s :=
  (Finset.univ.exists_min_image g ⟨i₀, Finset.mem_univ _⟩).choose

theorem univExistsMinImageLe {s : ℕ} (g : Fin s → ℝ) (i₀ l : Fin s) : g (univExistsMinImage g i₀) ≤ g l :=
  (Finset.univ.exists_min_image g ⟨i₀, Finset.mem_univ _⟩).choose_spec.2 l (Finset.mem_univ _)

theorem leAntisymmCiInfLeEq {s : ℕ} (g : Fin s → ℝ) (i₀ : Fin s) : ⨅ l, g l = g (univExistsMinImage g i₀) := by
  have : Nonempty (Fin s) := ⟨i₀⟩
  exact le_antisymm (ciInf_le (Set.finite_range g).bddBelow _) (le_ciInf fun l => univExistsMinImageLe g i₀ l)

def pre (E : Type) [Field E] [Algebra E AlgebraicClosureCarrier] (a : AlgebraicClosureCarrier) : E :=
  if h : subalgebraInProof E a then h.choose else 0

theorem preEqA {E : Type} [Field E] [Algebra E AlgebraicClosureCarrier] {a : AlgebraicClosureCarrier} (h : subalgebraInProof E a) :
    up (pre E a) = a := by
  unfold pre; rw [dif_pos h]; exact h.choose_spec

theorem algebraMapEqA_14 {E : Type} [Field E] [Algebra E AlgebraicClosureCarrier] {a : AlgebraicClosureCarrier} (h : subalgebraInProof E a) :
    algebraMap E AlgebraicClosureCarrier (pre E a) = a :=
  preEqA h

section

variable {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]

theorem algebraMapInProof_3 (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl AlgebraicClosureCarrier K) {n : ℤ} (c : AlgebraicClosureCarrier) {a : K} (h : P.oneLeFinrank n a) :
    P.oneLeFinrank n (algebraMap AlgebraicClosureCarrier K c * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have hc' : algebraMap AlgebraicClosureCarrier K c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [hC.unfoldVAdd AlgebraicClosureCarrier K P _ _ hc' ha, hC.ratFunc AlgebraicClosureCarrier K P c hc, zero_add]
  exact h

theorem aevalEqC (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl AlgebraicClosureCarrier K) {a : K} {c : AlgebraicClosureCarrier}
    (h : P.oneLeFinrank 1 (a - algebraMap AlgebraicClosureCarrier K c)) : P.val a = c := by
  have hex : ∃ c : AlgebraicClosureCarrier, P.oneLeFinrank 1 (a - algebraMap AlgebraicClosureCarrier K c) := ⟨c, h⟩
  have h' := hex.choose_spec
  have hvImpl : P.val a = hex.choose := by unfold PlaceImpl.val; rw [dif_pos hex]
  rw [hvImpl]
  by_contra hNeInProof
  have hd : P.oneLeFinrank 1 (algebraMap AlgebraicClosureCarrier K (hex.choose - c)) := by
    have := hC.addValuationWithTop AlgebraicClosureCarrier K P 1 _ _ h (algebraMapInProof_3 hC P (-1) h')
    convert this using 1
    simp only [map_sub, map_neg, map_one]
    ring
  have hne' : hex.choose - c ≠ 0 := sub_ne_zero.mpr hNeInProof
  rcases hd with hd | hd
  · exact hne' ((map_eq_zero _).mp hd)
  · rw [hC.ratFunc AlgebraicClosureCarrier K P _ hne'] at hd
    omega

theorem algebraMapEqSum (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl AlgebraicClosureCarrier K) {r : ℕ} (c : Fin r → AlgebraicClosureCarrier) (f : Fin r → K)
    (hf : ∀ j, P.oneLeFinrank 0 (f j)) : P.val (∑ j, c j • f j) = ∑ j, c j * P.val (f j) := by
  apply aevalEqC hC P
  have e : ∑ j, c j • f j - algebraMap AlgebraicClosureCarrier K (∑ j, c j * P.val (f j)) =
      ∑ j, algebraMap AlgebraicClosureCarrier K (c j) * (f j - algebraMap AlgebraicClosureCarrier K (P.val (f j))) := by
    simp only [map_sum, map_mul, Algebra.smul_def, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact Finset.sum_induction _ (P.oneLeFinrank 1) (fun x y hx hy => hC.addValuationWithTop AlgebraicClosureCarrier K P 1 x y hx hy)
    (Or.inl rfl) fun j _ => algebraMapInProof_3 hC P (c j) (hC.ratFunc_2 AlgebraicClosureCarrier K P (f j) (hf j))

end

section

variable {K E : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [Field E] [Algebra E AlgebraicClosureCarrier] (v : E → ℝ)
  (X : Frame AlgebraicClosureCarrier K) {s N : ℕ} (b : Fin s → AlgebraicClosureCarrier) (w : ℕ) {r : ℕ} (f : Fin r → K)

def isOpenMemTarget (Q : {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q}) : Fin s :=
  univExistsMinImage (fun l => v (pre E (Q.1.val X.x) - pre E (b l))) Q.2.2.choose

def existsNeZeroInjective (i : Fin r) (Q : {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q}) : E :=
  pre E (Q.1.val (f i)) * (pre E (Q.1.val X.x) - pre E (b (isOpenMemTarget v X b Q))) ^ w

theorem matrixEqPre (Q : Fin r → {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q}) :
    (Matrix.of fun i j => existsNeZeroInjective v X b w f i (Q j)).det =
      (∏ j, (pre E ((Q j).1.val X.x) - pre E (b (isOpenMemTarget v X b (Q j)))) ^ w) *
        (Matrix.of fun i j => pre E ((Q j).1.val (f i))).det := by
  rw [← Matrix.det_mul_row]
  congr 1
  ext i j
  simp [existsNeZeroInjective, mul_comm]

theorem valuationIdentityEqAeval (v' : AbsoluteValue AlgebraicClosureCarrier ℝ) (hv' : ∀ a, v' (up a) = v a)
    (hb : ∀ l, subalgebraInProof E (b l)) (Q : {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q})
    (hx : subalgebraInProof E (Q.1.val X.x)) :
    ⨅ l, v' (Q.1.val X.x - b l) = v (pre E (Q.1.val X.x) - pre E (b (isOpenMemTarget v X b Q))) := by
  have hg : ∀ l, v' (Q.1.val X.x - b l) = v (pre E (Q.1.val X.x) - pre E (b l)) := fun l => by
    rw [← hv']
    congr 1
    simp only [up, map_sub]
    exact (congrArg₂ (· - ·) (preEqA hx) (preEqA (hb l))).symm
  simp only [hg]
  exact leAntisymmCiInfLeEq _ _

theorem matrixIdentity_1125 (v : AbsoluteValue E ℝ) (v' : AbsoluteValue AlgebraicClosureCarrier ℝ) (hv' : ∀ a, v' (up a) = v a)
    (hb : ∀ l, subalgebraInProof E (b l)) (hx : ∀ Q : {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q}, subalgebraInProof E (Q.1.val X.x))
    (hfv : ∀ Q : {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q}, ∀ i, subalgebraInProof E (Q.1.val (f i)))
    (Q : Fin r → {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q}) :
    natDegreeEqDet v' X b w f (fun j => (Q j).1) = v (Matrix.of fun i j => existsNeZeroInjective v X b w f i (Q j)).det := by
  have hM : (Matrix.of fun i j => (Q j).1.val (f i)) =
      (algebraMap E AlgebraicClosureCarrier).mapMatrix (Matrix.of fun i j => pre E ((Q j).1.val (f i))) := by
    ext i j
    simp [preEqA (hfv _ _)]
  unfold natDegreeEqDet
  rw [matrixEqPre, map_mul, map_prod, hM, ← RingHom.map_det, hv', mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, valuationIdentityEqAeval v X b v' hv' hb (Q j) (hx (Q j))]

end

end hpreimageSubPlace

theorem hpreimageSubPlace : FrameConditionSchemeCondition_2 := by
  intro hC hpreimageSub hG hAnalyticAtLeMax N₀ N w K _ _ _ X s b hB hdegImpl hN hw r f hli hf
  obtain ⟨hfin, hsep⟩ := hG N₀ N w K X s b hB hdegImpl hN hw
  obtain ⟨Q₀, inrInProof_38, hDetDistinct_5⟩ := hsep r f hli hf
  have : Finite {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q} := hfin.to_subtype
  refine ⟨hfin.toFinset.biUnion
    (fun Q => insert (Q.val X.x) (Finset.univ.image fun i => Q.val (f i)))
    ∪ Finset.univ.image b, ?_⟩
  intro E _ _ _ hZImpl
  have hb : ∀ l, subalgebraInProof E (b l) := fun l =>
    hZImpl _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have hx : ∀ Q : {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q}, subalgebraInProof E (Q.1.val X.x) := fun Q =>
    hZImpl _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨Q.1, hfin.mem_toFinset.mpr Q.2, Finset.mem_insert_self _ _⟩))
  have hfv : ∀ Q : {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q}, ∀ i, subalgebraInProof E (Q.1.val (f i)) := fun Q i =>
    hZImpl _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Q.1, hfin.mem_toFinset.mpr Q.2,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩))
  let Q₁ : Fin r → {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q} := fun j => ⟨Q₀ j, (inrInProof_38 j).1⟩
  have hMatrixDistinct : (Matrix.of fun i j => hpreimageSubPlace.pre E ((Q₁ j).1.val (f i))).det ≠ 0 := by
    intro h
    apply hDetDistinct_5
    have e : (Matrix.of fun i j => (Q₀ j).val (f i)) =
        (algebraMap E AlgebraicClosureCarrier).mapMatrix
          (Matrix.of fun i j => hpreimageSubPlace.pre E ((Q₁ j).1.val (f i))) := by
      ext i j
      exact (hpreimageSubPlace.algebraMapEqA_14 (hfv (Q₁ j) i)).symm
    rw [e, ← RingHom.map_det, h, map_zero]
  have hc : ∀ j l, hpreimageSubPlace.pre E ((Q₁ j).1.val X.x) - hpreimageSubPlace.pre E (b l) ≠ 0 := by
    intro j l h
    apply (inrInProof_38 j).2
    refine ⟨l, ?_⟩
    have e := congrArg (algebraMap E AlgebraicClosureCarrier) h
    rw [map_sub, hpreimageSubPlace.algebraMapEqA_14 (hx _), hpreimageSubPlace.algebraMapEqA_14 (hb l), map_zero, sub_eq_zero] at e
    exact e.symm
  have hvol : ∀ v' : AbsoluteValue AlgebraicClosureCarrier ℝ, placeInProof_2 v' X b N w f =
      ⨆ Q : Fin r → {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q}, natDegreeEqDet v' X b w f (fun j => (Q j).1) := by
    intro v'
    rw [← (Equiv.subtypePiEquivPi (p := fun _ Q => ArithmeticCondition_54 X b N Q)).iSup_comp]
    rfl
  refine ⟨fun T => ?fin, fun v => ?inf⟩
  case inf =>
    have hNeInProof : (Matrix.of fun i j => hpreimageSubPlace.existsNeZeroInjective v X b w f i (Q₁ j)).det ≠ 0 := by
      rw [hpreimageSubPlace.matrixEqPre]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hc j _)) hMatrixDistinct
    obtain ⟨γ, hSubMemIdeal_2, vecMulVecInProof⟩ :=
      hAnalyticAtLeMax E {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q} v r (hpreimageSubPlace.existsNeZeroInjective v X b w f) ⟨Q₁, hNeInProof⟩
    refine ⟨γ, fun v' hv' => ⟨?_, fun i => ?_⟩⟩
    · rw [hvol]
      simp only [hpreimageSubPlace.matrixIdentity_1125 X b w f v v' hv' hb hx hfv]
      exact hSubMemIdeal_2
    · intro Q hQ
      by_cases hQb : Q.val X.x ∈ Set.range b
      · obtain ⟨l₀, hl₀⟩ := hQb
        have h0 : ⨅ l, v' (Q.val X.x - b l) = 0 := by
          have : Nonempty (Fin s) := ⟨l₀⟩
          refine le_antisymm ?_ (le_ciInf fun l => v'.nonneg _)
          refine (ciInf_le (Set.finite_range _).bddBelow l₀).trans ?_
          rw [hl₀, sub_self, map_zero]
        rw [h0, zero_pow hw.ne', mul_zero]
        exact zero_le_one
      · have hgeImpl : ∀ j, Q.oneLeFinrank 0 (f j) := fun j =>
          (hpreimageSub K X s b hB w (f j) (hf j) Q hQ.1 hQb).1
        rw [hpreimageSubPlace.algebraMapEqSum hC Q _ f hgeImpl, hpreimageSubPlace.valuationIdentityEqAeval v X b v' hv' hb ⟨Q, hQ⟩ (hx ⟨Q, hQ⟩)]
        have e1 : ∑ j, γ i j * hpreimageSubPlace.existsNeZeroInjective v X b w f j ⟨Q, hQ⟩ =
            (∑ j, γ i j * hpreimageSubPlace.pre E (Q.val (f j))) *
              (hpreimageSubPlace.pre E (Q.val X.x) -
                hpreimageSubPlace.pre E (b (hpreimageSubPlace.isOpenMemTarget v X b ⟨Q, hQ⟩))) ^ w := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hpreimageSubPlace.existsNeZeroInjective]
          ring
        have e2 : v' (∑ j, up (γ i j) * Q.val (f j)) =
            v (∑ j, γ i j * hpreimageSubPlace.pre E (Q.val (f j))) := by
          rw [← hv']
          congr 1
          simp only [up, map_sum, map_mul, hpreimageSubPlace.algebraMapEqA_14 (hfv ⟨Q, hQ⟩ _)]
        rw [e2, ← map_pow, ← map_mul, ← e1]
        exact vecMulVecInProof i ⟨Q, hQ⟩
  case fin =>
    have key : ∀ e : E, {v : FinitePlace E | e ≠ 0 ∧ v e ≠ 1}.Finite := by
      intro e
      by_cases he : e = 0
      · simp [he]
      · have hs : (Function.mulSupport fun v : FinitePlace E => v e).Finite :=
          FinitePlace.hasFiniteMulSupport he
        exact hs.subset fun v hvImpl => hvImpl.2
    have hUnivGtGood : ((⋃ Q : Fin r → {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q},
        {v : FinitePlace E | (Matrix.of fun i j => hpreimageSubPlace.pre E ((Q j).1.val (f i))).det ≠ 0 ∧
          v (Matrix.of fun i j => hpreimageSubPlace.pre E ((Q j).1.val (f i))).det ≠ 1}) ∪
        ⋃ (Q : {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q}) (l : Fin s),
          {v : FinitePlace E | hpreimageSubPlace.pre E (Q.1.val X.x) - hpreimageSubPlace.pre E (b l) ≠ 0 ∧
            v (hpreimageSubPlace.pre E (Q.1.val X.x) - hpreimageSubPlace.pre E (b l)) ≠ 1}).Finite :=
      (Set.finite_iUnion fun Q => key _).union
        (Set.finite_iUnion fun Q => Set.finite_iUnion fun l => key _)
    refine hUnivGtGood.subset fun v hvImpl => ?_
    by_contra hnot
    apply hvImpl
    have h1 : ∀ Q : Fin r → {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q},
        (Matrix.of fun i j => hpreimageSubPlace.pre E ((Q j).1.val (f i))).det ≠ 0 →
          v.1 (Matrix.of fun i j => hpreimageSubPlace.pre E ((Q j).1.val (f i))).det = 1 := fun Q h => by
      by_contra h'
      exact hnot (Or.inl (Set.mem_iUnion.mpr ⟨Q, h, h'⟩))
    have h2 : ∀ (Q : {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q}) (l : Fin s),
        hpreimageSubPlace.pre E (Q.1.val X.x) - hpreimageSubPlace.pre E (b l) ≠ 0 →
          v.1 (hpreimageSubPlace.pre E (Q.1.val X.x) - hpreimageSubPlace.pre E (b l)) = 1 := fun Q l h => by
      by_contra h'
      exact hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨Q, l, h, h'⟩))
    have hle : ∀ e : E, (e ≠ 0 → v.1 e = 1) → v.1 e ≤ 1 := fun e he => by
      by_cases h : e = 0
      · simp [h]
      · exact (he h).le
    rw [hvol]
    simp only [hpreimageSubPlace.matrixIdentity_1125 X b w f v.1 (T.fin v) (T.evalEqZero_10 v) hb hx hfv,
      hpreimageSubPlace.matrixEqPre, map_mul, map_prod, map_pow]
    have : Nonempty (Fin r → {Q : PlaceImpl AlgebraicClosureCarrier K // ArithmeticCondition_54 X b N Q}) := ⟨Q₁⟩
    apply le_antisymm
    · refine ciSup_le fun Q => ?_
      exact mul_le_one₀ (Finset.prod_le_one₀ (fun j _ => pow_nonneg (v.1.nonneg _) _)
        fun j _ => pow_le_one₀ (v.1.nonneg _) (hle _ (h2 _ _))) (v.1.nonneg _) (hle _ (h1 Q))
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove Q₁ ?_
      rw [h1 Q₁ hMatrixDistinct, Finset.prod_eq_one fun j _ => by rw [h2 _ _ (hc j _), one_pow], mul_one]

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
