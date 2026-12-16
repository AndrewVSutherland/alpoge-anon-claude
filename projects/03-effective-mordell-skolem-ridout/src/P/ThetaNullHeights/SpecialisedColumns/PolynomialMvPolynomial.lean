module
public import P.ThetaNullHeights.SpecialisedColumns.BoundedDegreeCol
public import P.ThetaNullHeights.SpecialisedColumns.ColHdiag
public import P.ThetaNullHeights.SpecialisedColumns.KeyMvPolynomial

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_5

open MvPolynomial Matrix Arithmetic.V.EffectiveForm NumberField Height Module Fintype

variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) {τ : Type} [DecidableEq τ] (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ}
  (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)

def polynomialMvPolynomial_23 (I : Fin k → 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  (Matrix.of fun a b => mvPolynomialBase_2 𝓗 a₀ (col b).1 (I a) (col b).2).det

theorem aevalEqMatrixGt {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) (I : Fin k → 𝓗.E) :
    aeval (baseInProof_12 x v) (polynomialMvPolynomial_23 𝓗 a₀ col I) =
      matrixGt (fun e (q : τ × 𝓗.E) => 𝓗.conjIdentity x a₀ (v q.1) e q.2) col I := by
  have h := RingHom.map_det (aeval (baseInProof_12 x v) : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] S).toRingHom
    (Matrix.of fun a b => mvPolynomialBase_2 𝓗 a₀ (col b).1 (I a) (col b).2)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [polynomialMvPolynomial_23, h, matrixGt]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, aevalEqConjIdentity]

theorem aevalEqMatrix_9 {K : Type} [CommRing K] (x : 𝒞.θ ⊕ 𝒞.η → K) (v : τ → 𝒞.θ ⊕ 𝒞.η → K)
    (I : Fin k → 𝓗.E) : aeval (baseInProof_12 x v) (cardMvPolynomial_2 𝓗 a₀ E₀ col σ I) = (Matrix.of fun a b => Sum.elim
      (elimMatrix_2 (fun j q => aeval (baseInProof_12 x v) (mvPolynomialBase 𝓗 a₀ E₀ j q)) col σ)
      (fun i j => 𝓗.isOfFinOrderEqValuationIdentity x E₀ (I i) j) a (σ b)).det := by
  have h := RingHom.map_det (aeval (baseInProof_12 x v) : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom
    (Matrix.of fun a b => Sum.elim (elimMatrix_2 (mvPolynomialBase 𝓗 a₀ E₀) col σ)
      (fun i => toAffinePoint_8 𝓗 E₀ (I i)) a (σ b))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [cardMvPolynomial_2, h]
  congr 1
  ext a b
  rcases a with i | i
  · simp [RingHom.mapMatrix_apply, aevalIdentity_379]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, toAffinePoint_8,
      ConeFintypeDecEqLabelData.isOfFinOrderEqValuationIdentity, RingHom.coe_coe, aeval_rename]
    rfl

theorem eqnConditionGt {K : Type} [Field K] [CharZero K] (w : 𝒞.θ ⊕ 𝒞.η → K) (hw : ∀ G ∈ 𝒞.I, aeval w G = 0)
    (D : Derivation ℚ K K) : ConeFintypeDecEqLabelData.EqnCondition 𝒞 w fun l => D (w l) := by
  intro G hG
  have h := Arithmetic.V.valuationInProof.FramesImpl.mvPolynomialIdentity_9 D w G
  rw [hw G hG, map_zero] at h
  rw [h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

omit [DecidableEq τ] in
theorem cardLePow_76 {G : ℕ → ℕ} (hG : ValuationCondition G) {s : ℕ} [Fintype τ] (hs : card (𝒞.θ ⊕ 𝒞.η) ≤ s)
    (hτ : card τ ≤ s) : card (Base 𝒞 τ) ≤ G^[2] s := by
  rw [Fintype.card_sum, Fintype.card_prod]
  exact hG.add_memInProof (i := 1) (hs.trans (hG.bLePow 1 s)) (hG.mulLeMax (i := 0) hτ hs)

theorem cardLePow_91 {G : ℕ → ℕ} (hG : ValuationCondition G) {s : ℕ} (hS : 𝓗.SizedImpl s) (hk : k ≤ g) :
    card (VariantsImpl 𝓗 k) ≤ G^[5] s := by
  obtain ⟨hθ, -, hΦ, hE, hg, -⟩ := finrankLeNcard hS
  have hr : g - k ≤ s := (Nat.sub_le g k).trans hg
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unit]
  have h1 : (g - k) * g ≤ G^[1] s := hG.mulLeMax (i := 0) hr hg
  have h2 : card 𝓗.E ^ k ≤ G^[1] s := hG.derivIdealSheafIterate_pow_le (i := 0) hE (hk.trans hg)
  have h3 : card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[2] s :=
    hG.mulLeMax (i := 1) (hG.derivIdealSheafIterate_pow_le (i := 0) hE hg) (hΦ.trans (hG.bLePow 1 s))
  have h4 : card 𝒞.θ + 1 ≤ G^[2] s :=
    hG.up (i := 1) (by have := hG.valuationStrictBound_2 s; rw [Function.iterate_one]; omega) (by norm_num)
  have h6Impl : card 𝓗.E ^ k + (card 𝓗.E ^ g * card 𝒞.Φ + (card 𝒞.θ + 1)) ≤ G^[4] s :=
    hG.add_memInProof (hG.up h2 (by norm_num)) (hG.add_memInProof h3 h4)
  exact hG.add_memInProof (hG.up h1 (by norm_num)) h6Impl

theorem liftCondition_208 (hSK : ColMatrixCondition) (extInProof_25 : MvPolynomialSpecialisesCondition_2) : LiftCondition_5 := by
  intro derivationInProof_134 G G' hL hT hLogDerivIdealSheafIterateLePow s g b k 𝒞 𝓗 E _ _ F _ _ w a₀ T aevalEqPolynomial x v E₀ col hS logHeightInProof_12 hbs colInProof_5 hF leMaxRight argumentInProof_51 hD hWfImpl
    hRankEqDim
  intro π
  have hG : ValuationCondition G := hL.1
  obtain ⟨hCol_6, toSInProof, -, -, -, -, hCompInProof_10, wittVector_118, valuationCondition_92, -⟩ := hT.1.1
  obtain ⟨hθs, hSupportMembership_2, hΦs, submoduleSpanInProof_53, hgs, hCol_13⟩ := finrankLeNcard hS
  have tendstoAtTop_25 : card E.τ ≤ s := leMaxRight.evalEqZero_3.1
  set W₀ : Base 𝒞 E.τ → E.K := baseInProof_12 w fun t l => aevalEqPolynomial t (w l) with monicInProof_36
  set X₀ : Base 𝒞 E.τ → F := baseInProof_12 x v with hValuationIdentity_3
  have hspec : Specialises W₀ X₀ := leMaxRight.specialisesGtElim
  have transcendentalAlgebraMap_9 : ∀ t, w (.inl (T t)) = E.y t := fun t => congrFun leMaxRight.free t
  set P := aeval w (𝓗.D E₀) with hPdef
  set A : Fin g → E.τ × 𝓗.E → E.K := fun j q => aeval W₀ (mvPolynomialBase 𝓗 a₀ E₀ j q) with hAEqAdd
  set C : 𝓗.E → Fin g → E.K := fun e j => 𝓗.isOfFinOrderEqValuationIdentity w E₀ e j with hCdef
  obtain ⟨-, hL2, -, frameInProof_5⟩ := logHeightInProof_12 E.K w argumentInProof_51
  have hA : ∀ j q, A j q = 𝓗.conjIdentity w a₀ (fun l => aevalEqPolynomial q.1 (w l)) (E₀ j) q.2 :=
    fun j q => aevalEqConjIdentity 𝓗 w _ a₀ q.1 (E₀ j) q.2
  have pairInProof_27 : ∀ e (q : E.τ × 𝓗.E), 𝓗.conjIdentity w a₀ (fun l => aevalEqPolynomial q.1 (w l)) e q.2 = P⁻¹ * ∑ j, C e j * A j q := by
    intro e q
    rw [eq_inv_mul_iff_mul_eq₀ hD]
    simp only [hA, hCdef]
    exact (frameInProof_5 _ (eqnConditionGt w argumentInProof_51.1 (aevalEqPolynomial q.1)) a₀ e q.2).2.2 E₀
  have hdiag : ∀ i j, C (E₀ i) j = if i = j then P else 0 := by
    intro i j
    split_ifs with h
    · subst h
      simp [hCdef, ConeFintypeDecEqLabelData.isOfFinOrderEqValuationIdentity, hPdef]
    · exact hL2 E₀ i j h
  have hColEqBy_2 : MatrixGtColCondition (fun e q => P⁻¹ * ∑ j, C e j * A j q) col := by
    have h : (fun e q => P⁻¹ * ∑ j, C e j * A j q) =
        fun e (q : E.τ × 𝓗.E) => 𝓗.conjIdentity w a₀ (fun l => aevalEqPolynomial q.1 (w l)) e q.2 :=
      funext fun e => funext fun q => (pairInProof_27 e q).symm
    rw [h]
    exact hRankEqDim
  obtain ⟨hk, σ, hμ, hkerImpl, hidImpl⟩ := hSK E.K (E.τ × 𝓗.E) 𝓗.E g k A C E₀ P col hD hdiag hColEqBy_2
  have hG' : ∀ n ≤ 99, G^[n] s ≤ G' s := fun n hn => (hG.powLeSize hn le_rfl).trans (hL.2 s)
  have e12Impl : G (G^[11] s) = G^[12] s := (Function.iterate_succ_apply' G 11 s).symm
  have hAevalGtElim_2 : ∀ c : 𝒞.θ, ∃ Q : MvPolynomial (Option E.τ) ℤ, Bounded (G s) Q ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) Q = 0 ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none Q) ≠ 0 :=
    fun c => hCompInProof_10 E s (w (.inl c)) (leMaxRight.evalEqZero_3.2.2 (.inl c))
  choose idealInProof_3 idealInProof_82 idealInProof_78 idealInProof_80 using hAevalGtElim_2
  obtain ⟨α, hα⟩ := argumentInProof_51.2
  obtain ⟨f, hf⟩ := hWfImpl
  have hunit : aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero hα.ne_zero hf) hD
  have hμ' : aeval W₀ (mvPolynomialBase_3 𝓗 a₀ E₀ col σ) ≠ 0 := by
    have h : aeval W₀ (mvPolynomialBase_3 𝓗 a₀ E₀ col σ) = (matrixInProof_285 A col σ).det := aevalIdentity_318 𝓗 a₀ E₀ col σ W₀
    rw [h]
    exact hμ
  have hkerImpl_2 : ∀ i q, ∑ j, aeval W₀ (elimMatrix_2 (mvPolynomialBase 𝓗 a₀ E₀) col σ i j) *
      aeval W₀ (mvPolynomialBase 𝓗 a₀ E₀ j q) = 0 := by
    intro i q
    have h : ∀ j, aeval W₀ (elimMatrix_2 (mvPolynomialBase 𝓗 a₀ E₀) col σ i j) = elimMatrix_2 A col σ i j :=
      fun j => aevalIdentity_379 𝓗 a₀ E₀ col σ W₀ i j
    simp only [h]
    exact hkerImpl i q
  set w₁ := baseVariants 𝓗 a₀ E₀ col σ T idealInProof_3 α f W₀ with hw₁
  have hden : ∀ j, aeval W₀ (variantsMvPolynomial_2 𝓗 a₀ E₀ col σ T idealInProof_3 α f j) ≠ 0 := by
    rintro (⟨i, j⟩ | I | q | c | u)
    · exact hμ'
    · simp only [variantsMvPolynomial_2, map_mul, map_pow]
      refine mul_ne_zero (pow_ne_zero _ hμ') (pow_ne_zero _ ?_)
      rw [aeval_rename]
      exact hD
    · simp [variantsMvPolynomial_2]
    · simp only [variantsMvPolynomial_2]
      rw [aeval_rename]
      have hF : (W₀ ∘ fun o : Option E.τ => (.inl (.inl (o.elim c T)) : Base 𝒞 E.τ)) =
          fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact transcendentalAlgebraMap_9 t
      rw [hF]
      exact idealInProof_80 c
    · simp only [variantsMvPolynomial_2]
      rw [aeval_rename]
      exact hunit
  have hbase : ∀ l, AlgOfSize (G^[2] s) E.y (W₀ l) := by
    rintro (l | ⟨t, l⟩)
    · exact algOfSize (leMaxRight.evalEqZero_3.2.2 l) (hG.bLePow 2 s)
    · have hderImpl : E.FamImpl (G s) fun i => aevalEqPolynomial t (E.y i) := by
        refine ⟨tendstoAtTop_25.trans (hG.bLePow 1 s), tendstoAtTop_25.trans (hG.bLePow 1 s), fun i => ?_⟩
        have h := (hCol_6 E s _ _ (leMaxRight.evalEqZero_3.2.2 l) (leMaxRight.evalEqZero_3.2.2 l)).2.2.2.2.2 (if t = i then 1 else 0)
          (by split_ifs <;> simp [Nat.one_le_two_pow])
        show AlgOfSize (G s) E.y (aevalEqPolynomial t (E.y i))
        rw [leMaxRight.dual]
        split_ifs at h ⊢ <;> simpa using h
      exact wittVector_118 E (G s) (aevalEqPolynomial t) (w l) hderImpl (algOfSize (leMaxRight.evalEqZero_3.2.2 l) (hG.bLePow 1 s))
  have hEncodeBoundEqBy : ∀ l, AlgOfSize (G^[10] s) E.y (w₁ l) := by
    rintro (l | j)
    · exact algOfSize (hbase l) (hG.powLeSize (by norm_num) le_rfl)
    · have h := (toSInProof E (G^[9] s) (Base 𝒞 E.τ)).1 W₀ (w₁ (.inr j))
        (fun l => algOfSize (hbase l) (hG.powLeSize (by norm_num) le_rfl))
        ⟨variantsMvPolynomial 𝓗 a₀ E₀ col σ j, variantsMvPolynomial_2 𝓗 a₀ E₀ col σ T idealInProof_3 α f j, boundedDegreeMemUniv hG hS a₀ E₀ col σ hk j,
          boundedDegreeCol hG hS a₀ E₀ col σ T idealInProof_3 α f hk idealInProof_82 j, hden j, by
            simp only [hw₁, baseVariants, Sum.elim_inr]
            field_simp [hden j]⟩
      rw [show (10 : ℕ) = 9 + 1 from rfl, Function.iterate_succ_apply']
      exact h
  set matrixInProof_55 : E.τ → Base 𝒞 E.τ := fun t => .inl (.inl (T t)) with hEqInProof_35
  have submoduleMatrix_214 : W₀ ∘ matrixInProof_55 = E.y := funext transcendentalAlgebraMap_9
  set aevalEqEvalEval := mvPolynomialBase_3 𝓗 a₀ E₀ col σ * rename Sum.inl (𝓗.D E₀) * ∏ j, variantsMvPolynomial_2 𝓗 a₀ E₀ col σ T idealInProof_3 α f j
    with colInProof_6
  have hCardEqBy_2 : Bounded (G^[11] s) aevalEqEvalEval := by
    have h1 : Bounded (G^[4] s + s + (Finset.univ : Finset (VariantsImpl 𝓗 k)).card * G^[9] s) aevalEqEvalEval :=
      boundedDegree_3 (boundedDegree_3 (boundedDegreeCol_2 hG hS a₀ E₀ col σ hk) (boundedDegreeRename (hS.formsImpl.2.1 E₀) _))
        (boundedDegreeMembership_3 Finset.univ _ fun j _ => boundedDegreeCol hG hS a₀ E₀ col σ T idealInProof_3 α f hk idealInProof_82 j)
    refine boundedDegree h1 ?_
    rw [Finset.card_univ]
    have hc := cardLePow_91 𝓗 hG hS hk
    have h2 : card (VariantsImpl 𝓗 k) * G^[9] s ≤ G^[10] s := hG.mulLeMax (hG.up hc (by norm_num)) le_rfl
    have h3 : G^[4] s + s ≤ G^[10] s := hG.up (hG.add_memInProof (i := 4) le_rfl (hG.bLePow 4 s)) (by norm_num)
    exact hG.add_memInProof h3 h2
  have listHeightLog : aeval W₀ aevalEqEvalEval ≠ 0 := by
    rw [colInProof_6, map_mul, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero hμ' ?_) (Finset.prod_ne_zero_iff.mpr fun j _ => hden j)
    rw [aeval_rename]
    exact hD
  obtain ⟨H, hH0, independentInProof_2, cardFinset⟩ := valuationCondition_92 E (G^[11] s) (Base 𝒞 E.τ) W₀ matrixInProof_55 aevalEqEvalEval submoduleMatrix_214
    (fun l => algOfSize (hbase l) (hG.powLeSize (by norm_num) le_rfl)) hCardEqBy_2 listHeightLog
  by_cases hx : aeval X₀ aevalEqEvalEval = 0
  · left
    refine ⟨H, hH0, boundedDegree independentInProof_2 ?_, cardFinset F X₀ hspec hx⟩
    rw [e12Impl]
    exact hG' 12 (by norm_num)
  have hx' : aeval X₀ (mvPolynomialBase_3 𝓗 a₀ E₀ col σ) * aeval X₀ (rename Sum.inl (𝓗.D E₀)) *
      ∏ j, aeval X₀ (variantsMvPolynomial_2 𝓗 a₀ E₀ col σ T idealInProof_3 α f j) ≠ 0 := by
    have h := hx
    rw [colInProof_6, map_mul, map_mul, map_prod] at h
    exact h
  have hAevalNeLeftNeZeroOfMul : aeval X₀ (mvPolynomialBase_3 𝓗 a₀ E₀ col σ) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx')
  have hPx : aeval x (𝓗.D E₀) ≠ 0 := by
    have h := right_ne_zero_of_mul (left_ne_zero_of_mul hx')
    rw [aeval_rename] at h
    exact h
  have hAevalDistinct_51 : ∀ j, aeval X₀ (variantsMvPolynomial_2 𝓗 a₀ E₀ col σ T idealInProof_3 α f j) ≠ 0 :=
    fun j => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx') j (Finset.mem_univ j)
  have hWx : aeval x (𝒞.W f) ≠ 0 := by
    have h := hAevalDistinct_51 (.inr (.inr (.inr (.inr ()))))
    change aeval X₀ (rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)) ≠ 0 at h
    rw [aeval_rename, map_mul, map_mul] at h
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
  set x' : Base 𝒞 E.τ ⊕ VariantsImpl 𝓗 k → F :=
    Sum.elim X₀ fun j => aeval X₀ (variantsMvPolynomial 𝓗 a₀ E₀ col σ j) / aeval X₀ (variantsMvPolynomial_2 𝓗 a₀ E₀ col σ T idealInProof_3 α f j) with truncateInProof_7
  have hspec' : Specialises w₁ x' :=
    extInProof_25 (Base 𝒞 E.τ) (VariantsImpl 𝓗 k) E.K F W₀ X₀ (variantsMvPolynomial 𝓗 a₀ E₀ col σ) (variantsMvPolynomial_2 𝓗 a₀ E₀ col σ T idealInProof_3 α f) hspec hden hAevalDistinct_51
  have hMatrixEqCol : (Matrix.of fun a b => ∑ j, C (E₀ (σ (.inr a))) j * A j (col b)) = P • matrixInProof_285 A col σ := by
    ext a b
    simp [hdiag, matrixInProof_285]
  have hN₀ : (Matrix.of fun a b => Sum.elim (elimMatrix_2 A col σ) (fun i => C (E₀ (σ (.inr i)))) a (σ b)).det =
      (matrixInProof_285 A col σ).det ^ (g - k) * P ^ k := by
    have h := hidImpl (E₀ ∘ σ ∘ .inr)
    simp only [Function.comp_apply] at h
    rw [hMatrixEqCol, det_smul, Fintype.card_fin] at h
    apply mul_left_cancel₀ hμ
    rw [← h]
    ring
  have hAevalIdentity_99 : ∀ I, aeval W₀ (cardMvPolynomial_2 𝓗 a₀ E₀ col σ I) =
      (Matrix.of fun a b => Sum.elim (elimMatrix_2 A col σ) (fun i => C (I i)) a (σ b)).det :=
    fun I => aevalEqMatrix_9 𝓗 a₀ E₀ col σ w (fun t l => aevalEqPolynomial t (w l)) I
  have hPW : aeval W₀ (rename Sum.inl (𝓗.D E₀)) = P := by
    rw [aeval_rename]
    rfl
  have hAevalEqCol : aeval W₀ (mvPolynomialBase_3 𝓗 a₀ E₀ col σ) = (matrixInProof_285 A col σ).det :=
    aevalIdentity_318 𝓗 a₀ E₀ col σ W₀
  let Λ := encodeBound 𝓗 E w aevalEqPolynomial a₀ E₀ col σ T idealInProof_3 α f argumentInProof_51 leMaxRight.one transcendentalAlgebraMap_9 leMaxRight.dual hD hμ' hkerImpl_2 hunit
    fun c => ⟨idealInProof_78 c, idealInProof_80 c⟩
  have extInProof_4 := derivationInProof_134 𝒞 g (g - k) k b s 𝓗 σ (Base 𝒞 E.τ ⊕ VariantsImpl 𝓗 k) E.K E.τ w₁ Λ logHeightInProof_12 colInProof_5
  have hInrIdentity_53 : Λ.u = fun I => (.inr (.inr (.inl I)) : Base 𝒞 E.τ ⊕ VariantsImpl 𝓗 k) := rfl
  have hInrEqAeval : ∀ j, w₁ (.inr j) = aeval W₀ (variantsMvPolynomial 𝓗 a₀ E₀ col σ j) / aeval W₀ (variantsMvPolynomial_2 𝓗 a₀ E₀ col σ T idealInProof_3 α f j) :=
    fun j => rfl
  have hu : w₁ ∘ Λ.u ≠ 0 := by
    intro h
    have h0 : w₁ (Λ.u (E₀ ∘ σ ∘ .inr)) = 0 := congrFun h (E₀ ∘ σ ∘ .inr)
    rw [hInrIdentity_53] at h0
    dsimp only at h0
    rw [hInrEqAeval] at h0
    change aeval W₀ (rename Sum.inl (𝓗.D E₀) * cardMvPolynomial_2 𝓗 a₀ E₀ col σ (E₀ ∘ σ ∘ .inr)) /
      aeval W₀ (mvPolynomialBase_3 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k) = 0 at h0
    rw [map_mul, map_mul, map_pow, map_pow, hPW, hAevalEqCol, hAevalIdentity_99] at h0
    simp only [Function.comp_apply] at h0
    rw [hN₀] at h0
    have hNeInProof : (matrixInProof_285 A col σ).det ^ (g - k) * P ^ k ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) (pow_ne_zero _ hD)
    rw [mul_div_assoc, div_self hNeInProof, mul_one] at h0
    exact hD h0
  have hvImpl : w₁ ∘ Λ.target ≠ 0 := by
    intro h
    have h0 := congrFun h (E₀, f)
    change aeval W₀ (rename Sum.inl (𝓗.D E₀ * 𝒞.W f ^ (g - k))) / aeval W₀ 1 = 0 at h0
    rw [map_one, div_one, aeval_rename, map_mul, map_pow] at h0
    exact mul_ne_zero hD (pow_ne_zero _ hf) h0
  have realInProof_115 : card (𝒞.θ ⊕ 𝒞.η) ≤ s := by
    have h := hS.addLtCard
    omega
  have finInfLeD : E.FamImpl (G^[11] s) w₁ := by
    refine ⟨tendstoAtTop_25.trans (hG.bLePow 11 s), ?_, fun l => algOfSize (hEncodeBoundEqBy l) (hG.powLeSize (by norm_num) le_rfl)⟩
    rw [Fintype.card_sum]
    have h6Impl : card (Base 𝒞 E.τ) + card (VariantsImpl 𝓗 k) ≤ G^[6] s :=
      hG.add_memInProof (hG.up (cardLePow_76 hG realInProof_115 tendstoAtTop_25) (by norm_num : 2 ≤ 5)) (cardLePow_91 𝓗 hG hS hk)
    exact hG.up h6Impl (by norm_num : 6 ≤ 11)
  have hCard_9 : card 𝒞.θ + card (Fin k → 𝓗.E) + card ((Fin g → 𝓗.E) × 𝒞.Φ) + (g - k) * (𝒞.k₁ + 1) +
      (g - k) * b ≤ G^[11] s := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hr : g - k ≤ s := (Nat.sub_le g k).trans hgs
    have h1 : card 𝓗.E ^ k ≤ G^[2] s := hG.up (hG.derivIdealSheafIterate_pow_le (i := 0) submoduleSpanInProof_53 (hk.trans hgs)) (by norm_num)
    have h2 : card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[2] s :=
      hG.mulLeMax (i := 1) (hG.derivIdealSheafIterate_pow_le (i := 0) submoduleSpanInProof_53 hgs) (hΦs.trans (hG.bLePow 1 s))
    have h3 : (g - k) * (𝒞.k₁ + 1) ≤ G^[2] s :=
      hG.mulLeMax (i := 1) (hr.trans (hG.bLePow 1 s)) (by have := hG.valuationStrictBound_2 s; rw [Function.iterate_one]; omega)
    have h4 : (g - k) * b ≤ G^[2] s := hG.up (hG.mulLeMax (i := 0) hr hbs) (by norm_num)
    have h0 : card 𝒞.θ ≤ G^[2] s := hθs.trans (hG.bLePow 2 s)
    have s1 : card 𝒞.θ + card 𝓗.E ^ k ≤ G^[3] s := hG.add_memInProof h0 h1
    have s2 : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[4] s :=
      hG.add_memInProof s1 (hG.up h2 (by norm_num : 2 ≤ 3))
    have s3Impl : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ + (g - k) * (𝒞.k₁ + 1) ≤ G^[5] s :=
      hG.add_memInProof s2 (hG.up h3 (by norm_num : 2 ≤ 4))
    have s4Impl : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ + (g - k) * (𝒞.k₁ + 1) + (g - k) * b ≤
        G^[6] s := hG.add_memInProof s3Impl (hG.up h4 (by norm_num : 2 ≤ 5))
    exact hG.up s4Impl (by norm_num : 6 ≤ 11)
  have hBaseVariants := hLogDerivIdealSheafIterateLePow E (G^[11] s) ((g - k) * (𝒞.k₁ + 1)) ((g - k) * b) (Base 𝒞 E.τ ⊕ VariantsImpl 𝓗 k) 𝒞.θ (Fin k → 𝓗.E)
    ((Fin g → 𝓗.E) × 𝒞.Φ) w₁ (Λ.point ∘ .inl) Λ.u Λ.target T finInfLeD hCard_9 (funext transcendentalAlgebraMap_9) ⟨a₀, leMaxRight.one⟩ hu hvImpl
    (ltOfLeOfLt extInProof_4 (hG.bLePow 11 s)) F x' (hF.trans (hG.bLePow 11 s)) hspec'
  rcases hBaseVariants with hex | hineq
  · left
    refine exceptionalInProof hex ?_
    rw [e12Impl]
    exact hG' 12 (by norm_num)
  right
  have hPointEqInl : x' ∘ (Λ.point ∘ Sum.inl) = x ∘ Sum.inl := rfl
  have eqnCutSubIff : x' ∘ Λ.target = fun q : (Fin g → 𝓗.E) × 𝒞.Φ =>
      (fun E' => aeval x (𝓗.D E')) q.1 * ((fun f' => aeval x (𝒞.W f')) ^ (g - k)) q.2 := by
    funext q
    change aeval X₀ (rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))) / aeval X₀ 1 = _
    rw [map_one, div_one, aeval_rename, map_mul, map_pow]
    rfl
  have hdimLe_2 : aeval X₀ (rename Sum.inl (𝓗.D E₀)) = aeval x (𝓗.D E₀) := by
    rw [aeval_rename]
    rfl
  have tendstoAtTop_26 : ∀ I, x' (Λ.u I) = aeval x (𝓗.D E₀) / aeval X₀ (mvPolynomialBase_3 𝓗 a₀ E₀ col σ) * π I := by
    intro I
    have hAevalRename : aeval W₀ (rename Sum.inl (𝓗.D E₀) ^ k * mvPolynomialBase_3 𝓗 a₀ E₀ col σ ^ (g - k) *
        polynomialMvPolynomial_23 𝓗 a₀ col I - mvPolynomialBase_3 𝓗 a₀ E₀ col σ * cardMvPolynomial_2 𝓗 a₀ E₀ col σ I) = 0 := by
      have e3Impl : aeval W₀ (polynomialMvPolynomial_23 𝓗 a₀ col I) =
          P⁻¹ ^ k * (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det := by
        have h' : aeval W₀ (polynomialMvPolynomial_23 𝓗 a₀ col I) = matrixGt (fun e (q : E.τ × 𝓗.E) =>
            𝓗.conjIdentity w a₀ (fun l => aevalEqPolynomial q.1 (w l)) e q.2) col I :=
          aevalEqMatrixGt 𝓗 a₀ col w (fun t l => aevalEqPolynomial t (w l)) I
        rw [h']
        show (Matrix.of fun i j => 𝓗.conjIdentity w a₀ (fun l => aevalEqPolynomial (col j).1 (w l)) (I i) (col j).2).det = _
        have hm : (Matrix.of fun i j => 𝓗.conjIdentity w a₀ (fun l => aevalEqPolynomial (col j).1 (w l)) (I i) (col j).2) =
            P⁻¹ • Matrix.of fun a b => ∑ j, C (I a) j * A j (col b) := by
          ext a b
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          exact pairInProof_27 (I a) (col b)
        rw [hm, det_smul, Fintype.card_fin]
      rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, hPW, hAevalEqCol, e3Impl, hAevalIdentity_99, ← hidImpl I, sub_eq_zero]
      have coneInProof_46 : P ^ k * P⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hD, one_pow]
      linear_combination ((matrixInProof_285 A col σ).det ^ (g - k) *
        (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det) * coneInProof_46
    have hrel := hspec _ hAevalRename
    rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, sub_eq_zero, hdimLe_2] at hrel
    have hMulIdentity_30 : aeval X₀ (polynomialMvPolynomial_23 𝓗 a₀ col I) = π I := aevalEqMatrixGt 𝓗 a₀ col x v I
    rw [hMulIdentity_30] at hrel
    have hN' : aeval X₀ (cardMvPolynomial_2 𝓗 a₀ E₀ col σ I) = aeval x (𝓗.D E₀) ^ k *
        aeval X₀ (mvPolynomialBase_3 𝓗 a₀ E₀ col σ) ^ (g - k) * π I / aeval X₀ (mvPolynomialBase_3 𝓗 a₀ E₀ col σ) := by
      rw [eq_div_iff hAevalNeLeftNeZeroOfMul, hrel]
      ring
    change aeval X₀ (rename Sum.inl (𝓗.D E₀) * cardMvPolynomial_2 𝓗 a₀ E₀ col σ I) /
      aeval X₀ (mvPolynomialBase_3 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k) = _
    rw [map_mul, map_mul, map_pow, map_pow, hdimLe_2, hN']
    field_simp <;> ring
  have hLogEqFilter : logHeight (x' ∘ Λ.u) = logHeight π := by
    have h : x' ∘ Λ.u = (aeval x (𝓗.D E₀) / aeval X₀ (mvPolynomialBase_3 𝓗 a₀ E₀ col σ)) • π := funext fun I => tendstoAtTop_26 I
    rw [h, logHeight_smul_eq_logHeight _ (div_ne_zero hPx hAevalNeLeftNeZeroOfMul)]
  have hLogBound_37 : logHeight (x' ∘ Λ.target) = logHeight (fun E' => aeval x (𝓗.D E')) +
      ((g - k : ℕ) : ℝ) * logHeight (fun f' => aeval x (𝒞.W f')) := by
    rw [eqnCutSubIff, logHeight_fun_mul_eq (x := fun E' => aeval x (𝓗.D E')) (y := (fun f' => aeval x (𝒞.W f')) ^ (g - k))
      (fun h => hPx (congrFun h E₀)) (fun h => pow_ne_zero (g - k) hWx (congrFun h f)), logHeight_pow]
  rw [hLogBound_37, hLogEqFilter, hPointEqInl] at hineq
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hnum : 0 ≤ logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)| := by
    have := logHeight_nonneg π
    have := logHeight_nonneg (x ∘ Sum.inl)
    linarith
  have hdivImpl : (logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)|) / ((G^[11] s : ℕ) + 1 : ℝ) ≤
      (logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)|) / ((s : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left hnum (by positivity)
    have := hG.bLePow 11 s
    exact_mod_cast Nat.add_le_add_right this 1
  have hC : ((G (G^[11] s) : ℕ) : ℝ) ≤ (G' s : ℝ) := by
    rw [e12Impl]
    exact_mod_cast hG' 12 (by norm_num)
  have hcast : ((g - k : ℕ) : ℝ) = (g : ℝ) - k := Nat.cast_sub hk
  rw [Nat.cast_mul, hcast] at hineq
  push_cast at hineq
  linarith [hineq, hdivImpl, hC]

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_5

namespace Arithmetic.AbelianHeights.ThetaNullHeight

public theorem boxBlock : LiftCondition_5 :=
  LiftCondition_5.liftCondition_208 LiftCondition_5.colHdiag LiftCondition_5.keyMvPolynomial_9

end Arithmetic.AbelianHeights.ThetaNullHeight
