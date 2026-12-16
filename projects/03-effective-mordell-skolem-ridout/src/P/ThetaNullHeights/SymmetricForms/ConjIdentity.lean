module
public import P.ThetaNullHeights.SymmetricForms.SubmoduleMatrixCondition
public import P.ThetaNullHeights.SymmetricForms.FilterConditionGtInl
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition
open MvPolynomial Arithmetic.V.EffectiveForm Fintype

namespace ValuationConditionConeCondition_2

section PairFilterLogUpdateCommData
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i

private theorem boundedDegree_3 (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegreeRename (f : σ → τ) (hP : Bounded g P) : Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem boundedDegreeMembership_2 (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) :=
  ((boundedDegree_2 σ τ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

private theorem boundedDegreeCard [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded g (M i j)) : Bounded (card τ * (g + card τ)) M.det :=
  (boundedDegree_2 σ τ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end PairFilterLogUpdateCommData

variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) {τ : Type}

private def mvPolynomialBase_2 (a₀ : 𝒞.θ) (c : 𝓗.E) (q : τ × 𝓗.E) :
    MvPolynomial ((𝒞.θ ⊕ 𝒞.η) ⊕ τ × (𝒞.θ ⊕ 𝒞.η)) ℤ :=
  ∑ c', rename Sum.inl (𝓗.R a₀ c q.2 c') * X (Sum.inr (q.1, Sum.inl c'))

private def polynomialMvPolynomial_23 (a₀ : 𝒞.θ) {k : ℕ} (col : Fin k → τ × 𝓗.E) (row : Fin k → 𝓗.E) :
    MvPolynomial ((𝒞.θ ⊕ 𝒞.η) ⊕ τ × (𝒞.θ ⊕ 𝒞.η)) ℤ :=
  (Matrix.of fun i j => mvPolynomialBase_2 𝓗 a₀ (row i) (col j)).det

private theorem aevalEqMatrixGt {S : Type} [CommRing S] (a₀ : 𝒞.θ) (x : 𝒞.θ ⊕ 𝒞.η → S)
    (v : τ → 𝒞.θ ⊕ 𝒞.η → S) {k : ℕ} (col : Fin k → τ × 𝓗.E) (row : Fin k → 𝓗.E) :
    aeval (Sum.elim x fun q : τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) (polynomialMvPolynomial_23 𝓗 a₀ col row) =
      matrixGt (fun c q => 𝓗.conjIdentity x a₀ (v q.1) c q.2) col row := by
  rw [polynomialMvPolynomial_23, AlgHom.map_det]
  unfold matrixGt
  congr 1
  ext i j
  simp [mvPolynomialBase_2, ConeFintypeDecEqLabelData.conjIdentity, aeval_rename]

private theorem boundedDegreeCard_27 {s : ℕ} (hS : 𝓗.SizedImpl s) (a₀ : 𝒞.θ) {k : ℕ} (col : Fin k → τ × 𝓗.E)
    (row : Fin k → 𝓗.E) : Bounded (k * (s + 1 + card 𝒞.θ + k)) (polynomialMvPolynomial_23 𝓗 a₀ col row) := by
  have hp : ∀ c (q : τ × 𝓗.E), Bounded (s + 1 + card 𝒞.θ) (mvPolynomialBase_2 𝓗 a₀ c q) := fun c q =>
    boundedDegreeMembership_2 Finset.univ _ fun c' _ =>
      boundedDegree_3 (boundedDegreeRename Sum.inl (hS.formsImpl.2.2.1 a₀ c q.2 c')) (boundedDegreeMvPolynomial _)
  have h := boundedDegreeCard (Matrix.of fun i j => mvPolynomialBase_2 𝓗 a₀ (row i) (col j)) fun i j => hp (row i) (col j)
  rw [Fintype.card_fin] at h
  exact h

private theorem matrixGtEqZero_2 {ε κ S : Type} [Fintype ε] [CommRing S] (N : ε → κ → S) {k : ℕ}
    (hk : card ε < k) (col : Fin k → κ) : matrixGt N col = 0 := by
  funext row
  have mulLeAdd : ¬ Function.Injective row := fun h => by
    have := Fintype.card_le_of_injective row h
    simp at this
    omega
  obtain ⟨i, j, hij, hNeInProof⟩ := Function.not_injective_iff.mp mulLeAdd
  show (Matrix.of fun i j => N (row i) (col j)).det = 0
  exact Matrix.det_zero_of_row_eq hNeInProof (by funext l; simp [hij])

private theorem matrixGtNeZero_2 {ε κ S : Type} [CommRing S] [Nontrivial S] (N : ε → κ → S)
    (col : Fin 0 → κ) : matrixGt N col ≠ 0 := fun h => by
  have := congrFun h Fin.elim0
  simp [matrixGt, Matrix.det_isEmpty] at this

end ValuationConditionConeCondition_2

open ValuationConditionConeCondition_2 in
public theorem conjIdentity_16 : ValuationConditionConeCondition_2 := by
  intro G hG hT s e g 𝒞 𝓗 E _ F _ _ w a₀ T aevalEqPolynomial x v hS constantZeroNumberField hgen
  classical
  obtain ⟨⟨hL, -⟩, -⟩ := hT
  have phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G := hL.1
  have wittVector_118 : SizeCalculus.DerivationFamCondition G := hL.2.2.2.2.2.2.2.1
  have valuationCondition_92 : SizeCalculus.MvPolynomialAlgOfSizeCondition G := hL.2.2.2.2.2.2.2.2.1
  set rangeFilter := fun c (q : E.τ × 𝓗.E) => 𝓗.conjIdentity w a₀ (fun l => aevalEqPolynomial q.1 (w l)) c q.2
  set rangeIoiDivisorsImage_2 := fun c (q : E.τ × 𝓗.E) => 𝓗.conjIdentity x a₀ (v q.1) c q.2
  let polynomialInProof_3 : ℕ → Prop := fun k => ∃ col : Fin k → E.τ × 𝓗.E, matrixGt rangeFilter col ≠ 0
  set k := Nat.findGreatest polynomialInProof_3 (card 𝓗.E)
  have hAddLeLog : k ≤ card 𝓗.E := Nat.findGreatest_le _
  obtain ⟨col, hcol⟩ : polynomialInProof_3 k := Nat.findGreatest_spec (Nat.zero_le _) ⟨Fin.elim0, matrixGtNeZero_2 rangeFilter _⟩
  have hw1 : ∀ col' : Fin (k + 1) → E.τ × 𝓗.E, matrixGt rangeFilter col' = 0 := by
    intro col'
    by_cases h : k + 1 ≤ card 𝓗.E
    · by_contra hNeInProof
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) h ⟨col', hNeInProof⟩
    · exact matrixGtEqZero_2 rangeFilter (by omega) col'
  have hx1 : ∀ col' : Fin (k + 1) → E.τ × 𝓗.E, matrixGt rangeIoiDivisorsImage_2 col' = 0 := by
    intro col'
    funext row
    exact (aevalEqMatrixGt 𝓗 a₀ x v col' row).symm.trans (hgen.specialisesGtElim _
      ((aevalEqMatrixGt 𝓗 a₀ w (fun t l => aevalEqPolynomial t (w l)) col' row).trans (congrFun (hw1 col') row)))
  obtain ⟨hNeIff, hNeIff_4⟩ := Function.ne_iff.mp hcol
  by_cases hx0 : matrixGt rangeIoiDivisorsImage_2 col hNeIff = 0
  · left
    have hnum := hS.addLtCard
    have he1 : e ≤ G e := (hG.valuationStrictBound_2 e).le
    have he2Impl : e ≤ G^[2] e := hG.bLePow 2 e
    have hPowEqLeRfl_9 : G e ≤ G^[2] e := hG.powLeSize (i := 1) (by norm_num) le_rfl
    have hz : ∀ l, AlgOfSize (G^[2] e) E.y
        ((Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => aevalEqPolynomial q.1 (w q.2)) l) := by
      rintro (l | ⟨t, l⟩)
      · exact exceptionalInProof he2Impl (hgen.evalEqZero_3.2.2 l)
      · have hc := (phiInProof_4 E e (w (.inl a₀)) (w (.inl a₀)) (hgen.evalEqZero_3.2.2 _) (hgen.evalEqZero_3.2.2 _)).2.2.2.2.2
        have hfam : E.FamImpl (G e) fun i => aevalEqPolynomial t (E.y i) := by
          refine ⟨hgen.evalEqZero_3.1.trans he1, hgen.evalEqZero_3.1.trans he1, fun i => ?_⟩
          show AlgOfSize (G e) E.y (aevalEqPolynomial t (E.y i))
          rw [hgen.dual t i]
          split_ifs
          · simpa using hc 1 (by simp [Nat.one_le_two_pow])
          · simpa using hc 0 (by simp)
        exact wittVector_118 E (G e) (aevalEqPolynomial t) (w l) hfam (exceptionalInProof he1 (hgen.evalEqZero_3.2.2 l))
    have hcard : card 𝒞.θ ≤ s := by
      have : card 𝒞.θ ≤ card (𝒞.θ ⊕ 𝒞.η) := by simp [Fintype.card_sum]
      omega
    have hbig : 3 * e + 1 ≤ G e := by
      have h1 := hG.2 e
      have h2 : (e + 2) ^ 2 ≤ (e + 2) ^ (e + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hsize : k * (s + 1 + card 𝒞.θ + k) ≤ G^[2] e :=
      hG.mulLeMax (i := 1) (x := k) (y := s + 1 + card 𝒞.θ + k) (by show k ≤ G e; omega)
        (by show s + 1 + card 𝒞.θ + k ≤ G e; omega)
    have hb := boundedDegree hsize (boundedDegreeCard_27 𝓗 hS a₀ col hNeIff)
    have hNeInProof : aeval (Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => aevalEqPolynomial q.1 (w q.2)) (polynomialMvPolynomial_23 𝓗 a₀ col hNeIff) ≠ 0 := by
      exact (aevalEqMatrixGt 𝓗 a₀ w (fun t l => aevalEqPolynomial t (w l)) col hNeIff).trans_ne hNeIff_4
    obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := valuationCondition_92 E (G^[2] e) _ (Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => aevalEqPolynomial q.1 (w q.2))
      (Sum.inl ∘ Sum.inl ∘ T) _
      (funext fun t => congrFun hgen.free t) hz hb hNeInProof
    have hG3 : G (G^[2] e) ≤ G^[9] e := by
      rw [← Function.iterate_succ_apply' G 2 e]
      exact hG.powLeSize (by norm_num) le_rfl
    refine ⟨H, hH0, boundedDegree hG3 boundedDegree_138, ?_⟩
    have hzeroImpl : aeval (Sum.elim x fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) (polynomialMvPolynomial_23 𝓗 a₀ col hNeIff) = 0 :=
      (aevalEqMatrixGt 𝓗 a₀ x v col hNeIff).trans hx0
    have hH := cardFinset F (Sum.elim x fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) hgen.specialisesGtElim hzeroImpl
    simpa only [Function.comp_def, Sum.elim_inl] using hH
  · exact Or.inr ⟨k, col, ⟨hcol, hw1⟩, ⟨fun h => hx0 (congrFun h hNeIff), hx1⟩⟩

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition
