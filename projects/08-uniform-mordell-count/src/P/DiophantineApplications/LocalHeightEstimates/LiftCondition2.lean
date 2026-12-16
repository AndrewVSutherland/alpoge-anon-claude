module
public import P.DiophantineApplications.LocalHeightEstimates.ArithmeticFrameCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

section Merge

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma inlCondition {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : InlCondition F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBd.trans hg,
    fun i j => (coeffInProof_56 i j).trans hH, fun j => (coeffInProof_57 j).trans hH, he⟩

private lemma quotOfSize_31 (hBd : MvPolynomialBoundedDegreeCondition) {τ τ' L : Type} [CommRing L] {w : τ' → L} (e : τ → τ')
    {g g' : ℕ} {x : L} (h : QuotOfSize g (w ∘ e) x) (hg : g ≤ g') : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, hb0Impl, he⟩ := h
  have hr := fun (P : MvPolynomial τ ℤ) (hP : Bounded g P) =>
    (hBd τ' τ' g g' (MvPolynomial.rename e P) 0).1 hg ((hBd τ τ' g g' P 0).2.2.2.2.2.2.2.2.2.1 hP e)
  refine ⟨MvPolynomial.rename e a, MvPolynomial.rename e b, hr a ha, hr b hb, ?_, ?_⟩
  · rwa [MvPolynomial.aeval_rename]
  · rwa [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]

private lemma valueNonneg_18 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma heightNonneg_4 (P : F[X][X]) : 0 ≤ height P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_18 _

end Merge

section Values

variable {L F : Type} [Field L] [Field F] (z : PointImpl L F)

private lemma pointEq {x : L} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  simp [PointImpl.val, h]

private lemma xMembership_40 {x : L} (h : z.val x ≠ 0) : x ∈ z.A := by
  by_contra hx
  exact h (by simp [PointImpl.val, hx])

private lemma mulIdentity_138 {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (z.A.mul_mem hx hy), ← map_mul]
  rfl

private lemma subIdentity_326 {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (z.A.sub_mem hx hy), ← map_sub]
  rfl

private lemma mulNeZero_18 {x y : L} (hx : z.val x ≠ 0) (hy : z.val y ≠ 0) : z.val (x * y) ≠ 0 := by
  rw [mulIdentity_138 z (xMembership_40 z hx) (xMembership_40 z hy)]
  exact mul_ne_zero hx hy

private lemma powNeZero_18 {x : L} (hx : z.val x ≠ 0) (n : ℕ) : z.val (x ^ n) ≠ 0 := by
  induction n with
  | zero =>
    rw [pow_zero, pointEq z z.A.one_mem]
    exact fun h => one_ne_zero ((map_one z.φ).symm.trans h)
  | succ n ih => rw [pow_succ]; exact mulNeZero_18 z ih hx

private lemma valueNeZero_452 (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {x : L} (hx : z.val x ≠ 0) :
    z.val x⁻¹ ≠ 0 := by
  have hm := xMembership_40 z hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx ((pointEq z z.A.zero_mem).trans (map_zero z.φ))
  have h := mulIdentity_138 z hm (hinv x hm hx)
  rw [mul_inv_cancel₀ hx0, pointEq z z.A.one_mem] at h
  intro h0
  rw [h0, mul_zero] at h
  exact one_ne_zero ((map_one z.φ).symm.trans h)

private lemma valueNeZero_441 (hinv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) {x y : L} (hx : z.val x ≠ 0)
    (hy : z.val y ≠ 0) : z.val (x / y) ≠ 0 := by
  rw [div_eq_mul_inv]
  exact mulNeZero_18 z hx (valueNeZero_452 z hinv hy)

private lemma detEqMatrix {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L) (h : ∀ b c, A b c ∈ z.A) :
    z.val A.det = (Matrix.of fun b c => z.val (A b c)).det := by
  let N : Matrix ι ι z.A := fun b c => ⟨_, h b c⟩
  have hN : z.A.subtype.mapMatrix N = A := by ext b c; rfl
  have hmem : A.det ∈ z.A := by rw [← hN, ← RingHom.map_det]; exact (N.det).2
  rw [pointEq z hmem]
  have : (⟨A.det, hmem⟩ : z.A) = N.det := by
    apply Subtype.ext
    change A.det = z.A.subtype N.det
    rw [RingHom.map_det, hN]
  rw [this, RingHom.map_det]
  congr 1
  ext b c
  simp only [Matrix.of_apply, pointEq z (h b c)]
  rfl

end Values

section EtaleCoordinates_2

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K} {M : Type} [DecidableEq M]
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M)

private def matrixInProof_68 : Matrix 𝓑.CardCarrier 𝓑.CardCarrier P.L := Matrix.of fun b c => inlIdentity P (.inr (j c)) b

private def polynomialMvPolynomial_4 (a : 𝓑.CardCarrier) (i : M) : P.L := ∑ b, (matrixInProof_68 P j).adjugate a b * inlIdentity P (.inr i) b

private def matrixAdjugate_2 (a : 𝓑.CardCarrier) (i : M) : P.L :=
  ∑ b, (matrixInProof_68 P j).adjugate a b * P.x (.inr i) (𝓑.D (𝓑.s b))

private def constantsImpl (δ : Derivation F P.L P.L) : Subring P.L where
  carrier := {a | δ a = 0}
  mul_mem' {a b} ha hb := by simp_all [Derivation.leibniz]
  one_mem' := δ.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := δ.map_zero
  neg_mem' {a} ha := by simp_all

private lemma matrixIdentity_1209 (a : 𝓑.CardCarrier) (i : M) :
    subalgebraOpensDualNumber P j a i = (matrixInProof_68 P j).det⁻¹ * polynomialMvPolynomial_4 P j a i := by
  simp only [subalgebraOpensDualNumber, matrixInlIdentity, polynomialMvPolynomial_4, matrixInProof_68, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma inrIdentity_68 {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.CardCarrier) :
    P.pd (.inr i) ((matrixInProof_68 P j).adjugate a b) = 0 ∧ P.pd (.inr i) (matrixInProof_68 P j).det = 0 := by
  let S := constantsImpl P (P.pd (.inr i))
  have hmem : ∀ b c, matrixInProof_68 P j b c ∈ S := fun b c => by
    change P.pd (.inr i) (P.x (.inr (j c)) (𝓑.s b)) = 0
    rw [P.hEqInProof]
    have : (Sum.inr i : 𝓑.CardCarrier ⊕ M) ≠ .inr (j c) := fun h => hi ⟨c, (Sum.inr_injective h).symm⟩
    simp [this]
  let N : Matrix 𝓑.CardCarrier 𝓑.CardCarrier S := fun b c => ⟨_, hmem b c⟩
  have hN : S.subtype.mapMatrix N = matrixInProof_68 P j := by ext b c; rfl
  constructor
  · have h := congrFun (congrFun (RingHom.map_adjugate S.subtype N) a) b
    rw [hN] at h
    rw [← h]
    exact (N.adjugate a b).2
  · rw [← hN, ← RingHom.map_det]
    exact (N.det).2

private lemma inrEqMatrixAdjugate {i : M} (hi : i ∉ Set.range j) (a : 𝓑.CardCarrier) :
    P.pd (.inr i) (polynomialMvPolynomial_4 P j a i) = matrixAdjugate_2 P j a i := by
  simp [polynomialMvPolynomial_4, matrixAdjugate_2, map_sum, Derivation.leibniz, (inrIdentity_68 P j hi a _).1, inlIdentity, P.hEqInProof]

private lemma inrEqZero_12 {i o : M} (hi : i ∉ Set.range j) (inlInProof_59 : i ≠ o) (a : 𝓑.CardCarrier) :
    P.pd (.inr i) (polynomialMvPolynomial_4 P j a o) = 0 := by
  have : (Sum.inr i : 𝓑.CardCarrier ⊕ M) ≠ .inr o := fun h => inlInProof_59 (Sum.inr_injective h)
  simp [polynomialMvPolynomial_4, map_sum, Derivation.leibniz, (inrIdentity_68 P j hi a _).1, inlIdentity, P.hEqInProof, this]

private lemma aevalIdentity_65 {o : M} {a₀ a : 𝓑.CardCarrier} {i : M} (hd : (matrixInProof_68 P j).det ≠ 0)
    (h₁ : polynomialMvPolynomial_4 P j a o ≠ 0) (h₂ : polynomialMvPolynomial_4 P j a₀ i ≠ 0) (h₃ : polynomialMvPolynomial_4 P j a₀ o ≠ 0) :
    matrixIdentity_3 P j o a₀ a i = polynomialMvPolynomial_4 P j a i * polynomialMvPolynomial_4 P j a₀ o / (polynomialMvPolynomial_4 P j a o * polynomialMvPolynomial_4 P j a₀ i) := by
  simp only [matrixIdentity_3, matrixIdentity_1209]
  field_simp

private lemma valuationIdentityEqEqn {o i : M} {a₀ a₁ : 𝓑.CardCarrier} (hi : i ∉ Set.range j) (inlInProof_59 : i ≠ o)
    (hd : (matrixInProof_68 P j).det ≠ 0) (h₁ : polynomialMvPolynomial_4 P j a₁ o ≠ 0) (h₂ : polynomialMvPolynomial_4 P j a₀ i ≠ 0)
    (h₃ : polynomialMvPolynomial_4 P j a₀ o ≠ 0) :
    valuationIdentity_5 P j o a₀ a₁ i = (matrixInProof_68 P j).det * polynomialMvPolynomial_4 P j a₀ o *
      (matrixAdjugate_2 P j a₁ i * polynomialMvPolynomial_4 P j a₀ i - polynomialMvPolynomial_4 P j a₁ i * matrixAdjugate_2 P j a₀ i) /
        (polynomialMvPolynomial_4 P j a₁ o * polynomialMvPolynomial_4 P j a₀ i ^ 3) := by
  rw [valuationIdentity_5, aevalIdentity_65 P j hd h₁ h₂ h₃, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz,
    inrEqMatrixAdjugate P j hi, inrEqMatrixAdjugate P j hi, inrEqZero_12 P j hi inlInProof_59, inrEqZero_12 P j hi inlInProof_59, matrixIdentity_1209]
  simp only [smul_eq_mul]
  field_simp
  ring

private lemma matrixIdentityEqMul {o i i' : M} {a₀ a₁ : 𝓑.CardCarrier} (hd : (matrixInProof_68 P j).det ≠ 0)
    (h₁ : polynomialMvPolynomial_4 P j a₁ o ≠ 0) (h₂ : polynomialMvPolynomial_4 P j a₀ i ≠ 0) (h₂' : polynomialMvPolynomial_4 P j a₀ i' ≠ 0)
    (h₃ : polynomialMvPolynomial_4 P j a₀ o ≠ 0) :
    matrixIdentity_3 P j o a₀ a₁ i - matrixIdentity_3 P j o a₀ a₁ i' = polynomialMvPolynomial_4 P j a₀ o *
      (polynomialMvPolynomial_4 P j a₁ i * polynomialMvPolynomial_4 P j a₀ i' - polynomialMvPolynomial_4 P j a₁ i' * polynomialMvPolynomial_4 P j a₀ i) /
        (polynomialMvPolynomial_4 P j a₁ o * polynomialMvPolynomial_4 P j a₀ i * polynomialMvPolynomial_4 P j a₀ i') := by
  rw [aevalIdentity_65 P j hd h₁ h₂ h₃, aevalIdentity_65 P j hd h₁ h₂' h₃]
  field_simp

end EtaleCoordinates_2

section PairFilterLogUpdateCommData

variable (hBd : MvPolynomialBoundedDegreeCondition) {σ : Type}
include hBd

private lemma xLePow {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded g p) : Bounded g' p :=
  (hBd σ σ g g' p 0).1 h hp

private lemma boundedDegreeMvPolynomial_38 (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) := (hBd σ σ g g 0 0).2.1

private lemma mvPolynomialInProof_663 (i : σ) : Bounded 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := (hBd σ σ 0 0 0 0).2.2.1 i

private lemma matrixInProof_122 : Bounded 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hBd σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

private lemma normSubLeAddLeAdd {g : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded g p) (hq : Bounded g q) :
    Bounded (g + 1) (p - q) := by
  rw [sub_eq_add_neg]
  exact (hBd σ σ g g p (-q)).2.2.2.2.2.1 hp ((hBd σ σ g g q 0).2.2.2.2.1 hq)

private lemma cardInProof_3 {g g' : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded g p) (hq : Bounded g' q) :
    Bounded (g + g') (p * q) := (hBd σ σ g g' p q).2.2.2.2.2.2.1 hp hq

private lemma boundedDegreeMembership_4 {ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) := ((hBd σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

private lemma matrixGtAeval {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ} (A : Matrix ι ι (MvPolynomial σ ℤ))
    (h : ∀ b c, Bounded g (A b c)) : Bounded (Fintype.card ι * (g + Fintype.card ι)) A.det :=
  (hBd σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 A h

end PairFilterLogUpdateCommData

section modelInProof_53

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K} {M : Type} [DecidableEq M]
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M)

private def finsuppMembership (p : M × (𝓑.CardCarrier ⊕ 𝓑.CardCarrier)) : P.L :=
  P.x (.inr p.1) (Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) p.2)

private def matrixCardCarrier_3 : Matrix 𝓑.CardCarrier 𝓑.CardCarrier (MvPolynomial (M × (𝓑.CardCarrier ⊕ 𝓑.CardCarrier)) ℤ) :=
  Matrix.of fun b c => MvPolynomial.X (j c, .inl b)

private def mvPolynomialCardCarrier_9 (a : 𝓑.CardCarrier) (i : M) : MvPolynomial (M × (𝓑.CardCarrier ⊕ 𝓑.CardCarrier)) ℤ :=
  ∑ b, (matrixCardCarrier_3 j).adjugate a b * MvPolynomial.X (i, .inl b)

private def mvPolynomialCardCarrier_8 (a : 𝓑.CardCarrier) (i : M) : MvPolynomial (M × (𝓑.CardCarrier ⊕ 𝓑.CardCarrier)) ℤ :=
  ∑ b, (matrixCardCarrier_3 j).adjugate a b * MvPolynomial.X (i, .inr b)

private lemma mvPolynomialEqMatrix_8 : (MvPolynomial.aeval (finsuppMembership P)).mapMatrix (matrixCardCarrier_3 j) = matrixInProof_68 P j := by
  ext b c
  simp [matrixCardCarrier_3, matrixInProof_68, finsuppMembership, inlIdentity]

private lemma aevalEqMatrix : MvPolynomial.aeval (finsuppMembership P) (matrixCardCarrier_3 j).det = (matrixInProof_68 P j).det := by
  rw [AlgHom.map_det, mvPolynomialEqMatrix_8]

private lemma mvPolynomialEqMatrix_10 (a b : 𝓑.CardCarrier) :
    MvPolynomial.aeval (finsuppMembership P) ((matrixCardCarrier_3 j).adjugate a b) = (matrixInProof_68 P j).adjugate a b := by
  rw [← mvPolynomialEqMatrix_8 P j, ← AlgHom.map_adjugate]
  rfl

private lemma mvPolynomialIdentity_491 (a : 𝓑.CardCarrier) (i : M) :
    MvPolynomial.aeval (finsuppMembership P) (mvPolynomialCardCarrier_9 j a i) = polynomialMvPolynomial_4 P j a i := by
  simp [mvPolynomialCardCarrier_9, polynomialMvPolynomial_4, mvPolynomialEqMatrix_10, finsuppMembership, inlIdentity]

private lemma mvPolynomialEqMatrixAdjugate (a : 𝓑.CardCarrier) (i : M) :
    MvPolynomial.aeval (finsuppMembership P) (mvPolynomialCardCarrier_8 j a i) = matrixAdjugate_2 P j a i := by
  simp [mvPolynomialCardCarrier_8, matrixAdjugate_2, mvPolynomialEqMatrix_10, finsuppMembership]

omit [DecidableEq M] in
private lemma boundedDegreeCard_3 (hBd : MvPolynomialBoundedDegreeCondition) (a b : 𝓑.CardCarrier) :
    Bounded (Fintype.card 𝓑.CardCarrier * (1 + Fintype.card 𝓑.CardCarrier)) ((matrixCardCarrier_3 (M := M) j).adjugate a b) := by
  rw [Matrix.adjugate_apply]
  apply matrixGtAeval hBd
  intro r s
  by_cases hr : r = b
  · subst hr
    rw [Matrix.updateRow_self]
    by_cases hs : s = a
    · subst hs; simpa using matrixInProof_122 hBd
    · simpa [Pi.single_apply, hs] using boundedDegreeMvPolynomial_38 hBd 1
  · rw [Matrix.updateRow_ne hr]
    exact mvPolynomialInProof_663 hBd _

omit [DecidableEq M] in
private lemma boundedDegreeCard_15 (hBd : MvPolynomialBoundedDegreeCondition) (a : 𝓑.CardCarrier) (i : M) :
    Bounded (Fintype.card 𝓑.CardCarrier * (1 + Fintype.card 𝓑.CardCarrier) + 1 + Fintype.card 𝓑.CardCarrier) (mvPolynomialCardCarrier_9 j a i) ∧
    Bounded (Fintype.card 𝓑.CardCarrier * (1 + Fintype.card 𝓑.CardCarrier) + 1 + Fintype.card 𝓑.CardCarrier)
      (mvPolynomialCardCarrier_8 j a i) := by
  constructor
  · simpa [mvPolynomialCardCarrier_9] using boundedDegreeMembership_4 hBd Finset.univ _ fun b _ => cardInProof_3 hBd (boundedDegreeCard_3 j hBd a b) (mvPolynomialInProof_663 hBd _)
  · simpa [mvPolynomialCardCarrier_8] using boundedDegreeMembership_4 hBd Finset.univ _ fun b _ => cardInProof_3 hBd (boundedDegreeCard_3 j hBd a b) (mvPolynomialInProof_663 hBd _)

end modelInProof_53

section ClsPrimesCondition

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma repIdentity_10 {t y : K} {g m : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm : m ≤ g) : InlCondition F t y g H (t ^ m) := by
  have h01Impl : ∀ x : F, (x = 0 ∨ x = 1) → ht x ≤ H := by
    rintro x (rfl | rfl) <;> simp [AbcStatement.ht, hH]
  refine ⟨Polynomial.C (Polynomial.X ^ m), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_,
    fun j => ?_, by rw [map_one, one_mul, Polynomial.eval₂_C]; simp⟩
  · rw [Polynomial.coeff_C]
    split_ifs <;> simp [hm]
  · apply h01Impl
    rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X_pow]; split_ifs <;> simp
    · simp
  · apply h01Impl
    rw [Polynomial.coeff_one]
    split_ifs <;> simp

private lemma inlCondition_6 (hAlgebraMapIdentity_8 : ValuationConditionJumpCondition) {G : ℕ → ℕ} (hG : ValuationCondition G) (injectiveAlgebraMap_25 : SubmonoidConditionRepCondition G) {𝓑 : MatrixIsSymmHermiteHermiteData F K}
    {P₀ : F[X][X]} {y : K} {g : ℕ} {H₀ H : ℝ} (hS : SizedImpl 𝓑 P₀ y g H₀) (hH : H₀ ≤ H) (b : 𝓑.CardCarrier) :
    InlCondition F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H)) (𝓑.s b) ∧
      InlCondition F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H)) (𝓑.D (𝓑.s b)) := by
  obtain ⟨hlt, -, -, hmono, harith, -⟩ := hAlgebraMapIdentity_8 G hG
  have memSpanPair : 0 ≤ H₀ := (heightNonneg_4 P₀).trans hS.height_le
  have hm : (b.2 : ℕ) ≤ g := by have := b.2.2; have := hS.cardBound_5 b.1; omega
  have hs : InlCondition F 𝓑.t y (G g) (G g * (1 + H₀)) (𝓑.s b) :=
    ((injectiveAlgebraMap_25 F K P₀ 𝓑.t y 𝓑.D g H₀ hS.model 𝓑.hOneIdentity hS.degree hS.height_le).2 _ _ (repIdentity_10 memSpanPair hm)
      (hS.basis b.1).2).1 _ (Or.inr (Or.inl rfl))
  have hFInProof : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hlt g; omega)
  have hdegImpl : DegreeLe P₀ (G g) := ⟨hS.degree.1.trans (hlt g).le, fun i => (hS.degree.2 i).trans (hlt g).le⟩
  have hFinrankIdentity : height P₀ ≤ G g * (1 + H₀) := hS.height_le.trans (by nlinarith)
  have hD : InlCondition F 𝓑.t y (G (G g)) (G (G g) * (1 + G g * (1 + H₀))) (𝓑.D (𝓑.s b)) :=
    ((injectiveAlgebraMap_25 F K P₀ 𝓑.t y 𝓑.D (G g) _ hS.model 𝓑.hOneIdentity hdegImpl hFinrankIdentity).2 _ _ hs hs).1 _ (Or.inr (Or.inr (Or.inr rfl)))
  have h1 : G g ≤ G^[10] g := by simpa using hmono 1 10 g g (by norm_num) le_rfl
  have h2 : G (G g) ≤ G^[2] g := le_rfl
  have h3 : G (G g) * (1 + G g) ≤ G^[3] g :=
    (harith 2 g _ _ h2 (by have := hlt (G g); change 1 + G g ≤ G (G g); omega)).2.1
  have h4 : G^[3] g ≤ G^[10] g := hmono 3 10 g g (by norm_num) le_rfl
  constructor
  · exact inlCondition hs h1 (mul_le_mul (by exact_mod_cast h1) (by linarith) (by linarith) (by positivity))
  · refine inlCondition hD (h2.trans ((hmono 2 10 g g (by norm_num) le_rfl))) ?_
    have h5 : ((G (G g) * (1 + G g) : ℕ) : ℝ) ≤ G^[10] g := by exact_mod_cast h3.trans h4
    push_cast at h5
    have hA : (0 : ℝ) ≤ G (G g) := by positivity
    have h6Impl : (G (G g) : ℝ) * (1 + G g * (1 + H₀)) ≤ G (G g) * (1 + G g) * (1 + H) := by
      nlinarith [mul_nonneg hA (mul_nonneg (Nat.cast_nonneg (G g)) (sub_nonneg.2 hH)),
        mul_nonneg hA (memSpanPair.trans hH)]
    exact h6Impl.trans (mul_le_mul_of_nonneg_right h5 (by linarith))

private theorem matrixNeInsert (hAlgebraMapIdentity_8 : ValuationConditionJumpCondition) (mDifferentiableAt : DerivationLinearIndependentCondition) (hGNotMemIdeal : CharZeroCardCarrierCondition)
    (hBd : MvPolynomialBoundedDegreeCondition) {G : ℕ → ℕ} (hG : ValuationCondition G) (injectiveAlgebraMap_25 : SubmonoidConditionRepCondition G) (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P₀ : F[X][X]) (y : K)
    (g : ℕ) (H₀ H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K) (M : Type) [Fintype M] [DecidableEq M]
    (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M) (o : M) (a₀ a₁ : 𝓑.CardCarrier) (hS : SizedImpl 𝓑 P₀ y g H₀)
    (hind : LinearIndependent F 𝓑.s) (hM : Fintype.card M ≤ g) (ho : o ∉ Set.range j) (ha : a₀ ≠ a₁) :
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L), n + 𝒰.card ≤ G^[10] g ∧
      (∀ f, InlCondition F 𝓑.t y (G^[10] g) (G^[10] g * (1 + H₀)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize (G^[10] g) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      ∀ (x : M → pointsImpl F K) (z : PointImpl P.L F), (∀ i, MvPolynomialLenData 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        DerivationPointPointsErrData P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
          (Matrix.of fun b c => valueImpl (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (subalgebraOpensDualNumber P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (subalgebraOpensDualNumber P j a₀ i) ≠ 0 ∧ z.val (valuationIdentity_5 P j o a₀ a₁ i) ≠ 0 ∧
            ∀ i' ∉ insert o (Set.range j), i ≠ i' → z.val (matrixIdentity_3 P j o a₀ a₁ i) ≠ z.val (matrixIdentity_3 P j o a₀ a₁ i') := by
  classical
  obtain ⟨-, -, -, hmono, -, -⟩ := hAlgebraMapIdentity_8 G hG
  have hK := hS.aevalEqAlgebraMap
  let e := Fintype.equivFin (𝓑.CardCarrier ⊕ 𝓑.CardCarrier)
  let Φ : Fin (Fintype.card (𝓑.CardCarrier ⊕ 𝓑.CardCarrier)) → K := fun f => Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) (e.symm f)
  have hdet0 : (matrixInProof_68 P j).det ≠ 0 := by
    have h := mDifferentiableAt F K 𝓑.D (𝓑.CardCarrier ⊕ M) 𝓑.CardCarrier P (j.trans ⟨Sum.inr, Sum.inr_injective⟩) 𝓑.s hind
    rwa [← Matrix.det_transpose] at h
  have hNumNeRatFunc : ∀ a, ∀ i ∉ Set.range j, polynomialMvPolynomial_4 P j a i ≠ 0 := fun a i hi h => by
    have := (hGNotMemIdeal F K hK 𝓑 M P j).1 a i hi
    rw [matrixIdentity_1209, h, mul_zero] at this
    exact this rfl
  have hout : ∀ {i}, i ∉ insert o (Set.range j) → i ∉ Set.range j ∧ i ≠ o := fun hi =>
    ⟨fun h => hi (Set.mem_insert_of_mem _ h), fun h => hi (h ▸ Set.mem_insert _ _)⟩
  have equationInProof : ∀ i ∉ insert o (Set.range j), valuationIdentity_5 P j o a₀ a₁ i = (matrixInProof_68 P j).det * polynomialMvPolynomial_4 P j a₀ o *
      (matrixAdjugate_2 P j a₁ i * polynomialMvPolynomial_4 P j a₀ i - polynomialMvPolynomial_4 P j a₁ i * matrixAdjugate_2 P j a₀ i) /
        (polynomialMvPolynomial_4 P j a₁ o * polynomialMvPolynomial_4 P j a₀ i ^ 3) := fun i hi =>
    valuationIdentityEqEqn P j (hout hi).1 (hout hi).2 hdet0 (hNumNeRatFunc a₁ o ho) (hNumNeRatFunc a₀ i (hout hi).1) (hNumNeRatFunc a₀ o ho)
  have hAevalGtElim : ∀ i ∉ insert o (Set.range j),
      matrixAdjugate_2 P j a₁ i * polynomialMvPolynomial_4 P j a₀ i - polynomialMvPolynomial_4 P j a₁ i * matrixAdjugate_2 P j a₀ i ≠ 0 := fun i hi h => by
    have := ((hGNotMemIdeal F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i hi).1
    rw [equationInProof i hi, h, mul_zero, zero_div] at this
    exact this rfl
  have infinitePlaceInProof_41 : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j),
      matrixIdentity_3 P j o a₀ a₁ i - matrixIdentity_3 P j o a₀ a₁ i' = polynomialMvPolynomial_4 P j a₀ o *
        (polynomialMvPolynomial_4 P j a₁ i * polynomialMvPolynomial_4 P j a₀ i' - polynomialMvPolynomial_4 P j a₁ i' * polynomialMvPolynomial_4 P j a₀ i) /
          (polynomialMvPolynomial_4 P j a₁ o * polynomialMvPolynomial_4 P j a₀ i * polynomialMvPolynomial_4 P j a₀ i') := fun i hi i' hi' =>
    matrixIdentityEqMul P j hdet0 (hNumNeRatFunc a₁ o ho) (hNumNeRatFunc a₀ i (hout hi).1) (hNumNeRatFunc a₀ i' (hout hi').1) (hNumNeRatFunc a₀ o ho)
  have hR0Impl : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j), i ≠ i' →
      polynomialMvPolynomial_4 P j a₁ i * polynomialMvPolynomial_4 P j a₀ i' - polynomialMvPolynomial_4 P j a₁ i' * polynomialMvPolynomial_4 P j a₀ i ≠ 0 := fun i hi i' hi' hii h => by
    have hsub := infinitePlaceInProof_41 i hi i' hi'
    rw [h, mul_zero, zero_div, sub_eq_zero] at hsub
    have h1 := ((hGNotMemIdeal F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i' hi').2 i hi hii
    have h2 := ((hGNotMemIdeal F K hK 𝓑 M P j).2 o ho a₀ a₁ ha i hi).1
    rw [valuationIdentity_5, hsub, h1, zero_div] at h2
    exact h2 rfl
  let MvPolynomialIccCondition : M → MvPolynomial (M × (𝓑.CardCarrier ⊕ 𝓑.CardCarrier)) ℤ := fun i =>
    mvPolynomialCardCarrier_8 j a₁ i * mvPolynomialCardCarrier_9 j a₀ i - mvPolynomialCardCarrier_9 j a₁ i * mvPolynomialCardCarrier_8 j a₀ i
  let LieRangeCondition : M × M → MvPolynomial (M × (𝓑.CardCarrier ⊕ 𝓑.CardCarrier)) ℤ := fun p =>
    mvPolynomialCardCarrier_9 j a₁ p.1 * mvPolynomialCardCarrier_9 j a₀ p.2 - mvPolynomialCardCarrier_9 j a₁ p.2 * mvPolynomialCardCarrier_9 j a₀ p.1
  let poly : Unit ⊕ (𝓑.CardCarrier × M) ⊕ M ⊕ (M × M) → MvPolynomial (M × (𝓑.CardCarrier ⊕ 𝓑.CardCarrier)) ℤ :=
    Sum.elim (fun _ => (matrixCardCarrier_3 j).det) (Sum.elim (fun p => mvPolynomialCardCarrier_9 j p.1 p.2) (Sum.elim MvPolynomialIccCondition LieRangeCondition))
  let valid : Unit ⊕ (𝓑.CardCarrier × M) ⊕ M ⊕ (M × M) → Prop :=
    Sum.elim (fun _ => True) (Sum.elim (fun p => p.2 ∉ Set.range j) (Sum.elim (fun i => i ∉ insert o (Set.range j))
      fun p => p.1 ∉ insert o (Set.range j) ∧ p.2 ∉ insert o (Set.range j) ∧ p.1 ≠ p.2))
  let 𝒰 : Finset P.L := (Finset.univ.filter valid).image fun τ => MvPolynomial.aeval (finsuppMembership P) (poly τ)
  have hmemU : ∀ τ, valid τ → MvPolynomial.aeval (finsuppMembership P) (poly τ) ∈ 𝒰 := fun τ h =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hQ : ∀ i, MvPolynomial.aeval (finsuppMembership P) (MvPolynomialIccCondition i) =
      matrixAdjugate_2 P j a₁ i * polynomialMvPolynomial_4 P j a₀ i - polynomialMvPolynomial_4 P j a₁ i * matrixAdjugate_2 P j a₀ i := fun i => by
    simp [MvPolynomialIccCondition, mvPolynomialIdentity_491, mvPolynomialEqMatrixAdjugate]
  have hR : ∀ p : M × M, MvPolynomial.aeval (finsuppMembership P) (LieRangeCondition p) =
      polynomialMvPolynomial_4 P j a₁ p.1 * polynomialMvPolynomial_4 P j a₀ p.2 - polynomialMvPolynomial_4 P j a₁ p.2 * polynomialMvPolynomial_4 P j a₀ p.1 := fun p => by
    simp [LieRangeCondition, mvPolynomialIdentity_491]
  have hNeInProof : ∀ τ, valid τ → MvPolynomial.aeval (finsuppMembership P) (poly τ) ≠ 0 := by
    rintro (_ | ⟨a, i⟩ | i | ⟨i, i'⟩) h
    · simpa [poly, aevalEqMatrix] using hdet0
    · simpa [poly, mvPolynomialIdentity_491] using hNumNeRatFunc a i h
    · simpa [poly, hQ] using hAevalGtElim i h
    · simpa [poly, hR] using hR0Impl i h.1 i' h.2.1 h.2.2
  have hc : Fintype.card 𝓑.CardCarrier ≤ g := hS.card_le
  have hc2Impl : 2 ≤ Fintype.card 𝓑.CardCarrier := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have hG3 : (g + 2) ^ 3 ≤ G^[10] g := by
    have h1 : (g + 2) ^ 3 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : G g ≤ G^[10] g := by simpa using hmono 1 10 g g (by norm_num) le_rfl
    exact h1.trans ((hG.2 g).trans h2)
  have hcg : Fintype.card 𝓑.CardCarrier * (1 + Fintype.card 𝓑.CardCarrier) ≤ g * (1 + g) := Nat.mul_le_mul hc (by omega)
  have hMBound : 2 * (g * (1 + g)) + 2 * g + 3 ≤ (g + 2) ^ 3 := by nlinarith [Nat.zero_le (g * g * g)]
  have hsize : Fintype.card 𝓑.CardCarrier * (1 + Fintype.card 𝓑.CardCarrier) + 1 + Fintype.card 𝓑.CardCarrier +
      (Fintype.card 𝓑.CardCarrier * (1 + Fintype.card 𝓑.CardCarrier) + 1 + Fintype.card 𝓑.CardCarrier) + 1 ≤ G^[10] g := by omega
  have aevalEqEvalEval : ∀ τ, Bounded (Fintype.card 𝓑.CardCarrier * (1 + Fintype.card 𝓑.CardCarrier) + 1 + Fintype.card 𝓑.CardCarrier +
      (Fintype.card 𝓑.CardCarrier * (1 + Fintype.card 𝓑.CardCarrier) + 1 + Fintype.card 𝓑.CardCarrier) + 1) (poly τ) := by
    rintro (_ | ⟨a, i⟩ | i | ⟨i, i'⟩)
    · exact xLePow hBd (by omega) (matrixGtAeval hBd (matrixCardCarrier_3 (M := M) j) fun b c => mvPolynomialInProof_663 hBd _)
    · exact xLePow hBd (by omega) (boundedDegreeCard_15 j hBd a i).1
    · exact normSubLeAddLeAdd hBd (cardInProof_3 hBd (boundedDegreeCard_15 j hBd a₁ i).2 (boundedDegreeCard_15 j hBd a₀ i).1)
        (cardInProof_3 hBd (boundedDegreeCard_15 j hBd a₁ i).1 (boundedDegreeCard_15 j hBd a₀ i).2)
    · exact normSubLeAddLeAdd hBd (cardInProof_3 hBd (boundedDegreeCard_15 j hBd a₁ i).1 (boundedDegreeCard_15 j hBd a₀ i').1)
        (cardInProof_3 hBd (boundedDegreeCard_15 j hBd a₁ i').1 (boundedDegreeCard_15 j hBd a₀ i).1)
  have hfam : (fun p : M × Fin (Fintype.card (𝓑.CardCarrier ⊕ 𝓑.CardCarrier)) => P.x (.inr p.1) (Φ p.2)) ∘
      (fun p : M × (𝓑.CardCarrier ⊕ 𝓑.CardCarrier) => (p.1, e p.2)) = finsuppMembership P := by
    funext p
    simp [Φ, finsuppMembership]
  refine ⟨Fintype.card (𝓑.CardCarrier ⊕ 𝓑.CardCarrier), Φ, 𝒰, ?_, ?_, ?_, ?_⟩
  · have h1 : 𝒰.card ≤ Fintype.card (Unit ⊕ (𝓑.CardCarrier × M) ⊕ M ⊕ (M × M)) :=
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit] at h1 ⊢
    have h2 : Fintype.card 𝓑.CardCarrier * Fintype.card M ≤ g * g := Nat.mul_le_mul hc hM
    have h3 : Fintype.card M * Fintype.card M ≤ g * g := Nat.mul_le_mul hM hM
    have h4 : 2 * (g * g) + 3 * g + 1 ≤ (g + 2) ^ 3 := by nlinarith [Nat.zero_le (g * g * g)]
    omega
  · intro f
    change InlCondition F 𝓑.t y _ _ (Sum.elim 𝓑.s (fun b => 𝓑.D (𝓑.s b)) (e.symm f))
    generalize e.symm f = s
    rcases s with b | b
    exacts [(inlCondition_6 hAlgebraMapIdentity_8 hG injectiveAlgebraMap_25 hS le_rfl b).1, (inlCondition_6 hAlgebraMapIdentity_8 hG injectiveAlgebraMap_25 hS le_rfl b).2]
  · intro u hu
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hu
    have hvImpl := (Finset.mem_filter.1 hτ).2
    refine ⟨hNeInProof τ hvImpl, quotOfSize_31 hBd (fun p : M × (𝓑.CardCarrier ⊕ 𝓑.CardCarrier) => (p.1, e p.2)) ?_ hsize⟩
    rw [hfam]
    exact ⟨poly τ, 1, aevalEqEvalEval τ, xLePow hBd (by omega) (matrixInProof_122 hBd), by simp, by simp⟩
  · intro x z hx hz hU
    have hvImpl : ∀ τ, valid τ → z.val (MvPolynomial.aeval (finsuppMembership P) (poly τ)) ≠ 0 := fun τ h => hU _ (hmemU τ h)
    have valuationLeProd : z.val (matrixInProof_68 P j).det ≠ 0 := by
      have := hvImpl (Sum.inl ()) trivial
      simpa [poly, aevalEqMatrix] using this
    have hRangeDistinct_3 : ∀ a, ∀ i ∉ Set.range j, z.val (polynomialMvPolynomial_4 P j a i) ≠ 0 := fun a i hi => by
      have := hvImpl (Sum.inr (Sum.inl (a, i))) hi
      simpa [poly, mvPolynomialIdentity_491] using this
    have inrInProof_40 : ∀ i ∉ insert o (Set.range j), z.val (matrixAdjugate_2 P j a₁ i * polynomialMvPolynomial_4 P j a₀ i -
        polynomialMvPolynomial_4 P j a₁ i * matrixAdjugate_2 P j a₀ i) ≠ 0 := fun i hi => by
      have := hvImpl (Sum.inr (Sum.inr (Sum.inl i))) hi
      simpa [poly, hQ] using this
    have dfInProof : ∀ i ∉ insert o (Set.range j), ∀ i' ∉ insert o (Set.range j), i ≠ i' →
        z.val (polynomialMvPolynomial_4 P j a₁ i * polynomialMvPolynomial_4 P j a₀ i' - polynomialMvPolynomial_4 P j a₁ i' * polynomialMvPolynomial_4 P j a₀ i) ≠ 0 :=
      fun i hi i' hi' hii => by
        have := hvImpl (Sum.inr (Sum.inr (Sum.inr (i, i')))) ⟨hi, hi', hii⟩
        simpa [poly, hR] using this
    refine ⟨?_, fun a => ?_, fun i hi => ⟨?_, ?_, fun i' hi' hii => ?_⟩⟩
    · have hNormLeX : ∀ b c, matrixInProof_68 P j b c ∈ z.A ∧ z.val (matrixInProof_68 P j b c) = valueImpl (x (j c)) (𝓑.s b) :=
        fun b c => by
          have hs : 𝓑.s b ∈ (x (j c)).1 := by simpa [Φ] using (hx (j c)).2 (e (Sum.inl b))
          simpa [matrixInProof_68, inlIdentity] using hz.mem (.inr (j c)) (𝓑.s b) hs
      have hm : (Matrix.of fun b c => z.val (matrixInProof_68 P j b c)) = Matrix.of fun b c => valueImpl (x (j c)) (𝓑.s b) := by
        ext b c
        simp [(hNormLeX b c).2]
      intro h0
      apply valuationLeProd
      rw [detEqMatrix z (matrixInProof_68 P j) fun b c => (hNormLeX b c).1, hm]
      exact h0
    · rw [matrixIdentity_1209]
      exact mulNeZero_18 z (valueNeZero_452 z hz.inv valuationLeProd) (hRangeDistinct_3 a o ho)
    · rw [matrixIdentity_1209]
      exact mulNeZero_18 z (valueNeZero_452 z hz.inv valuationLeProd) (hRangeDistinct_3 a₀ i (hout hi).1)
    · rw [equationInProof i hi]
      exact valueNeZero_441 z hz.inv (mulNeZero_18 z (mulNeZero_18 z valuationLeProd (hRangeDistinct_3 a₀ o ho)) (inrInProof_40 i hi))
        (mulNeZero_18 z (hRangeDistinct_3 a₁ o ho) (powNeZero_18 z (hRangeDistinct_3 a₀ i (hout hi).1) 3))
    · intro heq
      have hr : ∀ l ∉ insert o (Set.range j), z.val (matrixIdentity_3 P j o a₀ a₁ l) ≠ 0 := fun l hl => by
        rw [aevalIdentity_65 P j hdet0 (hNumNeRatFunc a₁ o ho) (hNumNeRatFunc a₀ l (hout hl).1) (hNumNeRatFunc a₀ o ho)]
        exact valueNeZero_441 z hz.inv (mulNeZero_18 z (hRangeDistinct_3 a₁ l (hout hl).1) (hRangeDistinct_3 a₀ o ho))
          (mulNeZero_18 z (hRangeDistinct_3 a₁ o ho) (hRangeDistinct_3 a₀ l (hout hl).1))
      have hd : z.val (matrixIdentity_3 P j o a₀ a₁ i - matrixIdentity_3 P j o a₀ a₁ i') ≠ 0 := by
        rw [infinitePlaceInProof_41 i hi i' hi']
        exact valueNeZero_441 z hz.inv (mulNeZero_18 z (hRangeDistinct_3 a₀ o ho) (dfInProof i hi i' hi' hii))
          (mulNeZero_18 z (mulNeZero_18 z (hRangeDistinct_3 a₁ o ho) (hRangeDistinct_3 a₀ i (hout hi).1)) (hRangeDistinct_3 a₀ i' (hout hi').1))
      rw [subIdentity_326 z (xMembership_40 z (hr i hi)) (xMembership_40 z (hr i' hi')), heq, sub_self] at hd
      exact hd rfl

private lemma linearIndependentInProof_24 (hVMemL : DerivationValuationCondition) {𝓑 : MatrixIsSymmHermiteHermiteData F K} {y : K} {H : ℝ}
    {q : 𝓑.CardCarrier → pointsImpl F K} (hq : ConstAlgebraMapClosedNData 𝓑 q) (hp : ∀ b, MvPolynomialLenData 𝓑 y H (q b)) :
    LinearIndependent F 𝓑.s := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hvImpl : Matrix.mulVec (Matrix.of fun r b => valueImpl (q r) (𝓑.s b)) c = 0 := by
    funext r
    obtain ⟨φ, hφ, hconst, -⟩ := (hVMemL F K).1 (q r)
    have ht : 𝓑.t ∈ (q r).1 := ((hp r).2.2 𝓑.t (Or.inl rfl)).1
    have hs : ∀ a, 𝓑.s a ∈ (q r).1 := fun a =>
      mul_mem (pow_mem ht _) ((hp r).2.2 _ (Or.inr (Or.inr (Or.inr ⟨a.1, rfl⟩)))).1
    have hcmImpl : ∀ a, algebraMap F K (c a) ∈ (q r).1 := fun a => (q r).2.1 (c a)
    let v : (q r).1 := ∑ a, ⟨algebraMap F K (c a), hcmImpl a⟩ * ⟨𝓑.s a, hs a⟩
    have hvc : (v : K) = ∑ a, c a • 𝓑.s a := by simp [v, Algebra.smul_def]
    have hv0Impl : v = 0 := Subtype.ext (by rw [hvc, hc]; rfl)
    have h := congrArg φ hv0Impl
    rw [map_zero, map_sum] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, hφ, hφ]
    simp only [hconst]
    ring
  intro b
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hq.2.2 hvImpl) b

end ClsPrimesCondition

theorem liftCondition_172 : LiftCondition_119 := by
  intro hAlgebraMapIdentity_8 hBd hVMemL mDifferentiableAt hGNotMemIdeal G G' hL injectiveAlgebraMap_25 F K _ _ _ _ 𝓑 P₀ y g H₀ H q M _ _ P j o a₀ a₁ hS _ hq hn hM ho ha
  classical
  have hG : ValuationCondition G := hL.1
  obtain ⟨-, -, -, hmono, -, -⟩ := hAlgebraMapIdentity_8 G hG
  have hle : G^[10] g ≤ G' g := (hmono 10 99 g g (by norm_num) le_rfl).trans (hL.2 g)
  have memSpanPair : 0 ≤ H₀ := (heightNonneg_4 P₀).trans hS.height_le
  obtain ⟨n, Φ, 𝒰, hc, hR, hU, hA⟩ := matrixNeInsert hAlgebraMapIdentity_8 mDifferentiableAt hGNotMemIdeal hBd hG injectiveAlgebraMap_25 𝓑 P₀ y g H₀ H q M P j o a₀ a₁
    hS (linearIndependentInProof_24 hVMemL hn hq) hM ho ha
  refine ⟨n, Φ, 𝒰, ∅, hc.trans hle, fun f => inlCondition (hR f) hle ?_, fun u hu => by
    obtain ⟨a, b, ha, hb, hb0Impl, he⟩ := (hU u hu).2
    exact ⟨(hU u hu).1, a, b, xLePow hBd hle ha, xLePow hBd hle hb, hb0Impl, he⟩, by simp, fun x z hx hz hu =>
      hA x z (fun i => (hx i).2) hz hu⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by linarith)

end Corollaries.Curves
