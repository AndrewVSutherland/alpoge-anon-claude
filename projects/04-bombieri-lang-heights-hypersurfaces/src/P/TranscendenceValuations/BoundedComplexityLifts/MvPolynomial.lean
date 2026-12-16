module
public import P.TranscendenceValuations.BoundedComplexityLifts.LiftConditionHeightTransferCondition
public import P.TranscendenceValuations.BoundedComplexityLifts.BoundedDegree

@[expose] public section

noncomputable section
namespace EffectiveEliminationInputs.PolynomialElimination
open MvPolynomial EffectiveEliminationInputs.EffectiveForm
open Fintype (card)

namespace CharZeroIsAlgClosedCondition_29

section Linear
variable {K m n : Type} [Field K] [Fintype m] [Fintype n]

theorem existsLinearIndependent_2 {V : Type} [AddCommGroup V] [Module K V] (v : n → V) {k : ℕ}
    (hk : k ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ s : Fin k → n, LinearIndependent K (v ∘ s) := by
  obtain ⟨κ', a, ha, hspImpl, hli⟩ := exists_linearIndependent' K v
  have : Finite κ' := Finite.of_injective a ha
  have : Fintype κ' := Fintype.ofFinite κ'
  rw [← hspImpl, finrank_span_eq_card hli] at hk
  let e : Fin k ↪ κ' := (Fin.castLEEmb hk).trans (Fintype.equivFin κ').symm.toEmbedding
  exact ⟨a ∘ e, hli.comp e e.injective⟩

omit [Fintype m] in
theorem kLeRank (A : Matrix m n K) {k : ℕ} (r : Fin k → m) (s : Fin k → n)
    (h : (A.submatrix r s).det ≠ 0) : k ≤ A.rank := by
  have := A.rank_submatrix_le r s
  rwa [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at this

theorem submatrixNeZero_5 (A : Matrix m n K) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ (r : Fin k → m) (s : Fin k → n), (A.submatrix r s).det ≠ 0 := by
  rw [A.rank_eq_finrank_span_cols] at hk
  obtain ⟨s, hs⟩ := existsLinearIndependent_2 A.col hk
  have hB : (A.submatrix id s).rank = k := by
    rw [← Matrix.rank_transpose]
    have : LinearIndependent K (Matrix.transpose (A.submatrix id s)).row := hs
    rw [this.rank_matrix, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_row] at hB
  obtain ⟨r, hr⟩ := existsLinearIndependent_2 (A.submatrix id s).row hB.ge
  refine ⟨r, s, ?_⟩
  have : LinearIndependent K (A.submatrix r s).row := hr
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp this)).ne_zero

def matrixInProof_320 {R : Type} {p q : Type} (A : Matrix p q R) (e : p → R) : Matrix p (Option q) R :=
  Matrix.of fun i o => o.elim (e i) (A i)

omit [Fintype m] [Fintype n] in
theorem submoduleIdentity_160 (A : Matrix m n K) (e : m → K) :
    Submodule.span K (Set.range (matrixInProof_320 A e).col) = Submodule.span K (insert e (Set.range A.col)) := by
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Option.exists]
  exact or_congr eq_comm Iff.rfl

theorem submoduleIffMatrix_3 (A : Matrix m n K) (e : m → K) :
    e ∈ Submodule.span K (Set.range A.col) ↔ (matrixInProof_320 A e).rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols A, Matrix.rank_eq_finrank_span_cols (matrixInProof_320 A e), submoduleIdentity_160]
  constructor
  · intro h
    rw [Submodule.span_insert_eq_span h]
  · intro h
    by_contra he
    have hlt : Submodule.span K (Set.range A.col) < Submodule.span K (insert e (Set.range A.col)) := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) fun heq => he ?_
      rw [heq]
      exact Submodule.subset_span (Set.mem_insert _ _)
    exact absurd h (not_le.mpr (Submodule.finrank_lt_finrank_of_lt hlt))

end Linear

section MatrixDetCarrier
variable {γ : Type}

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

theorem boundedDegreeSubmatrix {g : ℕ} {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ)) (hA : ∀ i j, Bounded g (A i j))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) : Bounded (k * (g + k)) (A.submatrix r s).det := by
  have := (boundedDegree_2 γ (Fin k) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (A.submatrix r s) fun i j => hA _ _
  simpa using this

theorem aevalIdentity_303 {L : Type} [Field L] (c : γ → L) {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) :
    aeval c (A.submatrix r s).det = ((A.map (aeval c)).submatrix r s).det := by
  rw [Matrix.submatrix_map]
  exact AlgHom.map_det (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] L) _

theorem matrixIdentity_712 {R S p q : Type} (f : R → S) (A : Matrix p q R) (e : p → R) :
    (matrixInProof_320 A e).map f = matrixInProof_320 (A.map f) fun i => f (e i) := by
  ext i o
  cases o <;> rfl

theorem aevalIff_44 {m n : Type} [Fintype m] [Fintype n] (g : ℕ) {Ω : Type} [Field Ω]
    (A : Matrix m n (MvPolynomial γ ℤ)) (e : m → MvPolynomial γ ℤ) (hA : ∀ i j, Bounded g (A i j))
    (he : ∀ i, Bounded g (e i)) (c : γ → Ω) :
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), (∃ k ≤ card m + 1, Bounded (k * (g + k)) μ) ∧
      aeval c μ ≠ 0 ∧ (∀ r ∈ R, (∃ k ≤ card m + 1, Bounded (k * (g + k)) r) ∧ aeval c r = 0) ∧
      ∀ (L : Type) [Field L] (c' : γ → L), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        ((fun i => aeval c' (e i)) ∈ Submodule.span L (Set.range (A.map (aeval c')).col) ↔
          (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)) := by
  classical
  have hMatrixNonneg : ∀ i o, Bounded g (matrixInProof_320 A e i o) := fun i o => by cases o <;> simp [matrixInProof_320, he, hA]
  obtain ⟨j, hj⟩ : ∃ j, (A.map (aeval c)).rank = j := ⟨_, rfl⟩
  have hjm : j ≤ card m := hj ▸ Matrix.rank_le_card_height _
  by_cases hinImpl : (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)
  · have hMatrixEqBy_23 := (submoduleIffMatrix_3 _ _).mp hinImpl
    rw [hj] at hMatrixEqBy_23
    obtain ⟨r, s, hrs⟩ := submatrixNeZero_5 (A.map (aeval c)) hj.ge
    refine ⟨(A.submatrix r s).det, Finset.univ.image fun submoduleInProof_2 : (Fin (j + 1) → m) × (Fin (j + 1) → Option n) =>
      ((matrixInProof_320 A e).submatrix submoduleInProof_2.1 submoduleInProof_2.2).det, ⟨j, by omega, boundedDegreeSubmatrix A hA r s⟩,
      by rwa [aevalIdentity_303], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, boundedDegreeSubmatrix _ hMatrixNonneg r' s'⟩, ?_⟩
      rw [aevalIdentity_303, matrixIdentity_712]
      by_contra h
      have := kLeRank _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [hinImpl, iff_true]
      rw [submoduleIffMatrix_3]
      rw [aevalIdentity_303] at hμ
      have h1 := kLeRank _ r s hμ
      have h2 : (matrixInProof_320 (A.map (aeval c')) fun i => aeval c' (e i)).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := submatrixNeZero_5 _ (not_lt.mp h)
        apply h'
        rw [← matrixIdentity_712, ← aevalIdentity_303]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega
  · have hMatrixEqBy_23 : j + 1 ≤ (matrixInProof_320 (A.map (aeval c)) fun i => aeval c (e i)).rank := by
      rw [submoduleIffMatrix_3, hj] at hinImpl
      omega
    obtain ⟨r, s, hrs⟩ := submatrixNeZero_5 _ hMatrixEqBy_23
    refine ⟨((matrixInProof_320 A e).submatrix r s).det, Finset.univ.image fun submoduleInProof_2 : (Fin (j + 1) → m) × (Fin (j + 1) → n) =>
      (A.submatrix submoduleInProof_2.1 submoduleInProof_2.2).det, ⟨j + 1, by omega, boundedDegreeSubmatrix _ hMatrixNonneg r s⟩,
      by rwa [aevalIdentity_303, matrixIdentity_712], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, boundedDegreeSubmatrix _ hA r' s'⟩, ?_⟩
      rw [aevalIdentity_303]
      by_contra h
      have := kLeRank _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [hinImpl, iff_false]
      rw [submoduleIffMatrix_3]
      rw [aevalIdentity_303, matrixIdentity_712] at hμ
      have h1 := kLeRank _ r s hμ
      have h2 : (A.map (aeval c')).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := submatrixNeZero_5 _ (not_lt.mp h)
        apply h'
        rw [← aevalIdentity_303]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega

end MatrixDetCarrier

section coeffMonomialMul
variable {ι κ : Type} [Fintype ι]

def expInProof_13 {b : ℕ} (a : ι → Fin b) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => (a l : ℕ)

@[simp] theorem expIdentity_86 {b : ℕ} (a : ι → Fin b) (l : ι) : expInProof_13 a l = a l := by
  simp [expInProof_13]

theorem injectiveExp {b : ℕ} : Function.Injective (expInProof_13 : (ι → Fin b) → ι →₀ ℕ) := by
  intro a a' h
  funext l
  exact Fin.ext (by simpa using DFunLike.congr_fun h l)

theorem expEqS {b : ℕ} (s : ι →₀ ℕ) (hs : ∀ l, s l < b) : ∃ a : ι → Fin b, expInProof_13 a = s :=
  ⟨fun l => ⟨s l, hs l⟩, by ext l; simp⟩

def matrixMvPolynomial_18 {S : Type} [CommSemiring S] (N D : ℕ) (P : κ → MvPolynomial ι S) :
    Matrix (ι → Fin (D + 1)) (κ × (ι → Fin (N + 1))) S :=
  Matrix.of fun β ia => (monomial (expInProof_13 ia.2) 1 * P ia.1).coeff (expInProof_13 β)

def mvPolynomialCoeff_2 (S : Type) [CommSemiring S] (D : ℕ) : (ι → Fin (D + 1)) → S :=
  fun β => (1 : MvPolynomial ι S).coeff (expInProof_13 β)

theorem matrixMapApplyGt_2 {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (N D : ℕ)
    (P : κ → MvPolynomial ι S) : (matrixMvPolynomial_18 N D P).map f = matrixMvPolynomial_18 N D fun i => map f (P i) := by
  ext β ia
  rw [Matrix.map_apply, matrixMvPolynomial_18, matrixMvPolynomial_18, Matrix.of_apply, Matrix.of_apply, ← coeff_map, map_mul,
    map_monomial, map_one]

theorem coeffMapMapOneEq {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (D : ℕ) (β : ι → Fin (D + 1)) :
    f (mvPolynomialCoeff_2 S D β) = mvPolynomialCoeff_2 T D β := by
  rw [mvPolynomialCoeff_2, mvPolynomialCoeff_2, ← coeff_map, map_one]

def mvPolynomialInProof_517 [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (x : κ × (ι → Fin (N + 1)) → K) (i : κ) : MvPolynomial ι K :=
  ∑ α, monomial (expInProof_13 α) (x (i, α))

theorem mulVecEqMvPolynomial_2 [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N D : ℕ} (P : κ → MvPolynomial ι K)
    (x : κ × (ι → Fin (N + 1)) → K) (β : ι → Fin (D + 1)) :
    (matrixMvPolynomial_18 N D P).mulVec x β = (∑ i, mvPolynomialInProof_517 x i * P i).coeff (expInProof_13 β) := by
  simp only [Matrix.mulVec, dotProduct, matrixMvPolynomial_18, Matrix.of_apply, mvPolynomialInProof_517, Fintype.sum_prod_type,
    Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> ring

theorem monomialEqZero_5 {K : Type} [CommSemiring K] {N g : ℕ} {P : MvPolynomial ι K}
    (hP : P.totalDegree ≤ g) (α : ι → Fin (N + 1)) (r : K) {s : ι →₀ ℕ} {l : ι} (hl : N + g < s l) :
    (monomial (expInProof_13 α) r * P).coeff s = 0 := by
  rw [coeff_monomial_mul']
  split_ifs with h
  · have : P.coeff (s - expInProof_13 α) = 0 := by
      by_contra hNeInProof
      have hd := (Finsupp.le_degree l (s - expInProof_13 α)).trans
        ((le_totalDegree (mem_support_iff.mpr hNeInProof)).trans hP)
      have := (α l).isLt
      rw [Finsupp.tsub_apply, expIdentity_86] at hd
      omega
    rw [this, mul_zero]
  · rfl

theorem mvPolynomialEqOne_12 [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N g : ℕ} (P : κ → MvPolynomial ι K)
    (hP : ∀ i, (P i).totalDegree ≤ g) (x : κ × (ι → Fin (N + 1)) → K)
    (hx : (matrixMvPolynomial_18 N (N + g) P).mulVec x = mvPolynomialCoeff_2 K (N + g)) : ∑ i, mvPolynomialInProof_517 x i * P i = 1 := by
  ext s
  by_cases hs : ∀ l, s l < N + g + 1
  · obtain ⟨β, rfl⟩ := expEqS s hs
    rw [← mulVecEqMvPolynomial_2, hx]
    rfl
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    have hs0 : (0 : ι →₀ ℕ) ≠ s := by
      rintro rfl
      simp at hl
    rw [coeff_one, ite_eq_right hs0]
    simp only [mvPolynomialInProof_517, Finset.sum_mul, coeff_sum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => monomialEqZero_5 (N := N) (hP i) α _ (l := l) (by omega)

theorem mvPolynomialInProof_577 [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (H : κ → MvPolynomial ι K)
    (hH : ∀ i, (H i).totalDegree ≤ N) (i : κ) :
    mvPolynomialInProof_517 (N := N) (fun ia => (H ia.1).coeff (expInProof_13 ia.2)) i = H i := by
  ext s
  simp only [mvPolynomialInProof_517, coeff_sum, coeff_monomial]
  by_cases hs : ∀ l, s l < N + 1
  · obtain ⟨α, rfl⟩ := expEqS s hs
    rw [Finset.sum_eq_single α (fun α' _ h => ite_eq_right fun h' => h (injectiveExp h'))
      (fun h => absurd (Finset.mem_univ α) h), ite_eq_left rfl]
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    rw [Finset.sum_eq_zero fun α _ => ite_eq_right ?_]
    · by_contra hNeInProof
      have hd := (Finsupp.le_degree l s).trans ((le_totalDegree (mem_support_iff.mpr (Ne.symm hNeInProof))).trans (hH i))
      omega
    · rintro rfl
      have := (α l).isLt
      rw [expIdentity_86] at hl
      omega

end coeffMonomialMul

section System
variable {γ ι : Type}

def mvPolynomialInProof_118 (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial γ ℤ) :=
  sumAlgEquiv ℤ ι γ (rename Sum.swap Q)

def mvPolynomialInProof_613 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι L :=
  aeval (Sum.elim (fun v => C (c v)) X) Q

theorem aevalEqMvPolynomial_7 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    map (aeval c).toRingHom (mvPolynomialInProof_118 Q) = mvPolynomialInProof_613 c Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialInProof_118, mvPolynomialInProof_613]
  | add p q hp hq => simp only [mvPolynomialInProof_118, mvPolynomialInProof_613, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [mvPolynomialInProof_118, mvPolynomialInProof_613, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem evalEqAeval_17 {L : Type} [CommRing L] (c : γ → L) (y : ι → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    eval y (mvPolynomialInProof_613 c Q) = aeval (Sum.elim c y) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialInProof_613]
  | add p q hp hq => simp only [mvPolynomialInProof_613, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [mvPolynomialInProof_613, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem mvPolynomialLeTotalDegree_18 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    (mvPolynomialInProof_613 c Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [mvPolynomialInProof_613, Q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  calc (s.prod fun v e => Sum.elim (fun v => C (c v)) X v ^ e).totalDegree
      ≤ ∑ v ∈ s.support, (Sum.elim (fun v => C (c v)) (X : ι → MvPolynomial ι L) v ^ s v).totalDegree :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ v ∈ s.support, s v := Finset.sum_le_sum fun v _ => by
        refine (totalDegree_pow _ _).trans ?_
        rcases v with v | v
        · simp
        · rcases subsingleton_or_nontrivial L with hL | hL
          · rw [Subsingleton.elim (Sum.elim (fun v => C (c v)) X (Sum.inr v) : MvPolynomial ι L) 0]
            simp
          · simp
    _ ≤ Q.totalDegree := le_totalDegree hs

end System

section AevalElimCondition
variable {γ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype ι] [DecidableEq ι] in
theorem boundedDegreeMvPolynomial_65 {g : ℕ} {Q : MvPolynomial (γ ⊕ ι) ℤ} (hQ : Bounded g Q) (a : ι →₀ ℕ) :
    Bounded g ((mvPolynomialInProof_118 Q).coeff a) :=
  (boundedDegree_2 ι γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
    ((boundedDegree_2 (γ ⊕ ι) (ι ⊕ γ) g g Q 0).2.2.2.2.2.2.2.2.2.1 hQ Sum.swap) a

theorem mulLeMulPowLePowRightLe {M M' : ℕ} (h : M ≤ M') (g : ℕ) : arithmeticInProof_41 M g ≤ arithmeticInProof_41 M' g :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem aevalIff_50 (hNS : InfiniteMvPolynomialCondition) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {M g : ℕ}
    (hM : card ι ≤ M) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (hY : ∀ i, (Y i).totalDegree ≤ g) (c : γ → Ω) :
    AevalElimCondition Y c ↔ (fun β => aeval c (mvPolynomialCoeff_2 (ι := ι) (MvPolynomial γ ℤ) (arithmeticInProof_41 M g + g) β)) ∉
      Submodule.span Ω (Set.range ((matrixMvPolynomial_18 (arithmeticInProof_41 M g) (arithmeticInProof_41 M g + g)
        fun i => mvPolynomialInProof_118 (Y i)).map (aeval c)).col) := by
  set N := arithmeticInProof_41 M g
  set P : κ → MvPolynomial ι Ω := fun i => mvPolynomialInProof_613 c (Y i) with hPdef
  have hP : ∀ i, (P i).totalDegree ≤ g := fun i => (mvPolynomialLeTotalDegree_18 c (Y i)).trans (hY i)
  have hmat : (matrixMvPolynomial_18 N (N + g) fun i => mvPolynomialInProof_118 (Y i)).map (aeval c) = matrixMvPolynomial_18 N (N + g) P := by
    rw [show (⇑(aeval c) : MvPolynomial γ ℤ → Ω) = ⇑(aeval c).toRingHom from rfl, matrixMapApplyGt_2]
    simp only [aevalEqMvPolynomial_7, hPdef]
  have periodPair : (fun β => aeval c (mvPolynomialCoeff_2 (ι := ι) (MvPolynomial γ ℤ) (N + g) β)) = mvPolynomialCoeff_2 Ω (N + g) :=
    funext fun β => coeffMapMapOneEq (aeval c).toRingHom _ β
  rw [hmat, periodPair, ← Matrix.range_mulVecLin, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨y, hy⟩ ⟨x, hx⟩
    have h1 := congrArg (eval y) (mvPolynomialEqOne_12 P hP x hx)
    simp [hPdef, evalEqAeval_17, hy] at h1
  · intro hx
    by_contra aevalElim_16
    apply hx
    obtain ⟨H, hH, hsum⟩ := hNS Ω ι κ g P hP (by
      intro y
      by_contra hallImpl
      push Not at hallImpl
      apply aevalElim_16
      obtain ⟨y0Impl, hy0⟩ : ∃ y0Impl : ι → Ω, algebraMap Ω (AlgebraicClosure Ω) ∘ y0Impl = y := by
        choose y0Impl hy0 using fun l => IsSepClosed.algebraMap_surjective Ω (AlgebraicClosure Ω) (y l)
        exact ⟨y0Impl, funext hy0⟩
      have key : ∀ p : MvPolynomial ι Ω, aeval (algebraMap Ω (AlgebraicClosure Ω) ∘ y0Impl) p =
          algebraMap Ω (AlgebraicClosure Ω) (eval y0Impl p) := fun p => by
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p v hp => simp [hp]
      refine ⟨y0Impl, fun i => ?_⟩
      have h := hallImpl i
      rw [← hy0, key, map_eq_zero_iff _ (algebraMap Ω (AlgebraicClosure Ω)).injective, hPdef,
        evalEqAeval_17] at h
      exact h)
    refine ⟨fun ia => (H ia.1).coeff (expInProof_13 ia.2), funext fun β => ?_⟩
    rw [mulVecEqMvPolynomial_2]
    have hc : ∀ i, mvPolynomialInProof_517 (N := N) (fun ia => (H ia.1).coeff (expInProof_13 ia.2)) i = H i :=
      mvPolynomialInProof_577 H fun i => (hH i).trans (mulLeMulPowLePowRightLe hM g)
    simp only [hc, hsum]
    rfl

theorem addLeSub_3 {M g k : ℕ} (hk : k ≤ (arithmeticInProof_41 M g + g + 1) ^ M + 1) :
    k * (g + k) ≤ arithmeticInProof_13 M g - 1 := by
  unfold arithmeticInProof_13
  obtain ⟨B, hB⟩ : ∃ B, B = g + M + 3 := ⟨_, rfl⟩
  rw [← hB]
  have hpowImpl : ∀ e, 1 ≤ B ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have h1 : arithmeticInProof_41 M g + g + 1 ≤ B ^ (M + 4) := by
    have ha : arithmeticInProof_41 M g ≤ B ^ (M + 3) := by
      rw [arithmeticInProof_41, pow_succ' B (M + 2)]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hb : g + 1 ≤ B ^ (M + 3) := (show g + 1 ≤ B by omega).trans (Nat.le_self_pow (by omega) _)
    calc arithmeticInProof_41 M g + g + 1 ≤ 2 * B ^ (M + 3) := by omega
      _ ≤ B * B ^ (M + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ (M + 4) := (pow_succ' B (M + 3)).symm
  have hS : (arithmeticInProof_41 M g + g + 1) ^ M ≤ B ^ ((M + 4) * M) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 M
  have hk' : k ≤ B ^ ((M + 4) * M + 1) := by
    rw [pow_succ]
    have := hpowImpl ((M + 4) * M)
    nlinarith
  have hgk : g + k ≤ B ^ ((M + 4) * M + 2) := by
    rw [pow_succ]
    have := hpowImpl ((M + 4) * M + 1)
    nlinarith
  have hprodImpl : k * (g + k) ≤ B ^ (2 * ((M + 4) * M) + 3) := by
    calc k * (g + k) ≤ B ^ ((M + 4) * M + 1) * B ^ ((M + 4) * M + 2) := Nat.mul_le_mul hk' hgk
      _ = B ^ (2 * ((M + 4) * M) + 3) := by rw [← pow_add]; ring_nf
  have hexpImpl : 2 * ((M + 4) * M) + 3 < 4 * (M + 2) ^ 3 := by nlinarith [Nat.zero_le (M ^ 3), Nat.zero_le (M ^ 2)]
  have hlt : B ^ (2 * ((M + 4) * M) + 3) < B ^ (4 * (M + 2) ^ 3) := Nat.pow_lt_pow_right (by omega) hexpImpl
  omega

end AevalElimCondition

end CharZeroIsAlgClosedCondition_29

open CharZeroIsAlgClosedCondition_29 in
theorem boundedDegreeMvPolynomial_14 : LiftConditionHeightTransferCondition_2 := by
  intro hNS γ ι κ Ω _ _ _ _ _ M g Y c hM hY
  classical
  set N := arithmeticInProof_41 M g
  have hA : ∀ β ia, Bounded g ((matrixMvPolynomial_18 N (N + g) fun i => mvPolynomialInProof_118 (Y i)) β ia) := by
    intro β ia
    simp only [matrixMvPolynomial_18, Matrix.of_apply, coeff_monomial_mul', one_mul]
    split_ifs
    · exact boundedDegreeMvPolynomial_65 (hY ia.1) _
    · exact (boundedDegree_2 γ γ g g 0 0).2.1
  have he : ∀ β, Bounded g (mvPolynomialCoeff_2 (ι := ι) (MvPolynomial γ ℤ) (N + g) β) := by
    intro β
    simp only [mvPolynomialCoeff_2, coeff_one]
    split_ifs
    · rw [← C_1]
      exact (boundedDegree_2 γ γ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · exact (boundedDegree_2 γ γ g g 0 0).2.1
  obtain ⟨μ, R, ⟨k, hk, hμB⟩, hNormBound_3, hR, hValuationIff⟩ := aevalIff_44 g _ _ hA he c
  have hcard : card (ι → Fin (N + g + 1)) + 1 ≤ (N + g + 1) ^ M + 1 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hM) 1
  have differentiableOnBall_3 : ∀ i, (Y i).totalDegree ≤ g := fun i => (hY i).1
  refine ⟨μ, R, boundedDegree (addLeSub_3 (hk.trans hcard)) hμB, hNormBound_3, fun r hr => ?_,
    fun Ω' _ _ _ c' h1 h2 => ?_⟩
  · obtain ⟨⟨k', hk', hB⟩, hrc⟩ := hR r hr
    exact ⟨boundedDegree ((addLeSub_3 (hk'.trans hcard)).trans (Nat.sub_le _ _)) hB, hrc⟩
  · rw [aevalIff_50 hNS hM Y differentiableOnBall_3 c', aevalIff_50 hNS hM Y differentiableOnBall_3 c]
    exact not_congr (hValuationIff Ω' c' h1 h2)

end EffectiveEliminationInputs.PolynomialElimination
