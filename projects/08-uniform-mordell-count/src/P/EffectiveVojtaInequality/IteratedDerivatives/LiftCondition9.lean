module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.IteratedDerivatives.ExistsMulMemOfAlgebraMapMemMap

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData (matrixNeNatAbs existsSubalgebraAlgebraicIndependent)
open Fintype (card)

private def supportCoeff_2 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem supportCoeffEqCoeff_3 {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : supportCoeff_2 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha]; rfl

private theorem supportCoeffBound_6 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff_3 support_add, supportCoeffEqCoeff_3 (P := P) Finset.subset_union_left,
    supportCoeffEqCoeff_3 (P := Q) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    have hc : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [hc]; exact Int.natAbs_add_le _ _

private theorem supportCoeffBound_4 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_6 _ _).trans (by omega)

private theorem supportCoeffLeNatAbs_3 {σ : Type} (a : σ →₀ ℕ) (c : ℤ) :
    supportCoeff_2 (monomial a c) ≤ c.natAbs := by
  classical
  rw [supportCoeffEqCoeff_3 support_monomial_subset, Finset.sum_singleton]; simp

private theorem supportCoeffBound_8 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  calc supportCoeff_2 (P * Q)
      = supportCoeff_2 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial a (P.coeff a) * monomial b (Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support,
          supportCoeff_2 (monomial a (P.coeff a) * monomial b (Q.coeff b)) :=
        (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun a _ => supportCoeffBound_4 _ _)
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [monomial_mul_monomial, ← Int.natAbs_mul]; exact supportCoeffLeNatAbs_3 _ _
    _ = supportCoeff_2 P * supportCoeff_2 Q := by rw [supportCoeff_2, supportCoeff_2, Finset.sum_mul_sum]

private theorem supportCoeffLeCard {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [C_1] using supportCoeffLeNatAbs_3 (σ := σ) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_8 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem supportCoeffLeOne {σ : Type} (i : σ) (e : ℕ) :
    supportCoeff_2 (X i ^ e : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]; exact supportCoeffLeNatAbs_3 _ _

private theorem supportCoeffLeOne_2 {σ : Type} (i : σ) : supportCoeff_2 (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using supportCoeffLeOne i 1

private theorem supportCoeffBound_54 {σ : Type} (P : MvPolynomial σ ℤ) :
    supportCoeff_2 (-P) ≤ supportCoeff_2 P := by
  have h : -P = monomial 0 (-1) * P := by rw [← C_apply, C_neg, C_1, neg_one_mul]
  rw [h]
  exact (supportCoeffBound_8 _ _).trans
    (by simpa using Nat.mul_le_mul_right _ (supportCoeffLeNatAbs_3 (σ := σ) 0 (-1)))

private theorem supportCoeffBound_11 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    supportCoeff_2 (rename f P) ≤ supportCoeff_2 P := by
  calc supportCoeff_2 (rename f P) = supportCoeff_2 (∑ a ∈ P.support, rename f (monomial a (P.coeff a))) := by
        conv_lhs => rw [P.as_sum, map_sum]
    _ ≤ ∑ a ∈ P.support, supportCoeff_2 (rename f (monomial a (P.coeff a))) := supportCoeffBound_4 _ _
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs :=
        Finset.sum_le_sum fun a _ => by rw [rename_monomial]; exact supportCoeffLeNatAbs_3 _ _
    _ = supportCoeff_2 P := rfl

private theorem supportCoeffLeTotalDegree_2 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    supportCoeff_2 (pderiv i P) ≤ P.totalDegree * supportCoeff_2 P := by
  calc supportCoeff_2 (pderiv i P) = supportCoeff_2 (∑ a ∈ P.support, pderiv i (monomial a (P.coeff a))) := by
        conv_lhs => rw [P.as_sum, map_sum]
    _ ≤ ∑ a ∈ P.support, supportCoeff_2 (pderiv i (monomial a (P.coeff a))) := supportCoeffBound_4 _ _
    _ ≤ ∑ a ∈ P.support, P.totalDegree * (P.coeff a).natAbs := Finset.sum_le_sum fun a ha => by
        rw [pderiv_monomial]
        refine (supportCoeffLeNatAbs_3 _ _).trans ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        exact Nat.mul_le_mul_right _
          ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree _ _))
    _ = P.totalDegree * supportCoeff_2 P := by rw [supportCoeff_2, Finset.mul_sum]

private theorem pderivEqZero {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun a ha => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  have := Finsupp.degree_mono (tsub_le_self : a - Finsupp.single i 1 ≤ a)
  simpa [Finsupp.degree_apply, Finsupp.sum] using this

private theorem mvPolynomialIdentity_9 {K σ : Type} [Field K] [CharZero K] [Fintype σ]
    (D : Derivation ℚ K K) (u : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval u P) = ∑ i, aeval u (pderiv i P) * D (u i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : aeval u (C c : MvPolynomial σ ℤ) = algebraMap ℚ K (c : ℚ) := by simp
    rw [h, D.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h : ∀ i, aeval u (pderiv i (p * X j)) * D (u i) =
        aeval u (pderiv i p) * D (u i) * u j + if i = j then aeval u p * D (u j) else 0 := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        aeval_X]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp,
      ← Finset.sum_mul]
    ring

private theorem mvPolynomialEqAeval_52 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (u : σ → K) {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (Q : Fin r → σ → MvPolynomial σ ℤ)
    (hQ : ∀ a l, aeval u (Q a l) = v a (u l)) (q R : ℕ) (hq : ∀ a l, (Q a l).totalDegree ≤ q)
    (hR : ∀ a l, supportCoeff_2 (Q a l) ≤ R) (P : MvPolynomial σ ℤ) :
    ∀ (m : ℕ) (a : Fin m → Fin r), ∃ P' : MvPolynomial σ ℤ, P'.totalDegree ≤ P.totalDegree + m * q ∧
      supportCoeff_2 P' ≤ supportCoeff_2 P * (card σ * (P.totalDegree + m * q) * R) ^ m ∧
      aeval u P' = matrixNeNatAbs (v ∘ a) (aeval u P) := by
  intro m
  induction m with
  | zero => intro a; exact ⟨P, by simp, by simp, by simp [matrixNeNatAbs]⟩
  | succ m ih =>
    intro a
    obtain ⟨P', hdegImpl, hnorm, heq⟩ := ih (a ∘ Fin.succ)
    refine ⟨∑ i, pderiv i P' * Q (a 0) i, ?_, ?_, ?_⟩
    · refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
      have := pderivEqZero i P'
      have := hq (a 0) i
      rw [add_mul, one_mul]
      omega
    · have hW : card σ * (P.totalDegree + m * q) * R ≤
          card σ * (P.totalDegree + (m + 1) * q) * R := by
        gcongr; omega
      have coeffInProof_54 : P'.totalDegree ≤ P.totalDegree + (m + 1) * q := by rw [add_mul]; omega
      calc supportCoeff_2 (∑ i, pderiv i P' * Q (a 0) i)
          ≤ ∑ i : σ, P'.totalDegree * supportCoeff_2 P' * R :=
            (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun i _ => (supportCoeffBound_8 _ _).trans
              (Nat.mul_le_mul (supportCoeffLeTotalDegree_2 i P') (hR (a 0) i)))
        _ = card σ * (P'.totalDegree * supportCoeff_2 P' * R) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ card σ * ((P.totalDegree + (m + 1) * q) *
              (supportCoeff_2 P * (card σ * (P.totalDegree + (m + 1) * q) * R) ^ m) * R) := by
            gcongr
            exact hnorm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW m))
        _ = supportCoeff_2 P * (card σ * (P.totalDegree + (m + 1) * q) * R) ^ (m + 1) := by ring
    · rw [map_sum]
      simp only [map_mul, hQ]
      rw [← mvPolynomialIdentity_9, heq, Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.DegSubSummableDegData.succIdentity_3]
      rfl

private theorem supportCoeffLeOne_8 {σ : Type} : supportCoeff_2 (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [← C_1, C_apply]; exact supportCoeffLeNatAbs_3 _ _

private theorem supportCoeffLeOne_9 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, supportCoeff_2 (f i) ≤ 1) : supportCoeff_2 (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportCoeffLeOne_8 (σ := σ)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine (supportCoeffBound_8 _ _).trans ?_
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
    calc supportCoeff_2 (f i) * supportCoeff_2 (∏ l ∈ s, f l) ≤ 1 * 1 := Nat.mul_le_mul h1 h2
      _ = 1 := rfl

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hn⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hn.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem mvPolynomialMemIdealIdentity (G : ℕ → ℕ) (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G)
    (hD : EtaleCoordinatesDerivationCondition G) (HasDerivAtCondition : EtaleCoordinates) (r g : ℕ) (v : Fin r → Derivation ℚ HasDerivAtCondition.K HasDerivAtCondition.K)
    (hX : HasDerivAtCondition.CardNatAbsCondition g) (hvImpl : HasDerivAtCondition.LinearIndependentCondition g v) :
    ∃ (σ : Type) (_ : Fintype σ) (u : σ → HasDerivAtCondition.K) (j : Fin HasDerivAtCondition.s → σ)
      (Q : Fin r → σ → MvPolynomial σ ℤ),
      card σ ≤ g + g * g ∧ (∀ l, AlgOfSize (G (G (G g))) HasDerivAtCondition.y (u l)) ∧ (∀ i, u (j i) = HasDerivAtCondition.T i) ∧
      (∀ a l, aeval u (Q a l) = v a (u l)) ∧ (∀ a l, (Q a l).totalDegree ≤ 2 * G (G g) + 3) ∧
      ∀ a l, supportCoeff_2 (Q a l) ≤ (g + 1) * (G (G g) + 1) * 4 ^ G (G g) := by
  classical
  have hX' : SizedImpl g HasDerivAtCondition.toFieldCharZeroCharZeroContractionData HasDerivAtCondition.y HasDerivAtCondition.c HasDerivAtCondition.w := hX
  obtain ⟨hind, -, htop, hcard, hc, hw, hT⟩ := hX'
  let ξ := HasDerivAtCondition.γ ⊕ HasDerivAtCondition.ι ⊕ Fin HasDerivAtCondition.s
  let x : ξ → HasDerivAtCondition.K := Sum.elim HasDerivAtCondition.c (Sum.elim HasDerivAtCondition.w HasDerivAtCondition.T)
  have hCardEqBy_63 : card ξ ≤ g := by
    simp only [ξ, Fintype.card_sum, Fintype.card_fin] at hcard ⊢; omega
  have hx : ∀ l, AlgOfSize g HasDerivAtCondition.y (x l) := by
    rintro (k | l | i)
    · exact hc k
    · exact hw l
    · exact hT i
  have hgen : ∀ f : HasDerivAtCondition.K, f ∈ gen x := by
    intro f
    have hle : gen (Sum.elim HasDerivAtCondition.c HasDerivAtCondition.w) ≤ gen x := by
      refine IntermediateField.adjoin.mono ℚ _ _ ?_
      rintro _ ⟨k | l, rfl⟩
      · exact ⟨Sum.inl k, rfl⟩
      · exact ⟨Sum.inr (Sum.inl l), rfl⟩
    exact hle (htop ▸ IntermediateField.mem_top)
  let E : FieldCharZeroCharZeroQuotData := { K := HasDerivAtCondition.K, τ := Fin HasDerivAtCondition.m ⊕ Fin HasDerivAtCondition.s, y := HasDerivAtCondition.y, indep := hind }
  obtain ⟨hr, hvf, -, -⟩ := hD HasDerivAtCondition g (Fin r) v hX hvImpl
  rw [Fintype.card_fin] at hr
  have hDerivativeIdentity_2 : g ≤ G g := (hG.valuationStrictBound_2 g).le
  have hgd : g ≤ G (G g) := hDerivativeIdentity_2.trans (hG.valuationStrictBound_2 _).le
  have hfam : E.FamImpl (G g) x := by
    refine ⟨?_, hCardEqBy_63.trans hDerivativeIdentity_2, fun l => algOfSize hDerivativeIdentity_2 (hx l)⟩
    show card (Fin HasDerivAtCondition.m ⊕ Fin HasDerivAtCondition.s) ≤ G g
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard ⊢; omega
  have hquot : ∀ a l, QuotOfSize (G (G g)) x (v a (x l)) := fun a l =>
    hS.2.2.2.2.1 E (G g) ξ x (v a (x l)) hfam (hvf a _ (hx l)) (hgen _)
  choose A B hA hB hB0 hAB using hquot
  obtain ⟨d, hd⟩ : ∃ d, d = G (G g) := ⟨_, rfl⟩
  rw [← hd] at hA hB hgd ⊢
  let σ := ξ ⊕ (Fin r × ξ)
  obtain ⟨u, hul, valueNeZero_14⟩ : ∃ u : σ → HasDerivAtCondition.K, (∀ l, u (Sum.inl l) = x l) ∧
      ∀ p : Fin r × ξ, u (Sum.inr p) = (aeval x (B p.1 p.2))⁻¹ :=
    ⟨Sum.elim x _, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨QL, hLogLeJ⟩ : ∃ QL : Fin r → ξ → MvPolynomial σ ℤ,
      ∀ a l, QL a l = rename Sum.inl (A a l) * X (Sum.inr (a, l)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨MatrixTraceCondition, hQR⟩ : ∃ MatrixTraceCondition : Fin r → Fin r × ξ → MvPolynomial σ ℤ, ∀ a p, MatrixTraceCondition a p =
      -(X (Sum.inr p) ^ 2 * ∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxu : ∀ P : MvPolynomial ξ ℤ, aeval u (rename Sum.inl P) = aeval x P := fun P => by
    rw [aeval_rename, show u ∘ Sum.inl = x from funext hul]
  have hvx : ∀ a l, aeval u (QL a l) = v a (x l) := fun a l => by
    rw [hLogLeJ, map_mul, hxu, aeval_X, valueNeZero_14, ← hAB, mul_right_comm, mul_inv_cancel₀ (hB0 a l), one_mul]
  have hVrEqExp : ∀ a p, aeval u (MatrixTraceCondition a p) = v a (u (Sum.inr p)) := fun a p => by
    rw [hQR, valueNeZero_14, Derivation.leibniz_inv, mvPolynomialIdentity_9]
    simp only [map_neg, map_mul, map_pow, map_sum, hxu, aeval_X, valueNeZero_14, hvx, smul_eq_mul, neg_mul]
  have hpB : ∀ p : Fin r × ξ, ∀ l,
      (rename Sum.inl (pderiv l (B p.1 p.2)) : MvPolynomial σ ℤ).totalDegree ≤ d ∧
      supportCoeff_2 (rename Sum.inl (pderiv l (B p.1 p.2)) : MvPolynomial σ ℤ) ≤ d * 2 ^ d := fun p l =>
    ⟨(totalDegree_rename_le _ _).trans ((pderivEqZero _ _).trans (hB p.1 p.2).1),
      (supportCoeffBound_11 _ _).trans ((supportCoeffLeTotalDegree_2 _ _).trans
        (Nat.mul_le_mul (hB p.1 p.2).1 (hB p.1 p.2).2))⟩
  have hLbImpl : ∀ a l, (QL a l).totalDegree ≤ d + 1 ∧ supportCoeff_2 (QL a l) ≤ 2 ^ d := fun a l => by
    rw [hLogLeJ]
    refine ⟨(totalDegree_mul _ _).trans ?_, (supportCoeffBound_8 _ _).trans ?_⟩
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : ξ → σ) (A a l)).trans (hA a l).1
      omega
    · have := (supportCoeffBound_11 (Sum.inl : ξ → σ) (A a l)).trans (hA a l).2
      have := supportCoeffLeOne_2 (Sum.inr (a, l) : σ)
      calc _ ≤ 2 ^ d * 1 := Nat.mul_le_mul ‹_› ‹_›
        _ = 2 ^ d := mul_one _
  have h4 : (2 : ℕ) ^ d * 2 ^ d = 4 ^ d := by rw [← mul_pow]; norm_num
  have hRb : ∀ a p, (MatrixTraceCondition a p).totalDegree ≤ 2 * d + 3 ∧
      supportCoeff_2 (MatrixTraceCondition a p) ≤ g * (d * 4 ^ d) := fun a p => by
    rw [hQR]
    refine ⟨?_, (supportCoeffBound_54 _).trans ((supportCoeffBound_8 _ _).trans ?_)⟩
    · rw [totalDegree_neg]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X_pow]
      have : (∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l).totalDegree ≤ 2 * d + 1 :=
        totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans (by
          have := (hpB p l).1; have := (hLbImpl a l).1; omega)
      omega
    · calc supportCoeff_2 (X (Sum.inr p) ^ 2 : MvPolynomial σ ℤ) *
            supportCoeff_2 (∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l)
          ≤ 1 * ∑ l : ξ, d * 2 ^ d * 2 ^ d :=
            Nat.mul_le_mul (supportCoeffLeOne _ _) ((supportCoeffBound_4 _ _).trans
              (Finset.sum_le_sum fun l _ => (supportCoeffBound_8 _ _).trans
                (Nat.mul_le_mul (hpB p l).2 (hLbImpl a l).2)))
        _ = card ξ * (d * 4 ^ d) := by
            rw [one_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc, h4]
        _ ≤ g * (d * 4 ^ d) := Nat.mul_le_mul_right _ hCardEqBy_63
  refine ⟨σ, inferInstance, u, fun i => Sum.inl (Sum.inr (Sum.inr i)),
    fun a => Sum.elim (QL a) (MatrixTraceCondition a), ?_, ?_, fun i => hul _, ?_, ?_, ?_⟩
  · simp only [σ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add hCardEqBy_63 (Nat.mul_le_mul (hr.trans
      (by simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega)) hCardEqBy_63)
  · rintro (l | p)
    · rw [hul]; exact algOfSize (hgd.trans (hG.valuationStrictBound_2 _).le) (hx l)
    · rw [valueNeZero_14]
      have hxd : ∀ l, AlgOfSize d E.y (x l) := fun l => algOfSize hgd (hx l)
      have := (hS.2.1 E d ξ).1 x _ hxd ⟨1, B p.1 p.2,
        ⟨by simp, supportCoeffLeOne_8.trans Nat.one_le_two_pow⟩,
        hB p.1 p.2, hB0 p.1 p.2, by rw [map_one, mul_inv_cancel₀ (hB0 p.1 p.2)]⟩
      exact this
  · rintro a (l | p)
    · rw [hul]; exact hvx a l
    · exact hVrEqExp a p
  · rintro a (l | p)
    · exact (hLbImpl a l).1.trans (by omega)
    · exact (hRb a p).1
  · have hR : 2 ^ d ≤ (g + 1) * (d + 1) * 4 ^ d := by
      calc 2 ^ d ≤ 1 * 1 * 4 ^ d := by
            rw [one_mul, one_mul, ← h4]; exact Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ _ := by gcongr <;> omega
    rintro a (l | p)
    · exact (hLbImpl a l).2.trans hR
    · refine (hRb a p).2.trans ?_
      calc g * (d * 4 ^ d) ≤ (g + 1) * ((d + 1) * 4 ^ d) := by gcongr <;> omega
        _ = _ := by ring

private theorem addBound_251 {G : ℕ → ℕ} (hG : ValuationCondition G) {g b : ℕ} (hgb : g ≤ b) :
    2 * G (G g) + 3 ≤ G^[4] b ∧ (g + 1) * (G (G g) + 1) * 4 ^ G (G g) ≤ G^[5] b ∧
      g + g * g ≤ G^[2] b := by
  have hd : G (G g) ≤ G^[2] b := hG.powLeSize (i := 2) le_rfl hgb
  have hPowEqLeTrans_2 : 1000 ≤ G^[2] b := hG.powBoundInProof_7 b
  have hg0 : g ≤ G^[0] b := hgb
  have hg2 : g ≤ G^[2] b := hG.up hg0 (by norm_num)
  have h2 : 2 ≤ G^[2] b := le_trans (by norm_num) hPowEqLeTrans_2
  have h1 : 1 ≤ G^[2] b := le_trans (by norm_num) hPowEqLeTrans_2
  have h4 : 4 ≤ G^[2] b := le_trans (by norm_num) hPowEqLeTrans_2
  refine ⟨hG.add_memInProof (hG.mulLeMax h2 hd) (hG.up (le_trans (by norm_num) hPowEqLeTrans_2) (by norm_num)), ?_,
    hG.add_memInProof (hG.up hg0 (by norm_num)) (hG.mulLeMax hg0 hg0)⟩
  exact hG.mulLeMax (hG.mulLeMax (hG.add_memInProof hg2 h1) (hG.add_memInProof hd h1))
    (hG.up (hG.derivIdealSheafIterate_pow_le h4 hd) (by norm_num))

theorem liftCondition_87 : LiftCondition_99 := by
  intro G G' hL hS hD HasDerivAtCondition r g v hX hvImpl
  classical
  have hG : ValuationCondition G := hL.1
  obtain ⟨σ, _, u, j, Q, hN, hsize, hj, hQ, hq, hR⟩ := mvPolynomialMemIdealIdentity G hG hS hD HasDerivAtCondition r g v hX hvImpl
  obtain ⟨hEvalIdeal, -, hUnivGtGood_2⟩ := addBound_251 hG (le_refl g)
  let e := Fintype.equivFin σ
  refine ⟨card σ, u ∘ e.symm, hL.le (hN.trans hUnivGtGood_2) (by norm_num),
    fun l => algOfSize ?_ (hsize _), fun n k m i a b => ?_⟩
  · exact hL.le (i := 3) (b := g) le_rfl (by norm_num)
  let P₀ : MvPolynomial σ ℤ := ∏ l, X (j (i l)) ^ (b l : ℕ)
  have hP₀ : aeval u P₀ = existsSubalgebraAlgebraicIndependent (HasDerivAtCondition.T ∘ i) b := by
    simp only [P₀, existsSubalgebraAlgebraicIndependent, map_prod, map_pow, aeval_X, hj, Function.comp_apply]
  have starRingEndInProof_7 : P₀.totalDegree ≤ n * k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ l, (X (j (i l)) ^ (b l : ℕ) : MvPolynomial σ ℤ).totalDegree
        ≤ ∑ _l : Fin n, k := Finset.sum_le_sum fun l _ => by
          rw [totalDegree_X_pow]; exact (b l).2.le
      _ = n * k := by simp
  have hPowIdentity_392 : supportCoeff_2 P₀ ≤ 1 := supportCoeffLeOne_9 _ _ fun l _ => supportCoeffLeOne _ _
  obtain ⟨P', hdegImpl, hnorm, heq⟩ := mvPolynomialEqAeval_52 u v Q hQ _ _ hq hR P₀ m a
  set q := 2 * G (G g) + 3
  set R := (g + 1) * (G (G g) + 1) * 4 ^ G (G g)
  set bbImpl := g + n + k + m
  obtain ⟨hqb, hRb, hMulIdentityEqSqrt⟩ := addBound_251 hG (show g ≤ bbImpl by omega)
  have hn : n ≤ G^[0] bbImpl := show n ≤ bbImpl by omega
  have hk : k ≤ G^[0] bbImpl := show k ≤ bbImpl by omega
  have hm : m ≤ G^[0] bbImpl := show m ≤ bbImpl by omega
  have hnk : n * k ≤ G^[1] bbImpl := hG.mulLeMax hn hk
  have hmqImpl : m * q ≤ G^[5] bbImpl := hG.mulLeMax (hG.up hm (by norm_num)) hqb
  have hPowLeMul_5 : n * k + m * q ≤ G^[6] bbImpl := hG.add_memInProof (hG.up hnk (by norm_num)) hmqImpl
  have hW : card σ * (n * k + m * q) * R ≤ G^[8] bbImpl :=
    hG.mulLeMax (hG.mulLeMax (hG.up (hN.trans hMulIdentityEqSqrt) (by norm_num)) hPowLeMul_5) (hG.up hRb (by norm_num))
  have maximalIdealValuation_2 : (card σ * (n * k + m * q) * R) ^ m ≤ G^[9] bbImpl := hG.derivIdealSheafIterate_pow_le hW (hG.up hm (by norm_num))
  refine ⟨rename e P', ?_, ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hdegImpl.trans ?_)
    have := hL.le hEvalIdeal (by norm_num)
    have : m * q ≤ G' g * m := by rw [mul_comm]; exact Nat.mul_le_mul_right _ this
    omega
  · refine (totalDegree_rename_le _ _).trans (hdegImpl.trans ?_)
    exact (Nat.add_le_add_right starRingEndInProof_7 _).trans (hL.le hPowLeMul_5 (by norm_num))
  · show supportCoeff_2 (rename e P') ≤ 2 ^ G' bbImpl
    refine (supportCoeffBound_11 _ _).trans (hnorm.trans ?_)
    calc supportCoeff_2 P₀ * (card σ * (P₀.totalDegree + m * q) * R) ^ m
        ≤ 1 * (card σ * (n * k + m * q) * R) ^ m := by gcongr
      _ ≤ G' bbImpl := by rw [one_mul]; exact hL.le maximalIdealValuation_2 (by norm_num)
      _ ≤ 2 ^ G' bbImpl := (Nat.lt_two_pow_self).le
  · rw [aeval_rename, show (u ∘ e.symm) ∘ e = u from funext fun l => by simp [e], heq, hP₀]

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
