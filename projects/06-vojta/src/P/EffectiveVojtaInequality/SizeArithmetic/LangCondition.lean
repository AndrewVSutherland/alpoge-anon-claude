import P.BombieriLangHeights.ExplicitTowerBounds.Depth
import P.VojtaSharpForm.GermDepthBounds.GermCoeProp
import P.EffectiveVojtaInequality.SizeArithmetic.AlgebraMapIdentity2
import P.EffectiveVojtaInequality.SizeArithmetic.AevalIdentity2
import P.EffectiveVojtaInequality.SizeArithmetic.EraseFinsupp
import P.BombieriLangHeights.DivisorialModels.LogNonneg
import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg2

noncomputable section
namespace Arithmetic.TowerFactorials
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm Arithmetic.ExplicitHeights.LiftLangCondition
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory (supportCoeffIdentity supportCoeffBound_3 supportCoeffBound supportCoeffBound_2 supportCoeffBound_5
  supportCoeffLeNatAbs)
open Fintype (card)

namespace LangCondition_13

theorem algOfSizeIffSized {L : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} :
    AlgOfSize (size L) y x ↔ SizedImpl 2 L y x := Iff.rfl

theorem totalDegreeEqDerivation {g b : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hgb : g ≤ b) (h : Bounded g P) :
    MatrixDerivationCondition 2 b P :=
  ⟨h.1.trans hgb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hgb)⟩

theorem sizedInProof_16 {g L : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (hg : g ≤ size L)
    (h : AlgOfSize g y x) : SizedImpl 2 L y x :=
  algOfSizeIffSized.1 (algOfSize hg h)

theorem sizeLeMax (L c : ℕ) : size (L + c) = size L ^ 2 ^ c := by
  unfold size
  rw [pow_add, pow_mul]

theorem sizeLePow_54 {g L : ℕ} (h : ∀ k < L, ¬ g ≤ size k) : size L ≤ (g + 2) ^ 2 := by
  cases L with
  | zero =>
    have h0 : size 0 = 2 := by simp [size]
    rw [h0]
    exact (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  | succ k =>
    have hk := h k (Nat.lt_succ_self k)
    rw [DualConditionCondition_3.sizeIdentity_6]
    have hk' : size k ≤ g + 2 := by omega
    nlinarith

theorem submoduleEqDep (g : ℕ) : ∃ L, g ≤ size L ∧ size L ≤ (g + 2) ^ 2 := by
  classical
  have ex : ∃ L, g ≤ size L := ⟨g, sizeBound_3 g⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, sizeLePow_54 fun k hk => Nat.find_min ex hk⟩

theorem sizeBound_51 {a g L c : ℕ} (hL : size L ≤ (g + 2) ^ 2) (hc : c ≤ 3000 * (a + 4)) :
    size (L + c) ≤ rankLePow a g := by
  have h5 : (10 : ℕ) ^ 5 = 100000 := by norm_num
  have hc' : c + 1 ≤ 10 ^ 5 * (a + 1) := by rw [h5]; omega
  rw [sizeLeMax, rankLePow]
  calc size L ^ 2 ^ c ≤ ((g + 2) ^ 2) ^ 2 ^ c := Nat.pow_le_pow_left hL _
    _ = (g + 2) ^ 2 ^ (c + 1) := by rw [← pow_mul, ← pow_succ']
    _ ≤ (g + 2) ^ 2 ^ (10 ^ 5 * (a + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) hc')

theorem algOfSize_73 {a g L c : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hL : size L ≤ (g + 2) ^ 2) (hc : c ≤ 3000 * (a + 4)) (h : SizedImpl 2 (L + c) y x) :
    AlgOfSize (rankLePow a g) y x :=
  algOfSize (sizeBound_51 hL hc) (algOfSizeIffSized.2 h)

theorem dimEqAdd_2 (a : ℕ) : dimInProof (a + 3) 1 = 1000 * (a + 4) := by
  unfold dimInProof
  ring

theorem powBoundInProof_1496 (a : ℕ) : (a + 2) ^ 2 + 4 ≤ 2 ^ (a + 3) := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ 2 (k + 3)]
    nlinarith [ih]

theorem sLePow {m a : ℕ} (h : m ≤ (a + 2) ^ 2) : m ≤ 2 ^ (a + 3) :=
  h.trans ((Nat.le_add_right _ 4).trans (powBoundInProof_1496 a))

theorem supportCoeffEqOne_2 {ι : Type} (i : ι) : supportCoeff (X i : MvPolynomial ι ℤ) = 1 := by
  rw [X, supportCoeffLeNatAbs]
  rfl

theorem supportCoeffIdentity_5 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    supportCoeff (rename f P) = supportCoeff P := by
  classical
  unfold supportCoeff
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

theorem supportCoeffIdentity_3 {ι : Type} (u : ℤˣ) (P : MvPolynomial ι ℤ) :
    supportCoeff (u • P) = supportCoeff P ∧ (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, supportCoeffIdentity, totalDegree_neg]
    exact ⟨rfl, rfl⟩

theorem supportCoeffLeCard_7 {ι n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℤ))
    (h : ∀ i j, supportCoeff (M i j) ≤ 1 ∧ (M i j).totalDegree ≤ 1) :
    supportCoeff M.det ≤ (card n).factorial ∧ M.det.totalDegree ≤ card n := by
  rw [Matrix.det_apply]
  constructor
  · refine (supportCoeffBound _ _).trans ?_
    calc ∑ σ : Equiv.Perm n, supportCoeff (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤ ∑ _σ : Equiv.Perm n, 1 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [(supportCoeffIdentity_3 _ _).1]
          exact (supportCoeffBound_5 _ _).trans (Finset.prod_le_one fun i _ => (h _ _).1)
      _ = (card n).factorial := by simp [Fintype.card_perm]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    rw [(supportCoeffIdentity_3 _ _).2]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : n, 1 := Finset.sum_le_sum fun i _ => (h _ _).2
      _ = card n := by simp

theorem sizedInProof_14 {L s : ℕ} {K : Type} [CommRing K] (T : Fin s → K) (i : Fin s) : SizedImpl 2 L T (T i) := by
  refine ⟨X none - X (some i), ?_, ⟨?_, ?_⟩, by simp⟩
  · refine sub_ne_zero.mpr fun h => (Option.some_ne_none i).symm ?_
    exact X_injective (σ := Option (Fin s)) (R := ℤ) h
  · have h1 : (X none - X (some i) : MvPolynomial (Option (Fin s)) ℤ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
    exact h1.trans ((by norm_num : 1 ≤ 2).trans (sizeBound_4 L))
  · rw [sub_eq_add_neg]
    refine (supportCoeffBound_3 _ _).trans ?_
    rw [supportCoeffIdentity, supportCoeffEqOne_2, supportCoeffEqOne_2]
    exact (Nat.pow_le_pow_right (by norm_num) (sizeBound_4 L)).trans' (by norm_num)

theorem sizedInProof_21 {L : ℕ} {τ K : Type} [Field K] {y : τ → K} {v : K} (h : SizedImpl 2 L y v) :
    SizedImpl 2 (L + 1) y v⁻¹ := by
  refine algOfSizeIffSized.1 (algOfSize ?_ (SizeCalculus.AlgOfSizeNatAbsCondition_2.algOfSize_7 y (size L) v (algOfSizeIffSized.2 h)))
  rw [DualConditionCondition_3.sizeIdentity_6]
  exact Nat.mul_le_mul_right _ (sizeBound_4 L)

theorem sizedDim_5 (hS : CharZeroIsTranscendenceBasis) {a L s : ℕ} {K ι : Type} [Field K] [CharZero K] [Fintype ι] {T : Fin s → K}
    (hT : IsTranscendenceBasis ℚ T) (hs : s ≤ a) (ha : 1 ≤ a) (hALeL : a ≤ L) (hι : card ι ≤ 2 ^ a) {w : ι → K}
    (hw : ∀ l, SizedImpl 2 L T (w l)) {A B : MvPolynomial ι ℤ} (hA : MatrixDerivationCondition 2 (size L) A) (hB : MatrixDerivationCondition 2 (size L) B)
    (hB0 : aeval w B ≠ 0) {x : K} (hx : aeval w B * x = aeval w A) :
    SizedImpl 2 (L + 2 * dimInProof a 1 + 1) T x := by
  have law := hS a 2 L s K ι T w hT hs hALeL le_rfl hι hw
  have hu := law.1 A hA
  have hvImpl := sizedInProof_21 (law.1 B hB)
  let v : Fin 2 → K := ![aeval w A, (aeval w B)⁻¹]
  have hv' : ∀ l, SizedImpl 2 (L + dimInProof a 1 + 1) T (v l) := by
    intro l
    fin_cases l
    · exact DualConditionCondition_3.sizedInProof (by norm_num) (by omega) hu
    · exact hvImpl
  have h2 : card (Fin 2) ≤ 2 ^ a := by
    rw [Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by norm_num) ha).trans' (by norm_num)
  have ackMembershipLeCard := hS a 2 (L + dimInProof a 1 + 1) s K (Fin 2) T v hT hs (by omega) le_rfl h2 hv'
  have hsmImpl : MatrixDerivationCondition 2 (size (L + dimInProof a 1 + 1)) (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) := by
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
      exact sizeBound_4 _
    · refine (supportCoeffBound_2 _ _).trans ?_
      rw [supportCoeffEqOne_2, supportCoeffEqOne_2]
      exact Nat.one_le_two_pow
  have h := ackMembershipLeCard.1 _ hsmImpl
  have he : aeval v (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) = x := by
    simp only [map_mul, aeval_X, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← hx, mul_comm (aeval w B) x, mul_assoc, mul_inv_cancel₀ hB0, mul_one]
  rw [he] at h
  exact DualConditionCondition_3.sizedInProof (by norm_num) (by omega) h

end LangCondition_13

open LangCondition_13 in
theorem langCondition_12 : TowerFactorials.LangCondition_13 := by
  intro hS a K _ _ n z hz hn
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro g ι _ w x hι hw ⟨A, B, hA, hB, hB0, hx⟩
    obtain ⟨hLNonneg, hg, hL0Impl⟩ := submoduleEqDep g
    have hGLeSize : g ≤ size (hLNonneg + (a + 3)) := hg.trans (sizeBound_2 (by omega))
    have h := sizedDim_5 hS hz (by omega : n ≤ a + 3) (by omega) (by omega : a + 3 ≤ hLNonneg + (a + 3))
      (sLePow hι) (fun l => sizedInProof_16 hGLeSize (hw l)) (totalDegreeEqDerivation hGLeSize hA)
      (totalDegreeEqDerivation hGLeSize hB) hB0 hx
    rw [dimEqAdd_2, show hLNonneg + (a + 3) + 2 * (1000 * (a + 4)) + 1 = hLNonneg + (a + 4 + 2000 * (a + 4)) by ring] at h
    exact algOfSize_73 hL0Impl (by omega) h
  ·
    intro g ι _ y x hy hyg hx halg
    obtain ⟨hLNonneg, hg, hL0Impl⟩ := submoduleEqDep g
    have hGLeSize : g ≤ size (hLNonneg + (a + 3)) := hg.trans (sizeBound_2 (by omega))
    have hc := LiftCountCondition_3.finrankLeNcard hz hy
    have law := hS (a + 3) 2 (hLNonneg + (a + 3)) n K ι z y hz (by omega) (by omega) le_rfl
      (sLePow (by nlinarith)) (fun l => sizedInProof_16 hGLeSize (hyg l))
    have h := law.2 x (sizedInProof_16 hGLeSize hx) hy halg
    rw [dimEqAdd_2, show hLNonneg + (a + 3) + 1000 * (a + 4) = hLNonneg + (a + 3 + 1000 * (a + 4)) by ring] at h
    exact algOfSize_73 hL0Impl (by omega) h
  ·
    intro g M hM
    obtain ⟨hLNonneg, hg, hL0Impl⟩ := submoduleEqDep g
    have hGLeSize : g ≤ size (hLNonneg + (a + 3)) := hg.trans (sizeBound_2 (by omega))
    let P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) := Matrix.of fun i j => X (i, j)
    have hb := supportCoeffLeCard_7 P fun i j => by simp only [P, Matrix.of_apply, supportCoeffEqOne_2, totalDegree_X, le_refl, and_self]
    have hnn : n * n ≤ size (hLNonneg + (a + 3)) :=
      calc n * n ≤ size n * size n := Nat.mul_le_mul (sizeBound_3 n) (sizeBound_3 n)
        _ = size (n + 1) := (DualConditionCondition_3.sizeIdentity_6 n).symm
        _ ≤ size (hLNonneg + (a + 3)) := sizeBound_2 (by omega)
    have hsmImpl : MatrixDerivationCondition 2 (size (hLNonneg + (a + 3))) P.det := by
      rw [Fintype.card_fin] at hb
      refine ⟨hb.2.trans ((sizeBound_3 n).trans (sizeBound_2 (by omega))), hb.1.trans ?_⟩
      calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
        _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
        _ = 2 ^ (n * n) := by rw [← pow_mul]
        _ ≤ 2 ^ size (hLNonneg + (a + 3)) := Nat.pow_le_pow_right (by norm_num) hnn
    have hcard : card (Fin n × Fin n) ≤ 2 ^ (a + 3) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact sLePow ((Nat.mul_le_mul (by omega : n ≤ a + 2) (by omega : n ≤ a + 2)).trans_eq (sq _).symm)
    have law := hS (a + 3) 2 (hLNonneg + (a + 3)) n K (Fin n × Fin n) z (fun p => M p.1 p.2) hz (by omega) (by omega)
      le_rfl hcard (fun p => sizedInProof_16 hGLeSize (hM p.1 p.2))
    have h := law.1 _ hsmImpl
    have he : aeval (fun p : Fin n × Fin n => M p.1 p.2) P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P]
    rw [he, dimEqAdd_2, show hLNonneg + (a + 3) + 1000 * (a + 4) = hLNonneg + (a + 3 + 1000 * (a + 4)) by ring] at h
    exact algOfSize_73 hL0Impl (by omega) h
  ·
    intro g D x hDz hx
    obtain ⟨hLNonneg, hg, hL0Impl⟩ := submoduleEqDep g
    have hGLeSize : g ≤ size (hLNonneg + (a + 3)) := hg.trans (sizeBound_2 (by omega))
    obtain ⟨Q, hQ, hAevalGtElim, hQ1Impl⟩ := DualConditionCondition_3.valuationEqOne_21 hz.1 (le_refl 2) (sizedInProof_16 hGLeSize hx)
    set S := size (hLNonneg + (a + 3) + 1) with hSdef
    have hS2 : 2 ≤ S := sizeBound_4 _
    have hnS : n ≤ S := (by omega : n ≤ hLNonneg + (a + 3) + 1).trans (sizeBound_3 _)
    have hR : ∀ o, (pderiv o Q).totalDegree ≤ S ∧ supportCoeff (pderiv o Q) ≤ S * 2 ^ S := fun o => by
      simpa using DualConditionCondition_3.pderivLeSupportCoeff_2 o hQ 1
    let u : Option (Fin n) ⊕ Fin n → K := Sum.elim (fun o => o.elim x z) fun i => D (z i)
    let B : MvPolynomial (Option (Fin n) ⊕ Fin n) ℤ := rename Sum.inl (pderiv none Q)
    let A : MvPolynomial (Option (Fin n) ⊕ Fin n) ℤ :=
      -∑ i, rename Sum.inl (pderiv (some i) Q) * X (Sum.inr i)
    have huB : aeval u B = aeval (fun o : Option (Fin n) => o.elim x z) (pderiv none Q) := by
      simp only [B, aeval_rename]
      rfl
    have hMem_23 : aeval u A =
        -∑ i, aeval (fun o : Option (Fin n) => o.elim x z) (pderiv (some i) Q) * D (z i) := by
      simp only [A, map_neg, map_sum, map_mul, aeval_rename, aeval_X]
      rfl
    have hchain := DualConditionCondition_3.mvPolynomialIdentity_9 D (fun o : Option (Fin n) => o.elim x z) Q
    rw [hAevalGtElim, map_zero, Fintype.sum_option] at hchain
    simp only [Option.elim_none, Option.elim_some] at hchain
    have hrel : aeval u B * D x = aeval u A := by
      rw [hMem_23, huB]
      linear_combination -hchain
    have hw : ∀ j, SizedImpl 2 (hLNonneg + (a + 3) + 1 + 1) z (u j) := by
      rintro ((_ | i) | i)
      · exact sizedInProof_16 (hGLeSize.trans (sizeBound_2 (by omega))) hx
      · exact sizedInProof_14 z i
      · exact sizedInProof_16 (hGLeSize.trans (sizeBound_2 (by omega))) (hDz i)
    have hBs : MatrixDerivationCondition 2 (size (hLNonneg + (a + 3) + 1 + 1)) B := by
      refine DualConditionCondition_3.submoduleMatrixRename ⟨(hR none).1.trans (sizeBound_2 (by omega)), (hR none).2.trans ?_⟩
        Sum.inl_injective
      simpa using DualConditionCondition_3.sizeBound_6 (L := hLNonneg + (a + 3) + 1) (k := 1) (le_refl 2) (by omega)
    have hAs : MatrixDerivationCondition 2 (size (hLNonneg + (a + 3) + 1 + 1)) A := by
      refine ⟨?_, ?_⟩
      · rw [totalDegree_neg, DualConditionCondition_3.sizeIdentity_6 (hLNonneg + (a + 3) + 1)]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X]
        have := (totalDegree_rename_le (Sum.inl : Option (Fin n) → Option (Fin n) ⊕ Fin n)
          (pderiv (some i) Q)).trans (hR (some i)).1
        nlinarith
      · rw [supportCoeffIdentity]
        refine (supportCoeffBound _ _).trans ?_
        calc ∑ i, supportCoeff (rename Sum.inl (pderiv (some i) Q) * X (Sum.inr i))
            ≤ ∑ _i : Fin n, S * 2 ^ S :=
              Finset.sum_le_sum fun i _ => (supportCoeffBound_2 _ _).trans (by
                rw [supportCoeffEqOne_2, mul_one, supportCoeffIdentity_5 Sum.inl_injective]
                exact (hR _).2)
          _ = n * (S * 2 ^ S) := by simp
          _ ≤ S ^ 2 * 2 ^ S := by
              rw [sq, mul_assoc]
              exact Nat.mul_le_mul_right _ hnS
          _ ≤ 2 ^ size (hLNonneg + (a + 3) + 1 + 1) := DualConditionCondition_3.sizeBound_6 (le_refl 2) hS2
    have hcard : card (Option (Fin n) ⊕ Fin n) ≤ 2 ^ (a + 3) := by
      rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
      exact sLePow (by nlinarith)
    have hB0 : aeval u B ≠ 0 := by
      rw [huB]
      exact hQ1Impl
    have h := sizedDim_5 hS hz (by omega : n ≤ a + 3) (by omega) (by omega : a + 3 ≤ hLNonneg + (a + 3) + 1 + 1)
      hcard hw hAs hBs hB0 hrel
    rw [dimEqAdd_2, show hLNonneg + (a + 3) + 1 + 1 + 2 * (1000 * (a + 4)) + 1 = hLNonneg + (a + 6 + 2000 * (a + 4)) by ring]
      at h
    exact algOfSize_73 hL0Impl (by omega) h

end Arithmetic.TowerFactorials
