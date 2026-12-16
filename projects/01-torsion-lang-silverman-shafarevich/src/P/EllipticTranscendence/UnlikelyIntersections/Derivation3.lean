import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.IntermediateFieldDerivationCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties.C

open JInvariantUnlikelyIntersections UnlikelyIntersections ModularRelationBounds MvPolynomial
open DimFinrankCondition_2 (aevalLeMul)

noncomputable section

abbrev FwdCarrier (n : ℕ) : Type := (Fin n × Fin 9) ⊕ Option (Fin n)

def elimAppend {n : ℕ} (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (g : Fin n → Fin 4 → ℂ) : FwdCarrier n → ℂ :=
  Sum.elim (fun p => ![t p.1, P p.1, Q p.1, R p.1, jInvariant Q R p.1, g p.1 0, g p.1 1, g p.1 2, g p.1 3] p.2) w

def derivationInProof_33 {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) : Derivation K ℂ ℂ where
  toFun := D
  map_add' := D.map_add
  map_smul' := fun c z => show D ((c : ℂ) * z) = (c : ℂ) * D z by
    have h0 : D (c : ℂ) = 0 := D.map_algebraMap (⟨c, h c.2⟩ : k)
    rw [Derivation.leibniz, h0]
    simp
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem derivationIdentity_99 {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) (z : ℂ) :
    derivationInProof_33 h D z = D z := rfl

section TotalDegreeTopCondition
variable {σ R : Type} [CommRing R]
theorem totalDegreeLeA_2 {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p - q).totalDegree ≤ a := (totalDegree_sub p q).trans (max_le hp hq)
theorem totalDegreeLeA {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p + q).totalDegree ≤ a := (totalDegree_add p q).trans (max_le hp hq)
theorem totalDegreeLeC {p q : MvPolynomial σ R} (a b : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b)
    (h : a + b ≤ c) : (p * q).totalDegree ≤ c := (totalDegree_mul p q).trans ((add_le_add hp hq).trans h)
theorem diagonalIdentity {p : MvPolynomial σ R} (a m : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (h : m * a ≤ c) :
    (p ^ m).totalDegree ≤ c := (totalDegree_pow p m).trans ((Nat.mul_le_mul_left m hp).trans h)
theorem mvPolynomialLeC_2 [Nontrivial R] (j : σ) {c : ℕ} (h : 1 ≤ c) : (X j : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_X]
  exact h
theorem mvPolynomialLeC (r : R) {c : ℕ} : (C r : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_C]
  exact Nat.zero_le _
end TotalDegreeTopCondition

theorem powBoundInProof_1338 (n δ : ℕ) (hδ : 2 ≤ δ) :
    (δ + 2 * (10 * n + 1) + 4) ^ (4 * (2 * (10 * n + 1)) + 8) ^ 2 ^ (2 * (10 * n + 1)) ≤ δ ^ ex n := by
  have h2 : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  set a := 2 * (10 * n + 1) with ha
  have hValueNonneg : 0 < δ := by omega
  have hB : δ + a + 4 ≤ δ ^ (a + 5) := by
    have h3 : a + 4 + 1 ≤ 2 ^ (a + 4) := h2 _
    calc δ + a + 4 ≤ δ * (a + 5) := by nlinarith
      _ ≤ δ * 2 ^ (a + 4) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ δ * δ ^ (a + 4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ _)
      _ = δ ^ (a + 5) := by ring
  have hn := h2 n
  have hc : 4 * a + 8 ≤ 2 ^ (n + 7) := by
    rw [pow_add]
    norm_num
    omega
  have hE : (4 * a + 8) ^ 2 ^ a ≤ 2 ^ ((n + 7) * 2 ^ a) := by
    rw [pow_mul 2 (n + 7) (2 ^ a)]
    exact Nat.pow_le_pow_left hc _
  have hd : (n + 7) * (2 ^ a + 1) ≤ 2 ^ 2 ^ (n + 8) := by
    have h4 : n + 7 ≤ 2 ^ (n + 3) := by rw [pow_add]; norm_num; omega
    have h5 : 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := a)
      omega
    have h6Impl : n + 3 + (a + 1) ≤ 2 ^ (n + 8) := by rw [pow_add]; norm_num; omega
    calc (n + 7) * (2 ^ a + 1) ≤ 2 ^ (n + 3) * 2 ^ (a + 1) := Nat.mul_le_mul h4 h5
      _ = 2 ^ (n + 3 + (a + 1)) := (pow_add 2 (n + 3) (a + 1)).symm
      _ ≤ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) h6Impl
  have hex : ModularOptimalSubvarieties.ex n = 2 ^ 2 ^ 2 ^ (n + 8) := rfl
  calc (δ + a + 4) ^ (4 * a + 8) ^ 2 ^ a ≤ (δ ^ (a + 5)) ^ (4 * a + 8) ^ 2 ^ a := Nat.pow_le_pow_left hB _
    _ = δ ^ ((a + 5) * (4 * a + 8) ^ 2 ^ a) := by rw [← pow_mul]
    _ ≤ δ ^ ModularOptimalSubvarieties.ex n := Nat.pow_le_pow_right hValueNonneg (by
        rw [hex]
        calc (a + 5) * (4 * a + 8) ^ 2 ^ a ≤ 2 ^ (n + 7) * 2 ^ ((n + 7) * 2 ^ a) := Nat.mul_le_mul (by omega) hE
          _ = 2 ^ ((n + 7) * (2 ^ a + 1)) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) hd)

theorem posCountable (fwdInProof : IntermediateFieldDerivationCondition) (differentiableOnEqExp : EncArrCondition) : IntermediateFieldDerivationCondition_2 := by
  intro n δ K k x J T1 I hKBound_3 pos hδ
  classical
  have realInProof_40 := pos.logLeFinrank
  have hKc : Countable K :=
    Function.Injective.countable (f := fun c : K => (⟨c, hKBound_3 c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨D, t, P, Q, R, w, a, g, hxr, hper⟩ := differentiableOnEqExp n k x J T1 I pos
  have hcard : 2 * Fintype.card (FwdCarrier n) ≤ 2 * (10 * n + 1) := by
    simp only [FwdCarrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    omega
  obtain ⟨naturalInProof_38, η, D', hWittVector_9, hδ1, hFwdCarrier⟩ := fwdInProof K (FwdCarrier n) (2 * (10 * n + 1)) (δ + 2 * (10 * n + 1) + 4)
    (elimAppend t P Q R w g) (derivationInProof_33 hKBound_3 D) hKc hcard (by omega) (by omega)
  obtain ⟨mvPolynomialSubring_2, D'', hC, hD'', hCalg, hMatroid_2⟩ := ModularOptimalSubvarieties.R.zMemIsAlgClosed D'
  set y := elimAppend t P Q R w g with hydef
  set symSigma : FwdCarrier n ⊕ FwdCarrier n → ℂ := Sum.elim η fun j => D' (η j) with ecInProof_3
  set addSubgroupInProof_5 : FwdCarrier n ⊕ FwdCarrier n → ℂ := Sum.elim y fun j => derivationInProof_33 hKBound_3 D (y j) with hZZ
  have fwd : ∀ G : MvPolynomial (FwdCarrier n ⊕ FwdCarrier n) K, G.totalDegree ≤ 4 → aeval addSubgroupInProof_5 G = 0 → aeval symSigma G = 0 :=
    fun G hG hz => hFwdCarrier.2.1 G (hG.trans (by omega)) hz
  have bwd : ∀ G : MvPolynomial (FwdCarrier n ⊕ FwdCarrier n) K, aeval symSigma G = 0 → aeval addSubgroupInProof_5 G = 0 := fun G hz => hFwdCarrier.1 G hz
  let elimInr_10 : FwdCarrier n → MvPolynomial (FwdCarrier n ⊕ FwdCarrier n) K := fun j => X (Sum.inl j)
  let dX : FwdCarrier n → MvPolynomial (FwdCarrier n ⊕ FwdCarrier n) K := fun j => X (Sum.inr j)
  have hSmulMemIdentity : ∀ j, aeval symSigma (elimInr_10 j) = η j := fun j => by simp [elimInr_10, symSigma]
  have hDistBound_10 : ∀ j, aeval symSigma (dX j) = D' (η j) := fun j => by simp [dX, symSigma]
  have valueInProof_5 : ∀ j, aeval addSubgroupInProof_5 (elimInr_10 j) = y j := fun j => by simp [elimInr_10, addSubgroupInProof_5]
  have cardinalInProof_2 : ∀ j, aeval addSubgroupInProof_5 (dX j) = D (y j) := fun j => by simp [dX, addSubgroupInProof_5, derivationIdentity_99]
  let mkHu : Fin n → Fin 9 → FwdCarrier n := fun i e => Sum.inl (i, e)
  have eisensteinSeriesUpperHalfPlane : ∀ i, y (mkHu i 0) = t i ∧ y (mkHu i 1) = P i ∧ y (mkHu i 2) = Q i ∧ y (mkHu i 3) = R i ∧
      y (mkHu i 4) = jInvariant Q R i ∧ y (mkHu i 5) = g i 0 ∧ y (mkHu i 6) = g i 1 ∧ y (mkHu i 7) = g i 2 ∧
      y (mkHu i 8) = g i 3 := fun i => by simp [hydef, elimAppend, mkHu]
  have expSymPowerSeries : ∀ o, y (Sum.inr o) = w o := fun o => rfl
  have hMkHuDistinct : ∀ i, η (mkHu i 2) ^ 3 ≠ η (mkHu i 3) ^ 2 := by
    intro i h0
    have h1 := bwd (elimInr_10 (mkHu i 2) ^ 3 - elimInr_10 (mkHu i 3) ^ 2) (by
      simp only [map_sub, map_pow, hSmulMemIdentity]
      rw [h0, sub_self])
    simp only [map_sub, map_pow, valueInProof_5, (eisensteinSeriesUpperHalfPlane i).2.2.1, (eisensteinSeriesUpperHalfPlane i).2.2.2.1] at h1
    exact (hper i).1.1 (sub_eq_zero.mp h1)
  have hPeriodPairIdentity_4 : ∀ i, i ∉ J → D' (η (mkHu i 0)) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (dX (mkHu i 0)) (by rw [hDistBound_10]; exact h0)
    rw [cardinalInProof_2, (eisensteinSeriesUpperHalfPlane i).1] at h1
    exact hi (((hper i).2.1).mp h1)
  have hProdEqDerivation : ∀ i, i ∉ J → η (mkHu i 7) * η (Sum.inr (a i)) + η (mkHu i 8) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (elimInr_10 (mkHu i 7) * elimInr_10 (Sum.inr (a i)) + elimInr_10 (mkHu i 8)) (by
      simp only [map_add, map_mul, hSmulMemIdentity]
      exact h0)
    simp only [map_add, map_mul, valueInProof_5, (eisensteinSeriesUpperHalfPlane i).2.2.2.2.2.2.2.1, (eisensteinSeriesUpperHalfPlane i).2.2.2.2.2.2.2.2, expSymPowerSeries] at h1
    exact ((hper i).2.2.2 hi).2.1 h1
  have hx' : ∀ i, η (mkHu i 4) * (η (mkHu i 2) ^ 3 - η (mkHu i 3) ^ 2) - 1728 * η (mkHu i 2) ^ 3 = 0 := by
    intro i
    have hdegImpl : (elimInr_10 (mkHu i 4) * (elimInr_10 (mkHu i 2) ^ 3 - elimInr_10 (mkHu i 3) ^ 2) -
        MvPolynomial.C 1728 * elimInr_10 (mkHu i 2) ^ 3).totalDegree ≤ 4 := by
      apply totalDegreeLeA_2
      · refine totalDegreeLeC 1 3 (mvPolynomialLeC_2 _ le_rfl) ?_ le_rfl
        exact totalDegreeLeA_2 (diagonalIdentity 1 3 (mvPolynomialLeC_2 _ le_rfl) le_rfl) (diagonalIdentity 1 2 (mvPolynomialLeC_2 _ le_rfl) (by norm_num))
      · exact totalDegreeLeC 0 3 (mvPolynomialLeC _) (diagonalIdentity 1 3 (mvPolynomialLeC_2 _ le_rfl) le_rfl) (by norm_num)
    have hz : aeval addSubgroupInProof_5 (elimInr_10 (mkHu i 4) * (elimInr_10 (mkHu i 2) ^ 3 - elimInr_10 (mkHu i 3) ^ 2) -
        MvPolynomial.C 1728 * elimInr_10 (mkHu i 2) ^ 3) = 0 := by
      simp only [map_sub, map_mul, map_pow, valueInProof_5, aeval_C, (eisensteinSeriesUpperHalfPlane i).2.2.1, (eisensteinSeriesUpperHalfPlane i).2.2.2.1, (eisensteinSeriesUpperHalfPlane i).2.2.2.2.1]
      have hNeInProof : Q i ^ 3 - R i ^ 2 ≠ 0 := sub_ne_zero.mpr (hper i).1.1
      rw [jInvariant, div_mul_cancel₀ _ hNeInProof]
      have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
      simp only [IntermediateField.algebraMap_apply, e]
      ring
    have h1 := fwd _ hdegImpl hz
    simp only [map_sub, map_mul, map_pow, hSmulMemIdentity, aeval_C, IntermediateField.algebraMap_apply] at h1
    have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
    rw [e] at h1
    exact h1
  have e4 : ((4 : K) : ℂ) = 4 := map_ofNat (algebraMap K ℂ) 4
  have e6 : ((6 : K) : ℂ) = 6 := map_ofNat (algebraMap K ℂ) 6
  have r1 : ∀ i, D' (η (mkHu i 1)) = D' (η (mkHu i 0)) * (η (mkHu i 1) ^ 2 - η (mkHu i 2)) := by
    intro i
    have h1 := fwd (dX (mkHu i 1) - dX (mkHu i 0) * (elimInr_10 (mkHu i 1) ^ 2 - elimInr_10 (mkHu i 2)))
      (totalDegreeLeA_2 (mvPolynomialLeC_2 _ (by norm_num)) (totalDegreeLeC 1 2 (mvPolynomialLeC_2 _ le_rfl)
        (totalDegreeLeA_2 (diagonalIdentity 1 2 (mvPolynomialLeC_2 _ le_rfl) le_rfl) (mvPolynomialLeC_2 _ (by norm_num))) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, valueInProof_5, cardinalInProof_2, (eisensteinSeriesUpperHalfPlane i).1, (eisensteinSeriesUpperHalfPlane i).2.1, (eisensteinSeriesUpperHalfPlane i).2.2.1]
        rw [(hper i).1.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, hSmulMemIdentity, hDistBound_10] at h1
    exact sub_eq_zero.mp h1
  have r2 : ∀ i, D' (η (mkHu i 2)) = D' (η (mkHu i 0)) * (4 * (η (mkHu i 1) * η (mkHu i 2) - η (mkHu i 3))) := by
    intro i
    have h1 := fwd (dX (mkHu i 2) - dX (mkHu i 0) * (MvPolynomial.C 4 * (elimInr_10 (mkHu i 1) * elimInr_10 (mkHu i 2) - elimInr_10 (mkHu i 3))))
      (totalDegreeLeA_2 (mvPolynomialLeC_2 _ (by norm_num)) (totalDegreeLeC 1 2 (mvPolynomialLeC_2 _ le_rfl)
        (totalDegreeLeC 0 2 (mvPolynomialLeC _) (totalDegreeLeA_2 (totalDegreeLeC 1 1 (mvPolynomialLeC_2 _ le_rfl) (mvPolynomialLeC_2 _ le_rfl) le_rfl) (mvPolynomialLeC_2 _ (by norm_num)))
          le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, valueInProof_5, cardinalInProof_2, aeval_C, IntermediateField.algebraMap_apply, e4,
          (eisensteinSeriesUpperHalfPlane i).1, (eisensteinSeriesUpperHalfPlane i).2.1, (eisensteinSeriesUpperHalfPlane i).2.2.1, (eisensteinSeriesUpperHalfPlane i).2.2.2.1]
        rw [(hper i).1.2.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, hSmulMemIdentity, hDistBound_10, aeval_C, IntermediateField.algebraMap_apply, e4] at h1
    exact sub_eq_zero.mp h1
  have addBound : ∀ i, D' (η (mkHu i 3)) = D' (η (mkHu i 0)) * (6 * (η (mkHu i 1) * η (mkHu i 3) - η (mkHu i 2) ^ 2)) := by
    intro i
    have h1 := fwd (dX (mkHu i 3) - dX (mkHu i 0) * (MvPolynomial.C 6 * (elimInr_10 (mkHu i 1) * elimInr_10 (mkHu i 3) - elimInr_10 (mkHu i 2) ^ 2)))
      (totalDegreeLeA_2 (mvPolynomialLeC_2 _ (by norm_num)) (totalDegreeLeC 1 2 (mvPolynomialLeC_2 _ le_rfl)
        (totalDegreeLeC 0 2 (mvPolynomialLeC _) (totalDegreeLeA_2 (totalDegreeLeC 1 1 (mvPolynomialLeC_2 _ le_rfl) (mvPolynomialLeC_2 _ le_rfl) le_rfl)
          (diagonalIdentity 1 2 (mvPolynomialLeC_2 _ le_rfl) le_rfl)) le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, valueInProof_5, cardinalInProof_2, aeval_C, IntermediateField.algebraMap_apply, e6,
          (eisensteinSeriesUpperHalfPlane i).1, (eisensteinSeriesUpperHalfPlane i).2.1, (eisensteinSeriesUpperHalfPlane i).2.2.1, (eisensteinSeriesUpperHalfPlane i).2.2.2.1]
        rw [(hper i).1.2.2.2]
        ring)
    simp only [map_sub, map_mul, map_pow, hSmulMemIdentity, hDistBound_10, aeval_C, IntermediateField.algebraMap_apply, e6] at h1
    exact sub_eq_zero.mp h1
  have hg' : ∀ i (e : Fin 4), D' (η (mkHu i (e.natAdd 5))) = 0 := by
    intro i e
    have h1 := fwd (dX (mkHu i (e.natAdd 5))) (mvPolynomialLeC_2 _ (by norm_num)) (by
      rw [cardinalInProof_2]
      fin_cases e
      · show D (y (mkHu i 5)) = 0
        rw [(eisensteinSeriesUpperHalfPlane i).2.2.2.2.2.1]; exact (hper i).2.2.1 0
      · show D (y (mkHu i 6)) = 0
        rw [(eisensteinSeriesUpperHalfPlane i).2.2.2.2.2.2.1]; exact (hper i).2.2.1 1
      · show D (y (mkHu i 7)) = 0
        rw [(eisensteinSeriesUpperHalfPlane i).2.2.2.2.2.2.2.1]; exact (hper i).2.2.1 2
      · show D (y (mkHu i 8)) = 0
        rw [(eisensteinSeriesUpperHalfPlane i).2.2.2.2.2.2.2.2]; exact (hper i).2.2.1 3)
    rwa [hDistBound_10] at h1
  have hHasStrictDerivAtSmulIdentity : ∀ i, i ∉ J → η (mkHu i 0) * (η (mkHu i 7) * η (Sum.inr (a i)) + η (mkHu i 8)) =
      η (mkHu i 5) * η (Sum.inr (a i)) + η (mkHu i 6) := by
    intro i hi
    have h1 := fwd (elimInr_10 (mkHu i 0) * (elimInr_10 (mkHu i 7) * elimInr_10 (Sum.inr (a i)) + elimInr_10 (mkHu i 8)) -
        (elimInr_10 (mkHu i 5) * elimInr_10 (Sum.inr (a i)) + elimInr_10 (mkHu i 6)))
      (totalDegreeLeA_2 (totalDegreeLeC 1 2 (mvPolynomialLeC_2 _ le_rfl) (totalDegreeLeA (totalDegreeLeC 1 1 (mvPolynomialLeC_2 _ le_rfl) (mvPolynomialLeC_2 _ le_rfl) le_rfl)
        (mvPolynomialLeC_2 _ (by norm_num))) (by norm_num))
        (totalDegreeLeA (totalDegreeLeC 1 1 (mvPolynomialLeC_2 _ le_rfl) (mvPolynomialLeC_2 _ le_rfl) (by norm_num)) (mvPolynomialLeC_2 _ (by norm_num))))
      (by
        simp only [map_sub, map_mul, map_add, valueInProof_5, expSymPowerSeries, (eisensteinSeriesUpperHalfPlane i).1, (eisensteinSeriesUpperHalfPlane i).2.2.2.2.2.1, (eisensteinSeriesUpperHalfPlane i).2.2.2.2.2.2.1,
          (eisensteinSeriesUpperHalfPlane i).2.2.2.2.2.2.2.1, (eisensteinSeriesUpperHalfPlane i).2.2.2.2.2.2.2.2]
        rw [((hper i).2.2.2 hi).2.2]
        ring)
    simp only [map_sub, map_mul, map_add, hSmulMemIdentity] at h1
    exact sub_eq_zero.mp h1
  have hx0 : ∀ i, i ∈ J → D' (η (mkHu i 4)) = 0 := by
    intro i hi
    obtain ⟨C0, -, hC0Impl, -⟩ := ModularOptimalSubvarieties.R.zMemIsAlgClosed D
    have hSumNonnegIdentity_2 : D (t i) = 0 := ((hper i).2.1).mpr hi
    have hAevalGtElim : Q i ∈ C0 := (hC0Impl _).mpr (by rw [(hper i).1.2.2.1, hSumNonnegIdentity_2, zero_mul])
    have hR0Impl : R i ∈ C0 := (hC0Impl _).mpr (by rw [(hper i).1.2.2.2, hSumNonnegIdentity_2, zero_mul])
    have hxm : jInvariant Q R i ∈ C0 := by
      rw [jInvariant]
      exact div_mem (mul_mem (ofNat_mem C0 1728) (pow_mem hAevalGtElim 3)) (sub_mem (pow_mem hAevalGtElim 3) (pow_mem hR0Impl 2))
    have h1 := fwd (dX (mkHu i 4)) (mvPolynomialLeC_2 _ (by norm_num)) (by
      rw [cardinalInProof_2, (eisensteinSeriesUpperHalfPlane i).2.2.2.2.1]
      exact (hC0Impl _).mp hxm)
    rwa [hDistBound_10] at h1
  have hc := ModularOptimalSubvarieties.R.aevalRenameTotalDegreeRenameLe (f := fun i : Fin n => (Sum.inl (mkHu i 4) : FwdCarrier n ⊕ FwdCarrier n))
    (fun i j h => by simpa [mkHu] using h) hFwdCarrier
  have e1 : (symSigma ∘ fun i : Fin n => (Sum.inl (mkHu i 4) : FwdCarrier n ⊕ FwdCarrier n)) = fun i => η (mkHu i 4) := rfl
  have e2 : (addSubgroupInProof_5 ∘ fun i : Fin n => (Sum.inl (mkHu i 4) : FwdCarrier n ⊕ FwdCarrier n)) = jInvariant Q R :=
    funext fun i => (eisensteinSeriesUpperHalfPlane i).2.2.2.2.1
  rw [e1, e2] at hc
  refine ⟨naturalInProof_38, mvPolynomialSubring_2, D'', fun i => η (mkHu i 0), fun i => η (mkHu i 1), fun i => η (mkHu i 2), fun i => η (mkHu i 3),
    fun o => η (Sum.inr o), a, fun i => η (mkHu i 4), hδ1.trans (powBoundInProof_1338 n δ hδ), ?_, hMatroid_2, ?_, ?_, ?_, ?_,
    hMkHuDistinct, ?_, ?_, ?_⟩
  · intro z
    rw [hC z, hD'']
  · intro c
    exact (hC _).mpr (D'.map_algebraMap c)
  · refine ⟨fun G hG => ?_, fun G hd hG => ?_, hc.2.2⟩
    · have h1 := hc.1 G hG
      have h2 := (hxr (MvPolynomial.map (IntermediateField.inclusion hKBound_3 : K →+* k) G)).mp
        (by rw [UnlikelyIntersections.Z.CoeImPosOneCoeTheory.mvPolynomialIdentity_135]; exact h1)
      rwa [UnlikelyIntersections.Z.CoeImPosOneCoeTheory.mvPolynomialIdentity_135] at h2
    · have h1 := (hxr (MvPolynomial.map (IntermediateField.inclusion hKBound_3 : K →+* k) G)).mpr
        (by rw [UnlikelyIntersections.Z.CoeImPosOneCoeTheory.mvPolynomialIdentity_135]; exact hG)
      rw [UnlikelyIntersections.Z.CoeImPosOneCoeTheory.mvPolynomialIdentity_135] at h1
      exact hc.2.1 G (hd.trans (by omega)) h1
  · funext i
    show η (mkHu i 4) = 1728 * η (mkHu i 2) ^ 3 / (η (mkHu i 2) ^ 3 - η (mkHu i 3) ^ 2)
    rw [eq_div_iff (sub_ne_zero.mpr (hMkHuDistinct i))]
    linear_combination hx' i
  · intro i hi
    rw [hD'']
    exact hPeriodPairIdentity_4 i hi
  · intro i
    rw [hD'']
    exact ⟨r1 i, r2 i, addBound i⟩
  · intro i hi
    exact (hC _).mpr (hx0 i hi)
  · intro i hi
    refine ⟨((hper i).2.2.2 hi).1, ?_⟩
    have b1Impl : ∀ e : Fin 4, η (mkHu i (e.natAdd 5)) ∈ IntermediateField.adjoin mvPolynomialSubring_2 {η (Sum.inr (a i))} := fun e =>
      IntermediateField.algebraMap_mem _ (⟨_, (hC _).mpr (hg' i e)⟩ : mvPolynomialSubring_2)
    have b2Impl := IntermediateField.mem_adjoin_simple_self mvPolynomialSubring_2 (η (Sum.inr (a i)))
    have ht : η (mkHu i 0) = (η (mkHu i 5) * η (Sum.inr (a i)) + η (mkHu i 6)) /
        (η (mkHu i 7) * η (Sum.inr (a i)) + η (mkHu i 8)) := eq_div_of_mul_eq (hProdEqDerivation i hi) (hHasStrictDerivAtSmulIdentity i hi)
    show η (mkHu i 0) ∈ _
    rw [ht]
    exact div_mem (add_mem (mul_mem (b1Impl 0) b2Impl) (b1Impl 1)) (add_mem (mul_mem (b1Impl 2) b2Impl) (b1Impl 3))

theorem posCountableMap : IntermediateFieldDerivationCondition → MvPolynomialAnalyticOnNhdCondition → EncArrCondition → MvPolynomialAevalCondition_5 → IntermediateFieldDisjointCondition := posCountableRatLogMap posCountable

end

end ModularOptimalSubvarieties.C
