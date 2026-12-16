module

public import P.EffectiveVojtaInequality.SizeArithmetic.Germ
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg2

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory
open Fintype (card)

private def polynomialIdentity_2 (a : ℕ) : ℕ := a + 4 + dimInProof (2 * a + 4) 1

private theorem expBound_33 (a : ℕ) : 3 * polynomialIdentity_2 a + 1 ≤ dimInProof a 2 := by
  unfold polynomialIdentity_2 dimInProof
  simp only [pow_one]
  nlinarith [Nat.zero_le a]

private theorem polynomialIdentityBound_5 (a : ℕ) : 4 ≤ polynomialIdentity_2 a := by
  unfold polynomialIdentity_2
  omega

private theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem supportCoeffIdentity_3 {ι : Type} (u : ℤˣ) (P : MvPolynomial ι ℤ) :
    supportCoeff (u • P) = supportCoeff P ∧ (u • P).totalDegree = P.totalDegree := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, supportCoeffIdentity, totalDegree_neg]
    exact ⟨rfl, rfl⟩

private theorem supportCoeffEqOne_2 {ι : Type} (i : ι) : supportCoeff (X i : MvPolynomial ι ℤ) = 1 := by
  rw [X, supportCoeffLeNatAbs]
  rfl

private theorem supportCoeffLeCard_7 {ι n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℤ))
    (h : ∀ i j, supportCoeff (M i j) ≤ 1 ∧ (M i j).totalDegree ≤ 1) :
    supportCoeff M.det ≤ (card n).factorial ∧ M.det.totalDegree ≤ card n := by
  rw [det_apply]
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

private theorem linearIndependentEqSubmodule {K V α : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, hspanImpl, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, hspanImpl]

private theorem matrixNeSubmodule {K μ ι : Type} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, hspanImpl⟩ := linearIndependentEqSubmodule (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, linearIndependentInProof_54, hspan'⟩ := linearIndependentEqSubmodule (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card linearIndependentInProof_54
    rw [hspan', ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := linearIndependentInProof_54
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [hspanImpl]
    exact Submodule.subset_span ⟨m, rfl⟩

private theorem rLeRank {K μ ν : Type} [Field K] [Fintype μ] [Fintype ν] (N : Matrix μ ν K) {r : ℕ}
    (f : Fin r → μ) (e : Fin r → ν) (h : (N.submatrix f e).det ≠ 0) : r ≤ N.rank := by
  classical
  have hli : LinearIndependent K (N.submatrix f e).row :=
    linearIndependent_rows_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  have linearIndependentInProof_54 : LinearIndependent K (N.row ∘ f) := LinearIndependent.of_comp (LinearMap.funLeft K K e) hli
  rw [rank_eq_finrank_span_row]
  calc r = Module.finrank K (Submodule.span K (Set.range (N.row ∘ f))) := by
        rw [finrank_span_eq_card linearIndependentInProof_54, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

private theorem valuationStrictBound_5 {K μ ν : Type} [Field K] [Fintype μ] [Fintype ν] (N : Matrix μ ν K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ν), (N.submatrix f e).det ≠ 0 ∧ N.rank ≤ r := by
  obtain ⟨r, f, e, hdetImpl, hspanImpl⟩ := matrixNeSubmodule N
  refine ⟨r, f, e, hdetImpl, ?_⟩
  rw [rank_eq_finrank_span_row]
  calc _ ≤ Module.finrank K (Submodule.span K (Set.range (N.row ∘ f))) :=
        Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact hspanImpl m))
    _ ≤ r := by
      have h := finrank_range_le_card (R := K) (N.row ∘ f)
      rw [Set.finrank] at h
      simpa using h

private theorem xEqZero_33 {K μ : Type} [Field K] {s : ℕ} (A : μ → Fin s → K) :
    ∃ frameInProof : Finset (Fin s), (∀ t : Fin s → K, ∃ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) ∧
      ∀ f ∈ frameInProof, x f = t f) ∧
      ∀ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) → (∀ f ∈ frameInProof, x f = 0) → x = 0 := by
  classical
  let P : Finset (Fin s) → Prop := fun frameInProof => ∀ t : Fin s → K, ∃ x : Fin s → K,
    (∀ m, ∑ i, A m i * x i = 0) ∧ ∀ f ∈ frameInProof, x f = t f
  have hP0 : P ∅ := fun t => ⟨0, fun m => by simp, by simp⟩
  obtain ⟨frameInProof, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have overInProof_24 : P frameInProof := (Finset.mem_filter.1 hF).2
  refine ⟨frameInProof, overInProof_24, fun x hx h0 => ?_⟩
  by_contra hNeInProof
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hNeInProof
  have hIntegrableIdentity_3 : i ∉ frameInProof := fun h => hi (h0 i h)
  have hPi : P (insert i frameInProof) := by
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
  have := hmax (insert i frameInProof) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
  rw [Finset.card_insert_of_notMem hIntegrableIdentity_3] at this
  omega

private theorem sumIdentity_9 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (v : ι → Derivation ℚ K K) (x : K) : (∑ a ∈ s, c a • v a) x = ∑ a ∈ s, c a * v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

private theorem pointEq {y : 𝒢.K} (h : y ∈ 𝒢.z.A) : 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := by
  simp [PointImpl.val, h]

private theorem valueEqZero_2 : 𝒢.z.val 0 = 0 := by
  rw [pointEq 𝒢 (zero_mem _)]
  exact map_zero 𝒢.z.φ

private theorem lift {m n : Type} (M : Matrix m n 𝒢.K) (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    ∃ M' : Matrix m n 𝒢.z.A, M = M'.map (↑) ∧ M.map 𝒢.z.val = M'.map 𝒢.z.φ :=
  ⟨Matrix.of fun i j => ⟨M i j, h i j⟩, by ext i j; rfl, by ext i j; exact pointEq 𝒢 (h i j)⟩

private theorem detEqMatrix {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n 𝒢.K) (h : ∀ i j, M i j ∈ 𝒢.z.A) :
    M.det ∈ 𝒢.z.A ∧ (M.map 𝒢.z.val).det = 𝒢.z.val M.det := by
  obtain ⟨M', hM, hvImpl⟩ := lift 𝒢 M h
  have hdetImpl : M.det = (M'.det : 𝒢.K) := by
    rw [hM, show M'.map (↑) = 𝒢.z.A.subtype.mapMatrix M' from rfl, ← RingHom.map_det]
    rfl
  refine ⟨hdetImpl ▸ M'.det.2, ?_⟩
  rw [hvImpl, pointEq 𝒢 (hdetImpl ▸ M'.det.2), show M'.map 𝒢.z.φ = 𝒢.z.φ.mapMatrix M' from rfl, ← RingHom.map_det]
  congr 1
  exact Subtype.ext hdetImpl.symm

variable {𝒢}

private theorem sizeBoundDim {a X L L' : ℕ} (h : 𝒢.IntermediateFieldValMaskMaskData a X L 2) (hL : L ≤ L') (hL' : L' + 1 ≤ L + dimInProof a 2) :
    𝒢.IntermediateFieldValMaskMaskData a X L' 0 := by
  obtain ⟨hs, hALeL, hX, hH⟩ := h
  have heightLeFinrank := sizeBound_2 (show L' + dimInProof a 0 ≤ L + dimInProof a 2 by simpa [dimInProof] using hL')
  exact ⟨hs, hALeL.trans hL, hX, fun H hH0 hsmImpl =>
    hH H hH0 ⟨hsmImpl.1.trans heightLeFinrank, hsmImpl.2.trans (Nat.pow_le_pow_right (by omega) heightLeFinrank)⟩⟩

variable [CharZero F]

private theorem sizedInProof_2 (hR : CharZeroGermCondition) {X L L' : ℕ} {f : 𝒢.K} (hX : 2 ≤ X) (h : L ≤ L') (hf : 𝒢.CoeffEvalCondition X L f) :
    𝒢.CoeffEvalCondition X L' f :=
  (hR F 𝒢 0 X L).1 X L' f (by omega) le_rfl h hf

private theorem polynomialIdentityAeval (hR : CharZeroGermCondition) {a X L : ℕ} (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) {ι : Type}
    [Fintype ι] (hι : card ι ≤ (a + 2) * (a + 2)) (y : ι → 𝒢.K) (hy : ∀ l, 𝒢.CoeffEvalCondition X L (y l))
    (P : MvPolynomial ι ℤ) (hdegImpl : P.totalDegree ≤ a + 2) (hl1Impl : supportCoeff P ≤ (a + 2) ^ (a + 2)) :
    𝒢.CoeffEvalCondition X (L + polynomialIdentity_2 a) (aeval y P) := by
  have h2 : a + 2 ≤ 2 ^ (a + 2) := Nat.lt_two_pow_self.le
  have hsq : (a + 2) * (a + 2) ≤ 2 ^ (2 * a + 4) := by
    rw [show 2 * a + 4 = (a + 2) + (a + 2) by ring, pow_add]
    exact Nat.mul_le_mul h2 h2
  have hN : (a + 2) * (a + 2) ≤ size (L + a + 4) := by
    refine hsq.trans ((Nat.pow_le_pow_right two_pos (by omega : 2 * a + 4 ≤ L + a + 4)).trans ?_)
    exact Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have finsuppSingle_53 : MatrixDerivationCondition X (size (L + a + 4)) P := by
    refine ⟨hdegImpl.trans ((Nat.le_mul_self _).trans hN), hl1Impl.trans ?_⟩
    calc (a + 2) ^ (a + 2) ≤ (2 ^ (a + 2)) ^ (a + 2) := Nat.pow_le_pow_left h2 _
      _ = 2 ^ ((a + 2) * (a + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ size (L + a + 4) := Nat.pow_le_pow_right two_pos hN
      _ ≤ X ^ size (L + a + 4) := Nat.pow_le_pow_left hX _
  have h := (hR F 𝒢 (2 * a + 4) X (L + a + 4)).2.2.2.1 ι y P (by omega) (by omega) hX (hι.trans hsq)
    (fun l => sizedInProof_2 hR hX (by omega) (hy l)) finsuppSingle_53
  have he : L + polynomialIdentity_2 a = L + a + 4 + dimInProof (2 * a + 4) 1 := by unfold polynomialIdentity_2; ring
  rwa [he]

private theorem coeffConditionIdentity (hR : CharZeroGermCondition) {a X L : ℕ} (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) :
    𝒢.CoeffEvalCondition X (L + polynomialIdentity_2 a) 0 := by
  simpa using polynomialIdentityAeval hR hs hALeL hX (ι := Empty) (by simp) Empty.elim (fun l => l.elim) 0 (by simp)
    (by simp [supportCoeffEqZero])

private theorem matrixEqOne_12 (hR : CharZeroGermCondition) {a X L : ℕ} (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) :
    𝒢.CoeffEvalCondition X (L + polynomialIdentity_2 a) 1 := by
  simpa using polynomialIdentityAeval hR hs hALeL hX (ι := Empty) (by simp) Empty.elim (fun l => l.elim) 1 (by simp)
    (by rw [supportCoeffEqOne]; exact Nat.one_le_pow _ _ (by omega))

private theorem polynomialIdentity_5 (hR : CharZeroGermCondition) {a X L : ℕ} (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.CoeffEvalCondition X L f) (hg : 𝒢.CoeffEvalCondition X L g) : 𝒢.CoeffEvalCondition X (L + polynomialIdentity_2 a) (f * g) := by
  have h := polynomialIdentityAeval hR hs hALeL hX (ι := Fin 2) (by simp; nlinarith) ![f, g]
    (fun l => by fin_cases l <;> assumption) (MvPolynomial.X 0 * MvPolynomial.X 1) ?_ ?_
  · simpa using h
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]
    omega
  · refine (supportCoeffBound_2 _ _).trans ?_
    rw [supportCoeffEqOne_2, supportCoeffEqOne_2]
    exact Nat.one_le_pow _ _ (by omega)

private theorem isRegularDet_2 (hR : CharZeroGermCondition) {a X L : ℕ} (hs : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) {n : Type}
    [Fintype n] [DecidableEq n] (hn : card n ≤ a) (M : Matrix n n 𝒢.K) (hM : ∀ i j, 𝒢.CoeffEvalCondition X L (M i j)) :
    𝒢.CoeffEvalCondition X (L + polynomialIdentity_2 a) M.det := by
  let P : Matrix n n (MvPolynomial (n × n) ℤ) := Matrix.of fun i j => MvPolynomial.X (i, j)
  have hb := supportCoeffLeCard_7 P fun i j => by
    simp only [P, Matrix.of_apply, supportCoeffEqOne_2, totalDegree_X, le_refl, and_self]
  have h := polynomialIdentityAeval hR hs hALeL hX (ι := n × n) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul (by omega) (by omega))
    (fun p => M p.1 p.2) (fun p => hM _ _) P.det (hb.2.trans (by omega)) ?_
  · have he : aeval (fun p : n × n => M p.1 p.2) P.det = M.det := by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [P]
    rwa [he] at h
  · calc supportCoeff P.det ≤ (card n).factorial := hb.1
      _ ≤ card n ^ card n := Nat.factorial_le_pow _
      _ ≤ (a + 2) ^ card n := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem addDistinct (hR : CharZeroGermCondition) {a X L L' : ℕ} (h : 𝒢.IntermediateFieldValMaskMaskData a X L 2) (hL : L ≤ L')
    (hL' : L' + 1 ≤ L + dimInProof a 2) {f : 𝒢.K} (hf : 𝒢.CoeffEvalCondition X L' f) :
    (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.CoeffEvalCondition X (L' + 1) f⁻¹ :=
  (hR F 𝒢 a X L').2.2.2.2.1 f (sizeBoundDim h hL hL') hf

private theorem rankIdentity_3 (hR : CharZeroGermCondition) {a X L : ℕ} (hr : 𝒢.IntermediateFieldValMaskMaskData a X L 2) {μ ν : Type} [Fintype μ] [Fintype ν]
    (M : Matrix μ ν 𝒢.K) (hν : card ν ≤ a) (hM : ∀ i j, 𝒢.CoeffEvalCondition X L (M i j)) :
    (M.map 𝒢.z.val).rank = M.rank := by
  classical
  have ⟨hs, hALeL, hX, _⟩ := hr
  have hb := expBound_33 a
  have hkeyImpl : ∀ (r : ℕ) (f : Fin r → μ) (e : Fin r → ν), r ≤ card ν →
      ((M.map 𝒢.z.val).submatrix f e).det = 𝒢.z.val (M.submatrix f e).det ∧
        ((M.submatrix f e).det ≠ 0 → 𝒢.z.val (M.submatrix f e).det ≠ 0) := by
    intro r f e hZModIdentity_19
    refine ⟨(detEqMatrix 𝒢 (M.submatrix f e) fun i j => (hM _ _).1).2, ?_⟩
    refine (addDistinct hR hr (Nat.le_add_right L (polynomialIdentity_2 a)) (by omega)
      (isRegularDet_2 hR hs hALeL hX (by simp; omega) _ fun i j => hM _ _)).1
  obtain ⟨r, f, e, h1, h2⟩ := valuationStrictBound_5 M
  obtain ⟨r', f', e', h1Impl, h2'⟩ := valuationStrictBound_5 (M.map 𝒢.z.val)
  have hr1 : r ≤ card ν := (rLeRank M f e h1).trans (rank_le_card_width M)
  have hFinrankIdentity_2 : r' ≤ card ν := (rLeRank _ f' e' h1Impl).trans (rank_le_card_width _)
  apply le_antisymm
  · refine h2'.trans (rLeRank M f' e' fun h0 => h1Impl ?_)
    rw [(hkeyImpl r' f' e' hFinrankIdentity_2).1, h0, valueEqZero_2]
  · exact h2.trans (rLeRank _ f e (by rw [(hkeyImpl r f e hr1).1]; exact (hkeyImpl r f e hr1).2 h1))

private theorem isPullbackSpec_2 (hR : CharZeroGermCondition) {a X L : ℕ} (hr : 𝒢.IntermediateFieldValMaskMaskData a X L 2) {μ : Type} [Fintype μ] [DecidableEq μ]
    (M : Matrix μ μ 𝒢.K) (hμ : card μ ≤ a) (hM : ∀ i j, 𝒢.CoeffEvalCondition X L (M i j)) :
    𝒢.CoeffEvalCondition X (L + dimInProof a 2) M.det ∧ (∀ i j, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (M⁻¹ i j)) ∧
      M⁻¹.map 𝒢.z.val = (M.map 𝒢.z.val)⁻¹ := by
  have ⟨hs, hALeL, hX, _⟩ := hr
  have hb := expBound_33 a
  have h4 := polynomialIdentityBound_5 a
  have hdetImpl := isRegularDet_2 hR hs hALeL hX hμ M hM
  have hA : ∀ i j, M i j ∈ 𝒢.z.A := fun i j => (hM i j).1
  have hValuationPolynomial := (detEqMatrix 𝒢 M hA).2
  have hPolynomialIdentityEqBy : ∀ i j, 𝒢.CoeffEvalCondition X (L + 3 * polynomialIdentity_2 a) (M⁻¹ i j) := by
    intro i j
    by_cases hd : M.det = 0
    · rw [nonsing_inv_apply_not_isUnit M (by rw [hd]; exact not_isUnit_zero)]
      exact sizedInProof_2 hR hX (by omega) (coeffConditionIdentity hR hs hALeL hX)
    · rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
      have hi := (addDistinct hR hr (Nat.le_add_right L (polynomialIdentity_2 a)) (by omega) hdetImpl).2
      have hadj : 𝒢.CoeffEvalCondition X (L + polynomialIdentity_2 a + polynomialIdentity_2 a) (M.updateRow j (Pi.single i 1)).det := by
        refine isRegularDet_2 hR hs (by omega) hX hμ _ fun i' j' => ?_
        rw [updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          exacts [matrixEqOne_12 hR hs hALeL hX, coeffConditionIdentity hR hs hALeL hX]
        · exact sizedInProof_2 hR hX (by omega) (hM _ _)
      have := polynomialIdentity_5 hR hs (by omega) hX (sizedInProof_2 hR hX (by omega) hi) hadj
      exact sizedInProof_2 hR hX (by omega) this
  refine ⟨sizedInProof_2 hR hX (by omega) hdetImpl, fun i j => sizedInProof_2 hR hX (by omega) (hPolynomialIdentityEqBy i j), ?_⟩
  by_cases hd : M.det = 0
  · have hDetIdentity_17 : (M.map 𝒢.z.val).det = 0 := by rw [hValuationPolynomial, hd, valueEqZero_2]
    rw [nonsing_inv_apply_not_isUnit M (by rw [hd]; exact not_isUnit_zero),
      nonsing_inv_apply_not_isUnit _ (by rw [hDetIdentity_17]; exact not_isUnit_zero)]
    ext i j
    simp [valueEqZero_2]
  · have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hd
    obtain ⟨M', hM', hExpIdentity_5⟩ := lift 𝒢 M hA
    obtain ⟨N', hN', hNMembership⟩ := lift 𝒢 M⁻¹ fun i j => (hPolynomialIdentityEqBy i j).1
    have hinj : Function.Injective (𝒢.z.A.subtype.mapMatrix : Matrix μ μ 𝒢.z.A →+* Matrix μ μ 𝒢.K) :=
      fun x y h => by ext i j; exact congrFun (congrFun h i) j
    have h1 : M' * N' = 1 := hinj (by
      rw [map_mul, map_one, show 𝒢.z.A.subtype.mapMatrix M' = M from hM'.symm,
        show 𝒢.z.A.subtype.mapMatrix N' = M⁻¹ from hN'.symm]
      exact mul_nonsing_inv M hu)
    symm
    refine inv_eq_right_inv ?_
    rw [hExpIdentity_5, hNMembership, show M'.map 𝒢.z.φ * N'.map 𝒢.z.φ = 𝒢.z.φ.mapMatrix (M' * N') by rw [map_mul]; rfl, h1,
      map_one]

private theorem dEqZero_12 (hR : CharZeroGermCondition) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) : d = 0 := by
  rw [(hR F 𝒢 0 2 0).2.2.1 d]
  simp [h]

omit [CharZero F] in
private theorem sumIdentity_271 (w : Fin 𝒢.s → 𝒢.K) (i : Fin 𝒢.s) : (∑ j, w j • 𝒢.D j) (𝒢.T i) = w i := by
  rw [sumIdentity_9]
  simp [𝒢.dual]

private theorem coeffEqZero_2 (hR : CharZeroGermCondition) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (hvImpl : LinearIndependent 𝒢.K v) (c : κ → 𝒢.K) (hc : ∀ i, ∑ b, c b * v b (𝒢.T i) = 0) : c = 0 := by
  have h0 : ∑ b, c b • v b = 0 := dEqZero_12 hR _ fun i => by rw [sumIdentity_9]; exact hc i
  funext b
  exact Fintype.linearIndependent_iff.1 hvImpl c h0 b

private theorem finrankLeNcard (hR : CharZeroGermCondition) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K)
    (hvImpl : LinearIndependent 𝒢.K v) : card κ ≤ 𝒢.s := by
  let matrixInProof_25 : Derivation ℚ 𝒢.K 𝒢.K →ₗ[𝒢.K] (Fin 𝒢.s → 𝒢.K) :=
    { toFun := fun d i => d (𝒢.T i), map_add' := fun d e => by ext i; simp
      map_smul' := fun c d => by ext i; simp }
  have hL : LinearIndependent 𝒢.K (matrixInProof_25 ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := coeffEqZero_2 hR v hvImpl c fun i => by
      have := congrFun hc i
      simpa [matrixInProof_25, Finset.sum_apply] using this
    exact fun b => congrFun h b
  simpa using hL.fintype_card_le_finrank

private theorem polynomialIdentityIdentity_82 (hR : CharZeroGermCondition) {a X L L₁ : ℕ} (hr : 𝒢.IntermediateFieldValMaskMaskData a X L 2) (hL : L ≤ L₁)
    (hL₁ : L₁ + 2 * polynomialIdentity_2 a + 1 ≤ L + dimInProof a 2) {μ ι : Type} [Fintype ι] (hι : card ι ≤ a) (A : μ → ι → 𝒢.K)
    (b : μ → 𝒢.K) (hA : ∀ m j, 𝒢.CoeffEvalCondition X L₁ (A m j)) (hb : ∀ m, 𝒢.CoeffEvalCondition X L₁ (b m))
    (aevalElim_16 : ∃ c : ι → 𝒢.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → 𝒢.K, (∀ j, 𝒢.CoeffEvalCondition X (L₁ + 2 * polynomialIdentity_2 a + 1) (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  have ⟨hs, hALeL, hX, _⟩ := hr
  obtain ⟨c', hc'⟩ := aevalElim_16
  obtain ⟨r, f, e, hdetImpl, hspanImpl⟩ := matrixNeSubmodule A
  set M : Matrix (Fin r) (Fin r) 𝒢.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' hkkImpl
    by_contra hNeInProof
    exact hdetImpl (Matrix.det_zero_of_column_eq hNeInProof fun i => by simp [M, hkkImpl])
  let c0 : Fin r → 𝒢.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → 𝒢.K := Function.extend e c0 0
  have hsum : ∀ w : ι → 𝒢.K, ∑ j, w j * c j = ∑ k, w (e k) * c0 k := fun w => by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have mulLeAdd : ∀ k, ∑ j, A (f k) j * c j = b (f k) := fun k => by
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hdetImpl]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  have hr' : card (Fin r) ≤ a := (Fintype.card_le_of_injective e he).trans hι
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hvalImpl : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [hvalImpl]
      have hd := isRegularDet_2 hR hs (hALeL.trans hL) hX hr' M fun k₁ k₂ => hA _ _
      have hi := (addDistinct hR hr (by omega) (by omega) hd).2
      have hn := isRegularDet_2 hR hs (hALeL.trans hL) hX hr' (M.updateCol k (b ∘ f)) fun k₁ k₂ => by
        rw [Matrix.updateCol_apply]
        split_ifs
        exacts [hb _, hA _ _]
      have := polynomialIdentity_5 hR hs (by omega) hX hi (sizedInProof_2 hR hX (by omega) hn)
      exact sizedInProof_2 hR hX (by omega) this
    · rw [show c j = 0 by simp [c, Function.extend_apply' _ _ _ hj]]
      exact sizedInProof_2 hR hX (by omega) (coeffConditionIdentity hR hs (hALeL.trans hL) hX)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (hspanImpl m)
    have hlinImpl : ∀ w : ι → 𝒢.K, ∑ j, A m j * w j = ∑ k, l k * ∑ j, A (f k) j * w j := fun w => by
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hlinImpl, ← hc', hlinImpl]
    simp only [mulLeAdd, hc']

private theorem derivationIffSum (hR : CharZeroGermCondition) {a X L : ℕ} (hr : 𝒢.IntermediateFieldValMaskMaskData a X L 2) {κ : Type} [Fintype κ]
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (transcendentalAlgebraMap_9 : 𝒢.LeadInlCarrier X L v) (μ : Type) (A : μ → Fin 𝒢.s → 𝒢.K)
    (hA : ∀ m i, 𝒢.CoeffEvalCondition X L (A m i)) (algebraMapInProof_153 : ∀ m b, ∑ i, A m i * v b (𝒢.T i) = 0) :
    ∃ (n : ℕ) (u : Fin n → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.LeadInlCarrier X (L + dimInProof a 2) (Sum.elim v u) ∧
      ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) ↔
        ∀ m, ∑ i, A m i * d (𝒢.T i) = 0 := by
  classical
  have ⟨hs, hALeL, hX, _⟩ := hr
  have hb := expBound_33 a
  obtain ⟨frameInProof, hsurj, hinj⟩ := xEqZero_33 A
  have hw : ∀ f : frameInProof, ∃ w : Fin 𝒢.s → 𝒢.K, (∀ j, 𝒢.CoeffEvalCondition X (L + polynomialIdentity_2 a + 2 * polynomialIdentity_2 a + 1) (w j)) ∧
      (∀ m, ∑ i, A m i * w i = 0) ∧ ∀ f' : frameInProof, w f' = if f' = f then 1 else 0 := by
    intro f
    have h0 : 𝒢.CoeffEvalCondition X (L + polynomialIdentity_2 a) 0 := coeffConditionIdentity hR hs hALeL hX
    have h1 : 𝒢.CoeffEvalCondition X (L + polynomialIdentity_2 a) 1 := matrixEqOne_12 hR hs hALeL hX
    obtain ⟨x, hx, hxF⟩ := hsurj (fun i => if i = (f : Fin 𝒢.s) then 1 else 0)
    obtain ⟨c, hc, hceq⟩ := polynomialIdentityIdentity_82 hR hr (L₁ := L + polynomialIdentity_2 a) (by omega) (by omega) (μ := μ ⊕ frameInProof)
      (ι := Fin 𝒢.s) (by simpa using hs)
      (Sum.elim A fun f' i => if i = (f' : Fin 𝒢.s) then 1 else 0)
      (Sum.elim 0 fun f' => if f' = f then 1 else 0)
      (by rintro (m | f') j; exacts [sizedInProof_2 hR hX (by omega) (hA m j), by simp only [Sum.elim_inr]; split_ifs <;> assumption])
      (by rintro (m | f'); exacts [h0, by simp only [Sum.elim_inr]; split_ifs <;> assumption])
      ⟨x, by rintro (m | f'); exacts [by simpa using hx m, by simp [hxF _ f'.2]]⟩
    exact ⟨c, hc, fun m => by simpa using hceq (.inl m), fun f' => by simpa using hceq (.inr f')⟩
  choose w hAlgOfSizeEqHsize hWBound withZeroInProof using hw
  let U : frameInProof → Derivation ℚ 𝒢.K 𝒢.K := fun f => ∑ j, w f j • 𝒢.D j
  have hUT : ∀ f i, U f (𝒢.T i) = w f i := fun f => sumIdentity_271 (w f)
  let Q : Submodule 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) :=
    { carrier := {d | ∀ m, ∑ i, A m i * d (𝒢.T i) = 0}
      add_mem' := fun {d e} hd he m => by
        simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hd m, he m, add_zero]
      zero_mem' := fun m => by simp
      smul_mem' := fun c d hd m => by
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (A m _)]
        rw [← Finset.mul_sum, hd m, mul_zero] }
  let t₀ : Set (Derivation ℚ 𝒢.K 𝒢.K) := Set.range v ∪ Set.range U
  have hByIdentity_295 : t₀ ⊆ Q := by
    rintro d (⟨b, rfl⟩ | ⟨f, rfl⟩)
    · exact fun m => algebraMapInProof_153 m b
    · exact fun m => by simp only [hUT]; exact hWBound f m
  have hDimEqBy_3 : ∀ d ∈ t₀, ∀ i, 𝒢.CoeffEvalCondition X (L + dimInProof a 2) (d (𝒢.T i)) := by
    rintro d (⟨b, rfl⟩ | ⟨f, rfl⟩) i
    · exact sizedInProof_2 hR hX (by omega) (transcendentalAlgebraMap_9.2 b i)
    · rw [hUT]
      exact sizedInProof_2 hR hX (by omega) (hAlgOfSizeEqHsize f i)
  have hInjectiveIdentity_5 : Function.Injective v := transcendentalAlgebraMap_9.1.injective
  obtain ⟨B, hBt, hsB, htBImpl, hB⟩ := exists_linearIndepOn_id_extension
    ((linearIndepOn_id_range_iff hInjectiveIdentity_5).2 transcendentalAlgebraMap_9.1) (Set.subset_union_left : Set.range v ⊆ t₀)
  have hfin : (B \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range U)).subset (Set.sdiff_subset.trans hBt)
  let e := hfin.toFinset.equivFin.symm
  let u : Fin hfin.toFinset.card → Derivation ℚ 𝒢.K 𝒢.K := fun k => (e k : Derivation ℚ 𝒢.K 𝒢.K)
  have hu : ∀ k, u k ∈ B \ Set.range v := fun k => hfin.mem_toFinset.1 (e k).2
  have hInjectiveIdentity_31 : Function.Injective u := fun k l h => e.injective (Subtype.ext h)
  have hrange : Set.range (Sum.elim v u) = B := by
    rw [Set.Sum.elim_range]
    have : Set.range u = B \ Set.range v := by
      ext d
      exact ⟨fun ⟨k, hk⟩ => hk ▸ hu k, fun hd => ⟨e.symm ⟨d, hfin.mem_toFinset.2 hd⟩, by simp [u]⟩⟩
    rw [this, Set.union_sdiff_cancel hsB]
  have hinjImpl : Function.Injective (Sum.elim v u) :=
    hInjectiveIdentity_5.sumElim hInjectiveIdentity_31 (fun b k h => (hu k).2 ⟨b, h⟩)
  have hli : LinearIndependent 𝒢.K (Sum.elim v u) :=
    (linearIndepOn_id_range_iff hinjImpl).1 (by rw [hrange]; exact hB)
  have hspanImpl : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = Submodule.span 𝒢.K t₀ := by
    rw [hrange]
    exact le_antisymm (Submodule.span_mono hBt) (Submodule.span_le.2 htBImpl)
  have hmem : ∀ b, Sum.elim v u b ∈ t₀ := fun b => hBt (hrange.subset (Set.mem_range_self b))
  refine ⟨_, u, ⟨hli, fun b i => hDimEqBy_3 _ (hmem b) i⟩, fun d => ?_⟩
  rw [hspanImpl]
  refine ⟨fun hd => Submodule.span_le.2 hByIdentity_295 hd, fun hd => ?_⟩
  · have hexpImpl : d = ∑ f : frameInProof, d (𝒢.T f) • U f := by
      rw [← sub_eq_zero]
      have hy := hinj (fun i => (d - ∑ f : frameInProof, d (𝒢.T f) • U f) (𝒢.T i)) (fun m => ?_) (fun f hf => ?_)
      · exact dEqZero_12 hR _ fun i => congrFun hy i
      · simp only [Derivation.sub_apply, sumIdentity_9, hUT, mul_sub, Finset.sum_sub_distrib, hd m,
          zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum, mul_left_comm (A m _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hWBound _ m, mul_zero, Finset.sum_const_zero]
      · have h := fun f' : frameInProof => withZeroInProof f' ⟨f, hf⟩
        simp only at h
        simp [hUT, h]
    rw [hexpImpl]
    exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩))

end Germ

theorem expBoundGerm : DualConditionCondition_7 := by
  intro hR F _ _ 𝒢 a X L hr
  have ⟨hs, hALeL, hX, _⟩ := hr
  have hb := expBound_33 a
  refine ⟨fun μ ν _ _ M hν hM => Germ.rankIdentity_3 hR hr M hν hM,
    fun μ _ _ M hμ hM => Germ.isPullbackSpec_2 hR hr M hμ hM, fun κ _ v hvImpl => ?_⟩
  have hκ := Germ.finrankLeNcard hR v hvImpl.1
  refine ⟨hκ, fun c hc b => ?_, fun μ A hA algebraMapInProof_153 => Germ.derivationIffSum hR hr v hvImpl μ A hA algebraMapInProof_153⟩
  obtain ⟨c', hc', heq⟩ := Germ.polynomialIdentityIdentity_82 hR hr le_rfl (by omega) (μ := Fin 𝒢.s) (ι := κ) (hκ.trans hs)
    (fun i b => v b (𝒢.T i)) (fun i => (∑ b, c b • v b) (𝒢.T i)) (fun i b => hvImpl.2 b i) hc
    ⟨c, fun i => by rw [sumIdentity_9]; simp only [mul_comm]⟩
  have h : c - c' = 0 := Germ.coeffEqZero_2 hR v hvImpl.1 _ fun i => by
    have h := heq i
    rw [sumIdentity_9] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h]
    simp only [mul_comm]
  rw [sub_eq_zero.1 h]
  exact Germ.sizedInProof_2 hR hX (by omega) (hc' b)

end Arithmetic.V.SharpForm
