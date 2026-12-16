module
public import P.DiophantineApplications.BoundedHeightCurvePoints.EvalEvalLineCount

@[expose] public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves
open NumberField Height Real Module MvPolynomial IsDedekindDomain Arithmetic.SuperellipticCurves Arithmetic.IsDedekindDomainHeightOneSpectrumTheory Arithmetic.V.EffectiveForm
  Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.EncardCoprimeTwoLeftTheory

namespace NumberFieldInfinitePlaceCondition_23

abbrev UniqueAlgEquivCarrier (k n : ℕ) : Type := (Fin (k + 2) × Fin (k + 2)) ⊕ Fin (k + 2) ⊕ Fin n

def evalIdentity_9 (k n : ℕ) (a : Fin (k + 2)) : MvPolynomial (UniqueAlgEquivCarrier k n ⊕ Unit ⊕ Fin (k + 2)) ℤ :=
  X (.inr (.inr a)) - X (.inr (.inl ())) - X (.inl (.inr (.inl a)))

variable {L : Type} [Field L] {k n : ℕ}

def aevalEqZero_4 (ρ : Fin (k + 1) → L) (z : Fin n → L) (x₀ : L) : UniqueAlgEquivCarrier k n → L :=
  Sum.elim (fun p => aevalIdentity_13 ρ p.1 - aevalIdentity_13 ρ p.2) (Sum.elim (fun a => x₀ - aevalIdentity_13 ρ a) z)

def valuationIdentity_4 (ρ : Fin (k + 1) → L) (x₀ x : L) : Unit ⊕ Fin (k + 2) → L :=
  Sum.elim (fun _ => x - x₀) (fun a => x - aevalIdentity_13 ρ a)

def tangentImpl (L : Type) [Field L] (k : ℕ) : Unit → Unit ⊕ Fin (k + 2) → L := fun _ _ => 1

theorem matrixIdentity_196 (y : Unit ⊕ Fin (k + 2) → L) (I : Unit → Unit ⊕ Fin (k + 2)) :
    matrixDet_3 y (tangentImpl L k) I = (y (I ()))⁻¹ := by
  rw [matrixDet_3, Matrix.det_unique]
  simp [tangentImpl]

theorem boundedDegreeEvalIdentity {g : ℕ} (hg : 4 ≤ g) (a : Fin (k + 2)) : Bounded g (evalIdentity_9 k n a) := by
  constructor
  · have h1 := totalDegree_sub (X (.inr (.inr a)) - X (.inr (.inl ())) : MvPolynomial (UniqueAlgEquivCarrier k n ⊕ Unit ⊕ Fin (k + 2)) ℤ)
      (X (.inl (.inr (.inl a))))
    have h2 := totalDegree_sub (X (.inr (.inr a)) : MvPolynomial (UniqueAlgEquivCarrier k n ⊕ Unit ⊕ Fin (k + 2)) ℤ) (X (.inr (.inl ())))
    simp only [totalDegree_X] at h1 h2
    unfold evalIdentity_9
    omega
  · have hs : (evalIdentity_9 k n a).support ⊆ {Finsupp.single (.inr (.inr a)) 1, Finsupp.single (.inr (.inl ())) 1,
        Finsupp.single (.inl (.inr (.inl a))) 1} := by
      intro m hm
      have h := support_sub _ _ _ hm
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp (support_sub _ _ _ h) with h | h <;> simp_all [support_X]
      · simp_all [support_X]
    have hc : ∀ m, ((evalIdentity_9 k n a).coeff m).natAbs ≤ 3 := by
      intro m
      simp only [evalIdentity_9, coeff_sub, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (evalIdentity_9 k n a).support, ((evalIdentity_9 k n a).coeff m).natAbs
        ≤ ∑ m ∈ ({Finsupp.single (.inr (.inr a)) 1, Finsupp.single (.inr (.inl ())) 1,
          Finsupp.single (.inl (.inr (.inl a))) 1} : Finset _), ((evalIdentity_9 k n a).coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hs
      _ ≤ 3 * 3 := by
          refine (Finset.sum_le_card_nsmul _ _ 3 fun m _ => hc m).trans ?_
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right 3 Finset.card_le_three
      _ ≤ 2 ^ g := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hg)

theorem inlEqRange (ρ : Fin (k + 1) → L) (z : Fin n → L) (x₀ x : L) :
    EndCondition (evalIdentity_9 k n) (aevalEqZero_4 ρ z x₀) (valuationIdentity_4 ρ x₀ x) (tangentImpl L k) := by
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · simp [evalIdentity_9, aevalEqZero_4, valuationIdentity_4]
  · have : (Matrix.of fun i j => aeval (Sum.elim (aevalEqZero_4 ρ z x₀) (valuationIdentity_4 ρ x₀ x))
        (pderiv (.inr (.inr j)) (evalIdentity_9 k n i))) = 1 := by
      ext i j
      simp [evalIdentity_9, pderiv_X, Pi.single_apply, Matrix.one_apply]
    rw [this, Matrix.det_one]
    exact one_ne_zero
  · simp [tangentImpl]
  · simp [tangentImpl, evalIdentity_9, pderiv_X, Pi.single_apply]


theorem uniqueAlgEquivLeTotalDegree_2 (H : MvPolynomial Unit L) : (uniqueAlgEquiv L Unit H).natDegree ≤ H.totalDegree := by
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [uniqueAlgEquiv_monomial]
  exact (Polynomial.natDegree_monomial_le _).trans
    ((monomial_le_degreeOf () hd).trans (degreeOf_le_totalDegree H ()))

theorem valuationIdentityGt_5 (ρ : Fin (k + 1) → L) (x₀ : L) (X : Finset L) (N : ℕ) (hN : N < X.card) :
    OverValuationCondition_2 N ((fun x => (valuationIdentity_4 ρ x₀ x, tangentImpl L k)) '' (X : Set L)) := by
  classical
  intro H hH hdegImpl
  by_contra hallImpl
  push Not at hallImpl
  set P := uniqueAlgEquiv L Unit H with hPdef
  have hP : P ≠ 0 := (map_ne_zero_iff _ (uniqueAlgEquiv L Unit).injective).mpr hH
  have oneLeExpExp : ∀ x ∈ X, P.IsRoot (x - x₀) := by
    intro x hx
    have h0 := hallImpl _ ⟨x, hx, rfl⟩
    have e := eval₂_const_uniqueAlgEquiv (f := H) (φ := RingHom.id L) (a := x - x₀)
    simp only [Polynomial.IsRoot, Polynomial.eval]
    rw [e]
    simpa [valuationIdentity_4] using h0
  have hsub : X.image (· - x₀) ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (oneLeExpExp x hx))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (sub_left_injective)] at h1
  have h2 := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  have h3 : P.natDegree ≤ H.totalDegree := uniqueAlgEquivLeTotalDegree_2 H
  omega

theorem logHeightLeJ {ρ : Fin (k + 1) → L} {J : ℝ} [NumberField L] (hJImpl : 0 ≤ J)
    (hρ : ∀ j, logHeight₁ (ρ j) ≤ J) (a : Fin (k + 2)) : logHeight₁ (aevalIdentity_13 ρ a) ≤ J := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simpa [aevalIdentity_13] using hJImpl
  · simpa [aevalIdentity_13] using hρ j

theorem logHeightLeAdd_3 [NumberField L] {J : ℝ} (hdegImpl : finrank ℚ L ≤ n) (hJImpl : 1 ≤ J) {u v : L}
    (hu : logHeight₁ u ≤ J) (hvImpl : logHeight₁ v ≤ J) : logHeight₁ (u - v) ≤ (n + 2) * J := by
  have h := logHeight₁_sub_le u v
  rw [totalWeight_eq_finrank] at h
  have differentiableOnEqExp : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h2 : (finrank ℚ L : ℝ) * Real.log 2 ≤ n * J :=
    mul_le_mul (by exact_mod_cast hdegImpl) (differentiableOnEqExp.trans hJImpl) (Real.log_nonneg (by norm_num)) (by positivity)
  nlinarith

theorem finitePlaceIff_3 [NumberField L] (w : FinitePlace L) {y : L} (hy : y ≠ 0) :
    w y = 1 ↔ vAdd (FinitePlace.maximalIdeal w) y = 0 := by
  have hvalImpl : (FinitePlace.maximalIdeal w).valuation L y ≠ 0 := by simpa using hy
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_eq_one,
    WithZeroMulInt.toNNReal_eq_one_iff _ _ (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _))]
  constructor
  · intro h
    simp only [vAdd, h, WithZero.log_one, neg_zero]
  · intro h
    have h' : WithZero.log ((FinitePlace.maximalIdeal w).valuation L y) = 0 := by simpa [vAdd] using h
    rw [← WithZero.exp_log hvalImpl, h', WithZero.exp_zero]

theorem sumLeAdd_14 [NumberField L] {A E : ℝ} {F : FinitePlace L → ℝ} {c : FinitePlace L → Prop}
    {dec : DecidablePred c} (h : A + ∑ᶠ w, (F w - if c w then Arithmetic.V.PairForm.normFinrank w else 0) ≤ E)
    (S : Set (HeightOneSpectrum (𝓞 L))) {U : Set (FinitePlace L)} (hU : U.Finite) (hF : ∀ w, F w ≠ 0 → w ∈ U)
    (hc : ∀ w, c w → w ∈ U ∧ FinitePlace.maximalIdeal w ∈ S)
    (hS : ∀ w, FinitePlace.maximalIdeal w ∈ S → w ∈ U) : A + ∑ᶠ w, F w ≤ normFinrank_2 S + E := by
  have hG : ∀ w, (if c w then Arithmetic.V.PairForm.normFinrank w else 0) ≠ 0 → w ∈ U := by
    intro w hw
    by_cases algebraMapInProof_149 : c w
    · exact (hc w algebraMapInProof_149).1
    · simp [algebraMapInProof_149] at hw
  rw [finsum_sub_distrib (hU.subset hF) (hU.subset hG)] at h
  have hI : ∀ w : FinitePlace L, (if c w then Arithmetic.V.PairForm.normFinrank w else 0) ≤
      S.indicator normFinrank (FinitePlace.equivHeightOneSpectrum w) := by
    intro w
    by_cases algebraMapInProof_149 : c w
    · simp only [algebraMapInProof_149, ↓reduceIte, FinitePlace.equivHeightOneSpectrum_apply, Set.indicator_of_mem (hc w algebraMapInProof_149).2]
      rfl
    · simp only [algebraMapInProof_149, ↓reduceIte]
      exact Set.indicator_nonneg (fun v _ => Real.log_natCast_nonneg _) _
  have hle : ∑ᶠ w, (if c w then Arithmetic.V.PairForm.normFinrank w else 0) ≤ normFinrank_2 S := by
    calc _ ≤ ∑ᶠ w, S.indicator normFinrank (FinitePlace.equivHeightOneSpectrum w) :=
          finsum_le_finsum (hU.subset hG) (hU.subset fun w hw => hS w (Set.mem_of_indicator_ne_zero hw)) hI
      _ = ∑ᶠ v, S.indicator normFinrank v := finsum_comp_equiv _
      _ = normFinrank_2 S := (finsum_mem_def _ _).symm
  linarith

end NumberFieldInfinitePlaceCondition_23

open NumberFieldInfinitePlaceCondition_23 in
theorem hcardCard_10 (valuationDistinct_8 : NumberFieldInfinitePlaceCondition_20) (G : ℕ → ℕ) (fibre : CorollariesCondition_5 G) : NumberFieldInfinitePlaceCondition_23 G := by
  intro k n g J θ L _ _ ρ z w₀ x₀ X hknImpl hL hg hJImpl hθ hOneLeExp hρ relsInProof houseInProof_9 hRepNonzero hx₀ hX hcard
  classical
  have hUnivEqLeTrans : Fintype.card (UniqueAlgEquivCarrier k n ⊕ Unit ⊕ Fin (k + 2)) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨p, hpT, hp⟩ := fibre g (UniqueAlgEquivCarrier k n) Unit (Fin (k + 2)) (evalIdentity_9 k n) hUnivEqLeTrans
    (fun a => boundedDegreeEvalIdentity (by nlinarith) a) L (hL.1.trans (by nlinarith)) (aevalEqZero_4 ρ z x₀)
    ((fun x => (valuationIdentity_4 ρ x₀ x, tangentImpl L k)) '' (X : Set L)) (by rintro _ ⟨x, -, rfl⟩; exact inlEqRange ρ z x₀ x)
    (valuationIdentityGt_5 ρ x₀ X _ hcard)
  obtain ⟨x, hAddLeX, rfl⟩ := hpT
  refine ⟨x, hAddLeX, ?_⟩
  obtain ⟨hxr, hxx₀, hxh, hcell⟩ := hX x hAddLeX
  have hNeInProof : ∀ a, x - aevalIdentity_13 ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hxr a (Finset.mem_univ a)
  have hneInProof : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
  obtain ⟨reprInProof, bL, hH⟩ := valuationDistinct_8 L (k + 1) (fun a => (x - aevalIdentity_13 ρ a)⁻¹) (fun a => inv_ne_zero (hNeInProof a))
  let a' : InfinitePlace L → Unit → Unit ⊕ Fin (k + 2) :=
    fun w => if w = w₀ then fun _ => .inl () else fun _ => .inr (reprInProof w)
  let b' : FinitePlace L → Unit → Unit ⊕ Fin (k + 2) := fun w _ => .inr (bL w)
  have ha' : ∀ w, matrixDet_3 (valuationIdentity_4 ρ x₀ x) (tangentImpl L k) (a' w) ≠ 0 := by
    intro w
    rw [matrixIdentity_196]
    simp only [a']
    split_ifs <;> simp [valuationIdentity_4, hneInProof, hNeInProof]
  have hb' : ∀ w, matrixDet_3 (valuationIdentity_4 ρ x₀ x) (tangentImpl L k) (b' w) ≠ 0 := by
    intro w
    rw [matrixIdentity_196]
    simp [b', valuationIdentity_4, hNeInProof]
  have key := hp a' b' ha' hb'
  simp only [matrixIdentity_196, b', valuationIdentity_4, Sum.elim_inr] at key
  have hinf : ∑ w : InfinitePlace L, (w.mult : ℝ) * log (w (x - aevalIdentity_13 ρ (reprInProof w))⁻¹) - log θ ≤
      ∑ w : InfinitePlace L, (w.mult : ℝ) *
        log (w (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - aevalIdentity_13 ρ a) (a' w ()))⁻¹) := by
    have htermImpl : ∀ w : InfinitePlace L, (w.mult : ℝ) * log (w (x - aevalIdentity_13 ρ (reprInProof w))⁻¹) +
        (if w = w₀ then -log θ else 0) ≤
        (w.mult : ℝ) * log (w (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - aevalIdentity_13 ρ a) (a' w ()))⁻¹) := by
      intro w
      by_cases hw : w = w₀
      · have hA : 0 < w (x - x₀) := w.pos_iff.mpr hneInProof
        have hB : 0 < w (x - aevalIdentity_13 ρ (reprInProof w)) := w.pos_iff.mpr (hNeInProof _)
        have hl : log (w (x - x₀)) ≤ log θ + log (w (x - aevalIdentity_13 ρ (reprInProof w))) := by
          rw [← Real.log_mul hθ.ne' hB.ne']
          exact Real.log_le_log hA (hw ▸ hcell _)
        have hm : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
        have hlt : log θ ≤ 0 := Real.log_nonpos hθ.le hOneLeExp
        simp only [a', hw, ite_true, Sum.elim_inl, map_inv₀, Real.log_inv]
        rw [← hw]
        nlinarith
      · simp [a', hw]
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => htermImpl w
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ w₀] at hsum
    simpa [sub_eq_add_neg] using hsum
  set U : Set (FinitePlace L) := ⋃ a, Function.mulSupport fun w : FinitePlace L => w (x - aevalIdentity_13 ρ a) with hUdef
  have hU : U.Finite := Set.finite_iUnion fun a => FinitePlace.hasFiniteMulSupport (hNeInProof a)
  have hmemU : ∀ w (a : Fin (k + 2)), w (x - aevalIdentity_13 ρ a) ≠ 1 → w ∈ U := fun w a h =>
    Set.mem_iUnion.mpr ⟨a, Function.mem_mulSupport.mpr h⟩
  have hfin := sumLeAdd_14 key (heightOneSpectrum_9 ρ x \ (heightOneSpectrum_7 ρ ∪ heightOneSpectrum_9 ρ x₀ ∪ heightOneSpectrum_13 z)) hU ?_ ?_ ?_
  rotate_left
  · intro w hw
    refine hmemU w (bL w) fun h1 => hw ?_
    rw [map_inv₀, h1, inv_one, Real.log_one]
  · rintro w ⟨hcoefImpl, -, hs⟩
    refine ⟨hmemU w _ hs, ⟨bL w, fun h0 => hs ((finitePlaceIff_3 w (hNeInProof _)).mpr h0)⟩, ?_⟩
    simp only [Set.mem_union, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨a, b, hab, hordImpl⟩
      have hnz : aevalIdentity_13 ρ a - aevalIdentity_13 ρ b ≠ 0 := sub_ne_zero.mpr (hρ.2.ne hab)
      exact hordImpl ((finitePlaceIff_3 w hnz).mp (hcoefImpl (.inl (a, b)) hnz))
    · rintro ⟨a, hordImpl⟩
      have hnz : x₀ - aevalIdentity_13 ρ a ≠ 0 := Finset.prod_ne_zero_iff.mp hx₀ a (Finset.mem_univ a)
      exact hordImpl ((finitePlaceIff_3 w hnz).mp (hcoefImpl (.inr (.inl a)) hnz))
    · rintro ⟨j, hordImpl⟩
      by_cases hz : z j = 0
      · exact hordImpl (by simp [hz, vAdd])
      · exact hordImpl ((finitePlaceIff_3 w hz).mp (hcoefImpl (.inr (.inr j)) hz))
  · rintro w ⟨⟨a, hordImpl⟩, -⟩
    exact hmemU w a fun h1 => hordImpl ((finitePlaceIff_3 w (hNeInProof a)).mp h1)
  have hr := logHeightLeJ (by linarith) relsInProof
  have hcf : ∀ j, logHeight₁ (aevalEqZero_4 ρ z x₀ j) ≤ (n + 2) * J := by
    rintro (⟨a, b⟩ | a | j)
    · exact logHeightLeAdd_3 hL.1 hJImpl (hr a) (hr b)
    · exact logHeightLeAdd_3 hL.1 hJImpl hRepNonzero (hr a)
    · have := houseInProof_9 j
      simp only [aevalEqZero_4, Sum.elim_inr]
      nlinarith
  have hq : ∀ l, logHeight₁ (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - aevalIdentity_13 ρ a) l) ≤ (n + 2) * J := by
    rintro (_ | a)
    · exact logHeightLeAdd_3 hL.1 hJImpl hxh hRepNonzero
    · exact logHeightLeAdd_3 hL.1 hJImpl hxh (hr a)
  have hs1 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j (_ : j ∈ Finset.univ) => hcf j
  have hs2Impl := Finset.sum_le_card_nsmul Finset.univ _ _ fun l (_ : l ∈ Finset.univ) => hq l
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    nsmul_eq_mul] at hs1 hs2Impl
  push_cast at hs1 hs2Impl
  have hSupportHouseEqBy_2 : (k : ℝ) ≤ n := by exact_mod_cast hknImpl
  have hcnt : ((k + 2) * (k + 2) + (k + 2 + n) + (1 + (k + 2)) : ℝ) ≤ (n + 4) ^ 2 := by nlinarith
  have realInProof_56 : (0 : ℝ) ≤ (n + 2) * J := by positivity
  set S1 := ∑ j, logHeight₁ (aevalEqZero_4 ρ z x₀ j) with hS1
  set S2Impl := ∑ l, logHeight₁ (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - aevalIdentity_13 ρ a) l) with hS2
  have hsum : S1 + S2Impl ≤ (n + 4) ^ 2 * ((n + 2) * J) := by
    have := mul_le_mul_of_nonneg_right hcnt realInProof_56
    nlinarith
  have hA : S1 + S2Impl + log |(discr L : ℝ)| ≤ (n + 4) ^ 3 * J := by
    have h2 : (1 : ℝ) ≤ 2 * (n + 4) ^ 2 := by nlinarith
    nlinarith [hL.2]
  have hg0 : (0 : ℝ) < g := by
    have : 0 < g := lt_of_lt_of_le (by positivity) hg
    exact_mod_cast this
  have hE : 1 / ((g : ℝ) + 1) * (S1 + S2Impl) + log |(discr L : ℝ)| / ((g : ℝ) + 1) ≤ (n + 4) ^ 3 * J / g := by
    have e1 : 1 / ((g : ℝ) + 1) * (S1 + S2Impl) + log |(discr L : ℝ)| / ((g : ℝ) + 1) =
        (S1 + S2Impl + log |(discr L : ℝ)|) / ((g : ℝ) + 1) := by ring
    have hN : (0 : ℝ) ≤ (n + 4) ^ 3 * J := mul_nonneg (by positivity) (by linarith)
    rw [e1]
    calc (S1 + S2Impl + log |(discr L : ℝ)|) / ((g : ℝ) + 1) ≤ (n + 4) ^ 3 * J / ((g : ℝ) + 1) := by gcongr
      _ ≤ (n + 4) ^ 3 * J / g := div_le_div_of_nonneg_left hN hg0 (by linarith)
  have hc : logHeightAevalIdentity ρ x = logHeight fun a => (x - aevalIdentity_13 ρ a)⁻¹ := rfl
  rw [hc, hH]
  linarith
end Corollaries.IntegralPointsOnCurves
