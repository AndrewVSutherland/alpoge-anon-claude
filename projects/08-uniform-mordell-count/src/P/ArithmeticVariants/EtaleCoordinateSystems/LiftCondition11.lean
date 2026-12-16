module
public import P.ArithmeticVariants.EtaleCoordinateSystems.Subst
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.ArithmeticVariants.EtaleCoordinateSystems.DisjSumUniv
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition
open AbcStatement NumberField MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

namespace LiftCondition_64

theorem mvPolynomialIdentity_9 {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]
    (D : Derivation R A A) (v : σ → A) (P : MvPolynomial σ R) :
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ o, aeval v p * aeval v (pderiv o (X i : MvPolynomial σ R)) * D (v o) =
        aeval v p * D (v i) := by
      rw [Finset.sum_eq_single i (fun o _ h => by rw [pderiv_X_of_ne (R := R) (Ne.symm h)]; simp) (by simp),
        pderiv_X_self, map_one, mul_one]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp_rw [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [hX, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun o _ => by ring

theorem aevalIdentity_124 {R ι σ : Type} [CommRing R] [Algebra R ℚ] [Fintype ι] [Fintype σ]
    (φ : σ → MvPolynomial ι ℚ) (P : MvPolynomial σ R) (x v : ι → ℚ) :
    ∑ l, v l * aeval x (pderiv l (aeval φ P)) =
      ∑ o, aeval x (aeval φ (pderiv o P)) * ∑ l, v l * aeval x (pderiv l (φ o)) := by
  have h : ∀ l, pderiv l (aeval φ P) = ∑ o, aeval φ (pderiv o P) * pderiv l (φ o) := fun l =>
    mvPolynomialIdentity_9 ((pderiv l : Derivation ℚ (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)).restrictScalars R) φ P
  simp_rw [h, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun l _ => by ring

theorem aevalIdentity_152 {ι : Type} [Fintype ι] [DecidableEq ι] (x v : ι → ℚ) (i : ι) :
    ∑ l, v l * aeval x (pderiv l (X i : MvPolynomial ι ℚ)) = v i := by
  rw [Finset.sum_eq_single i (fun l _ h => by rw [pderiv_X_of_ne (Ne.symm h)]; simp) (by simp)]
  simp

theorem fEqAlgebraMap {σ F : Type} [Field F] [CharZero F] {p : MvPolynomial σ F}
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  refine totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_eq_zero_iff σ p).mpr fun m hm i => ?_)
  by_contra hi
  have h1 : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
  have h0 : (0 : MvPolynomial σ F).coeff (m - Finsupp.single i 1) = 0 := by simp
  rw [h i, h0, h1] at this
  have hpos : (((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : F) + 1 ≠ 0 := by
    exact Nat.cast_add_one_ne_zero _
  exact mul_ne_zero (mem_support_iff.mp hm) hpos this.symm

theorem mvPolynomialLtTotalDegree {σ F : Type} [Field F] {i : σ} {p : MvPolynomial σ F} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := fun m hm => by
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
  obtain ⟨m, hm⟩ : (pderiv i p).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)
  have hle : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  have := key m hm
  omega

theorem evalIdentity_306 {ι F : Type} [Field F] [CharZero F] (p : ι → F) :
    ∀ (n : ℕ) (H : MvPolynomial ι F), H.totalDegree ≤ n → H ≠ 0 → eval p H = 0 →
      ∃ ℓ : List ι, ℓ.length ≤ n ∧ eval p (ℓ.foldr (fun i P => pderiv i P) H) = 0 ∧
        ∃ j, eval p (pderiv j (ℓ.foldr (fun i P => pderiv i P) H)) ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro H hd hH hp
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)
    rw [hc, eval_C] at hp
    exact absurd (by rw [hc, hp, map_zero]) hH
  | succ n ih =>
    intro H hd hH hp
    by_cases hj : ∃ j, eval p (pderiv j H) ≠ 0
    · exact ⟨[], by simp, by simpa using hp, by simpa using hj⟩
    push Not at hj
    obtain ⟨j, hj'⟩ : ∃ j, pderiv j H ≠ 0 := by
      by_contra hc
      push Not at hc
      have hC := fEqAlgebraMap hc
      rw [hC, eval_C] at hp
      exact hH (by rw [hC, hp, map_zero])
    obtain ⟨ℓ, hl, h0, k, hk⟩ := ih (pderiv j H) (by have := mvPolynomialLtTotalDegree hj'; omega) hj' (hj j)
    refine ⟨ℓ ++ [j], by simp; omega, ?_, k, ?_⟩
    · simpa [List.foldr_append] using h0
    · simpa [List.foldr_append] using hk

variable {K F : Type} [Field K] [Field F]

theorem evalIdentity_13 (z : PointImpl K F) (a : z.A) : z.val a = z.φ a := by
  simp [PointImpl.val]

theorem mvPolynomialIdentity_16 (z : PointImpl K F) {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (z.val ∘ w) P := by
  let w' : σ → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w P = ((aeval w' P : z.A) : K) :=
    (MvPolynomial.comp_aeval_apply w' (z.A.subtype.toIntAlgHom) P).symm
  refine ⟨h1 ▸ (aeval w' P).2, ?_⟩
  rw [h1, evalIdentity_13]
  have h2 := MvPolynomial.comp_aeval_apply w' (z.φ.toIntAlgHom) P
  simp only [RingHom.toIntAlgHom_apply] at h2
  have h3 : (fun i => z.φ (w' i)) = z.val ∘ w := funext fun i => (evalIdentity_13 z (w' i)).symm
  rw [h2, h3]

theorem sumIdentity_42 (z : PointImpl K F) {σ : Type} [Fintype σ] (a b : σ → K) (ha : ∀ o, a o ∈ z.A)
    (hb : ∀ o, b o ∈ z.A) : z.val (∑ o, a o * b o) = ∑ o, z.val (a o) * z.val (b o) := by
  have : ∑ o, a o * b o = ((∑ o, (⟨a o, ha o⟩ : z.A) * ⟨b o, hb o⟩ : z.A) : K) := by simp
  rw [this, evalIdentity_13, map_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [map_mul, ← evalIdentity_13, ← evalIdentity_13]

theorem valuationEqOne (z : PointImpl K F) : z.val 1 = 1 := by
  rw [show (1 : K) = ((1 : z.A) : K) from rfl, evalIdentity_13, map_one]

theorem valueEqZero_2 (z : PointImpl K F) : z.val 0 = 0 := by
  rw [show (0 : K) = ((0 : z.A) : K) from rfl, evalIdentity_13, map_zero]

theorem detEqMatrix (z : PointImpl K F) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, M i j ∈ z.A) : z.val M.det = (Matrix.of fun i j => z.val (M i j)).det := by
  let M' : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]
    rfl
  rw [h1, evalIdentity_13, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M']
  exact (evalIdentity_13 z _).symm


theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem valueEqZero_19 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

theorem nonemptyIffNeEmptySupportEqEmpty {σ τ F : Type} [Field F] [NumberField F] {e : ℕ} {R : ℝ} (f : σ → τ)
    (hf : Function.Injective f) (v : τ → F) (h : MvPolynomialAevalCondition_2 e R (v ∘ f)) : MvPolynomialAevalCondition_2 e R v := by
  classical
  obtain ⟨H, hH, hd, hc, logHeightLeFinrank⟩ := h
  have hR : 0 ≤ R := by
    obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hH)
    exact (valueNonneg_2 _).trans (hc α)
  refine ⟨rename f H, fun h0 => hH (rename_injective f hf (by rw [h0, map_zero])),
    (totalDegree_rename_le f H).trans hd, fun m => ?_, by rw [eval_rename]; exact logHeightLeFinrank⟩
  by_cases hm : ∃ α, Finsupp.mapDomain f α = m
  · obtain ⟨α, rfl⟩ := hm
    rw [coeff_rename_mapDomain f hf]
    exact hc α
  · push Not at hm
    rw [coeff_rename_eq_zero f H m fun α hα => absurd hα (hm α), valueEqZero_19]
    exact hR

theorem algOfSize {τ A : Type} [CommRing A] {y : τ → A} {x : A} {a b : ℕ} (hx : AlgOfSize a y x)
    (hab : a ≤ b) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, MvPolynomialBoundedDegreeCondition.boundedDegree hab hb, he⟩

theorem algOfSize_19 {τ A : Type} [CommRing A] (y : τ → A) (n : ℤ) (hn : n.natAbs ≤ 2) :
    AlgOfSize 2 y (n : A) := by
  refine ⟨X none - C n, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => n + 1) h
    simp at this
  · rw [sub_eq_add_neg]
    exact MvPolynomialBoundedDegreeCondition.boundedDegree_6 (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial none)
      (MvPolynomialBoundedDegreeCondition.boundedDegree_5 (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (by simpa using hn)))

theorem algOfSize_3 {τ A : Type} [CommRing A] (y : τ → A) (i : τ) : AlgOfSize 2 y (y i) := by
  refine ⟨X none - X (some i), fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
    simp at this
  · rw [sub_eq_add_neg]
    exact MvPolynomialBoundedDegreeCondition.boundedDegree_6 (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial none)
      (MvPolynomialBoundedDegreeCondition.boundedDegree_5 (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial (some i)))

theorem linearIndependentGt_27 (finrankInProof_22 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) (pderivInProof_12 : UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition.CharZeroIntermediateFieldCondition_6)
    (X : FieldCharZeroCharZeroContractionData) {b : ℕ} (t : Fin b → X.K) (ht : AlgebraicIndependent X.κ t) :
    LinearIndependent X.K (fun k l => X.D l (t k)) := by
  classical
  obtain ⟨S, hS, hB⟩ := exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
  obtain ⟨D', hD'⟩ := finrankInProof_22 X.K X.κ S Subtype.val hB
  have hexpImpl := pderivInProof_12 X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  have hinj := ht.injective
  rw [Fintype.linearIndependent_iff]
  intro a ha k
  have hl : ∀ l, ∑ k', a k' * X.D l (t k') = 0 := fun l => by
    simpa using congrFun ha l
  set E := D' ⟨t k, hS ⟨k, rfl⟩⟩
  have hE : ∀ k', E (t k') = ∑ j, E (X.T j) * X.D j (t k') := fun k' => by
    conv_lhs => rw [hexpImpl E fun x hx => hD'.1 _ x hx]
    simp
  have hδ : ∀ k', E (t k') = if k = k' then 1 else 0 := fun k' => by
    have := hD'.2 ⟨t k, hS ⟨k, rfl⟩⟩ ⟨t k', hS ⟨k', rfl⟩⟩
    simp only at this
    rw [this]
    congr 1
    exact propext ⟨fun h => hinj (Subtype.ext_iff.1 h), fun h => by rw [h]⟩
  calc a k = ∑ k', a k' * E (t k') := by simp [hδ]
    _ = ∑ j, E (X.T j) * ∑ k', a k' * X.D j (t k') := by
        simp_rw [hE, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [hl]

theorem valuationStrictBound_5 {K : Type} [Field K] {s b : ℕ} (c : Fin b → Fin s → K) (hc : LinearIndependent K c) :
    ∃ e : Fin b → Fin s, (Matrix.of fun a k => c k (e a)).det ≠ 0 := by
  classical
  let N : Matrix (Fin s) (Fin b) K := Matrix.of fun l k => c k l
  have hrank : N.transpose.rank = b := by
    have hT : N.transpose.row = c := by ext k l; rfl
    rw [Matrix.rank_eq_finrank_span_row, hT, finrank_span_eq_card hc]
    simp
  rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row] at hrank
  have htop : Submodule.span K (Set.range N.row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank]; simp)
  obtain ⟨κ, a, ha, hspanImpl, hli⟩ := exists_linearIndependent' K N.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let B := Module.Basis.mk hli (by rw [hspanImpl, htop])
  have hcard : Fintype.card κ = b := by
    rw [← Module.finrank_eq_card_basis B]
    simp
  let e' : Fin b ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e', fun h0 => ?_⟩
  have hrows : LinearIndependent K (Matrix.of fun i k => c k ((a ∘ e') i)).row :=
    (hli.comp e' e'.injective)
  exact (Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.linearIndependent_rows_iff_isUnit).1 hrows) |>.ne_zero h0

theorem sumNeZero_11 {s b : ℕ} (V : Fin s → Fin b → ℚ) (e : Fin b → Fin s)
    (he : (Matrix.of fun a k => V (e a) k).det ≠ 0) (h : Fin b → ℚ) (hh : h ≠ 0) :
    ∃ l, ∑ k, h k * V l k ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hh
  refine Matrix.eq_zero_of_mulVec_eq_zero he (funext fun a => ?_)
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  rw [← hc (e a)]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem aevalIdentity_52 {σ ι : Type} (φ : σ → MvPolynomial ι ℚ) (x : ι → ℚ) (Q : MvPolynomial σ ℤ) :
    aeval x (aeval φ Q) = aeval (fun o => aeval x (φ o)) Q :=
  MvPolynomial.comp_aeval_apply φ ((aeval x : MvPolynomial ι ℚ →ₐ[ℚ] ℚ).restrictScalars ℤ) Q

theorem arithmeticOne {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {R R' : ℝ} {v : σ → F}
    (h : MvPolynomialAevalCondition_2 e R v) (he : e ≤ e') (hR : R ≤ R') : MvPolynomialAevalCondition_2 e' R' v := by
  obtain ⟨H, hH, hd, hc, logHeightLeFinrank⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, logHeightLeFinrank⟩

end LiftCondition_64

open LiftCondition_64 in
theorem liftCondition_60 : LiftCondition_64 := by
  intro finrankInProof_22 pderivInProof_12 G G' hL hLogLeZ hVal hEt X g b t r J uniformPointsHbasisApply hti hsize hrel
  classical
  have hG : ValuationCondition G := hL.1
  obtain ⟨hSized, hAInProof_3, iffInProof_2, leMaxRight⟩ := uniformPointsHbasisApply
  obtain ⟨_, toSInProof, _, _, _, _, hCompInProof_10, wittVector_118, _⟩ := hLogLeZ
  set L := G^[3] g with hLdef
  have hGLeSize : g ≤ L := hG.bLePow 3 g
  have logMax_19 : G L ≤ G' g := hL.le (i := 4) (Function.iterate_succ_apply' G 3 g).symm.le (by norm_num)
  have hJImpl : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans iffInProof_2.1
  have hPderiv_6 : (G L : ℝ) ≤ G' g := by exact_mod_cast logMax_19
  have hByIdentity_783 : X.IntermediateFieldValMaskMaskData L (G L) J := by
    refine ⟨⟨hSized.indep, hSized.base, hSized.top, hSized.card_le.trans hGLeSize,
      ⟨fun j => algOfSize (hSized.size.1 j) hGLeSize, fun l => algOfSize (hSized.size.2.1 l) hGLeSize,
        fun i => algOfSize (hSized.size.2.2 i) hGLeSize⟩⟩,
      ⟨fun l => (hAInProof_3.1 l).trans ?_, fun i => (hAInProof_3.2 i).trans ?_⟩,
      ⟨hPderiv_6.trans iffInProof_2.1, fun k => (mul_le_mul_of_nonneg_right hPderiv_6 (valueNonneg_2 _)).trans (iffInProof_2.2 k)⟩,
      fun f hf => leMaxRight f (algOfSize hf logMax_19)⟩ <;>
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hGLeSize) hJImpl
  have hmem : ∀ f, AlgOfSize L X.y f → f ∈ X.z.A := fun f hf => hByIdentity_783.2.2.2 f (algOfSize hf (hG.valuationStrictBound_2 L).le)
  have hNeInProof : ∀ f, AlgOfSize L X.y f → f ≠ 0 → X.z.val f ≠ 0 := fun f hf h0 => ((hVal X L J).2 hByIdentity_783 f hf).1 h0
  let E : FieldCharZeroCharZeroQuotData := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hSized.indep⟩
  have hcard := hSized.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have hFInProof : g + 2 ≤ G g := hG.addBound_4 g
  have hPowEqBy_612 : 2 * G g ≤ G^[2] g := by
    have := hG.add_memInProof (i := 1) (b := g) (x := G g) (y := G g) le_rfl le_rfl
    rw [two_mul]; exact this
  have hDrestrict : ∀ l a, X.D l (X.c (X.j a)) = 0 := fun l a => X.vertical l _ (by
    rw [hSized.base]; exact IntermediateField.subset_adjoin _ _ ⟨X.j a, rfl⟩)
  have finInfLeD : ∀ l, E.FamImpl (g + 2) (fun i => X.D l (E.y i)) := fun l => by
    refine ⟨by simp [E]; omega, by simp [E]; omega, fun i => ?_⟩
    rcases i with a | i
    · change AlgOfSize (g + 2) X.y (X.D l (X.c (X.j a)))
      rw [hDrestrict]
      exact algOfSize (by simpa using algOfSize_19 X.y 0 (by norm_num)) (by omega)
    · change AlgOfSize (g + 2) X.y (X.D l (X.T i))
      rw [X.dual]
      split_ifs
      · exact algOfSize (by simpa using algOfSize_19 X.y 1 (by norm_num)) (by omega)
      · exact algOfSize (by simpa using algOfSize_19 X.y 0 (by norm_num)) (by omega)
  have hDt : ∀ l k, AlgOfSize (G (g + 2)) X.y (X.D l (t k)) := fun l k =>
    wittVector_118 E (g + 2) (X.D l) (t k) (finInfLeD l) (algOfSize (hsize k) (by omega))
  have hAlgOfSizeIdentity_70 : ∀ l k, AlgOfSize L X.y (X.D l (t k)) := fun l k =>
    algOfSize (hDt l k) (hG.up (hG.powBoundInProof_4 (i := 1) hFInProof) (by norm_num))
  have hli := linearIndependentGt_27 finrankInProof_22 pderivInProof_12 X.toFieldCharZeroCharZeroContractionData t hti
  have hbs : b ≤ X.s := by simpa using hli.fintype_card_le_finrank
  obtain ⟨e, he⟩ := valuationStrictBound_5 _ hli
  let SubgroupEquivSubmoduleCondition : Fin X.s → Fin b → ℚ := fun l k => X.z.val (X.D l (t k))
  have hV : (Matrix.of fun a k => SubgroupEquivSubmoduleCondition (e a) k).det ≠ 0 := by
    have heightLeFinrank : AlgOfSize (G (G (g + 2))) X.y (Matrix.of fun a k => X.D (e a) (t k)).det :=
      (toSInProof E (G (g + 2)) (Fin b)).2 _ (by simp; have := hG.valuationStrictBound_2 (g + 2); omega) fun a k => hDt _ _
    have := hNeInProof _ (algOfSize heightLeFinrank (hG.powBoundInProof_4 (i := 2) (hG.powBoundInProof_4 (i := 1) hFInProof))) he
    rw [detEqMatrix X.z (Matrix.of fun a k => X.D (e a) (t k)) fun a k => hmem _ (hAlgOfSizeIdentity_70 _ _)] at this
    simpa [SubgroupEquivSubmoduleCondition] using this
  let x : Fin b ⊕ Fin X.s → ℚ := Sum.elim (fun k => X.z.val (t k)) (fun i => X.z.val (X.T i))
  let subgroupInProof_10 : Finset (Fin b ⊕ Fin X.s) := Finset.univ.map Function.Embedding.inl
  let eT : Fin b → subgroupInProof_10 := fun k => ⟨Sum.inl k, by simp [subgroupInProof_10]⟩
  have hEBound : Function.Bijective eT := by
    refine ⟨fun k k' h => by simpa [eT] using h, fun u => ?_⟩
    obtain ⟨k, _, hk⟩ := Finset.mem_map.1 u.2
    exact ⟨k, Subtype.ext hk⟩
  have hTcard : subgroupInProof_10.card ≤ g := by simp [subgroupInProof_10]; omega
  obtain ⟨H₀, memSpanPair, hdegImpl, hcoefImpl, logHeightLeFinrank⟩ := nonemptyIffNeEmptySupportEqEmpty eT hEBound.1 (fun u : subgroupInProof_10 => x u) hrel
  obtain ⟨ℓ, hℓ, h0, j0Impl, hj0⟩ := evalIdentity_306 (fun u : subgroupInProof_10 => x u) g H₀ hdegImpl memSpanPair logHeightLeFinrank
  set Q := ℓ.foldr (fun i P => pderiv i P) H₀ with hQ
  have periodPair : (fun k => eval (fun u : subgroupInProof_10 => x u) (pderiv (eT k) Q)) ≠ 0 := fun hz => by
    obtain ⟨k, hk⟩ := hEBound.2 j0Impl
    exact hj0 (by rw [← hk]; exact congrFun hz k)
  obtain ⟨l, hl⟩ := sumNeZero_11 SubgroupEquivSubmoduleCondition e hV _ periodPair
  choose P hPb hP0 hP1 using fun k => hCompInProof_10 E g (t k) (hsize k)
  let elimAddCases_2 : Fin b → Option (Fin X.m ⊕ Fin X.s) → X.K := fun k o => o.elim (t k) X.y
  have hyA : ∀ k o, elimAddCases_2 k o ∈ X.z.A := fun k o => by
    rcases o with _ | a | i
    · exact hmem _ (algOfSize (hsize k) hGLeSize)
    · exact X.mem.1 _
    · exact X.mem.2.2 _
  have hyS : ∀ k o, AlgOfSize (2 * G g) X.y (elimAddCases_2 k o) := fun k o => by
    rcases o with _ | i
    · exact algOfSize (hsize k) (by omega)
    · exact algOfSize (algOfSize_3 X.y i) (by omega)
  have hASImpl : ∀ k o, AlgOfSize L X.y (aeval (elimAddCases_2 k) (pderiv o (P k))) := fun k o => by
    have hb1 : Bounded (2 * G g) (1 : MvPolynomial (Option (Fin X.m ⊕ Fin X.s)) ℤ) := by
      rw [← C_1]; exact MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (by simpa using Nat.one_le_two_pow)
    have := (toSInProof E (2 * G g) (Option (Fin X.m ⊕ Fin X.s))).1 (elimAddCases_2 k) (aeval (elimAddCases_2 k) (pderiv o (P k))) (hyS k)
      ⟨pderiv o (P k), 1, MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_5 (hPb k) o, hb1, by simp, by simp⟩
    exact algOfSize this (hG.powBoundInProof_4 (i := 2) hPowEqBy_612)
  let π := Fin X.m ⊕ H₀.support
  let p : π → ℚ := Sum.elim (fun a => X.z.val (X.c (X.j a))) (fun m => H₀.coeff m.1)
  let f : Fin b → Option (Fin X.m ⊕ Fin X.s) → π ⊕ (Fin b ⊕ Fin X.s) := fun k o =>
    o.elim (Sum.inr (Sum.inl k)) (Sum.elim (fun a => Sum.inl (Sum.inl a)) (fun i => Sum.inr (Sum.inr i)))
  let ρ : Fin b ⊕ Fin X.s → MvPolynomial (π ⊕ (Fin b ⊕ Fin X.s)) ℤ := Sum.elim (fun k => rename (f k) (P k))
    (fun i => if i = l then Arithmetic.Variants.LogDerivativeLemmas.Core.CutOutInWeightLiftCondition.mvPolynomialSupport_5 (Fin X.m) H₀ ℓ else 0)
  let T' : Finset (Fin b ⊕ Fin X.s) := (Finset.univ.erase l).map Function.Embedding.inr
  have hT' : ∀ i, i ≠ l → Sum.inr i ∈ T' := fun i hi =>
    Finset.mem_map.2 ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩, rfl⟩
  have hInlIdentity_50 : ∀ k, subst p (ρ (Sum.inl k)) =
      aeval (fun o => (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) (P k) :=
    fun k => by simp only [ρ, subst, Sum.elim_inl, aeval_rename]; rfl
  have hxk : ∀ k, (fun o => aeval x (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) =
      X.z.val ∘ elimAddCases_2 k := fun k => by
    funext o
    rcases o with _ | a | i <;> simp [f, p, x, elimAddCases_2, EtaleCoordinates.y]
  have hInrEqRename : subst p (ρ (Sum.inr l)) = rename Subtype.val Q := by
    simp only [ρ, Sum.elim_inr, ite_true]
    exact Arithmetic.Variants.LogDerivativeLemmas.Core.CutOutInWeightLiftCondition.aevalEqRename H₀ ℓ _
  have hCoeffNePowNeZero : ∀ k, aeval (elimAddCases_2 k) (P k) = 0 := hP0
  have hAevalDistinct_15 : ∀ k, aeval (elimAddCases_2 k) (pderiv none (P k)) ≠ 0 := hP1
  have hByIdentity_69 : AevalPderivCondition T' (fun i => subst p (ρ i)) x := by
    refine ⟨fun i hi => ?_, fun v hv0Impl hvImpl => ?_⟩
    · rcases i with k | i
      · dsimp only
        rw [hInlIdentity_50 k, aevalIdentity_52, hxk k, ← (mvPolynomialIdentity_16 X.z _ (hyA k) _).2, hCoeffNePowNeZero k, valueEqZero_2]
      · have hilImpl : i = l := by
          by_contra h
          exact hi (hT' i h)
        dsimp only
        rw [hilImpl, hInrEqRename, aeval_rename]
        exact h0
    · have zMod_270 : ∀ k, v (Sum.inl k) = v (Sum.inr l) * SubgroupEquivSubmoduleCondition l k := fun k => by
        have h1 := hvImpl (Sum.inl k) (by simp [T'])
        dsimp only at h1
        rw [hInlIdentity_50 k, aevalIdentity_124] at h1
        have hA : ∀ o, aeval x (aeval (fun o => (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) :
            MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) (pderiv o (P k))) = X.z.val (aeval (elimAddCases_2 k) (pderiv o (P k))) :=
          fun o => by rw [aevalIdentity_52, hxk k, (mvPolynomialIdentity_16 X.z _ (hyA k) _).2]
        have hW : ∀ o, ∑ u, v u * aeval x (pderiv u (Sum.elim (fun q => C (p q)) MvPolynomial.X (f k o) :
            MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) = o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) :=
          fun o => by
            rcases o with _ | a | i
            · exact aevalIdentity_152 x v (Sum.inl k)
            · show ∑ u, v u * aeval x (pderiv u (C (p (Sum.inl a)))) = 0
              simp
            · exact aevalIdentity_152 x v (Sum.inr i)
        simp_rw [hA, hW] at h1
        have hD := mvPolynomialIdentity_9 ((X.D l).restrictScalars ℤ) (elimAddCases_2 k) (P k)
        rw [hCoeffNePowNeZero k, map_zero] at hD
        have hMem_21 : ∀ o, ((X.D l).restrictScalars ℤ) (elimAddCases_2 k o) ∈ X.z.A := fun o => by
          rcases o with _ | a | i
          · exact hmem _ (hAlgOfSizeIdentity_70 l k)
          · show X.D l (X.c (X.j a)) ∈ X.z.A
            rw [hDrestrict]; exact zero_mem _
          · show X.D l (X.T i) ∈ X.z.A
            rw [X.dual]; split_ifs
            · exact one_mem _
            · exact zero_mem _
        have hU := congrArg X.z.val hD
        rw [valueEqZero_2, sumIdentity_42 X.z _ _ (fun o => (mvPolynomialIdentity_16 X.z _ (hyA k) _).1) hMem_21] at hU
        have hUo : ∀ o, X.z.val (((X.D l).restrictScalars ℤ) (elimAddCases_2 k o)) =
            o.elim (SubgroupEquivSubmoduleCondition l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0) := fun o => by
          rcases o with _ | a | i
          · rfl
          · show X.z.val (X.D l (X.c (X.j a))) = 0
            rw [hDrestrict, valueEqZero_2]
          · show X.z.val (X.D l (X.T i)) = if l = i then 1 else 0
            rw [X.dual]; split_ifs
            · exact valuationEqOne X.z
            · exact valueEqZero_2 X.z
        simp_rw [hUo] at hU
        set c := v (Sum.inr l)
        have hCombIdentity : ∑ o, X.z.val (aeval (elimAddCases_2 k) (pderiv o (P k))) *
            (o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
              c * o.elim (SubgroupEquivSubmoduleCondition l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) = 0 := by
          have : ∀ o, X.z.val (aeval (elimAddCases_2 k) (pderiv o (P k))) *
              (o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
                c * o.elim (SubgroupEquivSubmoduleCondition l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) =
              X.z.val (aeval (elimAddCases_2 k) (pderiv o (P k))) *
                o.elim (v (Sum.inl k)) (Sum.elim (fun _ => 0) fun i => v (Sum.inr i)) -
              c * (X.z.val (aeval (elimAddCases_2 k) (pderiv o (P k))) *
                o.elim (SubgroupEquivSubmoduleCondition l k) (Sum.elim (fun _ => 0) fun i => if l = i then 1 else 0)) := fun o => by ring
          rw [Finset.sum_congr rfl fun o _ => this o, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, ← hU]
          ring
        rw [Fintype.sum_option, Fintype.sum_sum_type] at hCombIdentity
        have hz2 : ∀ i, X.z.val (aeval (elimAddCases_2 k) (pderiv (some (Sum.inr i)) (P k))) *
            (v (Sum.inr i) - c * (if l = i then 1 else 0)) = 0 := fun i => by
          by_cases hi : l = i
          · rw [ite_eq_left_iff.2 (fun h => absurd hi h) , ← hi]; ring
          · rw [ite_eq_right_iff.2 (fun h => absurd h hi), hv0Impl _ (hT' i (Ne.symm hi))]; ring
        simp only [Option.elim, Sum.elim_inl, Sum.elim_inr, sub_zero, mul_zero,
          Finset.sum_const_zero, hz2, add_zero] at hCombIdentity
        have hAn := hNeInProof _ (hASImpl k none) (hAevalDistinct_15 k)
        rw [(mvPolynomialIdentity_16 X.z _ (hyA k) _).2] at hAn
        rw [(mvPolynomialIdentity_16 X.z _ (hyA k) _).2] at hCombIdentity
        have := (mul_eq_zero.1 hCombIdentity).resolve_left hAn
        linarith
      have h2 := hvImpl (Sum.inr l) (by simp [T'])
      dsimp only at h2
      have hAevalIdentity_4 : ∀ R : MvPolynomial subgroupInProof_10 ℚ, rename Subtype.val R =
          aeval (fun u : subgroupInProof_10 => (MvPolynomial.X u.1 : MvPolynomial (Fin b ⊕ Fin X.s) ℚ)) R := fun R => by
        rw [← aeval_X_left_apply (rename Subtype.val R), aeval_rename]; rfl
      rw [hInrEqRename, hAevalIdentity_4, aevalIdentity_124] at h2
      simp_rw [aevalIdentity_152] at h2
      have hB : ∀ u' : subgroupInProof_10, aeval x (aeval (fun u : subgroupInProof_10 => (MvPolynomial.X u.1 : MvPolynomial (Fin b ⊕ Fin X.s) ℚ))
          (pderiv u' Q)) = eval (fun u : subgroupInProof_10 => x u) (pderiv u' Q) := fun u' => by
        rw [← hAevalIdentity_4, aeval_rename]
        rfl
      simp_rw [hB] at h2
      rw [← Fintype.sum_bijective eT hEBound (fun k => eval (fun u : subgroupInProof_10 => x u) (pderiv (eT k) Q) * v (Sum.inl k))
        (fun u' : subgroupInProof_10 => eval (fun u : subgroupInProof_10 => x u) (pderiv u' Q) * v u'.1) (fun k => rfl)] at h2
      simp_rw [zMod_270] at h2
      have h3 : v (Sum.inr l) * ∑ k, eval (fun u : subgroupInProof_10 => x u) (pderiv (eT k) Q) * SubgroupEquivSubmoduleCondition l k = 0 := by
        rw [Finset.mul_sum, ← h2]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hvl : v (Sum.inr l) = 0 := (mul_eq_zero.1 h3).resolve_right hl
      funext u
      rcases u with k | i
      · rw [zMod_270, hvl, zero_mul]; rfl
      · by_cases hi : i = l
        · rw [hi, hvl]; rfl
        · exact hv0Impl _ (hT' i hi)
  have hLeRflIdentity_35 : G g ≤ L := hG.up (i := 1) (j := 3) (b := g) (x := G g) le_rfl (by norm_num)
  have hgg : g + g ≤ G g := hG.add_memInProof (i := 0) (b := g) (x := g) (y := g) le_rfl le_rfl
  have hL2 : b + X.s ≤ L := by omega
  have hN : (g + 1) ^ g ≤ G^[2] g :=
    hG.derivIdealSheafIterate_pow_le (i := 1) (le_trans (Nat.le_succ _) hFInProof : g + 1 ≤ G g) (hG.bLePow 1 g)
  have hNN : (g + 1) ^ g * (g + 1) ^ g ≤ L := hG.mulLeMax (i := 2) hN hN
  have hbound : ∀ i, Bounded L (ρ i) := by
    intro i
    rcases i with k | i
    · exact MvPolynomialBoundedDegreeCondition.boundedDegree hLeRflIdentity_35 (MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hPb k) (f k))
    · show Bounded L (if i = l then _ else 0)
      split_ifs
      · obtain ⟨h1, h2⟩ := Arithmetic.Variants.LogDerivativeLemmas.Core.CutOutInWeightLiftCondition.totalDegreeLeSupportCoeff_2 (γ := Fin X.m) ℓ hdegImpl hTcard hℓ
        exact ⟨h1.trans (by omega), h2.trans (hNN.trans Nat.lt_two_pow_self.le)⟩
      · exact MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_3 L
  have hHboundIdentity_2 := hEt L ℚ π (Fin b ⊕ Fin X.s) p T' ρ x (by simp; omega) hbound hByIdentity_69 (Sum.inr l)
  let φ : Option T' → Fin X.s := fun o => o.elim l fun u => u.1.elim (fun _ => l) id
  have hHTIff : ∀ u : T', ∃ i, i ≠ l ∧ u.1 = Sum.inr i := fun u => by
    obtain ⟨i, hi, hu⟩ := Finset.mem_map.1 u.2
    exact ⟨i, (Finset.mem_erase.1 hi).1, hu.symm⟩
  have hφ : Function.Injective φ := by
    intro o o' h
    rcases o with _ | u <;> rcases o' with _ | u'
    · rfl
    · obtain ⟨i', hi', hu'⟩ := hHTIff u'
      simp only [φ, Option.elim, hu', Sum.elim_inr, id] at h
      exact absurd h.symm hi'
    · obtain ⟨i, hi, hu⟩ := hHTIff u
      simp only [φ, Option.elim, hu, Sum.elim_inr, id] at h
      exact absurd h hi
    · obtain ⟨i, hi, hu⟩ := hHTIff u
      obtain ⟨i', hi', hu'⟩ := hHTIff u'
      simp only [φ, Option.elim, hu, hu', Sum.elim_inr, id] at h
      exact congrArg some (Subtype.ext (by rw [hu, hu', h]))
  have hcomp : (X.z.val ∘ X.T) ∘ φ = fun o : Option T' => o.elim (x (Sum.inr l)) fun u => x u := by
    funext o
    rcases o with _ | u
    · rfl
    · obtain ⟨i, hi, hu⟩ := hHTIff u
      simp [φ, hu, x]
  have hfinalImpl := nonemptyIffNeEmptySupportEqEmpty φ hφ (X.z.val ∘ X.T) (by rw [hcomp]; exact hHboundIdentity_2)
  refine arithmeticOne hfinalImpl logMax_19 ?_
  set S := ∑ k, ht (X.z.val (X.c k)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => valueNonneg_2 _
  have hr0 : 0 ≤ r := by
    obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 memSpanPair)
    exact (valueNonneg_2 _).trans (hcoefImpl α)
  have hInrMembership : ∑ a : Fin X.m, ht (X.z.val (X.c (X.j a))) ≤ g * S := by
    calc _ ≤ ∑ _a : Fin X.m, S := Finset.sum_le_sum fun a _ =>
          Finset.single_le_sum (f := fun k => ht (X.z.val (X.c k))) (fun k _ => valueNonneg_2 _)
            (Finset.mem_univ (X.j a))
      _ = X.m * S := by simp
      _ ≤ g * S := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : X.m ≤ g)) hS0
  have hsum2 : ∑ m : H₀.support, ht (H₀.coeff m.1) ≤ ((g + 1) ^ g : ℕ) * r := by
    calc _ ≤ ∑ _m : H₀.support, r := Finset.sum_le_sum fun m _ => hcoefImpl m.1
      _ = H₀.support.card * r := by simp
      _ ≤ ((g + 1) ^ g : ℕ) * r := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Arithmetic.Variants.LogDerivativeLemmas.Core.CutOutInWeightLiftCondition.supportLeTotalDegree hdegImpl hTcard) hr0
  have hRadicalEqBy : ∑ k, ht (p k) =
      ∑ a : Fin X.m, ht (X.z.val (X.c (X.j a))) + ∑ m : H₀.support, ht (H₀.coeff m.1) :=
    Fintype.sum_sum_type _
  set N := (g + 1) ^ g with hXIdentity_2
  have hC : G L * (1 + g + N) ≤ G' g := by
    have h4 : G L ≤ G^[4] g := (Function.iterate_succ_apply' G 3 g).symm.le
    have hPowEqAddMem : 1 + g ≤ G^[2] g := hG.up (i := 1) (j := 2) (b := g) (x := 1 + g) (by show 1 + g ≤ G g; omega) (by norm_num)
    have h3 : 1 + g + N ≤ G^[4] g := hG.up (hG.add_memInProof (i := 2) hPowEqAddMem hN) (by norm_num)
    exact hL.le (hG.mulLeMax (i := 4) h4 h3) (by norm_num)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  calc (G L : ℝ) * (1 + ∑ k, ht (p k)) ≤ G L * ((1 + g + N) * (1 + r + S)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [hRadicalEqBy]
        nlinarith [mul_nonneg hg0 hr0, mul_nonneg inlInr hS0, mul_nonneg hg0 hS0, mul_nonneg inlInr hr0]
    _ = ((G L * (1 + g + N) : ℕ) : ℝ) * (1 + r + S) := by push_cast; ring
    _ ≤ G' g * (1 + r + S) := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)

end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition
