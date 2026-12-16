import P.DiophantineApplications.PlaneOcticHeights.ExpInjWithZero
import P.DiophantineApplications.PlaneOcticHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

namespace irreducibleInProof_9

open Polynomial

attribute [local simp] _root_.map_ofNat

variable {K : Type} [Field K]

lemma mapSubMapAddGt {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (φ : F) (u : Fin 4 → R) : φ (planeOctic u) = planeOctic (fun i => φ (u i)) := by
  simp [planeOctic, octicQuartic, _root_.map_ofNat]

variable (K) in
def optionEquivLeftEqPolynomial : MvPolynomial (Fin 3) K :=
  planeOctic ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
    -(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)]

lemma mvPolynomialEqAdd_2 {R : Type} [CommRing R] [Algebra K R] (v : Fin 3 → R) :
    MvPolynomial.aeval v (optionEquivLeftEqPolynomial K) = planeOctic ![v 0, v 1, v 2, -(v 0 + v 1 + v 2)] := by
  rw [optionEquivLeftEqPolynomial, mapSubMapAddGt]
  congr 1
  ext i
  fin_cases i <;> simp

lemma mvPolynomialEqAdd_3 (v : Fin 3 → K) :
    MvPolynomial.eval v (optionEquivLeftEqPolynomial K) = planeOctic ![v 0, v 1, v 2, -(v 0 + v 1 + v 2)] := by
  rw [← MvPolynomial.coe_aeval_eq_eval]
  exact mvPolynomialEqAdd_2 v

lemma isHomogeneousInProof_78 {m p t : MvPolynomial (Fin 3) K} (hm : m.IsHomogeneous 2)
    (hp : p.IsHomogeneous 2) (ht : t.IsHomogeneous 2) : (octicQuartic m p t).IsHomogeneous 8 := by
  have hc : ∀ c : K, (MvPolynomial.C c : MvPolynomial (Fin 3) K).IsHomogeneous 0 :=
    fun c => MvPolynomial.isHomogeneous_C _ _
  have e : octicQuartic m p t = m ^ 4 - p * t * (MvPolynomial.C 5248 * m ^ 2 +
      MvPolynomial.C 81920 * m * (p + t) + MvPolynomial.C 262144 * (p ^ 2 + t ^ 2) +
      MvPolynomial.C 192512 * p * t) := by
    simp only [octicQuartic, _root_.map_ofNat]
  rw [e]
  exact (hm.pow 4).sub ((hp.mul ht).mul (((((hc _).mul (hm.pow 2)).add
    (((hc _).mul hm).mul (hp.add ht))).add ((hc _).mul ((hp.pow 2).add (ht.pow 2)))).add
    (((hc _).mul hp).mul ht)))

lemma isHomogeneousInProof_65 : (optionEquivLeftEqPolynomial K).IsHomogeneous 8 := by
  have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 3) K).IsHomogeneous 1 :=
    fun i => MvPolynomial.isHomogeneous_X _ _
  have hs : (-(MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) :
      MvPolynomial (Fin 3) K).IsHomogeneous 1 := (((hX 0).add (hX 1)).add (hX 2)).neg
  have h4 : (MvPolynomial.C 4 : MvPolynomial (Fin 3) K).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have e : (4 : MvPolynomial (Fin 3) K) = MvPolynomial.C 4 :=
    (_root_.map_ofNat MvPolynomial.C 4).symm
  unfold optionEquivLeftEqPolynomial planeOctic
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, e]
  exact isHomogeneousInProof_78 ((((hX 0).sub (hX 1)).pow 2).sub (h4.mul ((hX 2).mul hs)))
    ((hX 0).mul (hX 1)) ((hX 2).mul hs)

lemma mvPolynomialLeB (f : MvPolynomial (Fin 3) K) (w : Fin 3 → K[X])
    (hw : ∀ i, (w i).natDegree ≤ 1) : (MvPolynomial.aeval w f).natDegree ≤ f.totalDegree := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine natDegree_mul_le.trans ?_
  rw [Polynomial.algebraMap_eq, natDegree_C, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (w i ^ d i).natDegree ≤ ∑ i, d i :=
        Finset.sum_le_sum fun i _ => natDegree_pow_le.trans
          ((Nat.mul_le_mul_left _ (hw i)).trans (by simp))
    _ = d.sum (fun _ e => e) := (Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)).symm
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hd

lemma mvPolynomialIdentity_26 {A R : Type} [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    (ψ : A →+* R) (hψ : ∀ c, ψ (algebraMap K A c) = algebraMap K R c) (w : Fin 3 → A)
    (f : MvPolynomial (Fin 3) K) :
    ψ (MvPolynomial.aeval w f) = MvPolynomial.aeval (fun i => ψ (w i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [hψ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma isCoprimeInProof_5 {p q a b : K[X]} {n : K} (hn : n ≠ 0) (h : a * p + b * q = C n) :
    IsCoprime p q :=
  ⟨C n⁻¹ * a, C n⁻¹ * b, by
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ hn, C_1]⟩

lemma squarefreePull [CharZero K] : Squarefree (X ^ 3 + X + 2 : K[X]) := by
  apply Polynomial.Separable.squarefree
  have hd : derivative (X ^ 3 + X + 2 : K[X]) = 3 * X ^ 2 + 1 := by
    simp [_root_.map_ofNat]
    norm_num
  show IsCoprime _ _
  rw [hd]
  exact isCoprimeInProof_5 (a := 27 - 9 * X) (b := 3 * X ^ 2 - 9 * X + 2) (n := 56) (by norm_num)
    (by simp only [map_ofNat]; ring)

def idealSpan {R : Type} [CommRing R] (x y : R) : Fin 3 → R :=
  ![(x ^ 2 + 3 - 2 * y) ^ 2, (x ^ 2 + 3 + 2 * y) ^ 2, -2 * (x + 1) ^ 4]

lemma idealSpanIdentity_31 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x y : R) (i : Fin 3) :
    φ (idealSpan x y i) = idealSpan (φ x) (φ y) i := by
  fin_cases i <;> simp [idealSpan, _root_.map_ofNat]

def ev {R : Type} [CommRing R] [Algebra K R] (x y : R) : K[X][X] →+* R :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap K R) x) y

lemma powerSeriesEqAeval {R : Type} [CommRing R] [Algebra K R] (x y : R) (c : K) :
    ev x y (algebraMap K K[X][X] c) = algebraMap K R c := by
  simp [ev, Polynomial.algebraMap_apply]

variable (K) in
def irreducibleInProof_16 : K[X][X] := X ^ 2 - C (X ^ 3 + X + 2)

lemma natDegreeIdentity_30 : (irreducibleInProof_16 K).natDegree = 2 := natDegree_X_pow_sub_C

lemma optionEquivLeftEqAeval (F : K[X][X]) {R : Type} [CommRing R] [Algebra K R] (x y : R)
    (hxy : y ^ 2 = x ^ 3 + x + 2) :
    ev x y F = ((F %ₘ irreducibleInProof_16 K).coeff 1).eval₂ (algebraMap K R) x * y +
      ((F %ₘ irreducibleInProof_16 K).coeff 0).eval₂ (algebraMap K R) x := by
  have hD : (irreducibleInProof_16 K).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hdegImpl : (F %ₘ irreducibleInProof_16 K).natDegree ≤ 1 := by
    have h1 : irreducibleInProof_16 K ≠ 1 := by
      intro h
      have := congrArg natDegree h
      rw [natDegreeIdentity_30, natDegree_one] at this
      exact two_ne_zero this
    have := natDegree_modByMonic_lt F hD h1
    rw [natDegreeIdentity_30] at this
    omega
  have hz : ev x y (irreducibleInProof_16 K) = 0 := by
    have h1 : ev x y (C (X ^ 3 + X + 2 : K[X])) = x ^ 3 + x + 2 := by
      rw [ev, coe_eval₂RingHom, eval₂_C]
      simp
    have h2 : ev x y (X : K[X][X]) = y := by simp [ev]
    rw [irreducibleInProof_16, map_sub, map_pow, h1, h2, hxy, sub_self]
  conv_lhs => rw [← modByMonic_add_div F (irreducibleInProof_16 K)]
  rw [map_add, map_mul, hz, zero_mul, add_zero]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hdegImpl]
  simp [ev]

lemma aIdentity_114 {L : Type} [Field L] [Algebra K L] {t y : L} (ht : Transcendental K t)
    (hadj : IntermediateField.adjoin K {t, y} = ⊤)
    (hfin : Module.finrank (IntermediateField.adjoin K {t}) L = 2) (a b : K[X])
    (h : b.eval₂ (algebraMap K L) t * y + a.eval₂ (algebraMap K L) t = 0) :
    a = 0 ∧ b = 0 := by
  have hmem : ∀ p : K[X], p.eval₂ (algebraMap K L) t ∈ IntermediateField.adjoin K {t} := by
    intro p
    rw [← aeval_def]
    exact IntermediateField.algebra_adjoin_le_adjoin K _ (aeval_mem_adjoin_singleton K t)
  by_cases hb : b = 0
  · subst hb
    refine ⟨?_, rfl⟩
    by_contra ha
    simp only [eval₂_zero, zero_mul, zero_add] at h
    exact ht ⟨a, ha, by rw [aeval_def]; exact h⟩
  · exfalso
    have hbt : b.eval₂ (algebraMap K L) t ≠ 0 :=
      fun h0 => ht ⟨b, hb, by rw [aeval_def]; exact h0⟩
    have hy : y = -(a.eval₂ (algebraMap K L) t) / b.eval₂ (algebraMap K L) t := by
      field_simp
      linear_combination h
    have hInfIdentity_2 : y ∈ IntermediateField.adjoin K {t} := by
      rw [hy]
      exact div_mem (neg_mem (hmem a)) (hmem b)
    have htop : IntermediateField.adjoin K {t} = ⊤ := by
      rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with rfl | rfl
      · exact IntermediateField.mem_adjoin_simple_self K z
      · exact hInfIdentity_2
    rw [IntermediateField.finrank_eq_one_iff_eq_top.2 htop] at hfin
    norm_num at hfin

lemma valueEqZero_995 (regularCondition_11 : PlaneOcticParametrization) {L : Type} [Field L] [CharZero L] (P : L × L)
    (hP : P ∈ ellipticAffinePoints L) : planeOctic (octicParam P) = 0 := by
  let φ := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap φ.injective
  have hm : (φ P.1, φ P.2) ∈ ellipticAffinePoints (AlgebraicClosure L) := by
    have h : P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 := hP
    show φ P.2 ^ 2 = φ P.1 ^ 3 + φ P.1 + 2
    rw [← map_pow, h]
    simp
  have h := ((regularCondition_11 (AlgebraicClosure L) (octicParam (φ P.1, φ P.2))).2
    ⟨1, Or.inr ⟨_, hm, (one_smul _ _).symm⟩⟩).2
  have e : octicParam (φ P.1, φ P.2) = fun i => φ (octicParam P i) := by
    ext i
    fin_cases i <;> simp [octicParam]
  rw [e, ← mapSubMapAddGt] at h
  exact (map_eq_zero_iff φ φ.injective).1 h

lemma mvPolynomialIdentity_639 (regularCondition_11 : PlaneOcticParametrization) (submonoidCondition_6 : UniformlyEncardCondition) [CharZero K] [IsAlgClosed K]
    {f g : MvPolynomial (Fin 3) K} (hfg : optionEquivLeftEqPolynomial K = f * g) :
    (∀ P ∈ ellipticAffinePoints K, MvPolynomial.eval (idealSpan P.1 P.2) f = 0) ∨
      (∀ P ∈ ellipticAffinePoints K, MvPolynomial.eval (idealSpan P.1 P.2) g = 0) := by
  have hdegImpl : 0 < (X ^ 3 + X + 2 : K[X]).natDegree := by
    have : (X ^ 3 + X + 2 : K[X]).natDegree = 3 := by compute_degree!
    omega
  obtain ⟨L, _, _, t, y, -, hd⟩ := submonoidCondition_6 K (X ^ 3 + X + 2) squarefreePull hdegImpl
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hy : y ^ 2 = t ^ 3 + t + 2 := by
    rw [hd.2.2.1]
    simp
  have hMvPolynomialIdentity_33 : MvPolynomial.aeval (idealSpan t y) (optionEquivLeftEqPolynomial K) = 0 := by
    rw [mvPolynomialEqAdd_2]
    have h := valueEqZero_995 regularCondition_11 (t, y) hy
    convert h using 2
    ext i
    fin_cases i
    · simp [idealSpan, octicParam]
    · simp [idealSpan, octicParam]
    · simp [idealSpan, octicParam]
    · simp only [idealSpan, octicParam]
      simp
      linear_combination (-8) * hy
  rw [hfg, map_mul, mul_eq_zero] at hMvPolynomialIdentity_33
  have key : ∀ h : MvPolynomial (Fin 3) K, MvPolynomial.aeval (idealSpan t y) h = 0 →
      ∀ P ∈ ellipticAffinePoints K, MvPolynomial.eval (idealSpan P.1 P.2) h = 0 := by
    intro h hh P hP
    have e1 : ∀ {R : Type} [CommRing R] [Algebra K R] (x z : R),
        ev x z (MvPolynomial.aeval (idealSpan (C X : K[X][X]) X) h) = MvPolynomial.aeval (idealSpan x z) h := by
      intro R _ _ x z
      rw [mvPolynomialIdentity_26 (ev x z) (powerSeriesEqAeval x z)]
      have e2 : (fun i => ev x z (idealSpan (C X : K[X][X]) X i)) = idealSpan x z := by
        funext i
        rw [idealSpanIdentity_31]
        simp [ev]
      rw [e2]
    have hg := optionEquivLeftEqAeval (MvPolynomial.aeval (idealSpan (C X : K[X][X]) X) h) t y hy
    rw [e1, hh] at hg
    obtain ⟨ha, hb⟩ := aIdentity_114 hd.1 hd.2.1 hd.2.2.2 _ _ hg.symm
    have hP' : P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 := hP
    have := optionEquivLeftEqAeval (MvPolynomial.aeval (idealSpan (C X : K[X][X]) X) h) P.1 P.2 hP'
    rw [e1, ha, hb] at this
    simpa [MvPolynomial.coe_aeval_eq_eval] using this
  rcases hMvPolynomialIdentity_33 with h | h
  exacts [Or.inl (key f h), Or.inr (key g h)]

variable (K) in
def irreducibleInProof_14 : K[X] := (X ^ 4 - 80 * X ^ 3 + 2144 * X ^ 2 - 21760 * X + 1679616) *
  (X ^ 4 - 80 * X ^ 3 + 20064 * X ^ 2 - 738560 * X + 256)

lemma subEqEval_6 (s : K) : planeOctic ![s, 40 - s, -8, -32] = 256 * (irreducibleInProof_14 K).eval s := by
  simp [planeOctic, octicQuartic, irreducibleInProof_14]
  ring

lemma natDegreeIdentity_25 : (irreducibleInProof_14 K).natDegree = 8 := by
  unfold irreducibleInProof_14
  compute_degree!

lemma separableInProof_7 [CharZero K] : (irreducibleInProof_14 K).Separable := by
  have hd : derivative (irreducibleInProof_14 K) = 8 * X ^ 7 - 1120 * X ^ 6 + 171648 * X ^ 5 -
      12684800 * X ^ 4 + 422090752 * X ^ 3 - 6463365120 * X ^ 2 + 99542859776 * X -
      1240502763520 := by
    simp [irreducibleInProof_14]
    ring
  show IsCoprime _ _
  rw [hd]
  exact isCoprimeInProof_5 (n := 59119635105892898007574118400) (by norm_num)
    (a := -568648 * X ^ 6 + 68237760 * X ^ 5 - 11193608064 * X ^ 4 + 713521285120 * X ^ 3 -
      22030436775936 * X ^ 2 + 339515220541440 * X - 7121789538304000)
    (b := 71081 * X ^ 7 - 9951340 * X ^ 6 + 1879139920 * X ^ 5 - 148108632000 * X ^ 4 +
      5609580972800 * X ^ 3 - 112338762368000 * X ^ 2 + 3297458159251456 * X -
      47660270564229120)
    (by simp only [irreducibleInProof_14, map_ofNat]; ring)

lemma orderLeAbcStatement (regularCondition_11 : PlaneOcticParametrization) [CharZero K] [IsAlgClosed K] {f g : MvPolynomial (Fin 3) K}
    (hfg : optionEquivLeftEqPolynomial K = f * g) (hf : ∀ P ∈ ellipticAffinePoints K, MvPolynomial.eval (idealSpan P.1 P.2) f = 0) :
    8 ≤ f.totalDegree := by
  let w : Fin 3 → K[X] := ![X, 40 - X, -8]
  have hw : ∀ i, (w i).natDegree ≤ 1 := by
    intro i
    fin_cases i
    · simp [w]
    · show (40 - X : K[X]).natDegree ≤ 1
      compute_degree!
    · simp [w]
  have logHeightLeFinrank : ∀ (s : K) (p : MvPolynomial (Fin 3) K),
      (MvPolynomial.aeval w p).eval s = MvPolynomial.eval ![s, 40 - s, -8] p := by
    intro s p
    have := mvPolynomialIdentity_26 (Polynomial.evalRingHom s) (by simp) w p
    rw [coe_evalRingHom] at this
    rw [this, ← MvPolynomial.coe_aeval_eq_eval]
    have e2 : (fun i => (w i).eval s) = ![s, 40 - s, -8] := by
      funext i
      fin_cases i <;> simp [w]
    rw [e2]
    rfl
  have hO : ∀ s : K, MvPolynomial.eval ![s, 40 - s, -8] (optionEquivLeftEqPolynomial K) = 256 * (irreducibleInProof_14 K).eval s := by
    intro s
    rw [mvPolynomialEqAdd_3, ← subEqEval_6]
    congr 1
    ext i
    fin_cases i <;> simp
    ring
  have hNeInProof : irreducibleInProof_14 K ≠ 0 := by
    intro h
    have := natDegreeIdentity_25 (K := K)
    rw [h, natDegree_zero] at this
    exact absurd this (by norm_num)
  have hcard : (irreducibleInProof_14 K).roots.card = 8 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegreeIdentity_25]
  by_contra hlt
  push Not at hlt
  have canonicalHeights_8 : (MvPolynomial.aeval w f).natDegree ≤ 7 :=
    (mvPolynomialLeB f w hw).trans (by omega)
  by_cases h0 : MvPolynomial.aeval w f = 0
  · have := hO 0
    rw [← logHeightLeFinrank, hfg, map_mul, h0, zero_mul, eval_zero] at this
    norm_num [irreducibleInProof_14] at this
  · have hsub : (irreducibleInProof_14 K).roots ≤ (MvPolynomial.aeval w f).roots := by
      rw [Multiset.le_iff_subset (nodup_roots separableInProof_7)]
      intro s hs
      rw [mem_roots hNeInProof, IsRoot.def] at hs
      rw [mem_roots h0, IsRoot.def, logHeightLeFinrank]
      have hu : ∑ i, (![s, 40 - s, -8, -32] : Fin 4 → K) i = 0 ∧
          planeOctic (![s, 40 - s, -8, -32] : Fin 4 → K) = 0 := by
        refine ⟨?_, ?_⟩
        · simp [Fin.sum_univ_four]
          ring
        · rw [subEqEval_6, hs, mul_zero]
      obtain ⟨c, hc | ⟨P, hP, hc⟩⟩ := (regularCondition_11 K _).1 hu
      · have := congrFun hc 3
        simp at this
      · have h3 := congrFun hc 3
        simp [octicParam] at h3
        have hc1 : c = 1 := h3
        subst hc1
        have hvImpl : (![s, 40 - s, -8] : Fin 3 → K) = idealSpan P.1 P.2 := by
          funext i
          fin_cases i
          · simpa [idealSpan, octicParam] using congrFun hc 0
          · simpa [idealSpan, octicParam] using congrFun hc 1
          · simpa [idealSpan, octicParam] using congrFun hc 2
        rw [hvImpl]
        exact hf P hP
    have := (Multiset.card_le_card hsub).trans (card_roots' _)
    omega

lemma irreducibleInProof_20 (regularCondition_11 : PlaneOcticParametrization) (submonoidCondition_6 : UniformlyEncardCondition) [CharZero K] [IsAlgClosed K] :
    Irreducible (optionEquivLeftEqPolynomial K) := by
  have hNeInProof : optionEquivLeftEqPolynomial K ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval ![0, 40, -8]) h
    rw [mvPolynomialEqAdd_3] at this
    norm_num [planeOctic, octicQuartic] at this
  refine irreducible_iff.2 ⟨fun hu => ?_, fun f g hfg => ?_⟩
  · have := hu.map (MvPolynomial.eval (0 : Fin 3 → K))
    rw [mvPolynomialEqAdd_3] at this
    simp [planeOctic, octicQuartic] at this
  · have rEqZero : f ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hfg
      exact hNeInProof hfg
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hfg
      exact hNeInProof hfg
    have coeffInProof_52 : f.totalDegree + g.totalDegree ≤ 8 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain rEqZero hg0, ← hfg]
      exact isHomogeneousInProof_65.totalDegree_le
    have isUnitIdentity : ∀ h : MvPolynomial (Fin 3) K, h ≠ 0 → h.totalDegree = 0 → IsUnit h := by
      intro h h0 hd
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd
      rw [hd] at h0 ⊢
      refine (isUnit_iff_ne_zero.2 fun hc => h0 ?_).map MvPolynomial.C
      rw [hc, map_zero]
    rcases mvPolynomialIdentity_639 regularCondition_11 submonoidCondition_6 hfg with h | h
    · have := orderLeAbcStatement regularCondition_11 hfg h
      exact Or.inr (isUnitIdentity g hg0 (by omega))
    · have := orderLeAbcStatement regularCondition_11 (hfg.trans (mul_comm f g)) h
      exact Or.inl (isUnitIdentity f rEqZero (by omega))

lemma sumEqConjIdentity [CharZero K] : Function.Injective fun j : Fin 3 =>
    {u : Fin 4 → K | ∑ i, u i = 0 ∧ planeOctic (u ∘ pairSwap j) = 0} := by
  intro j j' h
  have hmem : (![1, 1, -2, 0] ∘ pairSwap j : Fin 4 → K) ∈
      {u : Fin 4 → K | ∑ i, u i = 0 ∧ planeOctic (u ∘ pairSwap j) = 0} := by
    fin_cases j <;>
      simp [pairSwap, planeOctic, octicQuartic, Fin.sum_univ_four, Function.comp_def,
        Equiv.swap_apply_def] <;> norm_num
  simp only at h
  rw [h] at hmem
  fin_cases j <;> fin_cases j' <;> first
    | rfl
    | (simp [pairSwap, planeOctic, octicQuartic, Fin.sum_univ_four, Function.comp_def,
        Equiv.swap_apply_def] at hmem; norm_num at hmem)

end irreducibleInProof_9

theorem irreducibleInProof_9 : ArithmeticPlaneOcticCondition_3 := by
  intro regularCondition_11 submonoidCondition_6 K _ _ _
  exact ⟨irreducibleInProof_9.irreducibleInProof_20 regularCondition_11 submonoidCondition_6, irreducibleInProof_9.sumEqConjIdentity⟩

end Arithmetic.PlaneOctic
