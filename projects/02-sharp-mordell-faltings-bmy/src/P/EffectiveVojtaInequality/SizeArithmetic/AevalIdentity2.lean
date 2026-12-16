module
public import P.EffectiveVojtaInequality.SizeArithmetic.Germ
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg2

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)

namespace LiftCountCondition_3

variable {K : Type} [Field K]

section Simple

variable {R : Type} [CommRing R] [Algebra R K]

def aevalIdentity_20 {β : Type} (y : β → K) (P : MvPolynomial (Option β) R) : Polynomial K :=
  (optionEquivLeft R β P).map (aeval y : MvPolynomial β R →ₐ[R] K).toRingHom

theorem aevalIdentityEqAeval {β : Type} (y : β → K) (x : K) (P : MvPolynomial (Option β) R) :
    (aevalIdentity_20 y P).eval x = aeval (fun o : Option β => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalIdentity_20]
  | add p q hp hq => simp_all [aevalIdentity_20]
  | mul_X p n hp => cases n <;> simp_all [aevalIdentity_20]

theorem aevalIdentityEqPolynomial {β : Type} (y : β → K) (P : MvPolynomial (Option β) R) :
    aevalIdentity_20 y (pderiv none P) = (aevalIdentity_20 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalIdentity_20]
  | add p q hp hq => simp_all [aevalIdentity_20]
  | mul_X p n hp => cases n <;> simp_all [aevalIdentity_20, Derivation.leibniz] <;> ring

theorem valuationEqOne_21 [CharZero K] {β : Type} (y : β → K) (hinj : Function.Injective (aeval y : MvPolynomial β R →ₐ[R] K))
    {x : K} {P : MvPolynomial (Option β) R} (hP : P ≠ 0) (hPx : aeval (fun o : Option β => o.elim x y) P = 0) :
    ∃ m, 0 < m ∧ m ≤ P.totalDegree ∧ aeval (fun o : Option β => o.elim x y) ((pderiv none)^[m - 1] P) = 0 ∧
      aeval (fun o : Option β => o.elim x y) ((pderiv none)^[m] P) ≠ 0 := by
  set q := aevalIdentity_20 y P with hq
  have hq0Impl : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hP)
  have oneLeExpExp : q.IsRoot x := by rw [Polynomial.IsRoot, hq, aevalIdentityEqAeval]; exact hPx
  set m := q.rootMultiplicity x with hMEqAdd
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq0Impl).mpr oneLeExpExp
  have hNeInProof : (Polynomial.derivative^[m] q).eval x ≠ 0 := by
    rw [hMEqAdd, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq0Impl)
  have hmgImpl : m ≤ P.totalDegree := by
    have hdegImpl : m ≤ q.natDegree := by
      by_contra h
      exact hNeInProof (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine hdegImpl.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact degreeOf_le_totalDegree P none
  have hiterImpl : ∀ k, aevalIdentity_20 y ((pderiv none)^[k] P) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', aevalIdentityEqPolynomial, ih]
  refine ⟨m, hm, hmgImpl, ?_, ?_⟩
  · rw [← aevalIdentityEqAeval, hiterImpl]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · rw [← aevalIdentityEqAeval, hiterImpl]
    exact hNeInProof

theorem mvPolynomialIdentity_3 {F : Type} [Field F] (z : PointImpl K F) {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A)
    (p : MvPolynomial ι ℤ) : z.val (aeval w p) = aeval (fun i => z.val (w i)) p := by
  let w' : ι → z.A := fun i => ⟨w i, hw i⟩
  have h1 : aeval w p = (aeval w' p : z.A) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, w']
  have hvalImpl : ∀ u : z.A, z.val u = z.φ u := fun u => by simp [PointImpl.val, u.2]
  have h3 : z.φ (aeval w' p) = aeval (fun i => z.φ (w' i)) p := by
    simpa using AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) w' z.φ.toIntAlgHom) p
  rw [h1, hvalImpl, h3]
  exact congrArg (fun v => aeval v p) (funext fun i => (hvalImpl (w' i)).symm)

end Simple

variable [CharZero K]

theorem isTranscendenceBasisIntermediate {ι : Type} {v : ι → K} (hvImpl : IsTranscendenceBasis ℚ v) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) v :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp hvImpl

theorem isIntegralDistinct_2 (finrankInProof_22 : DualCondition_2) {s : ℕ} {T : Fin s → K} (hT : IsTranscendenceBasis ℚ T) {ι : Type} [DecidableEq ι]
    {y : ι → K} (hy : AlgebraicIndependent ℚ y) (b : ι) :
    ∃ d : Derivation ℚ K K, ∀ c, d (y c) = if c = b then 1 else 0 := by
  classical
  obtain ⟨t, hytImpl, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range y) hy.to_subtype_range
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq hT)
  obtain ⟨D, -, hbalanced⟩ := finrankInProof_22 K ⊥ s _ (isTranscendenceBasisIntermediate (ht.comp_equiv e.symm))
  refine ⟨D (e ⟨y b, hytImpl ⟨b, rfl⟩⟩), fun c => ?_⟩
  have h := hbalanced (e ⟨y b, hytImpl ⟨b, rfl⟩⟩) (e ⟨y c, hytImpl ⟨c, rfl⟩⟩)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
  rw [h]
  by_cases hcb : c = b
  · subst hcb; simp
  · have hbc : e ⟨y b, hytImpl ⟨b, rfl⟩⟩ ≠ e ⟨y c, hytImpl ⟨c, rfl⟩⟩ := fun hbc =>
      hcb (hy.injective (congrArg Subtype.val (e.injective hbc))).symm
    simp [hbc, hcb]

theorem finrankLeNcard {s : ℕ} {T : Fin s → K} (hT : IsTranscendenceBasis ℚ T) {β : Type} [Fintype β]
    {y : β → K} (hy : AlgebraicIndependent ℚ y) : Fintype.card β ≤ s := by
  have h := hy.cardinalMk_le_trdeg
  rw [← hT.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h
  exact_mod_cast h

theorem mvPolynomialIdentity_9 {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation ℚ K K) (x : ι → K)
    (p : MvPolynomial ι ℚ) : D (aeval x p) = ∑ l, aeval x (pderiv l p) * D (x l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using D.map_algebraMap a
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]


theorem algebraicIndepOnNotMem {ι : Type} [Fintype ι] (z : ι → K) (hz : ¬ AlgebraicIndependent ℚ z) :
    ∃ (S : Finset ι) (i₀ : ι), i₀ ∉ S ∧ AlgebraicIndepOn ℚ z S ∧ IsAlgebraic (Algebra.adjoin ℚ (z '' S)) (z i₀) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset ι => AlgebraicIndepOn ℚ z S) Finset.card
    ⟨∅, by simpa [AlgebraicIndepOn] using (algebraMap ℚ K).injective⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hz (hS.comp (fun i => ⟨i, h i⟩) fun i j hij => congrArg Subtype.val hij)
  refine ⟨S, i₀, hi₀, hS, ?_⟩
  by_contra htrImpl
  have hinsImpl : AlgebraicIndepOn ℚ z (insert i₀ S : Finset ι) := by
    rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi₀)]
    exact ⟨hS, htrImpl⟩
  have := hmax _ hinsImpl
  rw [Finset.card_insert_of_notMem hi₀] at this
  omega

theorem sizeBound_2 {n n' : ℕ} (h : n ≤ n') : size n ≤ size n' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem sizeIdentity_8 (n : ℕ) : size (n + 2) = size n ^ 4 := by
  simp only [size, pow_add, ← pow_mul]
  norm_num

theorem sizeInProof_2 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (hb : b ≤ b') (hP : MatrixDerivationCondition X b P) :
    MatrixDerivationCondition X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

theorem pderivLeSupportCoeff_2 {X n k : ℕ} {σ : Type} (i : σ) {P : MvPolynomial σ ℤ} (hX : 2 ≤ X)
    (hP : MatrixDerivationCondition X (size n) P) (hk : k ≤ size n) : MatrixDerivationCondition X (size (n + 2)) ((pderiv i)^[k] P) := by
  rw [sizeIdentity_8]
  set b := size n
  have hiterImpl : ∀ j, ((pderiv i)^[j] P).totalDegree ≤ b ∧ supportCoeff ((pderiv i)^[j] P) ≤ b ^ j * X ^ b := by
    intro j
    induction j with
    | zero => exact ⟨hP.1, by simpa using hP.2⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.pderivEqZero _ i).trans ih.1,
        (Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeTotalDegree _ i).trans ?_⟩
      calc _ ≤ b * (b ^ j * X ^ b) := Nat.mul_le_mul ih.1 ih.2
        _ = b ^ (j + 1) * X ^ b := by ring
  have hb2 : 2 ≤ b := Nat.one_lt_two_pow (by positivity)
  have hPowEqLtTwoPowSelf : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  have hbbImpl : 2 * b ≤ b * b := Nat.mul_le_mul_right b hb2
  have realInProof_35 : b * b + b ≤ b ^ 4 := by
    have h4 : b ^ 4 = (b * b) * (b * b) := by ring
    have memComplSingletonIff_2 : 2 * (b * b) ≤ (b * b) * (b * b) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨(hiterImpl k).1.trans (by omega), (hiterImpl k).2.trans ?_⟩
  calc b ^ k * X ^ b ≤ (X ^ b) ^ b * X ^ b :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hPowEqLtTwoPowSelf k).trans (Nat.pow_le_pow_right (by positivity) hk))
    _ = X ^ (b * b + b) := by rw [← pow_mul, ← pow_add]
    _ ≤ X ^ (b ^ 4) := Nat.pow_le_pow_right (by omega) realInProof_35

end LiftCountCondition_3

open LiftCountCondition_3 in
theorem linearIndependentIff_2 : LiftCountCondition_3 := by
  intro finrankInProof_22 hSized updateInProof_19 F _ _ 𝒢 β _ y
  classical
  have hrep := (updateInProof_19 F 𝒢 0 0 0).2.2.1
  refine ⟨⟨fun hy => ?_, fun hlinImpl => ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg b
    have hgi : ∀ i, ∑ c, g c * 𝒢.D i (y c) = 0 := fun i => by simpa using congrFun hg i
    obtain ⟨d, hd⟩ := isIntegralDistinct_2 finrankInProof_22 𝒢.basis hy b
    have hdy : ∀ c, d (y c) = ∑ i, d (𝒢.T i) * 𝒢.D i (y c) := fun c => by
      conv_lhs => rw [hrep d]
      simp
    calc g b = ∑ c, g c * d (y c) := by simp [hd]
      _ = ∑ c, ∑ i, g c * (d (𝒢.T i) * 𝒢.D i (y c)) := by simp_rw [hdy, Finset.mul_sum]
      _ = ∑ i, d (𝒢.T i) * ∑ c, g c * 𝒢.D i (y c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      _ = 0 := by simp [hgi]
  · by_contra hDepPos_3
    obtain ⟨S, i₀, hi₀, hS, halg⟩ := algebraicIndepOnNotMem y hDepPos_3
    set spanUniv_3 : S → 𝒢.K := fun s => y s
    set w : Option S → 𝒢.K := fun o => o.elim (y i₀) spanUniv_3
    have hnot : ¬ AlgebraicIndependent ℚ w := by
      change ¬ AlgebraicIndependent ℚ (fun o : Option S => o.elim (y i₀) spanUniv_3)
      rw [AlgebraicIndependent.option_iff_transcendental (x := spanUniv_3) hS (y i₀), Transcendental, not_not]
      have hr : Set.range spanUniv_3 = y '' S := (Set.image_eq_range _ _).symm
      rw [hr]
      exact halg
    simp only [algebraicIndependent_iff, not_forall] at hnot
    obtain ⟨P, hPz, hP0⟩ := hnot
    obtain ⟨m, hm0, -, hQ, hQ'⟩ := valuationEqOne_21 spanUniv_3 (algebraicIndependent_iff_injective_aeval.mp hS) hP0 hPz
    set Q := (pderiv none)^[m - 1] P
    have hAevalDistinct_6 : aeval w (pderiv none Q) ≠ 0 := by
      rw [← Function.iterate_succ_apply' (pderiv none), Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
      exact hQ'
    set f : Option S → β := fun o => o.elim i₀ Subtype.val
    have hf : Function.Injective f := by
      rintro (_ | ⟨s, hs⟩) (_ | ⟨s', hs'⟩) h
      · rfl
      · simp only [f, Option.elim_none, Option.elim_some] at h
        exact absurd (h ▸ hs') hi₀
      · simp only [f, Option.elim_none, Option.elim_some] at h
        exact absurd (h ▸ hs) hi₀
      · simp only [f, Option.elim_some] at h
        subst h
        rfl
    have hyf : ∀ o, y (f o) = w o := by rintro (_ | _) <;> rfl
    have hcomp := Fintype.linearIndependent_iff.mp (hlinImpl.comp f hf) (fun o => aeval w (pderiv o Q)) (by
      funext i
      have h := mvPolynomialIdentity_9 (𝒢.D i) w Q
      rw [hQ, map_zero] at h
      simpa [hyf, mul_comm] using h.symm) none
    exact hAevalDistinct_6 hcomp
  · intro a X L f uniformPointsHbasisApply hy hyR hfR hkill
    obtain ⟨hsa, hALeL, hX, hH⟩ := uniformPointsHbasisApply
    have hcard : Fintype.card β ≤ 𝒢.s := finrankLeNcard 𝒢.basis hy
    have hCardIdentity_24 : Fintype.card β ≤ 2 ^ a := (hcard.trans hsa).trans a.lt_two_pow_self.le
    have hCardFrame : Fintype.card (Option β) ≤ 2 ^ a := by
      rw [Fintype.card_option]
      have := Nat.lt_two_pow_self (n := a)
      have h2 : a + 1 ≤ 2 ^ a := this
      omega
    have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f := by
      by_contra htrImpl
      have hind : AlgebraicIndependent ℚ (fun o : Option β => o.elim f y) :=
        (hy.option_iff_transcendental f).mpr htrImpl
      obtain ⟨d, hd⟩ := isIntegralDistinct_2 finrankInProof_22 𝒢.basis hind none
      have h1 := hd none
      have h0 := hkill d fun b => by simpa using hd (some b)
      simp only [Option.elim_none, ite_true] at h1
      exact zero_ne_one (h0.symm.trans h1)
    obtain ⟨P, hP0, hPs, hPz⟩ := (hSized a X L 𝒢.s 𝒢.K β 𝒢.T y 𝒢.basis hsa hALeL hX hCardIdentity_24
      fun l => (hyR l).2).2 f hfR.2 hy halg
    have hinj : Function.Injective (aeval y : MvPolynomial β ℤ →ₐ[ℤ] 𝒢.K) :=
      algebraicIndependent_iff_injective_aeval.mp (hy.restrictScalars (K := ℚ) Int.cast_injective)
    obtain ⟨m, hm0, hmdImpl, hQ, hQ'⟩ := valuationEqOne_21 y hinj hP0 hPz
    have hb : m ≤ size (L + dimInProof a 1) := hmdImpl.trans hPs.1
    have hsm1 := pderivLeSupportCoeff_2 none hX hPs (k := m - 1) (by omega)
    have hsmImpl := pderivLeSupportCoeff_2 none hX hPs hb
    have hc : 2 * dimInProof a 1 + 3 ≤ dimInProof a 2 := by
      have h1 : 1000 ≤ dimInProof a 1 := by
        show 1000 ≤ (1000 * (a + 1)) ^ 1
        rw [pow_one]
        omega
      have h2 : dimInProof a 2 = dimInProof a 1 * dimInProof a 1 := by
        show (1000 * (a + 1)) ^ 2 = (1000 * (a + 1)) ^ 1 * (1000 * (a + 1)) ^ 1
        ring
      have h3 : 1000 * dimInProof a 1 ≤ dimInProof a 1 * dimInProof a 1 := Nat.mul_le_mul_right _ h1
      omega
    have hc0 : dimInProof a 0 = 1 := pow_zero _
    refine ⟨(pderiv none)^[m - 1] P, sizeInProof_2 (by omega) (sizeBound_2 (by omega)) hsm1, hQ, ?_⟩
    set w : Option β → 𝒢.K := fun o => o.elim f y
    set L₂ := L + dimInProof a 1 + 2
    have hw : ∀ o, 𝒢.CoeffEvalCondition X L₂ (w o) := by
      rintro (_ | b)
      · exact (updateInProof_19 F 𝒢 a X L).1 X L₂ f (by omega) le_rfl (by omega) hfR
      · exact (updateInProof_19 F 𝒢 a X L).1 X L₂ (y b) (by omega) le_rfl (by omega) (hyR b)
    have hRLeG : 𝒢.CoeffEvalCondition X (L₂ + dimInProof a 1) (aeval w ((pderiv none)^[m] P)) :=
      (updateInProof_19 F 𝒢 a X L₂).2.2.2.1 (Option β) w _ hsa (by omega) hX hCardFrame hw hsmImpl
    have hInsertNotMem : 𝒢.IntermediateFieldValMaskMaskData a X (L₂ + dimInProof a 1) 0 :=
      ⟨hsa, by omega, hX, fun H hH0 hHs => hH H hH0 (sizeInProof_2 (by omega) (sizeBound_2 (by omega)) hHs)⟩
    have hvImpl := ((updateInProof_19 F 𝒢 a X (L₂ + dimInProof a 1)).2.2.2.2.1 _ hInsertNotMem hRLeG).1 hQ'
    rw [mvPolynomialIdentity_3 𝒢.z w fun o => (hw o).1] at hvImpl
    rw [← Function.iterate_succ_apply' (pderiv none), Nat.succ_eq_add_one, Nat.sub_add_cancel hm0]
    exact hvImpl

end Arithmetic.V.SharpForm
