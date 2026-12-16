import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.UnlikelyIntersections.RingKrullDimRingKrullDimEqOfRingEquiv
import P.EllipticTranscendence.UnlikelyIntersections.ArithmeticAction
import P.EllipticTranscendence.PeriodLattices.AevalTower
import P.EllipticTranscendence.PeriodLattices.HyNPosCount
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg
import P.EllipticTranscendence.UnlikelyIntersections.IdealInlCondition
import P.EllipticTranscendence.UnlikelyIntersections.CoefficientNorm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.HeightInequalities.KrullDimLEOneIffOfNoZeroDivisorsTheory

open MvPolynomial

noncomputable section

theorem trdegLeOne {K : Type} [Field K] {σ : Type} [Finite σ] (p : Ideal (MvPolynomial σ K))
    (hp : p.IsPrime) (hdim : ringKrullDim (MvPolynomial σ K ⧸ p) ≤ 1) :
    Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1 := by
  have := hp
  have : IsDomain (MvPolynomial σ K ⧸ p) := Ideal.Quotient.isDomain p
  have : Ring.KrullDimLE 1 (MvPolynomial σ K ⧸ p) :=
    Ring.krullDimLE_iff.mpr (by exact_mod_cast hdim)
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K (MvPolynomial σ K ⧸ p)
  let _ : Algebra (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := g.toRingHom.toAlgebra
  letI : SMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) := Algebra.toSMul
  have : IsScalarTower K (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.commutes r).symm)
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    ⟨fun x => hint x⟩
  have : FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial σ K ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hs : s ≤ 1 := by
    by_contra hs
    push Not at hs
    let i0 : Fin s := ⟨0, by omega⟩
    let i1Impl : Fin s := ⟨1, hs⟩
    have h01Impl : i1Impl ≠ i0 := by simp [i0, i1Impl, Fin.ext_iff]
    let mvPolynomialAeval_74 : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K := aeval (Function.update X i0 0)
    let mvPolynomialInProof_1022 : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s) K :=
      aeval (Function.update (Function.update X i0 0) i1Impl 0)
    have hcomp : mvPolynomialInProof_1022 = mvPolynomialInProof_1022.comp mvPolynomialAeval_74 := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j = i0
      · subst hj
        simp [mvPolynomialAeval_74, mvPolynomialInProof_1022, Function.update_apply]
      · simp [mvPolynomialAeval_74, mvPolynomialInProof_1022, Function.update_apply, hj]
    have hle : RingHom.ker mvPolynomialAeval_74 ≤ RingHom.ker mvPolynomialInProof_1022 := by
      intro f hf
      rw [RingHom.mem_ker] at hf ⊢
      rw [hcomp, AlgHom.comp_apply, hf, map_zero]
    have hNeInProof : RingHom.ker mvPolynomialAeval_74 ≠ RingHom.ker mvPolynomialInProof_1022 := by
      intro h
      have h2 : X i1Impl ∈ RingHom.ker mvPolynomialInProof_1022 := by
        rw [RingHom.mem_ker]
        simp [mvPolynomialInProof_1022]
      rw [← h, RingHom.mem_ker] at h2
      simp [mvPolynomialAeval_74, h01Impl] at h2
    have hbot : RingHom.ker mvPolynomialAeval_74 ≠ ⊥ := by
      intro h
      have h1 : X i0 ∈ RingHom.ker mvPolynomialAeval_74 := by
        rw [RingHom.mem_ker]
        simp [mvPolynomialAeval_74]
      rw [h, Ideal.mem_bot] at h1
      exact X_ne_zero i0 h1
    have := RingHom.ker_isPrime mvPolynomialAeval_74
    have hc0 : (⊥ : Ideal (MvPolynomial σ K ⧸ p)).under (MvPolynomial (Fin s) K) = ⊥ := by
      rw [Ideal.under_def]; exact Ideal.comap_bot_of_injective _ hinj
    obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker mvPolynomialAeval_74)
      (⊥ : Ideal (MvPolynomial σ K ⧸ p)) (by rw [hc0]; exact bot_le)
    have hQne : Q ≠ ⊥ := by
      intro h
      rw [h, hc0] at hQc
      exact hbot hQc.symm
    have := hQ.isMaximal_of_ne_bot hQne
    have hm := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := MvPolynomial (Fin s) K) Q
    rw [hQc] at hm
    exact hNeInProof (hm.eq_of_le (RingHom.ker_isPrime mvPolynomialInProof_1022).ne_top hle)
  have htrImpl := trdeg_add_eq K (MvPolynomial (Fin s) K) (A := MvPolynomial σ K ⧸ p)
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] at htrImpl
  rw [← htrImpl]
  simp only [Cardinal.mk_fin, Cardinal.lift_id]
  exact_mod_cast hs

theorem polynomialAevalTower {K R : Type} [Field K] [CommRing R] [Algebra K R] (a y : R)
    (H : Polynomial (Polynomial K)) :
    Polynomial.aevalTower (Polynomial.aeval (R := K) a) y H =
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K R) a) y := by
  have h : ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) =
      Polynomial.eval₂RingHom (algebraMap K R) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  show H.eval₂ ((Polynomial.aeval (R := K) a : Polynomial K →ₐ[K] R) : Polynomial K →+* R) y = _
  rw [h]

theorem hNeEval {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K))
    (htrImpl : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K) :
    ∃ H : Polynomial (Polynomial K), H ≠ 0 ∧
      H.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  by_contra hcon
  push Not at hcon
  let ψ := (Ideal.Quotient.mkₐ K p).comp
    (Polynomial.aevalTower (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F)
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hNeInProof
    apply hcon P hNeInProof
    have h : Ideal.Quotient.mk p (Polynomial.aevalTower
        (Polynomial.aeval (R := K) (X v : MvPolynomial σ K)) F P) = 0 := hP
    rw [← polynomialAevalTower]
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  have h2 := trdeg_le_of_injective ψ hinj
  rw [JInvariantUnlikelyIntersections.E.IsMaximalOfNeBotKrullDimLEIffTheory.trdegIdentity_7] at h2
  have h3 := h2.trans htrImpl
  norm_num at h3

theorem evalDistinct_32 {K R : Type} [Field K] [CommRing R] (p : Ideal R) (hp : p.IsPrime)
    (φ : Polynomial K →+* R) (F : R) (hF : F ∉ p) :
    ∀ (d : ℕ) (H : Polynomial (Polynomial K)), H.natDegree = d → H ≠ 0 → H.eval₂ φ F ∈ p →
      ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧ φ w + F * G.eval₂ φ F ∈ p := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro H hd hH hmem
    have hsplit : H.eval₂ φ F = F * H.divX.eval₂ φ F + φ (H.coeff 0) := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add H]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
    by_cases h0 : H.coeff 0 = 0
    · have hdivImpl : H.divX ≠ 0 := by
        intro h
        rw [Polynomial.divX_eq_zero_iff, h0, map_zero] at h
        exact hH h
      have hmemImpl : H.divX.eval₂ φ F ∈ p := by
        rw [hsplit, h0, map_zero, add_zero] at hmem
        exact (hp.mem_or_mem hmem).resolve_left hF
      have hdegImpl : H.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hd]
        have hpos : 0 < H.natDegree := by
          by_contra hz
          push Not at hz
          have hc := Polynomial.eq_C_of_natDegree_eq_zero (p := H) (by omega)
          rw [h0, map_zero] at hc
          exact hH hc
        omega
      exact ih _ hdegImpl H.divX rfl hdivImpl hmemImpl
    · refine ⟨H.coeff 0, H.divX, h0, ?_⟩
      rw [hsplit] at hmem
      rwa [add_comm] at hmem

theorem wNePolynomial {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K)) (hp : p.IsPrime)
    (htrImpl : Algebra.trdeg K (MvPolynomial σ K ⧸ p) ≤ 1) (v : σ) (F : MvPolynomial σ K)
    (hF : F ∉ p) :
    ∃ (w : Polynomial K) (G : Polynomial (Polynomial K)), w ≠ 0 ∧
      Polynomial.aeval (X v : MvPolynomial σ K) w +
        F * G.eval₂ (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v)) F ∈ p := by
  obtain ⟨H, hH, hmem⟩ := hNeEval p htrImpl v F
  obtain ⟨w, G, hw, hG⟩ := evalDistinct_32 p hp _ F hF _ H rfl hH hmem
  refine ⟨w, G, hw, ?_⟩
  rw [Polynomial.aeval_def]
  exact hG

theorem polynomialEqEval_15 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (P : Polynomial (Polynomial K)) (a y : S) :
    Polynomial.evalEval a y (P.map (Polynomial.mapRingHom (algebraMap K S))) =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) a) y := by
  have hc : (Polynomial.evalRingHom a).comp (Polynomial.mapRingHom (algebraMap K S)) =
      Polynomial.eval₂RingHom (algebraMap K S) a := by
    apply Polynomial.ringHom_ext
    · intro b
      simp
    · simp
  unfold Polynomial.evalEval
  rw [Polynomial.eval_map]
  have h2 := Polynomial.hom_eval₂ P (Polynomial.mapRingHom (algebraMap K S))
    (Polynomial.evalRingHom a) (Polynomial.C y)
  rw [Polynomial.coe_evalRingHom] at h2
  rw [h2, hc]
  simp

theorem polynomialEval_12 : UnlikelyIntersections.HeightInequalities.TorsionValuationSubringCondition := by
  intro n k p hp v _ F hF
  have htrImpl := trdegLeOne p hp.1 hp.2.1.le
  obtain ⟨w, G, hw, hG⟩ := wNePolynomial p hp.1 htrImpl v F hF
  refine ⟨w, -G, hw, ?_⟩
  rw [polynomialEqEval_15, Polynomial.eval₂_neg, mul_neg, sub_neg_eq_add]
  exact hG

theorem mvPolynomialEqPolynomial_13 {K S : Type} [Field K] [CommRing S] [Algebra K S] {σ : Type}
    (P : σ → S) (v : σ) (w : Polynomial K) (F : MvPolynomial σ K) (G : Polynomial (Polynomial K)) :
    MvPolynomial.aeval P (Polynomial.aeval (X v : MvPolynomial σ K) w -
        F * Polynomial.evalEval (X v) F
          (G.map (Polynomial.mapRingHom (algebraMap K (MvPolynomial σ K))))) =
      Polynomial.aeval (P v) w - MvPolynomial.aeval P F *
        G.eval₂ (Polynomial.eval₂RingHom (algebraMap K S) (P v)) (MvPolynomial.aeval P F) := by
  rw [map_sub, map_mul, polynomialEqEval_15, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  congr 2
  have h2 := Polynomial.hom_eval₂ G (Polynomial.eval₂RingHom (algebraMap K (MvPolynomial σ K)) (X v))
    ((MvPolynomial.aeval P : MvPolynomial σ K →ₐ[K] S) : MvPolynomial σ K →+* S) F
  simp only [RingHom.coe_coe] at h2
  rw [h2]
  congr 1
  apply Polynomial.ringHom_ext
  · intro b
    simp
  · simp

theorem polynomialEqZero_2 (evalEvalInProof_14 : TorsionValuationSubringCondition) {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) (hp : IsPrimeRingKrullDimCondition p) (F : MvPolynomialAlgebraicNumbersCarrier n k)
    (hF : F ∉ p) (v : Fin n ⊕ Fin k) : ∃ w : Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl, w ≠ 0 ∧
      ∀ P ∈ mvPolynomialAeval_5 p, MvPolynomial.aeval P F = 0 → Polynomial.aeval (P v) w = 0 := by
  by_cases hvImpl : v ∈ setoidSmul p
  · obtain ⟨w, G, hw, hG⟩ := evalEvalInProof_14 n k p hp v hvImpl F hF
    refine ⟨w, hw, fun P hP overInProof_24 => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ hG
    rw [mvPolynomialEqPolynomial_13, overInProof_24, zero_mul, sub_zero] at h
    exact h
  · have hv' : ∃ a : JInvariantUnlikelyIntersections.AlgebraicNumbersImpl, (MvPolynomial.X v - MvPolynomial.C a : MvPolynomialAlgebraicNumbersCarrier n k) ∈ p := by
      by_contra hc
      push Not at hc
      exact hvImpl hc
    obtain ⟨a, ha⟩ := hv'
    refine ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, fun P hP _ => ?_⟩
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ ha
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    exact h

theorem polynomialIdentity_106 (w : Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) (hw : w ≠ 0) :
    {z : ℂ | Polynomial.aeval z w = 0}.Finite := by
  have hm : w.map (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ).injective).2 hw
  refine (Polynomial.finite_setOfPred_isRoot hm).subset ?_
  intro z hz
  have hz' : Polynomial.aeval z w = 0 := hz
  show Polynomial.IsRoot _ z
  rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hz'

theorem isAlgebraicInProof_96 (w : Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) (hw : w ≠ 0) (z : ℂ)
    (hz : Polynomial.aeval z w = 0) : IsAlgebraic ℚ z := by
  rw [Polynomial.aeval_def] at hz
  obtain ⟨b, hb⟩ := JInvariantUnlikelyIntersections.E.IsMaximalOfNeBotKrullDimLEIffTheory.algebraMapEqA_12 w hw z hz
  rw [← hb]
  exact mem_algebraicClosure_iff.1 b.2

theorem isAlgebraicPolynomial (evalEvalInProof_14 : TorsionValuationSubringCondition) : IdealMvPolynomialCondition := by
  intro n k p hp F hF
  choose w hw hwP using polynomialEqZero_2 evalEvalInProof_14 p hp F hF
  refine ⟨?_, fun P hP overInProof_24 v => isAlgebraicInProof_96 (w v) (hw v) _ (hwP v P hP overInProof_24)⟩
  refine (Set.Finite.pi (t := fun v => {z : ℂ | Polynomial.aeval z (w v) = 0})
    (fun v => polynomialIdentity_106 (w v) (hw v))).subset ?_
  intro P hP
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
  exact fun v => hwP v P hP.1 hP.2

theorem polynomialEval_9 : UnlikelyIntersections.HeightInequalities.IdealMvPolynomialCondition := isAlgebraicPolynomial polynomialEval_12

theorem hiAlgebraicNumbers (evalEvalInProof_14 : TorsionValuationSubringCondition) : IdealInlCondition_3 := by
  intro n k p hp hex x
  obtain ⟨i, hi⟩ := hex
  have hi' : ∀ a : JInvariantUnlikelyIntersections.AlgebraicNumbersImpl, (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : MvPolynomialAlgebraicNumbersCarrier n k) ∉ p := hi
  by_cases hc : ∃ a : JInvariantUnlikelyIntersections.AlgebraicNumbersImpl, algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ a = x i
  · obtain ⟨a, ha⟩ := hc
    refine ((isAlgebraicPolynomial evalEvalInProof_14 n k p hp _ (hi' a)).1).subset ?_
    intro P hP
    refine ⟨hP.1, ?_⟩
    have h2 : P (Sum.inl i) = x i := congrFun hP.2 i
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, h2, ha, sub_self]
  · push Not at hc
    have key : ∀ j : Fin k, ∃ q : Polynomial ℂ, q ≠ 0 ∧
        ∀ P ∈ mvPolynomialAeval_5 p, inlInProof_26 P = x → q.eval (P (Sum.inr j)) = 0 := by
      intro j
      obtain ⟨w, G, hw, hG⟩ := evalEvalInProof_14 n k p hp _ hi _ (hp.2.2 j)
      let Hp : Polynomial (Polynomial JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) := Polynomial.C w - Polynomial.X * G
      have hHp : Hp ≠ 0 := by
        intro h
        have h0 := congrArg (fun q => q.coeff 0) h
        simp only [Hp, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          sub_zero, Polynomial.coeff_zero] at h0
        exact hw h0
      refine ⟨Hp.map (Polynomial.eval₂RingHom (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ) (x i)),
        JInvariantUnlikelyIntersections.E.IsMaximalOfNeBotKrullDimLEIffTheory.polynomialNeZero_7 Hp hHp (x i) hc, fun P hP hx => ?_⟩
      have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
      have h := hP' _ hG
      rw [mvPolynomialEqPolynomial_13, MvPolynomial.aeval_X] at h
      have h2 : P (Sum.inl i) = x i := congrFun hx i
      rw [h2] at h
      rw [Polynomial.eval_map]
      simp only [Hp, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact h
    choose q hq hqPImpl using key
    let t : Fin n ⊕ Fin k → Set ℂ :=
      fun v => Sum.elim (fun j => ({x j} : Set ℂ)) (fun j => {z | (q j).eval z = 0}) v
    refine (Set.Finite.pi (t := t) ?_).subset ?_
    · intro v
      cases v with
      | inl j => exact Set.finite_singleton _
      | inr j =>
        refine (Polynomial.finite_setOfPred_isRoot (hq j)).subset ?_
        intro z hz
        exact hz
    · intro P hP
      simp only [Set.mem_pi, Set.mem_univ, true_implies]
      intro v
      cases v with
      | inl j =>
        show P (Sum.inl j) ∈ ({x j} : Set ℂ)
        exact congrFun hP.2 j
      | inr j => exact hqPImpl j P hP.1 hP.2

theorem polynomialEval_16 : UnlikelyIntersections.HeightInequalities.IdealInlCondition_3 := hiAlgebraicNumbers polynomialEval_12

theorem algebraMapEqInl {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ algebraicNumbersMvPolynomial p) :
    ∃ x ∈ JInvariantUnlikelyIntersections.mvPolynomialEval_8 (pXImpl p), ∀ i : Fin n, algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ (x i) = P (Sum.inl i) := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  refine ⟨fun i => Q (Sum.inl i), ?_, fun i => rfl⟩
  intro F hF
  have h := hQ _ (Ideal.mem_comap.mp hF)
  rw [MvPolynomial.eval_rename] at h
  exact h

theorem idealCondition_27 : UnlikelyIntersections.HeightInequalities.IdealCondition_7 := by
  intro n k p hp
  refine ⟨fun i c hc => ?_, fun i i' N hii' => ?_⟩
  · obtain ⟨P, hP, hNeInProof⟩ := hp.1 i c hc
    obtain ⟨x, hx, hxP⟩ := algebraMapEqInl p P hP
    exact ⟨x, hx, by rw [hxP]; exact hNeInProof⟩
  · obtain ⟨P, hP, hNeInProof⟩ := hp.2.1 i i' N hii'
    obtain ⟨x, hx, hxP⟩ := algebraMapEqInl p P hP
    exact ⟨x, hx, by rw [hxP, hxP]; exact hNeInProof⟩

theorem algebraicNumbersMvPolynomial_2 : UnlikelyIntersections.HeightInequalities.IdealInlCondition := by
  intro n k p hp hnc
  have hc : ∀ i : Fin n, ∃ a : JInvariantUnlikelyIntersections.AlgebraicNumbersImpl,
      (MvPolynomial.X (Sum.inl i) - MvPolynomial.C a : MvPolynomialAlgebraicNumbersCarrier n k) ∈ p := by
    intro i
    by_contra h
    push Not at h
    exact hnc i h
  choose a ha using hc
  have hV : ∀ P ∈ algebraicNumbersMvPolynomial p, ∀ i, P (Sum.inl i) = algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ (a i) := by
    rintro P ⟨Q, hQ, -, rfl⟩ i
    have h := hQ _ (ha i)
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h
    show algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ (Q (Sum.inl i)) = _
    rw [h]
  have hG : ∀ P ∈ mvPolynomialAeval_5 p, ∀ i, P (Sum.inl i) = algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ (a i) := by
    intro P hP i
    have hP' : ∀ F ∈ p, MvPolynomial.aeval P F = 0 := hP
    have h := hP' _ (ha i)
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h
    exact h
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hP, i, i', i₂, i₂', -, hc1, -⟩
  unfold JInvariantUnlikelyIntersections.IsCMCondition_2 at hc1
  split_ifs at hc1 with hii
  · rw [show inlInProof_26 P i = algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ (a i) from hG P hP i] at hc1
    obtain ⟨P', hP', hNeInProof⟩ := hp.1 i _ hc1
    exact hNeInProof (hV P' hP' i)
  · obtain ⟨N, hN⟩ := hc1
    rw [show inlInProof_26 P i = algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ (a i) from hG P hP i,
      show inlInProof_26 P i' = algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ℂ (a i') from hG P hP i'] at hN
    obtain ⟨P', hP', hNeInProof⟩ := hp.2.1 i i' N hii
    apply hNeInProof
    rw [hV P' hP' i, hV P' hP' i']
    exact hN

theorem hconstInl : UnlikelyIntersections.HeightInequalities.IdealConditionSubalgebraCondition := by
  intro hZP hcon hns himgImpl hSLeUniv hconst A B hA hU n k p hp hconstInProof_7
  by_cases hi : ∃ i : Fin n, Sum.inl i ∈ setoidSmul p
  · obtain ⟨hprime, hdim⟩ := hcon n k p hp hi
    have hfin := hZP A B hA hU JInvariantUnlikelyIntersections.AlgebraicNumbersImpl n (pXImpl p) hprime hdim (hns n k p hconstInProof_7)
    refine (hfin.biUnion (t := fun x => {P | P ∈ mvPolynomialAeval_5 p ∧ inlInProof_26 P = x})
      (fun x _ => hSLeUniv n k p hp hi x)).subset ?_
    intro P hP
    obtain ⟨hIntermediateFieldIdentity, i1Impl, i1', i2Impl, hIntegrableOnEqBy_4, hNeInProof, h1, h2⟩ := hP
    simp only [Set.mem_iUnion]
    exact ⟨inlInProof_26 P, ⟨himgImpl n k p P hIntermediateFieldIdentity, i1Impl, i1', i2Impl, hIntegrableOnEqBy_4, hNeInProof, h1, h2⟩, hIntermediateFieldIdentity, rfl⟩
  · push Not at hi
    rw [hconst n k p hconstInProof_7 hi]
    exact Set.finite_empty

theorem isMaximalInProof_5 {σ : Type} (Q : Ideal (MvPolynomial σ JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)) (hQ : Q.IsPrime)
    (a : σ → JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) (ha : ∀ i, MvPolynomial.X i - MvPolynomial.C (a i) ∈ Q) : Q.IsMaximal := by
  have hsub : ∀ g : MvPolynomial σ JInvariantUnlikelyIntersections.AlgebraicNumbersImpl, g - MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add g h hg hh =>
      convert Q.add_mem hg hh using 1
      simp only [map_add]
      ring
    | mul_X g i hg =>
      have e : g * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval a (g * MvPolynomial.X i)) =
          (g - MvPolynomial.C (MvPolynomial.eval a g)) * MvPolynomial.X i +
            MvPolynomial.C (MvPolynomial.eval a g) * (MvPolynomial.X i - MvPolynomial.C (a i)) := by
        simp only [map_mul, MvPolynomial.eval_X]
        ring
      rw [e]
      exact Q.add_mem (Q.mul_mem_right _ hg) (Q.mul_mem_left _ (ha i))
  have heq : Q = RingHom.ker (MvPolynomial.eval a) := by
    ext g
    rw [RingHom.mem_ker]
    constructor
    · intro hg
      by_contra hNeInProof
      apply hQ.ne_top
      have hC : MvPolynomial.C (MvPolynomial.eval a g) ∈ Q := by
        have h := Q.sub_mem hg (hsub g)
        simpa using h
      exact Q.eq_top_of_isUnit_mem hC ((isUnit_iff_ne_zero.2 hNeInProof).map MvPolynomial.C)
    · intro hg
      have h := hsub g
      rwa [hg, map_zero, sub_zero] at h
  rw [heq]
  exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp⟩)

theorem isMaximalInProof_4 {n k : ℕ} (p : Ideal (MvPolynomialAlgebraicNumbersCarrier n k)) (hp : IsPrimeRingKrullDimCondition p)
    (Q : Ideal (MvPolynomial (Fin n) JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)) (hQ : Q.IsPrime) (hle : pXImpl p ≤ Q)
    (f : MvPolynomial (Fin n) JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) (hfQImpl : f ∈ Q) (hfp : f ∉ pXImpl p) : Q.IsMaximal := by
  have hTraceIdentity_6 := trdegLeOne p hp.1 hp.2.1.le
  have hpX := isPrimeInProof_12 p hp
  have hTrdegEqBy_4 : Algebra.trdeg JInvariantUnlikelyIntersections.AlgebraicNumbersImpl (MvPolynomial (Fin n) JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ⧸ pXImpl p) ≤ 1 := by
    refine le_trans (trdeg_le_of_injective (Ideal.quotientMapₐ p
      (MvPolynomial.rename (R := JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) (Sum.inl : Fin n → Fin n ⊕ Fin k)) le_rfl) ?_) hTraceIdentity_6
    exact Ideal.quotientMap_injective' (H := le_rfl) le_rfl
  have hx : ∀ i : Fin n, ∃ a : JInvariantUnlikelyIntersections.AlgebraicNumbersImpl, (MvPolynomial.X i - MvPolynomial.C a) ∈ Q := by
    intro i
    obtain ⟨w, G, hw, hG⟩ := wNePolynomial (pXImpl p) hpX hTrdegEqBy_4 i f hfp
    have hSubalgebraEqLog : Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) JInvariantUnlikelyIntersections.AlgebraicNumbersImpl) w ∈ Q := by
      have h1 := hle hG
      have h2 := Q.mul_mem_right
        (G.eval₂ (Polynomial.eval₂RingHom (algebraMap JInvariantUnlikelyIntersections.AlgebraicNumbersImpl (MvPolynomial (Fin n) JInvariantUnlikelyIntersections.AlgebraicNumbersImpl))
          (MvPolynomial.X i)) f) hfQImpl
      have h3 := Q.sub_mem h1 h2
      simpa using h3
    rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at hSubalgebraEqLog
    rcases hQ.mem_or_mem hSubalgebraEqLog with h | h
    · exfalso
      apply hQ.ne_top
      refine Q.eq_top_of_isUnit_mem h ?_
      rw [Polynomial.aeval_C]
      exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
    · obtain ⟨q, hq, hqQ⟩ := (hQ.multiset_prod_mem_iff_exists_mem _).1 h
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
      refine ⟨r, ?_⟩
      simpa using hqQ
  choose a ha using hx
  exact isMaximalInProof_5 Q hQ a ha

theorem dEqOne {d : WithBot ℕ∞} (h1 : d ≤ 1) (h0 : ¬ d ≤ 0) : d = 1 := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd bot_le h0
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h1Impl : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe, top_le_iff] at h1Impl
      exact ENat.top_ne_one h1Impl.symm
    | coe m =>
      norm_cast at h1 h0 ⊢
      omega

theorem algebraicNumbersMvPolynomial_3 : UnlikelyIntersections.HeightInequalities.IdealInlCondition_2 := by
  intro n k p hp hex
  obtain ⟨i0, hi0Impl⟩ := hex
  have hMvPolynomialIdentity_9 : ∀ a : JInvariantUnlikelyIntersections.AlgebraicNumbersImpl, (MvPolynomial.X (Sum.inl i0) - MvPolynomial.C a : MvPolynomialAlgebraicNumbersCarrier n k) ∉ p := hi0Impl
  have hpX := isPrimeInProof_12 p hp
  refine ⟨hpX, ?_⟩
  have : IsDomain (MvPolynomial (Fin n) JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ⧸ pXImpl p) := Ideal.Quotient.isDomain _
  have hle1 : Ring.KrullDimLE 1 (MvPolynomial (Fin n) JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ⧸ pXImpl p) := by
    rw [Ring.krullDimLE_one_iff_of_noZeroDivisors]
    intro I hI hIp
    let Q := I.comap (Ideal.Quotient.mk (pXImpl p))
    have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨z, hzI, hz0Impl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hfQImpl : f ∈ Q := hzI
    have hfp : f ∉ pXImpl p := fun h => hz0Impl (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have hKrullDimLE : pXImpl p ≤ Q := fun g hg => by
      show Ideal.Quotient.mk _ g ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hg]
      exact I.zero_mem
    have isMaximalInProof_12 := isMaximalInProof_4 p hp Q hQp hKrullDimLE f hfQImpl hfp
    have hk : RingHom.ker (Ideal.Quotient.mk (pXImpl p)) ≤ Q := by
      rw [Ideal.mk_ker]
      exact hKrullDimLE
    have hmapImpl := Ideal.IsMaximal.map_of_surjective_of_ker_le
      (f := Ideal.Quotient.mk (pXImpl p)) Ideal.Quotient.mk_surjective hk
    rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmapImpl
  have hnot : ¬ Ring.KrullDimLE 0 (MvPolynomial (Fin n) JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ⧸ pXImpl p) := by
    intro h0
    have hfieldImpl := Ring.KrullDimLE.isField_of_isDomain (R := MvPolynomial (Fin n) JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ⧸ pXImpl p)
    have hmax : (pXImpl p).IsMaximal := Ideal.Quotient.maximal_of_isField _ hfieldImpl
    obtain ⟨x, hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := JInvariantUnlikelyIntersections.AlgebraicNumbersImpl)).1 hmax
    have hm : MvPolynomial.X i0 - MvPolynomial.C (x i0) ∈ pXImpl p := by
      rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
    have h := Ideal.mem_comap.1 hm
    exact hMvPolynomialIdentity_9 (x i0) (by simpa using h)
  have h1 : ringKrullDim (MvPolynomial (Fin n) JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ⧸ pXImpl p) ≤ 1 := by
    exact_mod_cast Ring.krullDimLE_iff.1 hle1
  have h0 : ¬ ringKrullDim (MvPolynomial (Fin n) JInvariantUnlikelyIntersections.AlgebraicNumbersImpl ⧸ pXImpl p) ≤ 0 := fun h =>
    hnot (Ring.krullDimLE_iff.2 (by exact_mod_cast h))
  exact dEqOne h1 h0

theorem krullDimLE : UnlikelyIntersections.HeightInequalities.EvalEvalCondition_5 := fun _ => algebraicNumbersMvPolynomial_3

theorem subalgebraInProof_251 : UnlikelyIntersections.subalgebraInProof_6 :=
  hconstInl JInvariantUnlikelyIntersections.Top.hyNPosCount algebraicNumbersMvPolynomial_3 idealCondition_27 UnlikelyIntersections.HeightInequalities.hPMvPolynomial
    polynomialEval_16 algebraicNumbersMvPolynomial_2

end

end UnlikelyIntersections.HeightInequalities.KrullDimLEOneIffOfNoZeroDivisorsTheory
