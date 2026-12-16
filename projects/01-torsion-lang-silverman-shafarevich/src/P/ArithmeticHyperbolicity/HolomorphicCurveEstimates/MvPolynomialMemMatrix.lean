import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.SubmatrixDet

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.VecMulVecStarTheory

namespace Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.ExistsContinuousSumOneOfIsOpenIsTheory

open Arithmetic.Hyperbolic

variable {N R : ℕ}

private def dualNumber_2 (y : Space N) : Fin N × Fin N → ℂ := fun p => y p.1 * star (y p.2)

private lemma continuousDualNumber : Continuous (dualNumber_2 (N := N)) := by
  unfold dualNumber_2
  fun_prop

private lemma normIdentity_75 {y y' : Space N} (hy : detIdentity y = 1) (hy' : detIdentity y' = 1)
    (h : dualNumber_2 y = dualNumber_2 y') : ∃ a : ℂ, ‖a‖ = 1 ∧ y' = a • y := by
  set a : ℂ := ∑ l, y' l * star (y l) with ha
  have hsq : ∀ v : Space N, (∑ l, v l * star (v l)) = ((detIdentity v : ℝ) : ℂ) := by
    intro v
    simp only [detIdentity, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact Complex.mul_conj' _
  have hCoords : y' = a • y := by
    funext p
    have hp : ∀ l, y' l * star (y l) * y p = y' l * (y' p * star (y' l)) := by
      intro l
      have := congrFun h (p, l)
      simp only [dualNumber_2] at this
      rw [← this]
      ring
    simp only [Pi.smul_apply, smul_eq_mul, ha, Finset.sum_mul, hp]
    have := hsq y'
    rw [hy', Complex.ofReal_one] at this
    calc y' p = y' p * ∑ l, y' l * star (y' l) := by rw [this, mul_one]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨a, ?_, hCoords⟩
  have hn : detIdentity y' = ‖a‖ ^ 2 * detIdentity y := by
    rw [hCoords]
    simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [hy, hy', mul_one] at hn
  have h0 : 0 ≤ ‖a‖ := norm_nonneg a
  nlinarith [sq_nonneg (‖a‖ - 1), sq_nonneg (‖a‖ + 1)]

private lemma mvPolynomialEqStar (y : Space N) (Q : MvPolynomial (Fin N × Fin N) ℂ) :
    MvPolynomial.eval (dualNumber_2 y) (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q)) =
      star (MvPolynomial.eval (dualNumber_2 y) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp_all
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.eval_X, hp, star_mul]
    simp [dualNumber_2, mul_comm]

private lemma mvPolynomialStrictBound_3 {K : Set (Fin N × Fin N → ℂ)} (hK : IsCompact K)
    (hKs : ∀ M ∈ K, ∀ p, star (M p) = M p.swap) (g : (Fin N × Fin N → ℂ) → ℂ) (hg : ContinuousOn g K)
    {ε : ℝ} (hε : 0 < ε) : ∃ P : MvPolynomial (Fin N × Fin N) ℂ, ∀ M ∈ K, ‖MvPolynomial.eval M P - g M‖ < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let coords : Fin N × Fin N → C(K, ℂ) := fun p => ⟨fun M => M.1 p, (continuous_apply p).comp continuous_subtype_val⟩
  have heval : ∀ (Q : MvPolynomial (Fin N × Fin N) ℂ) (M : K),
      MvPolynomial.aeval coords Q M = MvPolynomial.eval M.1 Q := by
    intro Q M
    induction Q using MvPolynomial.induction_on with
    | C a => simp [Algebra.algebraMap_eq_smul_one]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, coords]
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { (MvPolynomial.aeval coords).range with
      star_mem' := by
        rintro f ⟨Q, rfl⟩
        refine ⟨MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q), ?_⟩
        ext M
        change MvPolynomial.aeval coords _ M = star (MvPolynomial.aeval coords Q M)
        rw [heval, heval]
        obtain ⟨M, hM⟩ := M
        have hOrderOfEqP : ∀ Q' : MvPolynomial (Fin N × Fin N) ℂ,
            MvPolynomial.eval M (MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) Q')) =
              star (MvPolynomial.eval M Q') := by
          intro Q'
          induction Q' using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp_all
          | mul_X p i hp =>
            simp only [map_mul, MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.eval_X, hp, star_mul]
            rw [hKs M hM i, mul_comm]
        exact hOrderOfEqP Q }
  have hsep : A.SeparatesPoints := by
    intro M M' hNeInProof
    have : M.1 ≠ M'.1 := fun h => hNeInProof (Subtype.ext h)
    obtain ⟨p, hp⟩ := Function.ne_iff.mp this
    refine ⟨coords p, ⟨coords p, ⟨MvPolynomial.X p, by simp⟩, rfl⟩, hp⟩
  have hdenseImpl := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let dotProductInProof : C(K, ℂ) := ⟨K.domRestrict g, hg.domRestrict⟩
  have hmem : dotProductInProof ∈ closure (A : Set C(K, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hdenseImpl]
    trivial
  obtain ⟨b, hMem_21, hb⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨Q, rfl⟩ := hMem_21
  refine ⟨Q, fun M hM => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := dotProductInProof) (g := MvPolynomial.aeval coords Q) ⟨M, hM⟩
  rw [heval, dist_comm, dist_eq_norm] at h1
  exact lt_of_le_of_lt h1 hb

private lemma matrixMemDualNumber {S : Set (Space N)} (hS : IsCompact S)
    (hS1 : ∀ y ∈ S, detIdentity y = 1) (G : Space N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ G y c})
    (hloc : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ y' in 𝓝 y, y' ∈ S → G y' c)
    (hNeInProof : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ G y c)
    (complexInProof_22 : ∀ y ∈ S, ∀ c, G y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S → G (a • y) c) :
    ∃ F : (Fin N × Fin N → ℂ) → Matrix (Fin R) (Fin R) ℂ, Continuous F ∧
      ∀ y ∈ S, (F (dualNumber_2 y)).IsHermitian ∧ G y (F (dualNumber_2 y)) := by
  classical
  choose! c0 coordsInProof_2 coordsInProof using hNeInProof
  let V : Space N → Set (Space N) := fun y => {z | ∀ᶠ z' in 𝓝 z, z' ∈ S → G z' (c0 y)}
  have hVo : ∀ y, IsOpen (V y) := fun y => isOpen_setOfPred_eventually_nhds
  let O : S → Set (Fin N × Fin N → ℂ) := fun y => (dualNumber_2 '' (S \ V y))ᶜ
  have hOo : ∀ y, IsOpen (O y) := fun y =>
    ((hS.diff (hVo y)).image continuousDualNumber).isClosed.isOpen_compl
  have hgood : ∀ (y : S), ∀ z ∈ S, dualNumber_2 z ∈ O y → G z (c0 y) := by
    intro y z hz hzO
    have hzV : z ∈ V y := by
      by_contra hn
      exact hzO ⟨z, ⟨hz, hn⟩, rfl⟩
    exact hzV.self_of_nhds hz
  have hcover : dualNumber_2 '' S ⊆ ⋃ y : S, O y := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    rintro ⟨w, ⟨hw, hwV⟩, hwz⟩
    obtain ⟨a, ha, rfl⟩ := normIdentity_75 (hS1 z hz) (hS1 w hw) hwz.symm
    exact hwV (hloc _ hw _ (complexInProof_22 z hz _ (coordsInProof z hz) a ha hw))
  obtain ⟨t, ht⟩ := (hS.image continuousDualNumber).elim_finite_subcover O hOo hcover
  let ι : Fin t.card → S := fun k => (t.equivFin.symm k : S)
  have hDualNumberEqBy_2 : dualNumber_2 '' S ⊆ ⋃ k, O (ι k) := by
    intro M hM
    obtain ⟨y, hytImpl, hyO⟩ := mem_iUnion₂.mp (ht hM)
    exact mem_iUnion.mpr ⟨t.equivFin ⟨y, hytImpl⟩, by simpa [ι] using hyO⟩
  obtain ⟨f, hExpEqBy_52, hSupportIdentity, hf01, -⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun k => hOo (ι k)) (hS.image continuousDualNumber) hDualNumberEqBy_2
  refine ⟨fun M => ∑ k, f k M • c0 (ι k), ?_, fun y hy => ?_⟩
  · exact continuous_finsetSum _ fun k _ => (f k).continuous.smul continuous_const
  · have hsum : ∑ k, f k (dualNumber_2 y) = 1 := by
      have := hSupportIdentity ⟨y, hy, rfl⟩
      simpa using this
    set T := Finset.univ.filter fun k => f k (dualNumber_2 y) ≠ 0
    have h1 : ∑ k ∈ T, f k (dualNumber_2 y) • c0 (ι k) = ∑ k, f k (dualNumber_2 y) • c0 (ι k) :=
      Finset.sum_filter_of_ne fun k _ hk h0 => hk (by rw [h0, zero_smul])
    have h2 : ∑ k ∈ T, f k (dualNumber_2 y) = 1 := by
      rw [Finset.sum_filter_ne_zero, hsum]
    have hmem := (hconv y hy).sum_mem (t := T) (fun k _ => (hf01 k _).1) h2 (fun k hk => by
      have hk' : f k (dualNumber_2 y) ≠ 0 := (Finset.mem_filter.mp hk).2
      have : dualNumber_2 y ∈ O (ι k) := hExpEqBy_52 k (subset_tsupport _ hk')
      exact ⟨coordsInProof_2 _ (ι k).2, hgood (ι k) y hy this⟩)
    rw [h1] at hmem
    exact hmem

private lemma existsMatrix_18 {S : Set (Space N)} (hS : IsCompact S) (G : Space N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hopen : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → G p.1 p.2)
    (F : Space N → Matrix (Fin R) (Fin R) ℂ) (hF : Continuous F) (hFG : ∀ y ∈ S, G y (F y)) :
    ∃ ε > 0, ∀ y ∈ S, ∀ c : Matrix (Fin R) (Fin R) ℂ, (∀ i j, ‖c i j - F y i j‖ < ε) → G y c := by
  let W : Set (Space N × (Fin R → Fin R → ℂ)) :=
    {q | ∀ᶠ q' in 𝓝 q, q'.1 ∈ S → G q'.1 (Matrix.of q'.2)}
  have isOpenInProof_31 : IsOpen W := isOpen_setOfPred_eventually_nhds
  let T : Set (Space N × (Fin R → Fin R → ℂ)) := (fun y => (y, Matrix.of.symm (F y))) '' S
  have hT : IsCompact T := hS.image (continuous_id.prodMk hF)
  have hTSubsetIcc : T ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hopen y hy (F y) (hFG y hy)
  obtain ⟨ε, hε, hSqrtEqBy_6⟩ := hT.exists_thickening_subset_open isOpenInProof_31 hTSubsetIcc
  refine ⟨ε, hε, fun y hy c hc => ?_⟩
  have hmem : ((y, Matrix.of.symm c) : Space N × (Fin R → Fin R → ℂ)) ∈ thickening ε T := by
    refine mem_thickening_iff.mpr ⟨(y, Matrix.of.symm (F y)), ⟨y, hy, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    refine (dist_pi_lt_iff hε).mpr fun i => (dist_pi_lt_iff hε).mpr fun j => ?_
    rw [dist_eq_norm]
    exact hc i j
  exact (hSqrtEqBy_6 hmem).self_of_nhds hy

theorem mvPolynomialMemMatrix {N R : ℕ} {S : Set (Space N)} (hS : IsCompact S)
    (hS1 : ∀ y ∈ S, detIdentity y = 1) (G : Space N → Matrix (Fin R) (Fin R) ℂ → Prop)
    (hconv : ∀ y ∈ S, Convex ℝ {c | c.IsHermitian ∧ G y c})
    (hopen : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ p in 𝓝 (y, c), p.1 ∈ S → G p.1 p.2)
    (hNeInProof : ∀ y ∈ S, ∃ c, c.IsHermitian ∧ G y c)
    (complexInProof_22 : ∀ y ∈ S, ∀ c, G y c → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S → G (a • y) c) :
    ∃ c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ, ∀ y ∈ S,
      (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)).IsHermitian ∧
      G y (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (c i j)) := by
  classical
  have hloc : ∀ y ∈ S, ∀ c, G y c → ∀ᶠ y' in 𝓝 y, y' ∈ S → G y' c := fun y hy c h =>
    ((continuous_id.prodMk continuous_const).tendsto y).eventually (hopen y hy c h)
  obtain ⟨F, hFc, hF⟩ := matrixMemDualNumber hS hS1 G hconv hloc hNeInProof complexInProof_22
  obtain ⟨ε, hε, hExistsMatrixHopen⟩ := existsMatrix_18 hS G hopen (fun y => F (dualNumber_2 y)) (hFc.comp continuousDualNumber)
    fun y hy => (hF y hy).2
  have hKs : ∀ M ∈ dualNumber_2 '' S, ∀ p, star (M p) = M p.swap := by
    rintro _ ⟨y, -, rfl⟩ p
    simp [dualNumber_2, mul_comm]
  have orderTopInProof_2 : ∀ i j, ∃ P : MvPolynomial (Fin N × Fin N) ℂ, ∀ M ∈ dualNumber_2 '' S,
      ‖MvPolynomial.eval M P - F M i j‖ < ε := fun i j =>
    mvPolynomialStrictBound_3 (hS.image continuousDualNumber) hKs (fun M => F M i j)
      ((continuous_apply j).comp ((continuous_apply i).comp hFc)).continuousOn hε
  choose P hP using orderTopInProof_2
  refine ⟨fun i j => (1 / 2 : ℂ) • (P i j + MvPolynomial.rename Prod.swap
    (MvPolynomial.map (starRingEnd ℂ) (P j i))), fun y hy => ?_⟩
  have hE : ∀ i j, MvPolynomial.eval (fun p => y p.1 * star (y p.2)) ((1 / 2 : ℂ) • (P i j +
      MvPolynomial.rename Prod.swap (MvPolynomial.map (starRingEnd ℂ) (P j i)))) =
      (1 / 2 : ℂ) * (MvPolynomial.eval (dualNumber_2 y) (P i j) + star (MvPolynomial.eval (dualNumber_2 y) (P j i))) := by
    intro i j
    change MvPolynomial.eval (dualNumber_2 y) _ = _
    simp only [MvPolynomial.smul_eval, map_add, mvPolynomialEqStar]
  have isHomogeneousInProof_97 := (hF y hy).1
  refine ⟨?_, hExistsMatrixHopen y hy _ fun i j => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hE, star_mul', star_add, star_star]
    simp only [one_div, star_inv₀, RCLike.star_def, map_ofNat]
    ring
  · simp only [Matrix.of_apply, hE]
    have h1 := hP i j (dualNumber_2 y) ⟨y, hy, rfl⟩
    have h2 := hP j i (dualNumber_2 y) ⟨y, hy, rfl⟩
    have hDualNumberIdentity : F (dualNumber_2 y) i j = (1 / 2 : ℂ) * (F (dualNumber_2 y) i j + star (F (dualNumber_2 y) j i)) := by
      rw [isHomogeneousInProof_97.apply i j]
      ring
    rw [hDualNumberIdentity]
    have : (1 / 2 : ℂ) * (MvPolynomial.eval (dualNumber_2 y) (P i j) + star (MvPolynomial.eval (dualNumber_2 y) (P j i))) -
        (1 / 2 : ℂ) * (F (dualNumber_2 y) i j + star (F (dualNumber_2 y) j i)) =
        (1 / 2 : ℂ) * ((MvPolynomial.eval (dualNumber_2 y) (P i j) - F (dualNumber_2 y) i j) +
          star (MvPolynomial.eval (dualNumber_2 y) (P j i) - F (dualNumber_2 y) j i)) := by
      rw [star_sub]
      ring
    rw [this, norm_mul]
    calc ‖(1 / 2 : ℂ)‖ * ‖(MvPolynomial.eval (dualNumber_2 y) (P i j) - F (dualNumber_2 y) i j) +
          star (MvPolynomial.eval (dualNumber_2 y) (P j i) - F (dualNumber_2 y) j i)‖
        ≤ (1 / 2) * (‖MvPolynomial.eval (dualNumber_2 y) (P i j) - F (dualNumber_2 y) i j‖ +
          ‖MvPolynomial.eval (dualNumber_2 y) (P j i) - F (dualNumber_2 y) j i‖) := by
          rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_star])
      _ < (1 / 2) * (ε + ε) := by gcongr
      _ = ε := by ring

end Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.ExistsContinuousSumOneOfIsOpenIsTheory
