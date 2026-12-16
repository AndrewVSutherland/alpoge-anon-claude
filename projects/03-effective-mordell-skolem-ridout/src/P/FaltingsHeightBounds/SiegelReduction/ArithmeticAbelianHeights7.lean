module

public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition6
import P.FaltingsHeightBounds.SiegelReduction.EvalMvPolynomial
import P.FaltingsHeightBounds.SiegelReduction.HdiffHbound
import P.FaltingsHeightBounds.SiegelReduction.HconnReplace
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Polynomial Filter Topology

private theorem mvPolynomialEqRange_10 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    mvPolynomialInProof_21 F s y =
      ∑ i ∈ Finset.range (F.natDegree + 1), MvPolynomial.eval s (F.coeff i) * y ^ i := by
  rw [mvPolynomialInProof_21, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp only [coeff_map]

private theorem continuousInProof_4 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous (fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 F p.1 p.2) := by
  simp only [mvPolynomialEqRange_10]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval (F.coeff i)).comp continuous_fst).mul (continuous_snd.pow i)

private theorem continuousOnGtMvPolynomial {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)} (hf : ContinuousOn f U) :
    ContinuousOn (fun s => mvPolynomialInProof_21 F s (f s)) U :=
  (continuousInProof_4 F).comp_continuousOn (continuousOn_id.prodMk hf)

private theorem mvPolynomialIdentity_118 {d : ℕ} (A B : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) : mvPolynomialInProof_21 (A * B) s y = mvPolynomialInProof_21 A s y * mvPolynomialInProof_21 B s y := by
  simp [mvPolynomialInProof_21, Polynomial.map_mul]

private def rangeNatDegree_19 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (F.natDegree + 1),
    MvPolynomial.eval s (F.coeff i) * ∑ j ∈ Finset.range i, y ^ j * z ^ (i - 1 - j)

private theorem mvPolynomialEqMul_23 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y z : ℂ) :
    mvPolynomialInProof_21 F s y - mvPolynomialInProof_21 F s z = (y - z) * rangeNatDegree_19 F s y z := by
  rw [mvPolynomialEqRange_10, mvPolynomialEqRange_10, rangeNatDegree_19, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul]
  ring

private theorem continuousInProof_79 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous (fun p : (Fin d → ℂ) × ℂ × ℂ => rangeNatDegree_19 F p.1 p.2.1 p.2.2) := by
  simp only [rangeNatDegree_19]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul
      (continuous_finsetSum _ fun j _ =>
        ((continuous_fst.comp continuous_snd).pow j).mul
          ((continuous_snd.comp continuous_snd).pow _))

private theorem mvPolynomialIdentity_398 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) : rangeNatDegree_19 F s y y = mvPolynomialInProof_21 (derivative F) s y := by
  rw [rangeNatDegree_19, mvPolynomialInProof_21, ← derivative_map, derivative_eval,
    sum_over_range' _ (fun n => by simp) (F.natDegree + 1) (Nat.lt_succ_of_le natDegree_map_le)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∑ j ∈ Finset.range i, y ^ j * y ^ (i - 1 - j) = i * y ^ (i - 1) := by
    rw [Finset.sum_congr rfl (g := fun _ => y ^ (i - 1)) fun j hj => by
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.mp hj
      omega]
    simp
  rw [h, coeff_map]
  ring

private theorem logDistinct {d : ℕ} (A B : Polynomial (MvPolynomial (Fin d) ℂ))
    (hA : A.natDegree ≠ 0)
    (h : IsCoprime
      (A.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))
      (B.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))) :
    ∃ (δ : MvPolynomial (Fin d) ℂ) (p q : Polynomial (MvPolynomial (Fin d) ℂ)), δ ≠ 0 ∧
      A * p + B * q = C δ := by
  obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant A B le_rfl le_rfl (Or.inl hA)
  refine ⟨_, p, q, ?_, e⟩
  intro h0
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ)
      (FractionRing (MvPolynomial (Fin d) ℂ))) := IsFractionRing.injective _ _
  have hres := resultant_map_map A B A.natDegree B.natDegree
    (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)))
  rw [h0, map_zero, ← natDegree_map_eq_of_injective hinj A,
    ← natDegree_map_eq_of_injective hinj B] at hres
  exact (resultant_eq_zero_iff.mp hres).2 h

private theorem mvPolynomialNeZero_74 {d : ℕ} {A B p q : Polynomial (MvPolynomial (Fin d) ℂ)}
    {δ : MvPolynomial (Fin d) ℂ} (e : A * p + B * q = C δ) {s : Fin d → ℂ}
    (hs : MvPolynomial.eval s δ ≠ 0) {y : ℂ} (hA : mvPolynomialInProof_21 A s y = 0) : mvPolynomialInProof_21 B s y ≠ 0 := by
  intro hB
  have h := congrArg (fun P => mvPolynomialInProof_21 P s y) e
  simp only [mvPolynomialInProof_21, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add,
    eval_mul, eval_C] at h hA hB
  rw [hA, hB] at h
  exact hs (by simpa using h.symm)

private theorem mvPolynomialEval_35 {d : ℕ} {F p q : Polynomial (MvPolynomial (Fin d) ℂ)}
    {δ : MvPolynomial (Fin d) ℂ} (e : F * p + derivative F * q = C δ) {s : Fin d → ℂ}
    (hs : MvPolynomial.eval s δ ≠ 0) : (F.map (MvPolynomial.eval s)).Separable := by
  have e' := congrArg (Polynomial.map (MvPolynomial.eval s)) e
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map] at e'
  have hC : C (MvPolynomial.eval s δ)⁻¹ * C (MvPolynomial.eval s δ) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hs, C_1]
  refine ⟨p.map (MvPolynomial.eval s) * C (MvPolynomial.eval s δ)⁻¹,
    q.map (MvPolynomial.eval s) * C (MvPolynomial.eval s δ)⁻¹, ?_⟩
  linear_combination C (MvPolynomial.eval s δ)⁻¹ * e' + hC

private theorem valueEqZero_1125 {d : ℕ} {D δ : MvPolynomial (Fin d) ℂ} (hδ : δ ≠ 0)
    {g : (Fin d → ℂ) → ℂ} (hg : ContinuousOn g {s | MvPolynomial.eval s D ≠ 0})
    (h : ∀ s, MvPolynomial.eval s D ≠ 0 → MvPolynomial.eval s δ ≠ 0 → g s = 0) :
    ∀ s, MvPolynomial.eval s D ≠ 0 → g s = 0 := by
  intro s₀ hs₀
  by_contra hg₀
  have hU : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s D ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval D) continuous_const
  have hW := hg.isOpen_inter_preimage hU (isOpen_compl_singleton (x := (0 : ℂ)))
  have logHeightLeFinrank : (fun s => MvPolynomial.eval s δ) =ᶠ[𝓝 s₀] 0 := by
    filter_upwards [hW.mem_nhds ⟨hs₀, hg₀⟩] with s hs
    by_contra hNeInProof
    exact hs.2 (h s hs.1 hNeInProof)
  have hallImpl := (AnalyticOnNhd.eval_mvPolynomial δ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ s₀) logHeightLeFinrank
  exact hδ (MvPolynomial.funext fun s => by simpa using hallImpl (Set.mem_univ s))

private theorem irreducibleAlgebraMap_7 {d : ℕ} {A : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hA : A.Monic) (hirr : Irreducible A) :
    Irreducible
      (A.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)))) :=
  hA.irreducible_iff_irreducible_map_fraction_map.mp hirr

private theorem natDegreeNeZero_3 {d : ℕ}
    {A : Polynomial (MvPolynomial (Fin d) ℂ)} (hA : A.Monic) (hirr : Irreducible A) :
    A.natDegree ≠ 0 := fun h0 =>
  hirr.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hA h0]; exact isUnit_one)

private theorem mvPolynomialIdentity_652 {d : ℕ} {D : MvPolynomial (Fin d) ℂ}
    {Q : Polynomial (MvPolynomial (Fin d) ℂ)} {f : (Fin d → ℂ) → ℂ} (hD : D ≠ 0) (hQ : Q.Monic)
    (hirr : Irreducible Q)
    (oneLeExpExp : ∀ s, MvPolynomial.eval s D ≠ 0 → mvPolynomialInProof_21 Q s (f s) = 0)
    (hf : ContinuousOn f {s | MvPolynomial.eval s D ≠ 0}) :
    ∃ c : MvPolynomial (Fin d) ℂ, ∀ s, MvPolynomial.eval s D ≠ 0 → f s = MvPolynomial.eval s c := by
  have hdegImpl := natDegreeNeZero_3 hQ hirr
  have hsepK := (irreducibleAlgebraMap_7 hQ hirr).separable
  obtain ⟨δ, p, q, hδ, e⟩ := logDistinct Q (derivative Q) hdegImpl
    (by rw [← derivative_map]; exact hsepK)
  have hE0 : D * δ ≠ 0 := mul_ne_zero hD hδ
  have submoduleSpanInProof_53 : ∀ s, MvPolynomial.eval s (D * δ) ≠ 0 →
      MvPolynomial.eval s D ≠ 0 ∧ MvPolynomial.eval s δ ≠ 0 := fun s hs => by
    rw [map_mul] at hs
    exact ⟨left_ne_zero_of_mul hs, right_ne_zero_of_mul hs⟩
  have hconn := hconnReplace evalMvPolynomial_2
    hdiffHbound d Q (D * δ) hQ hirr hE0
    (fun s hs => mvPolynomialEval_35 e (submoduleSpanInProof_53 s hs).2)
  have hV : IsOpen {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0} :=
    isOpen_ne_fun ((MvPolynomial.continuous_eval _).comp continuous_fst) continuous_const
  have hfp : ContinuousOn (fun p : (Fin d → ℂ) × ℂ => f p.1)
      {p | MvPolynomial.eval p.1 (D * δ) ≠ 0} :=
    hf.comp continuous_fst.continuousOn fun p hp => (submoduleSpanInProof_53 p.1 hp).1
  have hu : IsOpen {p : (Fin d → ℂ) × ℂ |
      MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ rangeNatDegree_19 Q p.1 p.2 (f p.1) ≠ 0} :=
    ((continuousInProof_79 Q).comp_continuousOn
      (continuousOn_fst.prodMk (continuousOn_snd.prodMk hfp))).isOpen_inter_preimage hV
      isOpen_compl_singleton
  have hvImpl : IsOpen {p : (Fin d → ℂ) × ℂ |
      MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0} :=
    (continuousOn_snd.sub hfp).isOpen_inter_preimage hV isOpen_compl_singleton
  have hcover : {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
      mvPolynomialInProof_21 Q p.1 p.2 = 0} ⊆
      {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ rangeNatDegree_19 Q p.1 p.2 (f p.1) ≠ 0} ∪
      {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0} := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    by_cases hyf : y = f s
    · left
      refine ⟨hs, ?_⟩
      simp only
      rw [← hyf, mvPolynomialIdentity_398]
      exact mvPolynomialNeZero_74 e (submoduleSpanInProof_53 s hs).2 hy
    · exact Or.inr ⟨hs, sub_ne_zero.mpr hyf⟩
  have hdisj : {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
      mvPolynomialInProof_21 Q p.1 p.2 = 0} ∩
      ({p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ rangeNatDegree_19 Q p.1 p.2 (f p.1) ≠ 0} ∩
      {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0}) = ∅ := by
    ext ⟨s, y⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hs, hy⟩, ⟨-, hH⟩, ⟨-, hNeInProof⟩⟩
    have h := mvPolynomialEqMul_23 Q s y (f s)
    rw [hy, oneLeExpExp s (submoduleSpanInProof_53 s hs).1, sub_zero] at h
    exact (mul_ne_zero hNeInProof hH) h.symm
  have hallImpl : ∀ s y, MvPolynomial.eval s (D * δ) ≠ 0 → mvPolynomialInProof_21 Q s y = 0 → y = f s := by
    rcases (isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected) _ _ hu hvImpl hcover
      hdisj with h | h
    · intro s y hs hy
      by_contra hNeInProof
      have hm : (s, y) ∈ {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
          mvPolynomialInProof_21 Q p.1 p.2 = 0} ∩
          ({p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
            rangeNatDegree_19 Q p.1 p.2 (f p.1) ≠ 0} ∩
          {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0}) :=
        ⟨⟨hs, hy⟩, h ⟨hs, hy⟩, hs, sub_ne_zero.mpr hNeInProof⟩
      rw [hdisj] at hm
      exact hm
    · exfalso
      obtain ⟨⟨s, y⟩, hs, -⟩ := hconn.nonempty
      exact (@h (s, f s) ⟨hs, oneLeExpExp s (submoduleSpanInProof_53 s hs).1⟩).2 (sub_self _)
  obtain ⟨⟨s₀, y₀⟩, hs₀, -⟩ := hconn.nonempty
  have hMinpolyIdentity_2 : Q.natDegree = 1 := by
    have hsep := mvPolynomialEval_35 e (submoduleSpanInProof_53 s₀ hs₀).2
    have hNeInProof : Q.map (MvPolynomial.eval s₀) ≠ 0 := (hQ.map _).ne_zero
    have hsub : (Q.map (MvPolynomial.eval s₀)).roots ⊆ {f s₀} := fun x hx => by
      rw [Multiset.mem_singleton]
      exact hallImpl s₀ x hs₀ ((mem_roots hNeInProof).mp hx)
    have hle := Multiset.card_le_card ((Multiset.le_iff_subset (nodup_roots hsep)).mpr hsub)
    rw [IsAlgClosed.card_roots_eq_natDegree, hQ.natDegree_map, Multiset.card_singleton] at hle
    omega
  refine ⟨-Q.coeff 0, valueEqZero_1125 (g := fun s => f s - MvPolynomial.eval s (-Q.coeff 0))
    hδ (hf.sub (MvPolynomial.continuous_eval _).continuousOn) ?_ |> fun h s hs =>
      sub_eq_zero.mp (h s hs)⟩
  intro s hs hTotalDegreeLeS
  have h := oneLeExpExp s hs
  rw [mvPolynomialInProof_21, hQ.eq_X_add_C hMinpolyIdentity_2] at h
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_add, eval_X,
    eval_C] at h
  simp only [map_neg]
  linear_combination h

private theorem mvPolynomialIdentity_614 {d : ℕ} {D : MvPolynomial (Fin d) ℂ}
    {A B : Polynomial (MvPolynomial (Fin d) ℂ)} {f : (Fin d → ℂ) → ℂ} (hD : D ≠ 0)
    (hA : A.natDegree ≠ 0)
    (hcop : IsCoprime
      (A.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))
      (B.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)))))
    (oneLeExpExp : ∀ s, MvPolynomial.eval s D ≠ 0 → mvPolynomialInProof_21 (A * B) s (f s) = 0)
    (hf : ContinuousOn f {s | MvPolynomial.eval s D ≠ 0}) :
    (∀ s, MvPolynomial.eval s D ≠ 0 → mvPolynomialInProof_21 A s (f s) = 0) ∨
      (∀ s, MvPolynomial.eval s D ≠ 0 → mvPolynomialInProof_21 B s (f s) = 0) := by
  obtain ⟨δ, p, q, hδ, e⟩ := logDistinct A B hA hcop
  have hE0 : D * δ ≠ 0 := mul_ne_zero hD hδ
  have submoduleSpanInProof_53 : ∀ s, MvPolynomial.eval s (D * δ) ≠ 0 →
      MvPolynomial.eval s D ≠ 0 ∧ MvPolynomial.eval s δ ≠ 0 := fun s hs => by
    rw [map_mul] at hs
    exact ⟨left_ne_zero_of_mul hs, right_ne_zero_of_mul hs⟩
  have hDE : ∀ s, MvPolynomial.eval s D ≠ 0 → MvPolynomial.eval s δ ≠ 0 →
      MvPolynomial.eval s (D * δ) ≠ 0 := fun s h1 h2 => by
    rw [map_mul]
    exact mul_ne_zero h1 h2
  have hconn := evalMvPolynomial_2 d (D * δ) hE0
  have hV : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have hfVImpl : ContinuousOn f {s | MvPolynomial.eval s (D * δ) ≠ 0} :=
    hf.mono fun s hs => (submoduleSpanInProof_53 s hs).1
  have hu : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ mvPolynomialInProof_21 A s (f s) ≠ 0} :=
    (continuousOnGtMvPolynomial A hfVImpl).isOpen_inter_preimage hV isOpen_compl_singleton
  have hvImpl : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ mvPolynomialInProof_21 B s (f s) ≠ 0} :=
    (continuousOnGtMvPolynomial B hfVImpl).isOpen_inter_preimage hV isOpen_compl_singleton
  have hcover : {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0} ⊆
      {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ mvPolynomialInProof_21 A s (f s) ≠ 0} ∪
      {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ mvPolynomialInProof_21 B s (f s) ≠ 0} := by
    intro s hs
    by_cases hAs : mvPolynomialInProof_21 A s (f s) = 0
    · exact Or.inr ⟨hs, mvPolynomialNeZero_74 e (submoduleSpanInProof_53 s hs).2 hAs⟩
    · exact Or.inl ⟨hs, hAs⟩
  have hdisj : {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0} ∩
      ({s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ mvPolynomialInProof_21 A s (f s) ≠ 0} ∩
      {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ mvPolynomialInProof_21 B s (f s) ≠ 0}) = ∅ := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hs, ⟨-, hAs⟩, ⟨-, hBs⟩⟩
    have h := oneLeExpExp s (submoduleSpanInProof_53 s hs).1
    rw [mvPolynomialIdentity_118] at h
    exact mul_ne_zero hAs hBs h
  rcases (isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected) _ _ hu hvImpl hcover
    hdisj with h | h
  · refine Or.inr (valueEqZero_1125 hδ (continuousOnGtMvPolynomial B hf) fun s hs hTotalDegreeLeS => ?_)
    have hr := oneLeExpExp s hs
    rw [mvPolynomialIdentity_118] at hr
    exact (mul_eq_zero.mp hr).resolve_left (h (hDE s hs hTotalDegreeLeS)).2
  · refine Or.inl (valueEqZero_1125 hδ (continuousOnGtMvPolynomial A hf) fun s hs hTotalDegreeLeS => ?_)
    have hr := oneLeExpExp s hs
    rw [mvPolynomialIdentity_118] at hr
    exact (mul_eq_zero.mp hr).resolve_right (h (hDE s hs hTotalDegreeLeS)).2

private theorem qEqMonic {d : ℕ} {Q : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hQ : Q.Monic) (h0 : Q.natDegree ≠ 0) (hirr : ¬ Irreducible Q) :
    ∃ A B : Polynomial (MvPolynomial (Fin d) ℂ), Q = A * B ∧ A.Monic ∧ B.Monic ∧
      Irreducible A ∧ A.natDegree < Q.natDegree ∧ B.natDegree < Q.natDegree := by
  have hunit : ¬ IsUnit Q := fun hu => h0 (by rw [hQ.isUnit_iff.mp hu, natDegree_one])
  obtain ⟨A₀, hA₀, B₀, hWfDvdMonoidExistsIrreducibleFactor_2⟩ := WfDvdMonoid.exists_irreducible_factor hunit hQ.ne_zero
  have hlc : A₀.leadingCoeff * B₀.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hWfDvdMonoidExistsIrreducibleFactor_2, hQ.leadingCoeff]
  obtain ⟨u, hu⟩ := IsUnit.of_mul_eq_one _ hlc
  have hA : (A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ)).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hu, Units.mul_inv]
  have hAB : Q =
      A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ) * (C (↑u : MvPolynomial (Fin d) ℂ) * B₀) := by
    rw [hWfDvdMonoidExistsIrreducibleFactor_2, mul_assoc, ← mul_assoc (C _), ← C_mul, Units.inv_mul, C_1, one_mul]
  have hB : (C (↑u : MvPolynomial (Fin d) ℂ) * B₀).Monic := hA.of_mul_monic_left (hAB ▸ hQ)
  have hIrreducibleIdentity_4 : Irreducible (A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ)) :=
    (associated_mul_unit_right A₀ _ (isUnit_C.mpr u⁻¹.isUnit)).irreducible hA₀
  have gam_3 := natDegreeNeZero_3 hA hIrreducibleIdentity_4
  have hBd : (C (↑u : MvPolynomial (Fin d) ℂ) * B₀).natDegree ≠ 0 := fun h => hirr (by
    rw [hAB, eq_one_of_monic_natDegree_zero hB h, mul_one]
    exact hIrreducibleIdentity_4)
  have hdegImpl : Q.natDegree = (A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ)).natDegree +
      (C (↑u : MvPolynomial (Fin d) ℂ) * B₀).natDegree := by
    rw [hAB]
    exact hA.natDegree_mul hB
  exact ⟨_, _, hAB, hA, hB, hIrreducibleIdentity_4, by omega, by omega⟩

private theorem mvPolynomialIdentity_412 {d : ℕ} {D : MvPolynomial (Fin d) ℂ}
    {f : (Fin d → ℂ) → ℂ} (hD : D ≠ 0) (hf : ContinuousOn f {s | MvPolynomial.eval s D ≠ 0})
    (n : ℕ) :
    ∀ Q : Polynomial (MvPolynomial (Fin d) ℂ), Q.natDegree = n → Q.Monic →
      (∀ s, MvPolynomial.eval s D ≠ 0 → mvPolynomialInProof_21 Q s (f s) = 0) →
      ∃ c : MvPolynomial (Fin d) ℂ, ∀ s, MvPolynomial.eval s D ≠ 0 →
        f s = MvPolynomial.eval s c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hn hQ oneLeExpExp
  by_cases hirr : Irreducible Q
  · exact mvPolynomialIdentity_652 hD hQ hirr oneLeExpExp hf
  by_cases h0 : Q.natDegree = 0
  · refine ⟨0, fun s hs => ?_⟩
    have h := oneLeExpExp s hs
    rw [eq_one_of_monic_natDegree_zero hQ h0] at h
    simp [mvPolynomialInProof_21] at h
  obtain ⟨A, B, hAB, hA, hB, hIrreducibleIdentity_4, gam_3, hBd⟩ := qEqMonic hQ h0 hirr
  subst hn
  by_cases hdvd : A ∣ B
  · obtain ⟨B₂, hB₂⟩ := hdvd
    refine ih _ hBd B rfl hB fun s hs => ?_
    have h := oneLeExpExp s hs
    rw [hAB, mvPolynomialIdentity_118, hB₂, mvPolynomialIdentity_118] at h
    rw [hB₂, mvPolynomialIdentity_118]
    rcases mul_eq_zero.mp h with h | h
    · rw [h, zero_mul]
    · exact h
  · have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ)
        (FractionRing (MvPolynomial (Fin d) ℂ))) := IsFractionRing.injective _ _
    have hcop := (irreducibleAlgebraMap_7 hA hIrreducibleIdentity_4).coprime_iff_not_dvd.mpr
      fun h => hdvd ((map_dvd_map _ hinj hA).mp h)
    rcases mvPolynomialIdentity_614 hD (natDegreeNeZero_3 hA hIrreducibleIdentity_4) hcop
      (fun s hs => by rw [← hAB]; exact oneLeExpExp s hs) hf with h | h
    · exact ih _ gam_3 A rfl hA h
    · exact ih _ hBd B rfl hB h

public theorem arithmeticAbelianHeights_30 : MvPolynomialPolynomialCondition_10 := by
  intro d D Q f hD hQ oneLeExpExp hf
  exact mvPolynomialIdentity_412 hD hf _ Q rfl hQ oneLeExpExp

end Arithmetic.AbelianHeights
