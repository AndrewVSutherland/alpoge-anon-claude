import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section reprInProof_8

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

theorem reprIdentity_31 (e : Basis (Fin 2) K W) (w : W) :
    natDegreeNeEval e w = C (e.repr w 0) * X 0 + C (e.repr w 1) * X 1 := by
  simp [natDegreeNeEval, Basis.constr_apply_fintype, Fin.sum_univ_two, smul_eq_C_mul]

theorem evalEqRepr_2 (e : Basis (Fin 2) K W) (p : Fin 2 → K) (w : W) :
    eval p (natDegreeNeEval e w) = e.repr w 0 * p 0 + e.repr w 1 * p 1 := by
  simp [reprIdentity_31]

theorem isHomogeneousInProof_89 (e : Basis (Fin 2) K W) (w : W) : (natDegreeNeEval e w).IsHomogeneous 1 := by
  rw [reprIdentity_31]
  exact ((isHomogeneous_X K 0).C_mul _).add ((isHomogeneous_X K 1).C_mul _)

theorem isHomogeneousMembership (e : Basis (Fin 2) K W) (S : Set W) :
    ∀ n, ∀ g ∈ (natDegreeNeEval e '' S) ^ n, g.IsHomogeneous n := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero, Set.mem_one] at hg
    subst hg
    exact isHomogeneous_one _ _
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨w, -, rfl⟩ := hb
    exact (ih a ha).mul (isHomogeneousInProof_89 e w)

theorem valuationLeOne_78 (e : Basis (Fin 2) K W) (S : Set W) (V : ValuationSubring K) (p : Fin 2 → K)
    (h : ∀ g ∈ S, V.valuation (eval p (natDegreeNeEval e g)) ≤ 1) :
    ∀ n, ∀ g ∈ (natDegreeNeEval e '' S) ^ n, V.valuation (eval p g) ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro g hg
    rw [pow_zero, Set.mem_one] at hg
    subst hg
    simp
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hg
    obtain ⟨w, hw, rfl⟩ := hb
    rw [map_mul, map_mul]
    exact mul_le_one' (ih a ha) (h w hw)

theorem aevalLeN_2 {φ : MvPolynomial (Fin 2) K} {n : ℕ} (h : φ.IsHomogeneous n) :
    (aeval ![(Polynomial.X : Polynomial K), 1] φ).natDegree ≤ n := by
  rw [φ.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem homogenizeDistinct [IsAlgClosed K] (e : Basis (Fin 2) K W) :
    ∀ (n : ℕ) (p : Polynomial K), p ≠ 0 →
    p.natDegree ≤ n → ∃ (a : K) (w : Fin n → W), a ≠ 0 ∧ (∀ i, w i ≠ 0) ∧
      p.homogenize n = C a * ∏ i, natDegreeNeEval e (w i) := by
  intro n
  induction n with
  | zero =>
    intro p hp hd
    refine ⟨p.coeff 0, Fin.elim0, fun h => hp ?_, fun i => i.elim0, ?_⟩
    · rw [Polynomial.eq_C_of_natDegree_le_zero hd, h, map_zero]
    · conv_lhs => rw [Polynomial.eq_C_of_natDegree_le_zero hd]
      simp
  | succ n ih =>
    intro p hp hd
    by_cases hn : p.natDegree ≤ n
    · obtain ⟨a, w, ha, hw, h⟩ := ih p hp hn
      refine ⟨a, Fin.snoc (α := fun _ => W) w (e 1), ha, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using e.ne_zero 1
        · simpa using hw j
      · have := Polynomial.homogenize_mul p 1 hn (n := 1) (by simp)
        rw [mul_one] at this
        rw [this, h, Fin.prod_univ_castSucc]
        simp [natDegreeNeEval, mul_assoc]
    · have hdegImpl : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp]
        exact_mod_cast (show p.natDegree ≠ 0 by omega)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdegImpl
      have hpq : (Polynomial.X - Polynomial.C r) * (p /ₘ (Polynomial.X - Polynomial.C r)) = p :=
        Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
      set q := p /ₘ (Polynomial.X - Polynomial.C r)
      have hq : q ≠ 0 := by
        rintro h
        rw [h, mul_zero] at hpq
        exact hp hpq.symm
      have hNatDegreeStrictBound : q.natDegree = n := by
        have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq
        rw [hpq, Polynomial.natDegree_X_sub_C] at this
        omega
      obtain ⟨a, w, ha, hw, h⟩ := ih q hq hNatDegreeStrictBound.le
      refine ⟨a, Fin.snoc (α := fun _ => W) w (e 0 - r • e 1), ha, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          intro h0
          have := congrArg (fun v => e.repr v 0) h0
          simp at this
        · simpa using hw j
      · have := Polynomial.homogenize_mul q (Polynomial.X - Polynomial.C r) hNatDegreeStrictBound.le (n := 1)
          (by rw [Polynomial.natDegree_X_sub_C])
        rw [mul_comm q, hpq] at this
        rw [this, h, Fin.prod_univ_castSucc]
        simp [natDegreeNeEval, mul_assoc, smul_eq_C_mul, sub_eq_add_neg]

theorem prodDistinct_4 [IsAlgClosed K] (e : Basis (Fin 2) K W) {φ : MvPolynomial (Fin 2) K} {n : ℕ}
    (h : φ.IsHomogeneous n) (h0 : φ ≠ 0) : ∃ (a : K) (w : Fin n → W), a ≠ 0 ∧ (∀ i, w i ≠ 0) ∧
      φ = C a * ∏ i, natDegreeNeEval e (w i) := by
  have hh := Polynomial.homogenize_eq_of_isHomogeneous h rfl
  have hp : aeval ![(Polynomial.X : Polynomial K), 1] φ ≠ 0 := by
    intro hz
    rw [hz, Polynomial.homogenize_zero] at hh
    exact h0 hh.symm
  obtain ⟨a, w, ha, hw, e'⟩ := homogenizeDistinct e n _ hp (aevalLeN_2 h)
  exact ⟨a, w, ha, hw, hh ▸ e'⟩

theorem reprNeZero (o : monomialOrder (Fin 2)) (e : Basis (Fin 2) K W) (F : Fin 2 → W)
    (hz : ∀ i j, FinsuppSingleCondition o i j → e.repr (F i) j = 0) (hd : ∀ i, e.repr (F i) i ≠ 0) :
    e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0 ≠ 0 := by
  rcases FinsuppSingleCondition.disjointUnionImpl o (show (0 : Fin 2) ≠ 1 by decide) with h | h
  · rw [hz 0 1 h, zero_mul, sub_zero]
    exact mul_ne_zero (hd 0) (hd 1)
  · rw [hz 1 0 h, mul_zero, sub_zero]
    exact mul_ne_zero (hd 0) (hd 1)

theorem xEqAdd {a b c d x y : K} (h : a * d - b * c ≠ 0) :
    x = (x * d - y * c) / (a * d - b * c) * a + (y * a - x * b) / (a * d - b * c) * c ∧
      y = (x * d - y * c) / (a * d - b * c) * b + (y * a - x * b) / (a * d - b * c) * d := by
  constructor <;>
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
    ring

theorem addIdentity_730 {a b c d : K} (h : a * d - b * c ≠ 0) (γ : K) :
    a * ((d - γ * b) / (a * d - b * c)) + b * ((γ * a - c) / (a * d - b * c)) = 1 ∧
      c * ((d - γ * b) / (a * d - b * c)) + d * ((γ * a - c) / (a * d - b * c)) = γ := by
  constructor
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq h]
    ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]
    ring

theorem wEqRepr_3 (e : Basis (Fin 2) K W) (F : Fin 2 → W)
    (hΔ : e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0 ≠ 0) (w : W) :
    w = ((e.repr w 0 * e.repr (F 1) 1 - e.repr w 1 * e.repr (F 1) 0) /
        (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0)) • F 0 +
      ((e.repr w 1 * e.repr (F 0) 0 - e.repr w 0 * e.repr (F 0) 1) /
        (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0)) • F 1 := by
  have h := xEqAdd (x := e.repr w 0) (y := e.repr w 1) hΔ
  refine e.ext_elem (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  · exact h.1
  · exact h.2

theorem evalIdentity_396 (e : Basis (Fin 2) K W) (F : Fin 2 → W)
    (hΔ : e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0 ≠ 0) (γ : K) :
    ∃ p : Fin 2 → K, eval p (natDegreeNeEval e (F 0)) = 1 ∧ eval p (natDegreeNeEval e (F 1)) = γ := by
  have h := addIdentity_730 hΔ γ
  refine ⟨![(e.repr (F 1) 1 - γ * e.repr (F 0) 1) /
      (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0),
    (γ * e.repr (F 0) 0 - e.repr (F 1) 0) /
      (e.repr (F 0) 0 * e.repr (F 1) 1 - e.repr (F 0) 1 * e.repr (F 1) 0)], ?_, ?_⟩ <;>
    simp only [evalEqRepr_2, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact h.1
  · exact h.2

end reprInProof_8

theorem valuationEqOne_163 {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
    {V : ValuationSubring K} (hV : Over L Ω V) {l : L} (hl : l ≠ 0) :
    V.valuation (coeffEqSupport Ω l : K) = 1 := by
  have hu : IsUnit (⟨coeffEqSupport Ω l, hV l⟩ : V) :=
    IsUnit.of_mul_eq_one ⟨coeffEqSupport Ω l⁻¹, hV l⁻¹⟩ (Subtype.ext (by simp [coeffEqSupport, hl]))
  exact (V.valuation_eq_one_iff _).mp hu

theorem spanRangeMean_2 : GroundAvoidsCentersCondition_3 := by
  intro hSLImpl hLinearIndependentGt L Ω K _ _ _ _ _ t x ht hx W _ _ o G e M hC m D φ hφ hS
  have := hx.closed
  have : Module.Finite K W := Module.Finite.of_basis e
  by_cases hV : ∃ V : ValuationSubring K, Over L Ω V
  swap
  · push Not at hV
    exact ⟨fun _ => e 0, fun _ => 0,
      fun _ => ⟨by simpa using e.ne_zero 0, fun V hV' => absurd hV' (hV V)⟩,
      ⟨1, one_ne_zero, fun V hV' => absurd hV' (hV V)⟩⟩
  obtain ⟨V₀, locInl⟩ := hV
  have hframe : ∀ V, Over L Ω V → ∃ F : Fin 2 → W, (∀ i, F i ∈ zModIff V 1 (G : Set W)) ∧
      (∀ i j, FinsuppSingleCondition o i j → e.repr (F i) j = 0) ∧ (∀ i, e.repr (F i) i ≠ 0) ∧
      ∀ g ∈ zModIff V 1 (G : Set W), ∃ c : Fin 2 → K, (∀ i, c i ∈ V) ∧ g = ∑ i, c i • F i := by
    intro V hV
    obtain ⟨F, hF, hc⟩ := hLinearIndependentGt L Ω K t x ht hx W (Fin 2) o G e M hC V hV
    refine ⟨F, fun i => (hF i).1, fun i j h => (hF i).2.1 j h, fun i h0 => valueNeZero_25 (M i) V ?_, hc⟩
    rw [← (hF i).2.2, h0, map_zero]
  have hspanImpl : Submodule.span K (G : Set W) = ⊤ := by
    obtain ⟨F, hF, hz, hd, -⟩ := hframe V₀ locInl
    have hΔ := reprNeZero o e F hz hd
    rw [eq_top_iff]
    intro w _
    rw [wEqRepr_3 e F hΔ w]
    exact add_mem (Submodule.smul_mem _ _ (yMemSubmodule_2 (hF 0)))
      (Submodule.smul_mem _ _ (yMemSubmodule_2 (hF 1)))
  have hhom : φ.IsHomogeneous m := by
    rw [← mem_homogeneousSubmodule]
    refine hBoundInProof_5 (H := (homogeneousSubmodule (Fin 2) K m).toAddSubgroup) (fun c g hg _ => ?_)
      (show φ ∈ zModIff V₀ (logHeightLeFinrank_2 D V₀) ((natDegreeNeEval e '' (G : Set W)) ^ m) from hS V₀ locInl)
    exact Submodule.smul_mem _ c ((mem_homogeneousSubmodule _ _).2 (isHomogeneousMembership e _ m g hg))
  obtain ⟨a, w, ha, hw, hφa⟩ := prodDistinct_4 e hhom hφ
  have hstepImpl : ∀ i, ∃ N, MatrixTranslateIsSymmPhaseCases L Ω G ⊥ (w i) N := fun i =>
    (hSLImpl L Ω K t x ht hx W G ⊥ (w i)).1 hspanImpl (by simpa using hw i)
  choose N hN using hstepImpl
  refine ⟨w, N, hN, valuationBound_29.mpr ⟨a, ha, fun V hV => ?_⟩⟩
  rw [addBound_14, sumMemProd]
  obtain ⟨F, hF, hz, hd, hc⟩ := hframe V hV
  choose c hc0 hcvImpl using fun i => uNeValuation (N i) V
  have hu : ∀ i, c i • w i ∈ zModIff V 1 (G : Set W) := fun i => by
    obtain ⟨z, hz', hm⟩ := ((hN i).2 V hV (c i)).mpr (hcvImpl i).le
    rw [Submodule.mem_bot] at hz'
    rwa [hz', add_zero] at hm
  choose co reprInProof_9 hcoe using fun i => hc _ (hu i)
  have hprim : ∀ i, ¬(V.valuation (co i 0) < 1 ∧ V.valuation (co i 1) < 1) := by
    rintro i ⟨hα, hβ⟩
    obtain ⟨δ, hValuation_22, hPowEqMulPos, hδ1⟩ : ∃ δ : K, V.valuation (co i 0) ≤ V.valuation δ ∧
        V.valuation (co i 1) ≤ V.valuation δ ∧ V.valuation δ < 1 := by
      rcases le_total (V.valuation (co i 0)) (V.valuation (co i 1)) with h | h
      · exact ⟨co i 1, h, le_rfl, hβ⟩
      · exact ⟨co i 0, le_rfl, h, hα⟩
    have hValueNonneg : δ ≠ 0 := by
      rintro rfl
      have h0 : co i 0 = 0 := by simpa using hValuation_22
      have h1 : co i 1 = 0 := by simpa using hPowEqMulPos
      have := hcoe i
      rw [Fin.sum_univ_two, h0, h1, zero_smul, zero_smul, add_zero] at this
      exact smul_ne_zero (hc0 i) (hw i) this
    have hValuationEqZeroLtIff : 0 < V.valuation δ := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hValueNonneg)
    have heq : (δ⁻¹ * c i) • w i = (δ⁻¹ * co i 0) • F 0 + (δ⁻¹ * co i 1) • F 1 := by
      rw [← smul_smul, hcoe i, Fin.sum_univ_two, smul_add, smul_smul, smul_smul]
    have hmem : (δ⁻¹ * c i) • w i ∈ zModIff V 1 (G : Set W) := by
      rw [heq]
      refine add_mem (smulIff _ ?_ (hF 0)) (smulIff _ ?_ (hF 1)) <;>
        rw [mul_one, map_mul, map_inv₀, inv_mul_le_iff₀ hValuationEqZeroLtIff, mul_one] <;> assumption
    have hle := ((hN i).2 V hV (δ⁻¹ * c i)).mp ⟨0, zero_mem _, by rwa [add_zero]⟩
    rw [← hcvImpl i, map_mul, map_inv₀, inv_mul_le_iff₀ hValuationEqZeroLtIff] at hle
    have hcpos : 0 < V.valuation (c i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 i))
    have hlt : V.valuation δ * V.valuation (c i) < 1 * V.valuation (c i) :=
      mul_lt_mul_of_pos_right hδ1 hcpos
    rw [one_mul] at hlt
    exact lt_irrefl _ (lt_of_le_of_lt hle hlt)
  have := ht.char
  have := CharZero.infinite L
  have hUnivGtGood : ∀ i, {l : L | V.valuation (co i 0 + co i 1 * coeffEqSupport Ω l) < 1}.Subsingleton := by
    intro i l hl l' hl'
    by_contra hNeInProof
    have hu1 : V.valuation (coeffEqSupport Ω (l - l') : K) = 1 := valuationEqOne_163 hV (sub_ne_zero.mpr hNeInProof)
    have hβ : V.valuation (co i 1) < 1 := by
      have heq : co i 1 * coeffEqSupport Ω (l - l') =
          (co i 0 + co i 1 * coeffEqSupport Ω l) - (co i 0 + co i 1 * coeffEqSupport Ω l') := by
        simp only [coeffEqSupport, map_sub]
        ring
      have h2 := V.valuation.map_sub (co i 0 + co i 1 * coeffEqSupport Ω l) (co i 0 + co i 1 * coeffEqSupport Ω l')
      rw [← heq, map_mul, hu1, mul_one] at h2
      exact lt_of_le_of_lt h2 (max_lt hl hl')
    have hα : V.valuation (co i 0) < 1 := by
      have heq : co i 0 = (co i 0 + co i 1 * coeffEqSupport Ω l) - co i 1 * coeffEqSupport Ω l := by ring
      rw [heq]
      refine lt_of_le_of_lt (V.valuation.map_sub _ _) (max_lt hl ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr (hV l))) hβ
    exact hprim i ⟨hα, hβ⟩
  obtain ⟨l, hl⟩ := ((Set.finite_iUnion fun i => (hUnivGtGood i).finite).infinite_compl).nonempty
  have hgood : ∀ i, V.valuation (co i 0 + co i 1 * coeffEqSupport Ω l) = 1 := fun i => by
    refine le_antisymm ((V.valuation_le_one_iff _).mpr
      (add_mem (reprInProof_9 i 0) (mul_mem (reprInProof_9 i 1) (hV l)))) (not_lt.mp fun h => hl ?_)
    exact Set.mem_iUnion.mpr ⟨i, h⟩
  obtain ⟨p, hp0, hp1⟩ := evalIdentity_396 e F (reprNeZero o e F hz hd) (coeffEqSupport Ω l)
  have hEvalEqAdd : ∀ d : Fin 2 → K, eval p (natDegreeNeEval e (∑ j, d j • F j)) = d 0 + d 1 * coeffEqSupport Ω l := by
    intro d
    simp only [Fin.sum_univ_two, map_add, map_smul, smul_eval, hp0, hp1, mul_one]
  have hValuationEqBy_34 : ∀ g ∈ (G : Set W), V.valuation (eval p (natDegreeNeEval e g)) ≤ 1 := by
    intro g hg
    obtain ⟨d, hCombEqSubMem, rfl⟩ := hc g (gMembership_4 hg)
    rw [hEvalEqAdd]
    exact (V.valuation_le_one_iff _).mpr (add_mem (hCombEqSubMem 0) (mul_mem (hCombEqSubMem 1) (hV l)))
  have incInProof : V.valuation (eval p φ) ≤ logHeightLeFinrank_2 D V := by
    have h1 := specIffTop (aeval p).toLinearMap
      (show φ ∈ zModIff V (logHeightLeFinrank_2 D V) ((natDegreeNeEval e '' (G : Set W)) ^ m) from hS V hV)
    have h2 : V.valuation ((aeval p).toLinearMap φ) ≤ logHeightLeFinrank_2 D V * 1 := valuationLeMul_3 (fun s hs => by
      obtain ⟨g, hg, rfl⟩ := hs
      simpa [coe_aeval_eq_eval] using valuationLeOne_78 e _ V p hValuationEqBy_34 m g hg) h1
    simpa [coe_aeval_eq_eval] using h2
  have hwi : ∀ i, c i * eval p (natDegreeNeEval e (w i)) = co i 0 + co i 1 * coeffEqSupport Ω l := fun i => by
    rw [← hEvalEqAdd, ← hcoe i, map_smul, smul_eval]
  have key : V.valuation a = V.valuation (eval p φ) * ∏ i, logHeightLeFinrank_2 (N i) V := by
    have h1 : ∏ i, V.valuation (c i * eval p (natDegreeNeEval e (w i))) = 1 := by
      simp only [hwi, hgood, Finset.prod_const_one]
    simp only [map_mul, Finset.prod_mul_distrib, hcvImpl] at h1
    rw [hφa, eval_mul, eval_C, map_prod, map_mul, map_prod]
    calc V.valuation a = V.valuation a *
        ((∏ i, logHeightLeFinrank_2 (N i) V) * ∏ i, V.valuation (eval p (natDegreeNeEval e (w i)))) := by rw [h1, mul_one]
      _ = _ := by ac_rfl
  rw [key]
  calc _ ≤ logHeightLeFinrank_2 D V * ∏ i, logHeightLeFinrank_2 (N i) V := mul_le_mul' incInProof le_rfl
    _ = _ := mul_comm _ _


end Arithmetic.Parshin.LatticeChernInequality
