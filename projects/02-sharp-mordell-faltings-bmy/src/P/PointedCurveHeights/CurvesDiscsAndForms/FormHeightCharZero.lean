import P.PointedCurveHeights.CurvesDiscsAndForms.ContainsSpecialLinearMatrixCondition

noncomputable section

open Set Arithmetic.V.SchemeSetting

namespace Arithmetic.MilnorWood.TupleHeightInequality
open CoversAndRothBounds
open Hyperbolic (detIdentity DominatesImpl)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem modelGen {d : ℕ} (y : Fin d → K)
    [FiniteDimensional (IntermediateField.adjoin k (range y)) K] : Nonempty (Model k K) := by
  classical
  set L := IntermediateField.adjoin k (range y)
  let B := Module.finBasis L K
  let g : Fin (d + Module.finrank L K) → K := Sum.elim y (fun i => (B i : K)) ∘ finSumFinEquiv.symm
  let x : Fin (d + Module.finrank L K + 1) → K := Fin.cons 1 fun i => if g i = 0 then 1 else g i
  refine ⟨⟨_, x, rfl, fun b => ?_, ?_⟩⟩
  · refine Fin.cases one_ne_zero (fun i => ?_) b
    simp only [x, Fin.cons_succ]
    split_ifs with h
    exacts [one_ne_zero, h]
  set F := IntermediateField.adjoin k (range x)
  have hg : ∀ i, g i ∈ F := by
    intro i
    by_cases h : g i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  have hy : ∀ a, y a ∈ F := fun a => by simpa [g] using hg (finSumFinEquiv (Sum.inl a))
  have hB : ∀ i, (B i : K) ∈ F := fun i => by simpa [g] using hg (finSumFinEquiv (Sum.inr i))
  have hL : L ≤ F := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hy a)
  refine eq_top_iff.2 fun z _ => ?_
  rw [← B.sum_repr z]
  exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hL (B.repr z i).2) (hB i)

private theorem xMemO_2 (O : ValuationSubring K) (hO : ∀ c : k, algebraMap k K c ∈ O) {x : K}
    (hx : IsIntegral k x) : x ∈ O := by
  let _ : Algebra k O := ((algebraMap k K).codRestrict O hO).toAlgebra
  have : IsScalarTower k O K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := O))
  rw [← hz]
  exact z.2

private def cardEqMatrix {d n : ℕ} {y : Fin d → K} (A : GenIndexLocRedData k y n) (t : Fin 3 → K) :
    Fin A.M ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ Fin A.N ⊕ Fin A.N ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ Fin 3 → K
  | .inl i => A.w i
  | .inr (.inl i) => y i
  | .inr (.inr (.inl p)) => (y p.1 - y p.2)⁻¹
  | .inr (.inr (.inr (.inl b))) => (A.σ b)⁻¹
  | .inr (.inr (.inr (.inr (.inl b)))) => A.integralIdentity b
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) => (A.integralIdentity b)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) => (A.z p.1 p.2)⁻¹
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))) => t i

private theorem rMembership_9 {d n : ℕ} {y : Fin d → K} (A : GenIndexLocRedData k y n) (t : Fin 3 → K) (R : Subalgebra k K)
    (h : ∀ i, cardEqMatrix A t i ∈ R) : A.SignIdentityWittVectorCondition R ∧ ∀ i, t i ∈ R :=
  ⟨⟨fun i => h (.inl i), fun i => ⟨h (.inr (.inl i)), fun j => h (.inr (.inr (.inl (i, j))))⟩,
    fun b => ⟨h (.inr (.inr (.inr (.inl b)))), h (.inr (.inr (.inr (.inr (.inl b))))),
      h (.inr (.inr (.inr (.inr (.inr (.inl b)))))), fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, i))))))))⟩⟩,
    fun i => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr i)))))))⟩

section Points
variable [Algebra k ℂ] {R : Subalgebra k K}

private theorem algebraMapInProof_2 (φ : MvPolynomialAevalCondition R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [MvPolynomialAevalCondition.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem valuationEqUnder (φ : MvPolynomialAevalCondition R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [MvPolynomialAevalCondition.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

private theorem valuationEqOne (φ : MvPolynomialAevalCondition R) : φ.val (1 : K) = 1 := by
  simp only [MvPolynomialAevalCondition.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private theorem valuationNeZero (φ : MvPolynomialAevalCondition R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 := by
  intro h
  have := algebraMapInProof_2 φ hs hs'
  rw [mul_inv_cancel₀ h0, valuationEqOne, h, zero_mul] at this
  exact one_ne_zero this

private theorem oneLeDetIdentity_2 {d : ℕ} {y : Fin (d + 2) → K} (hy1 : y 1 = 1) (φ : MvPolynomialAevalCondition R) : 1 ≤ detIdentity (φ.inlIdentity y) := by
  have h := Finset.single_le_sum (f := fun a => ‖φ.inlIdentity y a‖ ^ 2) (fun a _ => by positivity) (Finset.mem_univ 1)
  show 1 ≤ ∑ a, ‖φ.inlIdentity y a‖ ^ 2
  simpa [MvPolynomialAevalCondition.inlIdentity, hy1, valuationEqOne] using h

end Points

private theorem detIdentityBound_8 [Algebra k ℂ] {n d : ℕ} {y : Fin (d + 2) → K} (A : GenIndexLocRedData k y (n + 1))
    {R : Subalgebra k K} (hR : PosMatrixSubData R) (hy : ∀ a, y a ∈ R) (hw : ∀ i, A.w i ∈ R) {s : K} {e : ℕ} (hs : s ∈ R)
    (hdom : ∀ i, DominatesImpl k (fun a => y a ^ e) (s * (A.w ∘ A.o) i)) :
    ∃ C : ℝ, ∀ φ : MvPolynomialAevalCondition R, ‖φ.val s‖ ^ 2 * (1 + detIdentity (φ.inlIdentity A.submonoidEndRes)) ≤ C * detIdentity (φ.inlIdentity y) ^ e := by
  choose B hB using fun i : Fin (n + 2) => hR (Fin (d + 2)) (fun a => y a ^ e) (s * A.w (A.o i))
    (fun a => R.pow_mem (hy a) e) (R.mul_mem hs (hw _)) (hdom i)
  refine ⟨(∑ i, |B i|) * (d + 2), fun φ => ?_⟩
  have periodPair : detIdentity (φ.inlIdentity fun a => y a ^ e) ≤ (d + 2) * detIdentity (φ.inlIdentity y) ^ e := by
    calc detIdentity (φ.inlIdentity fun a => y a ^ e) = ∑ a, (‖φ.val (y a)‖ ^ 2) ^ e := by
          simp only [detIdentity, MvPolynomialAevalCondition.inlIdentity, valuationEqUnder φ (hy _), norm_pow, ← pow_mul, mul_comm]
      _ ≤ ∑ _a : Fin (d + 2), detIdentity (φ.inlIdentity y) ^ e := Finset.sum_le_sum fun a _ =>
          pow_le_pow_left₀ (by positivity) (Finset.single_le_sum (f := fun a => ‖φ.inlIdentity y a‖ ^ 2)
            (fun a _ => by positivity) (Finset.mem_univ a)) e
      _ = (d + 2) * detIdentity (φ.inlIdentity y) ^ e := by simp
  have hN : 0 ≤ detIdentity (φ.inlIdentity fun a => y a ^ e) := Finset.sum_nonneg fun _ _ => by positivity
  have hsum : ‖φ.val s‖ ^ 2 * (1 + detIdentity (φ.inlIdentity A.submonoidEndRes)) = ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 := by
    simp only [algebraMapInProof_2 φ hs (hw _), norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Fin.sum_univ_succ, A.one, valuationEqOne, norm_one, one_pow]
    rfl
  rw [hsum]
  calc ∑ i, ‖φ.val (s * A.w (A.o i))‖ ^ 2 ≤ ∑ i, |B i| * detIdentity (φ.inlIdentity fun a => y a ^ e) :=
        Finset.sum_le_sum fun i _ => (hB i φ).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN)
    _ = (∑ i, |B i|) * detIdentity (φ.inlIdentity fun a => y a ^ e) := by rw [Finset.sum_mul]
    _ ≤ (∑ i, |B i|) * ((d + 2) * detIdentity (φ.inlIdentity y) ^ e) :=
        mul_le_mul_of_nonneg_left periodPair (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = (∑ i, |B i|) * (d + 2) * detIdentity (φ.inlIdentity y) ^ e := by ring

private theorem effectiveFormInlIdentity [Algebra k ℂ] {n d : ℕ} {R : Subalgebra k K} (U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n) (ξ : Fin n → K)
    (y : Fin (d + 2) → K) {s : K} {e : ℕ} {C : ℝ} (hp : U.p = MvPolynomialAevalCondition.inlIdentity ξ) (hmodImpl : U.MvPolynomialEvalCondition_3 (MvPolynomialAevalCondition.val s))
    (hNeInProof : U.Ω.Nonempty) (hs : ∀ φ : MvPolynomialAevalCondition R, φ.val s ≠ 0) (hy : ∀ φ : MvPolynomialAevalCondition R, 1 ≤ detIdentity (φ.inlIdentity y))
    (hC : ∀ φ : MvPolynomialAevalCondition R, ‖φ.val s‖ ^ 2 * (1 + detIdentity (φ.inlIdentity ξ)) ≤ C * detIdentity (φ.inlIdentity y) ^ e) :
    U.EffectiveFormImpl ((e : ℝ) • maxLeRange (MvPolynomialAevalCondition.inlIdentity y) - U.α) := by
  classical
  refine ⟨1, one_pos, U.Ω.indicator (MvPolynomialAevalCondition.val s), ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _, C,
    fun x hx => ?_⟩, ?_⟩
  · exact (hmodImpl.1 O σ hσ).congr fun ζ hζ => by simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1]
  · rw [indicator_of_mem hx]
    have hN : 0 < detIdentity (MvPolynomialAevalCondition.inlIdentity y x) := lt_of_lt_of_le one_pos (hy x)
    have hP : 0 < 1 + detIdentity (U.p x) := by
      have : 0 ≤ detIdentity (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hexpImpl : Real.exp ((((1 : ℕ) : ℝ) • ((e : ℝ) • maxLeRange (MvPolynomialAevalCondition.inlIdentity y) - U.α) : MvPolynomialAevalCondition R → ℝ) x) =
        detIdentity (MvPolynomialAevalCondition.inlIdentity y x) ^ e / (1 + detIdentity (U.p x)) := by
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, maxLeRange, SpaceMvPolynomialIsCoveringMapOnData.α, one_mul]
      rw [Real.exp_sub, Real.exp_log hP, Real.exp_nat_mul, Real.exp_log hN]
    rw [hexpImpl, mul_div_assoc', le_div_iff₀ hP, hp]
    exact hC x
  · obtain ⟨x, hx⟩ := hNeInProof
    intro h0
    have := congr_fun h0 x
    rw [indicator_of_mem hx] at this
    exact hs x this

theorem formHeightCharZero : ContainsSpecialLinearMatrixCondition_4 := by
  intro ofSymmApply hAtlasIdentity iffInProof_3 containsSpecialLinearLog hClosedBallCons argumentInProof_20 hFrame_77 formHeightInProof_15 formHeightInProof_17 formHeightImpl hCastNonnegIdentity_30 trivSqZeroExt_11 hPos k K _ _ _ _ n d D y hinj hy0
    hy1 hfin j
  have : CharZero k := (algebraMap k ℂ).charZero
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨b, hb⟩ := ((ofSymmApply k K n).2 D).1 (d + 2) y halg
  cases n with
  | zero =>
    have hk : Algebra.IsAlgebraic k K := hb.isEmpty_iff_isAlgebraic.mp inferInstance
    refine ⟨1, one_ne_zero, fun O hO => ⟨Fin.elim0, fun _ i => i.elim0, fun a => ?_⟩⟩
    have hy : y a ∈ O := xMemO_2 O hO (hk.isAlgebraic (y a)).isIntegral
    simpa [eNNReal_2, Matrix.det_isEmpty] using pow_le_one' (O.valuation_le_one ⟨y a, hy⟩) j
  | succ n =>
    have htrImpl : HasTrdeg k K (n + 1) := ⟨_, hb⟩
    have hBaseChangeIdentity_3 : Nonempty (Model k K) := modelGen y
    obtain ⟨A⟩ := hAtlasIdentity k K (n + 1) d y hBaseChangeIdentity_3 htrImpl hinj hy0 hy1
    obtain ⟨bAImpl, hMem_21⟩ := ((ofSymmApply k K (n + 1)).2 A.D).1 (d + 2) y halg
    have hjacImpl : arithmeticEqMvPolynomial A.D (y ∘ bAImpl) ≠ 0 := (((ofSymmApply k K (n + 1)).2 A.D).2.1 htrImpl _).1 hMem_21
    obtain ⟨c, hc⟩ := iffInProof_3 k K (n + 1) (d + 2) y A hinj
    obtain ⟨s, e, hs, hdom⟩ := containsSpecialLinearLog k K d (n + 1 + 1) y (A.w ∘ A.o) hy1 halg
    obtain ⟨R, U, hU, hu⟩ := argumentInProof_20 k K _ (n + 1) A.submonoidEndRes A.D (cardEqMatrix A ![(arithmeticEqMvPolynomial A.D (y ∘ bAImpl))⁻¹, s, s⁻¹]) hBaseChangeIdentity_3
      A.basis A.dual
    obtain ⟨hElimIdentity_2, ht⟩ := rMembership_9 A _ R hu
    have hyR : ∀ a, y a ∈ R := fun a => (hElimIdentity_2.2.1 a).1
    have elimInProof_171 := formHeightInProof_17 k K (n + 1) d c y A R U hinj hy0 hy1 hc hElimIdentity_2 hU
    obtain ⟨N, bbImpl, T, hcov, hdisc⟩ := formHeightInProof_15 k K (n + 1) d c y A R U hinj hy0 hy1 hc hElimIdentity_2 hU
    have hInlIdentityIdentity_2 := trivSqZeroExt_11 (n + 1) d N c (MvPolynomialAevalCondition R) U (MvPolynomialAevalCondition.inlIdentity y) (A.expBound U c) T _ _ hU.dimKer elimInProof_171.1
      (elimInProof_171.2 N bbImpl T hcov hdisc)
    have hindep := (hFrame_77 k K (n + 1) R U A.submonoidEndRes (y ∘ bAImpl) A.D hU (fun i => hyR _) hjacImpl (ht 0)).1
    have hpos := hPos n d (MvPolynomialAevalCondition R) U (MvPolynomialAevalCondition.inlIdentity y) (A.expBound U c) bAImpl hU.dimKer hU.valueNeZero_103.isOpen elimInProof_171.1 hindep hInlIdentityIdentity_2
    obtain ⟨C, hC⟩ := detIdentityBound_8 A hU.normLeEval hyR hElimIdentity_2.1 (ht 1) hdom
    have hbig : U.EffectiveFormImpl ((e : ℝ) • maxLeRange (MvPolynomialAevalCondition.inlIdentity y) - U.α) :=
      effectiveFormInlIdentity U A.submonoidEndRes y hU.proj (hU.detIdentityZeroLeOne s (ht 1)) hU.dimKer.2.nonempty
        (fun φ => valuationNeZero φ (ht 1) (ht 2) hs) (oneLeDetIdentity_2 hy1) hC
    obtain ⟨h, hh, hNeInProof⟩ := hCastNonnegIdentity_30 (n + 1) d e (MvPolynomialAevalCondition R) U (MvPolynomialAevalCondition.inlIdentity y) (A.expBound U c) bAImpl hU.dimKer elimInProof_171.1 hindep hInlIdentityIdentity_2
      hpos hbig j
    have hcast : ((j + (n + 1) + 3 : ℕ) : ℝ) = (j : ℝ) + ((n + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
    obtain ⟨f, hf, hform⟩ := formHeightImpl k K (n + 1) d c y A R U hinj hy0 hy1 hc hElimIdentity_2 hU (j + (n + 1) + 3) j
      ⟨h, by rw [hcast]; exact hh, hNeInProof⟩
    obtain ⟨cc, hcc, hlv⟩ := ((ofSymmApply k K (n + 1)).2 A.D).2.2 D
    refine ⟨f * cc ^ (j + (n + 1) + 3), mul_ne_zero hf (pow_ne_zero _ hcc), fun O hO => ?_⟩
    obtain ⟨b0Impl, hb0Impl⟩ := hc.1 O hO
    obtain ⟨u, hu1, hu2⟩ := hClosedBallCons k K (n + 1) d y (A.ring b0Impl : Set K) (A.z b0Impl) (A.a b0Impl) A.D O hy0 (A.chartImpl b0Impl).2
      (fun x hx => hb0Impl x hx)
    refine ⟨u, hu1, fun a => ?_⟩
    have hvImpl : O.valuation (A.integralIdentity_3 b0Impl) = O.valuation (eNNReal_2 A.D u) := hu2.symm
    calc O.valuation (y a ^ j * (f * cc ^ (j + (n + 1) + 3)))
        = O.valuation (y a ^ j * f) * O.valuation cc ^ (j + (n + 1) + 3) := by rw [← mul_assoc, map_mul, map_pow]
      _ ≤ O.valuation (A.integralIdentity_3 b0Impl) ^ (j + (n + 1) + 3) * O.valuation cc ^ (j + (n + 1) + 3) :=
        mul_le_mul_left (hform O b0Impl hb0Impl a) _
      _ = O.valuation (eNNReal_2 D u) ^ (j + (n + 1) + 3) := by rw [hlv u, hvImpl, map_mul, mul_pow, mul_comm]

end Arithmetic.MilnorWood.TupleHeightInequality
