import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.PlaceIntegrality.NumberFieldSmoothCurveCondition
import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeTowerMapSmul
import P.ArithmeticMiyaokaYau.PlaceIntegrality.HcompOfAlgebraMapEq
import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeCondition2
import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeCondition
import P.ArithmeticMiyaokaYau.PlaceIntegrality.LetIField

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData.LeCsInfMinChoiceTheory
open Module FunctionFieldCurves NumberField DynamicalSetting PluricanonicalDegree IsDedekindDomain EffectiveFormImpl
open scoped Classical

theorem inlBound {g : ℕ} (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) {J : ℕ} (hJImpl : (2 * g - 2 + 3 * dim g 2) / ε ≤ J)
    (ν : ℕ) (m : ℕ → ℕ) (s : ℝ) (hν : ν ≤ dim g 2) (hm : ∀ i, 0 < m i)
    (hs : ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s) : ∃ κ : IntMetricSpaceMulActionDepClass g J, κ.ν = ν ∧ (∀ j < ν, κ.m j ≤ m j) ∧
      κ.addBound_20 ≤ addBound_20 g s + ε := by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨α, a0, a1, e⟩ := addBoundEqPow hg s
  have J0Impl : (0 : ℝ) < J + 1 := by positivity
  have f1 := Nat.floor_le (mul_nonneg a0 J0Impl.le)
  have f2 := Nat.lt_floor_add_one (α * (J + 1))
  obtain ⟨κ, k1Impl, k2Impl, k3⟩ : ∃ κ : IntMetricSpaceMulActionDepClass g J, κ.ν = ν ∧ (∀ j < ν, κ.m j = min (m j) (J + 1)) ∧
      κ.α * (J + 1) = ⌊α * (J + 1)⌋₊ := by
    refine ⟨(⟨ν, by omega⟩, fun j => ⟨min (m j - 1) J, by omega⟩, ⟨⌊α * (J + 1)⌋₊, ?_⟩), rfl, fun j hj => ?_,
      div_mul_cancel₀ _ J0Impl.ne'⟩
    · have : (⌊α * (J + 1)⌋₊ : ℝ) < J + 2 := by nlinarith
      exact_mod_cast this
    · have := hm j
      simp only [IntMetricSpaceMulActionDepClass.m, dif_pos (hj.trans_le hν)]
      omega
  refine ⟨κ, k1Impl, fun j hj => k2Impl j hj ▸ min_le_left _ _, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (J + 1) := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ one_div_pos.2 J0Impl
  have b1Impl : κ.α ≤ α := le_of_mul_le_mul_right (k3 ▸ f1) J0Impl
  have b2Impl : α - κ.α ≤ δ := by rw [hδ, le_div_iff₀ J0Impl]; linarith
  have b3Impl : ∑ i ∈ Finset.range ν, (1 / κ.m i : ℝ) ≤ s + dim g 2 * δ := by
    refine (Finset.sum_le_sum (g := fun i => 1 / (m i : ℝ) + δ) fun i hi => ?_).trans ?_
    · rw [k2Impl i (Finset.mem_range.1 hi)]
      rcases min_choice (m i) (J + 1) with h | h <;> rw [h]
      · linarith
      · rw [hδ, Nat.cast_succ]
        exact le_add_of_nonneg_left (by positivity)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add hs (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hν) d0.le)
  have b4Impl : κ.z ≤ α ^ 2 * (s + dim g 2 * δ) :=
    mul_le_mul (pow_le_pow_left₀ κ.valueNonneg_90 b1Impl 2) (k1Impl ▸ b3Impl) (by positivity) (by positivity)
  have pointSubmoduleLePow : α ^ 2 * (dim g 2 * δ) ≤ dim g 2 * δ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ a0 a1)
  have phiInProof : (2 * g - 2 + 3 * dim g 2) * δ ≤ ε := by
    rw [hδ, mul_one_div, div_le_iff₀' J0Impl]
    rw [div_le_iff₀ hε] at hJImpl
    linarith
  have phiInProof_2 := mul_le_mul_of_nonneg_left b2Impl (by linarith : (0 : ℝ) ≤ 2 * g - 2)
  rw [e, IntMetricSpaceMulActionDepClass.addBound_20]
  linarith

def LamNumberFieldCondition_8 : Prop := ∃ c : ℕ × ℕ × ℕ × AbsInvData → ℝ, lamInProof c ∧ ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε →
  ∃ A : ℝ, A = c (g, d, m, inlEqOne ε) ∧ ∀ (F : Type) [Field F]
  [NumberField F] (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.genus = g → C.PrimeIsDedekindDomainCondition S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, SchemeIsIntegralCondition C (l.valuation F).valuationSubring s ∧ addBound_20 g s ≤ r l) → ∃ V : ℝ,
    (∀ h ∈ normLeEval C 1, V ≤ h) ∧
    V + (m * (m - 1) / 2 * (∑ l ∈ S, (r l + 2 * ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A) ∈ normLeEval C m

theorem relBound_29 (encodeInProof_9 : Scheme.NumberFieldSmoothCurveCondition_5) (linkInProof_3 : FrameRationalPointCondition) (hTr : ArithmeticAbelianHeightsCondition_23) (baseInProof_25 : Base)
    (locInProof_62 : FrameFinitePlaceCondition) (sumElimInProof_5 : EtaleCoordinatesCoordConstPrimesData) (linkInProof_4 : LamFrameCondition_3) (hSP : LamNumberFieldCondition_2) (distCone : LamNumberFieldCondition_6) : LamNumberFieldCondition_8 := by
  obtain ⟨cn, caImpl, matrixInProof_26, ta, hSP⟩ := hSP
  obtain ⟨cN, c₀, cf, matrixGt_3, t₀, aevalMemSubmodule_2, distCone⟩ := distCone
  obtain ⟨cc, algebraMapIdentity_3, linkInProof_4⟩ := linkInProof_4
  obtain ⟨subringInProof_20, fromRowsEqMul, finiteIndexInProof_19⟩ : ∃ c : ℕ × ℕ × ℕ × AbsInvData → ℕ, lamInProof c ∧ ∀ p,
      c p = ⌈(2 * p.1 - 2 + 3 * ((2 * 2 - 1) * (p.1 - 1) : ℕ) : ℝ) / p.2.2.2.val⌉₊ :=
    ⟨_, (lamInProof.lamGt_10 (by fun_prop) (by fun_prop)).primeLogbPrime, fun _ => rfl⟩
  obtain ⟨c1, t1, e1⟩ : ∃ c : ℕ × ℕ × ℕ × AbsInvData → AbsInvData, lamInProof c ∧ ∀ p,
      c p = inlEqOne (p.2.2.2.val / (4 * (|caImpl (p.1, p.2.1)| + 1))) :=
    ⟨_, lamInProof.lamGt_6 (by fun_prop) (by fun_prop) fun p => by linarith [abs_nonneg (caImpl (p.1, p.2.1))], fun _ => rfl⟩
  obtain ⟨c2, t2, e2⟩ : ∃ c : ℕ × ℕ × ℕ × AbsInvData → AbsInvData, lamInProof c ∧ ∀ p,
      c p = inlEqOne (p.2.2.2.val / (4 * ((|c₀ (p.1, cn (p.1, p.2.1))| + 1) * (|caImpl (p.1, p.2.1)| + 1)))) :=
    ⟨_, lamInProof.lamGt_6 (by fun_prop) (by fun_prop) fun p => by
      nlinarith [abs_nonneg (caImpl (p.1, p.2.1)), abs_nonneg (c₀ (p.1, cn (p.1, p.2.1)))], fun _ => rfl⟩
  refine ⟨fun p => (p.2.2.1 : ℝ) * ((p.2.2.1 : ℝ) - 1) / 2 * p.2.2.2.val + p.2.2.2.val * p.2.1 +
    p.2.1 * |cc (cN (p.1, cn (p.1, p.2.1)), p.1, c2 p)| +
    p.2.1 * |cf (p.1, cn (p.1, p.2.1), subringInProof_20 p, p.2.1, p.2.2.1, c1 p)|, by fun_prop, fun g d m ε hg hm hε => ?_⟩
  obtain ⟨n, hSingleIdentity_18, en, singleIdentity, hspImpl⟩ := hSP g d hg
  obtain ⟨N₀, A₀, matrixInProof_52, e₀, hfb⟩ := distCone g n hg
  obtain ⟨J, hSubring_15⟩ : ∃ J, J = subringInProof_20 (g, d, m, inlEqOne ε) := ⟨_, rfl⟩
  have hJImpl := inlBound hg hε (J := J) (by rw [hSubring_15, finiteIndexInProof_19]; exact Nat.le_ceil _)
  have hpa : |hSingleIdentity_18| + 1 ≠ 0 := by positivity
  have hAddDistinct_3 : (|A₀| + 1) * (|hSingleIdentity_18| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|hSingleIdentity_18| + 1)) * (|hSingleIdentity_18| + 1) = ε / 4 := by field_simp
  have he2Impl : ε / (4 * ((|A₀| + 1) * (|hSingleIdentity_18| + 1))) * ((|A₀| + 1) * (|hSingleIdentity_18| + 1)) = ε / 4 := by
    field_simp
  have hE1Nonneg : 0 < ε / (4 * (|hSingleIdentity_18| + 1)) := by positivity
  have hE2Nonneg_2 : 0 < ε / (4 * ((|A₀| + 1) * (|hSingleIdentity_18| + 1))) := by positivity
  obtain ⟨hLink, efImpl, hTranscendentalDistinct⟩ := hfb J d m _ hm hE1Nonneg
  obtain ⟨castInProof_2, polynomialEqMvPolynomial, hc⟩ := linkInProof_4 N₀ g _ hE2Nonneg_2
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |castInProof_2| + d * |hLink|, by
    simp only [e1, e2, efImpl, polynomialEqMvPolynomial, hSubring_15, matrixInProof_52, e₀, en, singleIdentity], ?_⟩
  clear efImpl polynomialEqMvPolynomial hSubring_15 matrixInProof_52 e₀ en singleIdentity e1 e2 finiteIndexInProof_19
  intro F _ _ C S r hd hgen hgood hS
  obtain ⟨z, G, hplImpl, hFinrankIdentity⟩ := hspImpl F C S hd hgen hgood
  obtain ⟨K, _, _, _, _, j, P, zetaInProof_5, hsmoothInProof, hH, hH0, logHeightLeNum⟩ := baseInProof_25 F C n z G hplImpl
  have hg' : genusImpl AlgebraicClosureCarrier K = g := hsmoothInProof.trans hgen
  obtain ⟨Y, s, b, V, rankOneInProof, hHg_3, hHg_2, hvol⟩ := hTranscendentalDistinct F K P hd hg'
  have edgeInProof_8 : P.RationalPointInProof F Y.x := rankOneInProof.rat
  have hcmp := hc F K C j zetaInProof_5 n P Y s b V logHeightLeNum rankOneInProof hHg_2
  have hg2 : 2 ≤ genusImpl AlgebraicClosureCarrier K := hg' ▸ hg
  have hHcoordEachIdentity : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDBound_4 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, lastInProof_6, hSupportEqBy_6⟩ := maximalIdealEqLog S fun l => r l + ε
  have houseCoeff : ∀ l, IntegralCondition P Y g l J (R l) := fun l => by
    have link := fun s h => hg' ▸ locInProof_62 F K C j zetaInProof_5 n P Y l s hg2 logHeightLeNum edgeInProof_8 h
    rw [lastInProof_6]
    split_ifs with hl
    · rcases hS _ hl with h | ⟨s, hs, h⟩
      · exact .inl (by linarith)
      · obtain ⟨ν, m, h1, h2, h3, h4⟩ := link s hs
        obtain ⟨κ, rfl, k2Impl, k3⟩ := hJImpl ν m s h1 h2 h3
        exact .inr ⟨κ, impHq h4 k2Impl, by linarith⟩
    · obtain ⟨ν, m, -, h2, h3, h4⟩ := link _ (onePosInl (encodeInProof_9 F C _ (maximalIdealInProof.comapAtTop _) (hgood _ hl)))
      exact integralCondition_3 J h4 h2 (by simpa using h3)
  have hQ : finrank ℚ F * P.H ≤ |hSingleIdentity_18| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| + 1) := by
    unfold SmoothCurve.bound at hFinrankIdentity
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self hSingleIdentity_18) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self hSingleIdentity_18) hD
    have h3 := le_abs_self hSingleIdentity_18
    linarith
  have hb := hHg_3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  refine ⟨_, fun h hh => sub_le_iff_le_add.2 (hcmp h hh), ?_⟩
  intro E _ _ _ C' p hp
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] AlgebraicClosureCarrier := IsAlgClosed.lift
  let _ : Algebra E AlgebraicClosureCarrier := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', hHcomp, hRationalPointUnivCard⟩ := sumElimInProof_5 F K C j zetaInProof_5 n P logHeightLeNum E C' p hcomp hp
  have hRationalPointEqCommutes : ∀ y, P.RationalPointInProof F y → P.RationalPointInProof E y := fun y hy γ _ => hy γ fun a => γ.commutes a
  have subfieldInProof_128 : ∀ y, P.RationalPointInProof F y → y ∈ Set.range j' := fun y hy => (hRationalPointUnivCard y).1 (hRationalPointEqCommutes y hy)
  refine (hTr E K C' j' hHcomp Y m _ (subfieldInProof_128 _ edgeInProof_8) (by omega)).2 ?_
  intro N f γ γ' hF
  have hIn : subalgebraInProof F ≤ subalgebraInProof E := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap F E c, hcomp c⟩
  have hN : PluricanonicalDegree.InfDetFinDimData P Y m f γ γ' := by
    refine ⟨fun v => ⟨(hF.inf v).1, fun i σ hσ => ?_⟩,
      fun v => ⟨(hF.fin v).1, fun i v' V hv' hV => ?_⟩, hF.unit⟩
    · exact (linkInProof_3 E K C' j' hHcomp F n P Y σ m subfieldInProof_128 edgeInProof_8 _
        (maximalIdealInProof.sumMemAeval C' j' hHcomp _ _ hF.mem) ((hF.inf v).2 i σ hσ)).1 hm
    · obtain ⟨c, hc, u, -, he⟩ := (hF.fin v).2 i v' V hv' hV
      exact ⟨c, hc, u, he⟩
  have hvImpl := hvol E R N f γ γ' hIn houseCoeff hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have hMulLtN : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine maximalIdealInProof.evalIff hvImpl hEF (Nat.cast_nonneg _) ?_
  refine maximalIdealInProof.instConjActToConjAct hc1 hε hL hD hHcoordEachIdentity hDBound_4 (abs_nonneg _) (abs_nonneg _) he1 he2Impl
    hE1Nonneg.le hE2Nonneg_2.le hQ hb (sub_add_cancel _ _).ge hSupportEqBy_6.le ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem lamLamGt (h : LamNumberFieldCondition_8) (hF : NumberFieldSmoothCurveCondition_4) : LamNumberFieldCondition_4 := by
  obtain ⟨c, algebraMapIdentity_3, h⟩ := h
  have t : lamInProof fun p : ℕ × ℕ × ℕ × AbsInvData => inlEqOne (p.2.2.2.val / 2) :=
    lamInProof.lamGt_6 (by fun_prop) (by fun_prop) fun _ => one_le_two
  refine ⟨fun p => c (p.1, p.2.1, p.2.2.1, inlEqOne (p.2.2.2.val / 2)),
    algebraMapIdentity_3.comp (.evalEqZero (by fun_prop) (.evalEqZero (by fun_prop) (.evalEqZero (by fun_prop) t))), fun g d m ε hg hm hε => ?_⟩
  obtain ⟨A, eA, h⟩ := h g d m (ε / 2) hg hm (half_pos hε)
  refine ⟨A, eA, fun F _ _ C S r hd hgen hgood hS => ?_⟩
  obtain ⟨V, h1, h2⟩ := h F C S r hd hgen hgood hS
  have e1 : V ≤ transcendentalEqFinrank C 1 := le_csInf (hF F C 1 (hgen ▸ hg) one_pos).1 h1
  have e2 : transcendentalEqFinrank C m ≤ _ := csInf_le (hF F C m (hgen ▸ hg) (by omega)).2 h2
  have hMulLtN : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have e3Impl := mul_nonneg (show (0 : ℝ) ≤ m * (m - 1) / 2 by nlinarith) (mul_nonneg (half_pos hε).le (logNonneg_17 F))
  rw [mul_div_cancel₀ _ two_ne_zero] at e2
  linarith

end Arithmetic.Parshin.ConeFintypeDecEqLabelData.LeCsInfMinChoiceTheory

namespace Arithmetic.EffectiveFormImpl
open Parshin ConeFintypeDecEqLabelData

theorem toSubmoduleSchemeCondition : LocConditionSubmoduleCondition_2 := fun g l f c p b =>
  have toSubmoduleInProof_2 := schemeCondition_2 g.schemeInProof
  LeCsInfMinChoiceTheory.lamLamGt (LeCsInfMinChoiceTheory.relBound_29 g.schemeInProof_7 (schemeCondition_3 g.aevalEqAlgebraMap g.schemeInProof g.schemeInProof_5 g.schemeInProof_10 toSubmoduleInProof_2)
    (letIField g.aevalEqAlgebraMap g.place g.schemeInProof g.schemeInProof_5 g.detIdentityLeM g.schemeInProof_8 g.schemeInProof_3 g.schemeInProof_4 g.schemeInProof_9 toSubmoduleInProof_2)
    (schemeTower g.schemeInProof g.schemeInProof_5 g.detIdentityLeM g.schemeInProof_3 g.schemeInProof_6 g.towerImpl) l (hcompOfAlgebraMapEq g.schemeInProof g.place) c p b) f

end Arithmetic.EffectiveFormImpl
