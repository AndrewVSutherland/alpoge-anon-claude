import P.ArithmeticMiyaokaYau.PlaceIntegrality.FrameFinitePlaceCondition
import P.ArithmeticMiyaokaYau.PlaceIntegrality.MaximalIdealEmb
import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves NumberField DynamicalSetting PluricanonicalDegree IsDedekindDomain
open scoped Classical

def NumberFieldSmoothCurveCondition_29 : Prop := ∀ g d : ℕ, 2 ≤ g → ∃ B : ℝ, ∀ (m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A A' : ℝ, ∀ (F : Type) [Field F]
  [NumberField F] (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.genus = g → C.PrimeIsDedekindDomainCondition S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, SchemeIsIntegralCondition C (l.valuation F).valuationSubring s ∧ addBound_20 g s ≤ r l) → ∃ V : ℝ,
    V ≤ B * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) + A' ∧ (∀ h ∈ normLeEval C 1, V ≤ h) ∧
    V + (m * (m - 1) / 2 * (∑ l ∈ S, (r l + 2 * ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A) ∈ normLeEval C m

theorem maximalIdealEqLog {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (r : HeightOneSpectrum (𝓞 F) → ℝ) : ∃ R : FinitePlace F →₀ ℝ,
      (∀ l, R l = if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) ∧
      R.sum (fun l k => k * dNotMemAdjoin l) = ∑ l ∈ S, r l * Real.log (Ideal.absNorm l.asIdeal) := by
  refine ⟨.onFinset (S.image FinitePlace.mk) (fun l => if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) fun l hl =>
    Finset.mem_image.2 ⟨_, by_contra fun h => hl (if_neg h), FinitePlace.mk_maximalIdeal l⟩, fun l => rfl, ?_⟩
  rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_image fun a _ b _ h => FinitePlace.mk_eq_iff.1 h]
  exact Finset.sum_congr rfl fun l hl => by simp [dNotMemAdjoin, FinitePlace.maximalIdeal_mk, hl]

theorem relBound_29 (pl : NumberFieldPlaceCondition) (encodeInProof_9 : Scheme.NumberFieldSmoothCurveCondition_5) (linkInProof_3 : FrameRationalPointCondition) (hTr : ArithmeticAbelianHeightsCondition_23) (baseInProof_25 : Base)
    (locInProof_62 : FrameFinitePlaceCondition) (sumElimInProof_5 : EtaleCoordinatesCoordConstPrimesData) (linkInProof_4 : DepMatrixCondition) (hCr : DataImpl.FrameCondition_5)
    (hSP : ∀ g, 2 ≤ g → SmoothCurve.NumberFieldSmoothCurveCondition g) (distCone : NumberFieldFinrankCondition_100) : NumberFieldSmoothCurveCondition_29 := by
  intro g d hg
  obtain ⟨n, hSingleIdentity_18, hspImpl⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hfb⟩ := distCone g n hg
  obtain ⟨hLink_3, hLink_2, hcrImpl⟩ := hCr g ((N₀ + 1) ^ 2)
  refine ⟨hLink_3 * (|A₀| * |hSingleIdentity_18|), fun m ε hm hε => ?_⟩
  obtain ⟨J, hJImpl⟩ := inlBound hg hε
  have hpa : |hSingleIdentity_18| + 1 ≠ 0 := by positivity
  have hAddDistinct_3 : (|A₀| + 1) * (|hSingleIdentity_18| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|hSingleIdentity_18| + 1)) * (|hSingleIdentity_18| + 1) = ε / 4 := by field_simp
  have he2Impl : ε / (4 * ((|A₀| + 1) * (|hSingleIdentity_18| + 1))) * ((|A₀| + 1) * (|hSingleIdentity_18| + 1)) = ε / 4 := by
    field_simp
  have hE1Nonneg : 0 < ε / (4 * (|hSingleIdentity_18| + 1)) := by positivity
  have hE2Nonneg_2 : 0 < ε / (4 * ((|A₀| + 1) * (|hSingleIdentity_18| + 1))) := by positivity
  obtain ⟨hLink, hTranscendentalDistinct⟩ := hfb J d m _ hm hE1Nonneg
  obtain ⟨castInProof_2, hc⟩ := linkInProof_4 N₀ g _ hE2Nonneg_2
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |castInProof_2| + d * |hLink|,
    hLink_3 * (|A₀| * |hSingleIdentity_18| + |A₀| * d + d) + d * |castInProof_2|, ?_⟩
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
  have hb0Impl : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  refine ⟨_, ?_, fun h hh => sub_le_iff_le_add.2 (hcmp h hh), ?_⟩
  · have c1 := mul_le_mul_of_nonneg_left (hcrImpl K Y s b V rankOneInProof.branch (by
      have := rankOneInProof.le
      have := Nat.mul_le_mul (show s ≤ N₀ by omega) (show asIdealEqP Y ≤ N₀ by omega)
      rw [DataImpl.AtTopMeasureCondition]
      nlinarith) hHg_2) hHcoordEachIdentity.le
    have c2 := mul_le_mul_of_nonneg_left hb hHcoordEachIdentity.le
    have c3Impl := mul_le_mul_of_nonneg_left hQ (abs_nonneg A₀)
    have ofNatCond := mul_le_mul_of_nonneg_left hDBound_4 (abs_nonneg A₀)
    have ofNatCond_2 : hLink_3 * (finrank ℚ F * (ht b + 1)) ≤ hLink_3 * (|A₀| * (|hSingleIdentity_18| * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) +
        Real.log |(discr F : ℝ)| + 1)) + |A₀| * d + d) := mul_le_mul_of_nonneg_left (by linarith) hLink_2
    have dvdRflAlg := mul_le_mul hDBound_4 (neg_le_abs castInProof_2)
    have dvdRflMk := (mul_le_mul_of_nonneg_left (neg_le_abs castInProof_2) hHcoordEachIdentity.le).trans (mul_le_mul_of_nonneg_right hDBound_4 (abs_nonneg _))
    have htFinrankBound := mul_nonneg hHcoordEachIdentity.le (mul_nonneg hE2Nonneg_2.le hb0Impl)
    linarith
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

theorem logNonneg_17 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact Real.log_intCast_nonneg _

theorem lamLamGt (h : NumberFieldSmoothCurveCondition_29) (hF : NumberFieldSmoothCurveCondition_4) : NumberFieldSmoothCurveCondition_14 := by
  intro g d m ε hg hm hε
  obtain ⟨B, h⟩ := h g d hg
  obtain ⟨A, A', h⟩ := h m (ε / 2) hm (half_pos hε)
  refine ⟨A, fun F _ _ C S r hd hgen hgood hS => ?_⟩
  obtain ⟨V, -, h1, h2⟩ := h F C S r hd hgen hgood hS
  have e1 : V ≤ transcendentalEqFinrank C 1 := le_csInf (hF F C 1 (hgen ▸ hg) one_pos).1 h1
  have e2 : transcendentalEqFinrank C m ≤ _ := csInf_le (hF F C m (hgen ▸ hg) (by omega)).2 h2
  have hMulLtN : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have e3Impl := mul_nonneg (show (0 : ℝ) ≤ m * (m - 1) / 2 by nlinarith) (mul_nonneg (half_pos hε).le (logNonneg_17 F))
  rw [mul_div_cancel₀ _ two_ne_zero] at e2
  linarith

theorem subgroupBGtScheme (h : NumberFieldSmoothCurveCondition_29) : NumberFieldSmoothCurveCondition_30 := by
  intro g d ε hg hε
  obtain ⟨B, h⟩ := h g d hg
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (B / (ε / 2))
  refine ⟨m₀ + 2, fun m hm => ?_⟩
  obtain ⟨A, A', h⟩ := h m (ε / 4) (by omega) (by positivity)
  refine ⟨A + A', fun F E _ _ _ _ _ C C' p S r hd hgen hp hgood hS n t s γ γ' a1 a2 a3 a4Impl ackBound_2 ackBound_3 => ?_⟩
  obtain ⟨V, h1, -, h2⟩ := h F C S r hd hgen hgood hS
  refine (h2 E C' p hp n t s γ γ' a1 a2 a3 a4Impl ackBound_2 ackBound_3).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have prodEqMul : (m₀ + 2 : ℝ) ≤ m := by exact_mod_cast hm
  have m0 : (0 : ℝ) ≤ m₀ := m₀.cast_nonneg
  have hD := logNonneg_17 F
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hR : 0 ≤ ∑ l ∈ S, r l * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l hl => mul_nonneg
    ((hS l hl).elim (fun h => by linarith) fun ⟨s, h, h'⟩ => (addBoundNonneg_2 hg (sNonneg h)).trans h')
    (Real.log_natCast_nonneg _)
  simp only [add_mul _ _ (Real.log (Ideal.absNorm _)), Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [div_le_iff₀ (half_pos hε)] at hm₀
  have b1Impl : B ≤ m ^ 2 / 2 * (ε / 2) := hm₀.trans (mul_le_mul_of_nonneg_right (by nlinarith) (half_pos hε).le)
  have b2Impl := mul_le_mul_of_nonneg_right b1Impl (add_nonneg hL hD)
  have b3Impl := mul_nonneg (show (0 : ℝ) ≤ m / 2 by positivity) (add_nonneg (add_nonneg hR (mul_nonneg (half_pos hε).le hL))
    (mul_nonneg (show (0 : ℝ) ≤ 2 * g - 2 + ε / 4 by linarith) hD))
  have b4Impl := mul_nonneg (sq_nonneg (m : ℝ)) (mul_nonneg hε.le hD)
  linarith

theorem impHgood (h : NumberFieldSmoothCurveCondition_30) : NumberFieldSmoothCurveCondition_6 := fun g d ε hg hε => (h g d ε hg hε).imp fun _ h m hm =>
  (h m hm).imp fun _ h F E _ _ _ _ _ C C' p S r hd hgen hp hgood hS => h F E C C' p S (fun l => r l) hd hgen hp hgood
    fun l hl => (hS l hl).imp (fun h => by
      have : (2 * g : ℝ) ≤ r l + 2 := by exact_mod_cast (by omega : 2 * g ≤ r l + 2)
      linarith) fun ⟨ν, h, h'⟩ => ⟨ν, onePosInl h, (addBoundLeMul hg _).trans (by exact_mod_cast h')⟩

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
