module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.UnivFilter
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.LogLeSum

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent

namespace SubgroupOfCondition

theorem sumNonneg {F : Type} [Field F] [NumberField F] {r : ℕ} (z : Fin (r + 1) → F) (t : F) (e : ℕ) :
    0 ≤ sumInProof_2 z t e :=
  finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg <| by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le

end SubgroupOfCondition

open SubgroupOfCondition_3 SubgroupOfCondition in
theorem hqhomInProof : SubgroupOfCondition := by
  intro hconvInProof hqhomInProof_2 hMul hqhomInProof_3 k _ _ r ι _ ρ hρ ω G hspImpl hclImpl K _ _ o ξ hg s e hs hred hno ε hε
  classical
  obtain ⟨Φ⟩ := hconvInProof k r ι ρ hρ ω G hspImpl hclImpl K o ξ hg
  obtain ⟨N, hPs⟩ := hqhomInProof_2 k r ι ρ hρ ω K o ξ Φ Unit (fun _ => s) e (fun _ => hs) hno
  obtain ⟨-, hs0⟩ := aevalNeZero_8 ω hno hg.1.2.1
  let isCMAlgebraicClosure : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ ξ b ≠ 0
  have hIs : ∀ b ∈ isCMAlgebraicClosure, ω.MatrixDerivationCondition ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := fun b hb => by
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.1 hb).2
    have hsbImpl : aeval (fun l => ξ l / ξ b) s ≠ 0 := by
      have : (fun l => ξ l / ξ b) = (ξ b)⁻¹ • ξ := by
        funext l
        simp [div_eq_inv_mul]
      rw [this, aevalEqAlgebraMap_2 hs]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb2)) hs0
    exact hMul k r ι ρ hρ ω K o ξ Φ hspImpl b hb1 hb2 s hsbImpl (hred b hb1 hb2)
  obtain ⟨A₀, hA₀⟩ := hPs.add (LogForms.MatrixDerivationCondition.mprInProof isCMAlgebraicClosure hIs)
  obtain ⟨𝒢, h𝒢⟩ := hA₀ ε hε
  choose subalgebraInProof_5 hC using h𝒢
  choose mvPowerSeries_6 RangeIsAlgClosedCondition minpolyIdentity hNatDegreeLeN_2 minpolyIdentity_18 hNatDegreeLeN using fun g : K => finitePlaceEqAlgebraMap (k := k) hg.2.1 hg.1.2.1 g
  let q : MvPolynomial (Fin (r + 1)) k := X o * (∏ b ∈ isCMAlgebraicClosure, X b) * s * ∏ g ∈ 𝒢, mvPowerSeries_6 g
  have hqhom : q.IsHomogeneous (1 + ∑ b ∈ isCMAlgebraicClosure, 1 + e + ∑ g ∈ 𝒢, minpolyIdentity g) :=
    (((isHomogeneous_X k o).mul (IsHomogeneous.prod _ _ _ fun b _ => isHomogeneous_X k b)).mul hs).mul
      (IsHomogeneous.prod _ _ _ fun g _ => hNatDegreeLeN_2 g)
  have hAevalIdentity_21 : aeval ξ q ≠ 0 := by
    simp only [q, map_mul, map_prod, aeval_X, hg.1.2.1, one_mul]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b hb => (Finset.mem_filter.1 hb).2.2) hs0)
      (Finset.prod_ne_zero_iff.2 fun g _ => minpolyIdentity_18 g)
  obtain ⟨castInProof_2, Bc, hc⟩ := hqhomInProof_3 k r ι Unit ρ hρ ω G hspImpl hclImpl (fun _ => q) (fun _ => ⟨_, hqhom⟩)
  refine ⟨q, _, |A₀| + N + e * |castInProof_2|, fun d => |subalgebraInProof_5 d| + e * |Bc d|, hqhom, hAevalIdentity_21, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  have hbc := ω.valueNonneg_45 z
  have hD := LogForms.oneLeLog_2 F
  have hh := logHeight_nonneg z
  have hzcImpl := sumNonneg z (aeval z s) e
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hMulEqMulLeMulOfNonnegRight_13 : A₀ * ω.heightOneSpectrumValuation_2 z ≤ |A₀| * ω.heightOneSpectrumValuation_2 z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
  have hC' : subalgebraInProof_5 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      |subalgebraInProof_5 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have hMulEqMulNonneg_8 : 0 ≤ (e : ℝ) * |castInProof_2| * ω.heightOneSpectrumValuation_2 z := mul_nonneg (mul_nonneg e0 (abs_nonneg _)) hbc
  have hValueNonneg_82 : 0 ≤ (e : ℝ) * |Bc (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (mul_nonneg e0 (abs_nonneg _)) (by linarith)
  have hMulEqMulNonneg_30 : 0 ≤ |A₀| * ω.heightOneSpectrumValuation_2 z := mul_nonneg (abs_nonneg _) hbc
  have inlInr : 0 ≤ (N : ℝ) * ω.heightOneSpectrumValuation_2 z := mul_nonneg (Nat.cast_nonneg _) hbc
  have hC0Impl : 0 ≤ |subalgebraInProof_5 (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_nonneg (abs_nonneg _) (by linarith)
  have hMatrixIdentity_4 : 0 ≤ ε * logHeight z := mul_nonneg hε.le hh
  by_cases hqz : aeval z q = 0
  · have hon : P.subringInProof_3 fun _ : Unit => q := (LogForms.Point.SrcCompatAevalIffTgtData.subringIffEval (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hc F E z P hP hon with h | h
    · exact Or.inl h
    · right
      have h1 : castInProof_2 * ω.heightOneSpectrumValuation_2 z ≤ |castInProof_2| * ω.heightOneSpectrumValuation_2 z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
      have h2 : Bc (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
          |Bc (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      have h3 : (e : ℝ) * logHeight z ≤
          e * (|castInProof_2| * ω.heightOneSpectrumValuation_2 z + |Bc (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (by linarith) e0
      nlinarith
  · right
    have hzo : z o ≠ 0 := fun h0 => hqz (by simp only [q, map_mul, aeval_X, h0, zero_mul])
    have heightLeFinrank : aeval z s ≠ 0 := fun h0 => hqz (by simp only [q, map_mul, h0, mul_zero, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (LogForms.Point.SrcCompatAevalIffTgtData.aevalIffEval hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self hzo
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact aevalEqZero_13 ω hρ hg z hzρ hzo
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, aevalEqAlgebraMap_2 hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hzo)) hqz
    obtain ⟨aevalIdentityAeval, hqA, hCoeffMemComap⟩ := aevalIdentity_184 ξ x hspec q hxq
    have hHqhom_3 : ∀ l, ξ l ∈ aevalIdentityAeval.A ∧ aevalIdentityAeval.val (ξ l) = x l := fun l => by simpa using hCoeffMemComap (X l)
    have hk : ∀ c : k, algebraMap k K c ∈ aevalIdentityAeval.A ∧ aevalIdentityAeval.val (algebraMap k K c) = algebraMap k F c := fun c => by
      simpa using hCoeffMemComap (C c)
    have hA : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p ∈ aevalIdentityAeval.A := fun p => (hCoeffMemComap p).1
    have hdvd : ∀ a, a ∣ q → (aeval ξ a)⁻¹ ∈ aevalIdentityAeval.A := fun a ha => aevalMembership_10 aevalIdentityAeval ξ hA hqA ha hAevalIdentity_21
    have hchart : ∀ b ∈ isCMAlgebraicClosure, ∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p ∈ aevalIdentityAeval.A ∧
        aevalIdentityAeval.val (aeval (fun l => ξ l / ξ b) p) = aeval (fun l => x l / x b) p := by
      intro b hb p
      have hValueNeZero_22 := (Finset.mem_filter.1 hb).2.2
      have hinv : (ξ b)⁻¹ ∈ aevalIdentityAeval.A := by
        have := hdvd (X b) ((((Finset.dvd_prod_of_mem X hb).mul_left (X o)).mul_right s).mul_right _)
        simpa using this
      have hPowEqMapInv : aevalIdentityAeval.val (ξ b)⁻¹ = (x b)⁻¹ := by rw [eqOrNeInvZeroEq aevalIdentityAeval (hHqhom_3 b).1 hinv hValueNeZero_22, (hHqhom_3 b).2]
      have hy : ∀ l, ξ l / ξ b ∈ aevalIdentityAeval.A ∧ aevalIdentityAeval.val (ξ l / ξ b) = x l / x b := fun l => by
        refine ⟨by rw [div_eq_mul_inv]; exact aevalIdentityAeval.A.mul_mem (hHqhom_3 l).1 hinv, ?_⟩
        rw [div_eq_mul_inv, algebraMapInProof_2 aevalIdentityAeval (hHqhom_3 l).1 hinv, (hHqhom_3 l).2, hPowEqMapInv, div_eq_mul_inv]
      obtain ⟨h1, h2⟩ := mvPolynomialIdentity_3 aevalIdentityAeval hk _ (fun l => (hy l).1) p
      refine ⟨h1, ?_⟩
      rw [h2]
      exact congrArg (fun y => aeval y p) (funext fun l => (hy l).2)
    have hMemUnionLeftIdentity : ∀ g ∈ 𝒢, g ∈ aevalIdentityAeval.A := fun g hg' => by
      have hinv := hdvd (mvPowerSeries_6 g) ((Finset.dvd_prod_of_mem mvPowerSeries_6 hg').mul_left _)
      have : g = aeval ξ (RangeIsAlgClosedCondition g) * (aeval ξ (mvPowerSeries_6 g))⁻¹ := by rw [← hNatDegreeLeN g, mul_inv_cancel_right₀ (minpolyIdentity_18 g)]
      rw [this]
      exact aevalIdentityAeval.A.mul_mem (hA _) hinv
    have hAevalNeMapMul : aeval x s ≠ 0 := fun h0 => hxq (by simp only [q, map_mul, h0, mul_zero, zero_mul])
    obtain ⟨T₀, S, c, hT₀, hS, hsplit⟩ := unionEqNumberField ω (fun _ : Unit => s) (fun _ => hs) x hxo () hAevalNeMapMul
    simp only [ciSup_const] at hS hsplit
    have hCBound_2 : ∀ w ∈ S, c w ∈ isCMAlgebraicClosure := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, fun h0 => h2 ?_⟩
      simpa using hspec (X (c w)) (by simpa using h0)
    have hEqInProof_35 : ∀ b ∈ isCMAlgebraicClosure, ∀ w ∈ S.filter (fun w => c w = b), ∀ l, w (aevalIdentityAeval.val (ξ l / ξ b)) ≤ 1 := by
      intro b hb w hw l
      obtain ⟨hwS, algebraMapInProof_149⟩ := Finset.mem_filter.1 hw
      have := (hchart b hb (X l)).2
      simp only [aeval_X] at this
      rw [this, ← algebraMapInProof_149]
      exact (hS w hwS).2.2.1 l
    have hlt : ∀ w ∈ S, w (aeval z s) < w (z (c w)) ^ e := by
      intro w hw
      obtain ⟨-, h2, -, h4⟩ := hS w hw
      have hzb : z (c w) ≠ 0 := fun h0 => h2 (by rw [hx]; simp [h0])
      have heq : (fun l => x l / x (c w)) = (z (c w))⁻¹ • z := by
        rw [hx]
        funext l
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [heq, aevalEqAlgebraMap_2 hs, map_mul, map_pow, map_inv₀, inv_pow,
        inv_mul_lt_iff₀ (pow_pos ((FinitePlace.pos_iff).2 hzb) e), mul_one] at h4
      exact h4
    have hHqhom : ∀ l, aevalIdentityAeval.val (ξ l) = x l := fun l => (hHqhom_3 l).2
    have hAevalEqAlgebraMap_3 : aevalIdentityAeval.val (aeval ξ s) = aeval x s := (hCoeffMemComap s).2
    have ht₁ : (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((⨆ l, v (x l)) ^ e / v (aeval x s)) +
        ∑ w ∈ T₀, Real.log ((⨆ l, w (x l)) ^ e / w (aeval x s)) -
        N * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
        ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (aevalIdentityAeval.val (ξ l))) ^ e /
          ⨆ i : Unit, v (aevalIdentityAeval.val (aeval ξ ((fun _ => s) i)))) +
          ∑ w ∈ T₀, (Real.log ((⨆ l, w (aevalIdentityAeval.val (ξ l))) ^ e / ⨆ i : Unit, w (aevalIdentityAeval.val (aeval ξ ((fun _ => s) i)))) -
            N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      simp only [hHqhom, hAevalEqAlgebraMap_3, ciSup_const, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    let specInProof_3 : Fin (r + 1) → ℝ := fun b => ∑ w ∈ S.filter (fun w => c w = b),
      (-Real.log (w (aevalIdentityAeval.val (aeval (fun l => ξ l / ξ b) s))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    have ht₂ : ∑ w ∈ S, (-Real.log (w (aeval (fun l => x l / x (c w)) s)) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) = ∑ b ∈ isCMAlgebraicClosure, specInProof_3 b := by
      rw [← Finset.sum_fiberwise_of_maps_to hCBound_2]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun w hw => ?_
      have algebraMapInProof_149 := (Finset.mem_filter.1 hw).2
      rw [algebraMapInProof_149, (hchart b hb s).2]
    have hmainImpl := hC (finrank ℚ F) F rfl aevalIdentityAeval hMemUnionLeftIdentity (fun c => (hk c).1) _
      ⟨_, _, ⟨T₀, ht₁⟩, ⟨specInProof_3, fun b hb => ⟨_, hEqInProof_35 b hb, rfl⟩, ht₂.le⟩, le_rfl⟩
    have hHqhom_2 : (fun l => aevalIdentityAeval.val (ξ l)) = x := funext hHqhom
    rw [hHqhom_2] at hmainImpl
    have hbnd : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.heightOneSpectrumValuation_2 x := by
      have h := AevalMvPowerSeriesTheory.finitePlaceBound ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      exact e1.symm.le.trans (by convert h)
    have hCoeffMemS := logLeSum z heightLeFinrank e S c hlt
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero hzo)
    have hbcxImpl : ω.heightOneSpectrumValuation_2 x = ω.heightOneSpectrumValuation_2 z := by
      rw [hxs]
      exact finsumCongrFinitePlaceEq ω z (inv_ne_zero hzo)
    rw [logHeight_eq_zero_of_subsingleton (fun _ : Unit => aeval x s), hhx] at hsplit
    rw [hhx, hbcxImpl] at hmainImpl
    rw [hbcxImpl] at hbnd
    have hMulIdentityEqSqrt : (N : ℝ) * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ N * ω.heightOneSpectrumValuation_2 z :=
      mul_le_mul_of_nonneg_left hbnd (Nat.cast_nonneg _)
    have hsdImpl : ∑ w ∈ S, (-Real.log (w (aeval (fun l => x l / x (c w)) s)) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) = ∑ w ∈ S, -Real.log (w (aeval (fun l => x l / x (c w)) s)) -
        ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Finset.sum_sub_distrib _ _
    nlinarith

end Corollaries.LogCotangent
