import P.ArithmeticMiyaokaYau.GaloisStablePoints.ArithmeticEffectiveFormCondition
import P.ArithmeticMiyaokaYau.GaloisStablePoints.IsNonarchimedeanIff

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Parshin Parshin.PluricanonicalDegree
open Module FunctionFieldCurves NumberField DynamicalSetting
open scoped Classical

private theorem instConjActToConjAct {V m e IsAlgebraicSubringCondition tendstoGtCoeff ty Y c psumInProof_6 η A B t : ℝ} (he : 0 < e) (hm : 2 ≤ m)
    (hη : 0 ≤ η) (hA : psumInProof_6 ≤ A) (h1 : e * (V - IsAlgebraicSubringCondition) ≤ tendstoGtCoeff) (h2 : tendstoGtCoeff ≤ m * (m - 1) / 2 * ty + e * (B + t))
    (h3 : ty ≤ e * (Y + c + psumInProof_6 * η)) : 
    V ≤ m * (m - 1) / 2 * (Y + A * η) + (IsAlgebraicSubringCondition + m * (m - 1) / 2 * c) + B + t := by
  have b1Impl : m * (m - 1) / 2 * ty ≤ m * (m - 1) / 2 * (e * (Y + c + psumInProof_6 * η)) :=
    mul_le_mul_of_nonneg_left h3 (by nlinarith)
  have b2Impl : m * (m - 1) / 2 * (Y + c + psumInProof_6 * η) ≤ m * (m - 1) / 2 * (Y + c + A * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have b3Impl := mul_le_mul_of_nonneg_left b2Impl he.le
  refine le_of_mul_le_mul_left ?_ he
  nlinarith

theorem psumLam : LamConditionCondition_5 := by
  intro pl finsuppAntidiagIffDegree ch st psum ⟨c₁, t₁, hc₁⟩ ⟨c₂, t₂, hc₂⟩ ⟨c₃, t₃, hc₃⟩
  have t1 : lamInProof fun n : ℕ => Real.log n.factorial := .lamGtLog (by fun_prop)
  refine ⟨fun p => c₃ p.2 * (p.2.1 * p.2.1 + 1) + ∑ s ∈ Finset.range (p.2.2.1 + 1), c₁ (p.2.1, s) +
      (2 * p.1 - 2) * p.2.2.1,
    fun p => c₂ (p.2.2.1, p.2.2.2.2, (2 * p.2.2.2.2 - 1) * (p.1 - 1)) + p.2.2.2.2 * (p.2.2.2.2 - 1) / 2 *
      ((2 * p.1 - 2) * Real.log p.2.2.1.factorial + (2 * p.1 - 2) * (p.2.2.1 * p.2.2.1)),
    .lamGtAdd (.lamGtAdd (by fun_prop) (AbsSumLeSumAbsAddLeAddLeftTheory.isNonarchimedeanIff (f := fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => c₁ (q.1.2.1, q.2))
      (by fun_prop) (by fun_prop))) (by fun_prop),
    .lamGtAdd (by fun_prop) (.lamGtMul (by fun_prop) (.lamGtAdd (.lamGtMul (by fun_prop) (t1.comp (by fun_prop)))
      (by fun_prop))), fun g d N₀ J hg => ?_⟩
  obtain ⟨expAevalIdentity, eA, hLamMembership, hMulLeMulOfNonnegLeftIdentity_2⟩ := hc₃ d N₀ J
  choose HasDerivAtCondition eCImpl pderivInProof_11 hFinrankIdentity using fun s => hc₁ d s
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), HasDerivAtCondition s := Finset.sum_nonneg fun s _ => pderivInProof_11 s
  refine ⟨expAevalIdentity * (d * d + 1) + ∑ s ∈ Finset.range (N₀ + 1), HasDerivAtCondition s + (2 * g - 2) * N₀, by simp only [eA, eCImpl],
    by positivity, fun m hm => ?_⟩
  obtain ⟨IsAlgebraicSubringCondition, eL, hleft⟩ := hc₂ N₀ m (dim g m) (by omega)
  refine ⟨IsAlgebraicSubringCondition + m * (m - 1) / 2 * ((2 * g - 2) * Real.log N₀.factorial + (2 * g - 2) * (N₀ * N₀)), by rw [eL], ?_⟩
  clear eA eCImpl eL hc₁ hc₂ hc₃
  intro F K _ _ _ _ _ _ n C E _ _ _ Y n₀ n₁ s r b u e R f γ γ' A₀ η ε B hFE hd hgen h₀ h₁ hodd hrs hη hsmImpl hmo algebraMapInProof_147
    hR hspImpl hno
  obtain ⟨rankOneInProof, depCondition_7⟩ := st F K n C g n₀ n₁ N₀ s Y b e A₀ hsmImpl
  obtain ⟨P⟩ := pl.idealNeZero F
  obtain ⟨c, q, ⟨hq, hq', hc⟩, scInProof_7⟩ := hMulLeMulOfNonnegLeftIdentity_2 F K n C hd P Y s r g n₀ n₁ b u η _ e R rankOneInProof hmo hgen hg h₀ h₁ hodd
    hsmImpl.rat.2 depCondition_7 hR
  obtain ⟨Z, hZImpl⟩ := algebraMapInProof_147 _ ((((ch K Y).2.2 Y).2.2 m).2.2 _ f hspImpl)
  obtain ⟨E', _, _, _, hEE, hZE⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below F E' T (hFE.trans hEE)
  choose ι hι using fun a : F => (hFE.trans hEE) (up a) ⟨a, rfl⟩
  obtain ⟨y, hy, hyi, hyf, hytImpl⟩ := psum F E' P T D R N₀.factorial (2 * g - 2) ((2 * g - 2) * (N₀ * (N₀ + η)))
    N₀.factorial_ne_zero hχ
  obtain ⟨l, hl, hlv, hlt⟩ := hleft F K n C E E' T Y Y s b f γ γ' hT hEE rankOneInProof
    (fun j => hspImpl ▸ Submodule.subset_span ⟨j, rfl⟩) hno
  have hb0Impl : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hW := hsmImpl.height
  have hL := (pl.plain F).2.2.2.1
  have hsN : s ≤ N₀ := by have := hsmImpl.card; omega
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hE : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast finrank_pos
  have hd' : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  generalize A₀ * (C.H + 1) = W at *
  have hPolynomialGtAlgebraMap : 0 ≤ W := hb0Impl.trans hW
  have x0 : 0 ≤ W + valuationLtOne_5 F + 1 := by positivity
  have x1 : 0 ≤ expAevalIdentity * (d * d + 1) * (W + valuationLtOne_5 F + 1) := by positivity
  have x2Impl := mul_nonneg hS x0
  have powBoundInProof_2 : 0 ≤ (2 * g - 2) * N₀ * (W + valuationLtOne_5 F + 1) := by positivity
  have hh : expAevalIdentity * (finrank ℚ F * (finrank ℚ F * W) + ht b + valuationLtOne_5 F + 1) ≤ η + (expAevalIdentity * (d * d + 1) +
      ∑ s ∈ Finset.range (N₀ + 1), HasDerivAtCondition s + (2 * g - 2) * N₀) * (W + valuationLtOne_5 F + 1) := by
    have y1Impl : (finrank ℚ F : ℝ) * (finrank ℚ F * W) ≤ d * (d * W) := by gcongr
    have y2 : 0 ≤ (d : ℝ) * d * (valuationLtOne_5 F + 1) := by positivity
    have hRLeY : expAevalIdentity * (finrank ℚ F * (finrank ℚ F * W) + ht b + valuationLtOne_5 F + 1) ≤ expAevalIdentity * ((d * d + 1) * (W + valuationLtOne_5 F + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hLamMembership
    nlinarith
  have key := hZImpl E' T (fun ν w => (c ν w).map ι) (fun _ => ι q) _ y l hZE
    (fun ν => ⟨fun h => hq (by have := hι q; rw [h] at this; simpa [up] using this.symm), fun w hw =>
      ⟨fun h => (hc ν w hw).1 ?_, fun i => by simpa only [Matrix.map_apply, hι] using ((hc ν w hw).2 i).trans hh⟩⟩)
    (by simpa only [hι] using hq'.trans hh) (fun a => (hFinrankIdentity s F hd b r u η hη rankOneInProof.points hmo a).trans ?_) hy hl hlv
    (fun v => ?_) (fun v => ?_)
  · refine instConjActToConjAct hE (by exact_mod_cast hm) (psumInProof_6 := (2 * g - 2) * N₀) hη ?_ hlt key (hytImpl.trans (le_of_eq (by ring)))
    have : 0 ≤ expAevalIdentity * (d * d + 1) := by positivity
    linarith
  · have e1 : (algebraMap E' AlgebraicClosureCarrier).mapMatrix ((c ν w).map ι) = (algebraMap F AlgebraicClosureCarrier).mapMatrix (c ν w) := by
      ext i j; exact hι _
    have e2 := (algebraMap E' AlgebraicClosureCarrier).map_det ((c ν w).map ι)
    rw [h, e1, ← RingHom.map_det, map_zero] at e2
    exact (map_eq_zero _).1 e2.symm
  · have y1Impl : HasDerivAtCondition s ≤ ∑ s ∈ Finset.range (N₀ + 1), HasDerivAtCondition s :=
      Finset.single_le_sum (fun s _ => pderivInProof_11 s) (Finset.mem_range.2 (by omega))
    have y2 : HasDerivAtCondition s * (ht b + valuationLtOne_5 F + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), HasDerivAtCondition s) * (W + valuationLtOne_5 F + 1) :=
      mul_le_mul y1Impl (by linarith) (by positivity) hS
    nlinarith
  · obtain ⟨σ, hσ⟩ := hT.inf v
    have e1 : ⇑(T.inf v) = fun a => ‖σ a‖ := funext hσ
    have e2 := (finsuppAntidiagIffDegree.pole (T.inf v) s r b u).1 η hη (e1 ▸ hmo.inf σ)
    have e3Impl : (r : ℝ) ≤ N₀ := by exact_mod_cast hrs.trans hsN
    rw [hyi]
    exact mul_le_mul_of_nonneg_left (e2.trans (by gcongr)) hχ
  · have := scInProof_7 (T.fin v) (D.fin v) (D.t v) (hT.fin v) (one_pos.trans_le (D.pos v)) (D.evalEqZero_10 v)
    rw [hyf]
    simpa only [valuationStrictBound, Matrix.map_apply, hι] using this

end Arithmetic.EffectiveFormImpl
