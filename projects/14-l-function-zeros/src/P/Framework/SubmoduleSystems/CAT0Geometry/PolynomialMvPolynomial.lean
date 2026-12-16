module

public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import P.Framework.SubmoduleSystems.CAT0Geometry.FilterEqLim
import P.Framework.SubmoduleSystems.CAT0Geometry.SupportLeUniv
import P.Framework.SubmoduleSystems.CAT0Geometry.UnivEqProj
import P.MetricUltralimits.CAT0Ultralimits.MetricSpaceDist

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]
open RadialMetricAction
def DegMatrixCondition (deg : L → EReal) (h : L2Filtration L) : Prop :=
  (∀ S, deg S ≤ (conePairing (ofLatticeElement S) h : ℝ)) ∧ ∀ a, deg (h.step a) = (conePairing (ofLatticeElement (h.step a)) h : ℝ)
structure DegERealBotData (deg : L → EReal) : Prop where
  bot : deg ⊥ = 0
  top : deg ⊤ ≠ ⊥
  ne_top : ∀ a, deg a ≠ ⊤
  sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)
  existsIdealWellFoundedGt : @UpperSemicontinuous L _ (RealValuedLattice.metricSpaceInProof (L := L)).toUniformSpace.toTopologicalSpace _
    deg

private theorem eRealLeDeg {deg : L → EReal}
    (existsIdealWellFoundedGt : @UpperSemicontinuous L _ (RealValuedLattice.metricSpaceInProof (L := L)).toUniformSpace.toTopologicalSpace _
      deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, RealValuedLattice.rankDistance S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) :
    (c : EReal) ≤ deg T := by
  let _ := RealValuedLattice.metricSpaceInProof (L := L)
  by_contra! hlt
  obtain ⟨r, hr1, hr2Impl⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (existsIdealWellFoundedGt T r hr1)
  obtain ⟨S, hS, hdegImpl⟩ := h (min δ (c - r)) (lt_min hδ (sub_pos.2 (mod_cast hr2Impl)))
  have : c - min δ (c - r) < r := mod_cast hdegImpl.trans (hball (hS.trans_le (min_le_left _ _)))
  linarith [min_le_right δ (c - r)]

private theorem DegERealBotData.degBoundInProof_8 {deg : L → EReal} (hd : DegERealBotData deg) : ∃ P : Sublattice L,
    (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧ ∀ a ∈ P, ∀ b ∈ P,
      (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have key : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := by
    intro a b ha hb
    constructor <;> intro h0 <;> simpa [h0, ha, hb] using hd.sup a b
  refine ⟨{ carrier := {S | deg S ≠ ⊥}
            supClosed' := fun a ha b hb => (key a b ha hb).1
            infClosed' := fun a ha b hb => (key a b ha hb).2 }, fun S => Iff.rfl,
    fun a ha b hb => ?_⟩
  obtain ⟨hs, hi⟩ := key a b ha hb
  have h' := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) hs, ← EReal.coe_toReal (hd.ne_top _) hi] at h'
  exact_mod_cast h'

theorem DegERealBotData.degBoundInProof_10 {deg : L → EReal} (hd : DegERealBotData deg) (B : ℝ)
    (hB : ∀ x : L2Filtration L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → integratedDegree (fun S => (deg S).toReal) x ≤ B * radius x) :
    ∃ h : L2Filtration L, DegMatrixCondition deg h ∧ radius h ≤ |B| := by
  obtain ⟨P, hP, hsup⟩ := hd.degBoundInProof_8
  set d : L → ℝ := fun S => (deg S).toReal
  have hcoe : ∀ S ∈ P, deg S = (d S : EReal) :=
    fun S hS => (EReal.coe_toReal (hd.ne_top S) ((hP S).1 hS)).symm
  have h0 : d ⊥ = 0 := by simp [d, hd.bot]
  have bot : ⊥ ∈ P := (hP ⊥).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (hP ⊤).2 hd.top
  have hB' : ∀ y : L2Filtration L, (Set.range y.step).Finite → (∀ a, y.step a ∈ P) →
      integratedDegree d y ≤ B * radius y := fun y hy hyP => hB y hy fun a => (hP _).1 (hyP a)
  have hR : ValBotLintegralLiminfLeTheory.SublatticeBotMemTopMemIioData P d :=
    { bot_mem := bot
      top_mem := top
      bot := h0
      sup := hsup
      existsIdealWellFoundedGt := fun T c hc => by
        have hle : (c : EReal) ≤ deg T := eRealLeDeg hd.existsIdealWellFoundedGt fun ε hε => by
          obtain ⟨S, hS, h1, h2⟩ := hc ε hε
          exact ⟨S, h1, by rw [hcoe S hS]; exact_mod_cast h2⟩
        have hT : T ∈ P := (hP T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) hle)
        exact ⟨hT, by rw [hcoe T hT] at hle; exact_mod_cast hle⟩
      bdd := ⟨|B| * √(totalRank L), fun S hS =>
        (ValBotLintegralLiminfLeTheory.mulBoundInProof_101 h0 bot top hB' hS).trans <| by
          gcongr; exacts [le_abs_self B, CompleteRankLattice.leTopOrdNonnegLe S]⟩ }
  obtain ⟨h, hle, hstepImpl, hn⟩ := hR.filterEqLim hB'
  refine ⟨h, ⟨fun S => ?_, fun a => ?_⟩, hn⟩
  · by_cases hS : S ∈ P
    · rw [hcoe S hS]; exact_mod_cast hle S hS
    · simp [not_not.1 (mt (hP S).2 hS)]
  · rw [hcoe _ (hstepImpl a).1, (hstepImpl a).2]

private theorem eRealEqSum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) :=
  (map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) f s).symm

theorem degBoundInProof_10 (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (existsIdealWellFoundedGt : @UpperSemicontinuous L _ (RealValuedLattice.metricSpaceInProof (L := L)).toUniformSpace.toTopologicalSpace _
      deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : L2Filtration L), Antitone S →
      (∀ z, conePairing z x = ∑ i, w i * conePairing z (ofLatticeElement (S i)) - c * z.firstMoment) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * radius x : ℝ)) :
    ∃ h : L2Filtration L, DegMatrixCondition deg h := by
  set d : L → ℝ := fun S => (deg S).toReal
  have h0Impl : d ⊥ = 0 := by simp [d, h0]
  refine (DegERealBotData.degBoundInProof_10 ⟨h0, h1, hT, sup, existsIdealWellFoundedGt⟩ B fun x hx hNeInProof => ?_).imp fun h hh => hh.1
  obtain ⟨n, β, hβ, htop, hxs⟩ := strictMonoEqStep hx
  let S : Fin (n + 1) → L := fun i => x.step (β i)
  let w : Fin (n + 1) → ℝ≥0 :=
    Fin.cons (β 0).toNNReal fun i : Fin n => (β i.succ - β i.castSucc).toNNReal
  let c : ℝ≥0 := (-β 0).toNNReal
  have hw : ∀ i : Fin n, ((β i.succ - β i.castSucc).toNNReal : ℝ) = β i.succ - β i.castSucc :=
    fun i => Real.coe_toNNReal _ (sub_nonneg.2 (hβ.monotone (Fin.castSucc_le_succ i)))
  have key : ∀ f : L → ℝ, f ⊥ = 0 → integratedDegree f x = ∑ i, (w i : ℝ) * f (S i) - (c : ℝ) * f ⊤ := by
    intro f hf
    rw [ValBotLintegralLiminfLeTheory.succIdentity_4 hβ htop hxs hx hf, Fin.sum_univ_succ]
    simp only [w, S, c, Fin.cons_zero, Fin.cons_succ, hw, htop]
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    linear_combination (-f ⊤) * max_zero_sub_max_neg_zero_eq_self (β 0)
  have hdegImpl : ∀ T, deg T ≠ ⊥ → deg T = (d T : EReal) :=
    fun T hT' => (EReal.coe_toReal (hT T) hT').symm
  have hchain := hB (n + 1) S w c x (fun i j hij => x.anti (hβ.monotone hij)) fun z => by
    rw [matrixIdentity z x, degIdentityTopIdentityGt x z, key (fun T => conePairing (ofLatticeElement T) z) (ValBotLintegralLiminfLeTheory.matrixEqZero_16 z)]
    rw [topIdentity_3]
    simp only [matrixIdentity (ofLatticeElement _) z]
  have e : ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ =
      ((∑ i, (w i : ℝ) * d (S i) - c * d ⊤ : ℝ) : EReal) := by
    rw [EReal.coe_sub, ← eRealEqSum, EReal.coe_mul, ← hdegImpl ⊤ h1]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, ← hdegImpl _ (hNeInProof _)]
  rw [key d h0Impl]
  exact_mod_cast e ▸ hchain

def polynomialMvPolynomial_2 (deg : L → EReal) (h x : L2Filtration L) : ℝ≥0∞ :=
  ∫⁻ a, (((conePairing (ofLatticeElement (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg totalDegreeLeMul : L → EReal} {h h' : L2Filtration L}

private theorem stepStrictBound_5 (x : L2Filtration L) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, RealValuedLattice.rankDistance (x.step a) ⊤ < ε := by
  have hm : Monotone fun n : ℕ => x.step (-(n : ℝ)) :=
    fun m n hmn => x.anti (neg_le_neg (Nat.cast_le.2 hmn))
  have hsup : ⨆ n : ℕ, x.step (-(n : ℝ)) = ⊤ := by
    rw [eq_top_iff, ← x.top]
    exact iSup_le fun a => (exists_nat_ge (-a)).elim fun n hn =>
      le_iSup_of_le n (x.anti (by linarith))
  have hlim := hsup ▸ CompleteRankLattice.tendstoGtAtTop_7 hm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨-(N : ℝ), ?_⟩
  rw [RealValuedLattice.subIdentity_3 le_top]
  linarith [(abs_lt.1 (hN N le_rfl)).1]

private theorem matrixStrictBound (x : L2Filtration L) (T : L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S, RealValuedLattice.rankDistance S T < δ → |conePairing (ofLatticeElement S) x - conePairing (ofLatticeElement T) x| < ε := by
  have hn : 0 ≤ radius x := dist_nonneg
  refine ⟨(ε / (radius x + 1)) ^ 2, by positivity, fun S hS => (matrixTopIdentity S T x).trans_lt ?_⟩
  have := (lt_div_iff₀ (by positivity)).1 ((Real.sqrt_lt' (by positivity)).2 hS)
  nlinarith [Real.sqrt_nonneg (RealValuedLattice.rankDistance S T)]

theorem DegMatrixCondition.addEqRange (H : DegMatrixCondition deg h)
    (existsIdealWellFoundedGt : @UpperSemicontinuous L _ (RealValuedLattice.metricSpaceInProof (L := L)).toUniformSpace.toTopologicalSpace _
      deg) :
    deg ⊤ = (h.firstMoment : ℝ) := by
  rw [← topIdentity_3 h]
  refine le_antisymm (H.1 ⊤) (eRealLeDeg existsIdealWellFoundedGt fun ε hε => ?_)
  obtain ⟨δ, hδ, valuationAlgebraMap_5⟩ := matrixStrictBound h ⊤ hε
  obtain ⟨a, ha⟩ := stepStrictBound_5 h (lt_min hε hδ)
  refine ⟨h.step a, ha.trans_le (min_le_left _ _), ?_⟩
  rw [H.2 a]
  have := abs_lt.1 (valuationAlgebraMap_5 _ (ha.trans_le (min_le_right _ _)))
  exact_mod_cast (show conePairing (ofLatticeElement ⊤) h - ε < conePairing (ofLatticeElement (h.step a)) h by linarith)

private theorem eRealIff {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simpa using EReal.coe_ne_bot (e - r)
  | top => simp
  | coe g =>
    rw [← EReal.coe_sub, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff]
    constructor <;> intro <;> linarith

private theorem DegMatrixCondition.matrixGt_61 (hd : DegERealBotData deg) (H : DegMatrixCondition deg h) :
    ValBotLintegralLiminfLeTheory.BotTopRankBoundLiminfData fun S => (((conePairing (ofLatticeElement S) h : ℝ) : EReal) - deg S).toENNReal where
  bot := by rw [ValBotLintegralLiminfLeTheory.matrixEqZero_16, hd.bot]; simp
  top := by rw [topIdentity_3, H.addEqRange hd.existsIdealWellFoundedGt, ← EReal.coe_sub, sub_self]; simp
  rankBound_2 := by
    let _ := RealValuedLattice.metricSpaceInProof (L := L)
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun y => ?_
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    have hpre : (fun S => (((conePairing (ofLatticeElement S) h : ℝ) : EReal) - deg S).toENNReal) ⁻¹' Set.Iic y =
        {S | ((conePairing (ofLatticeElement S) h - y.toReal : ℝ) : EReal) ≤ deg S} := by
      ext S
      simpa [ENNReal.ofReal_toReal hy] using eRealIff (ENNReal.toReal_nonneg (a := y))
    rw [hpre]
    refine isClosed_of_closure_subset fun T hT => ?_
    rw [Metric.mem_closure_iff] at hT
    refine eRealLeDeg hd.existsIdealWellFoundedGt fun ε hε => ?_
    obtain ⟨δ, hδ, valuationAlgebraMap_5⟩ := matrixStrictBound h T (half_pos hε)
    obtain ⟨S, hS, hTS⟩ := hT (min ε δ) (lt_min hε hδ)
    have hST : RealValuedLattice.rankDistance S T < min ε δ := by rwa [RealValuedLattice.supCommInfCommEq]
    refine ⟨S, hST.trans_le (min_le_left _ _), lt_of_lt_of_le ?_ hS⟩
    have := abs_lt.1 (valuationAlgebraMap_5 S (hST.trans_le (min_le_right _ _)))
    exact_mod_cast (show conePairing (ofLatticeElement T) h - y.toReal - ε < conePairing (ofLatticeElement S) h - y.toReal by linarith)

theorem DegMatrixCondition.lowerSemicontinuousDeg (hd : DegERealBotData deg) (H : DegMatrixCondition deg h) : LowerSemicontinuous (polynomialMvPolynomial_2 deg h) :=
  (H.matrixGt_61 hd).lowerSemicontinuousInProof_2
theorem DegMatrixCondition.rangeLtDeg (hd : DegERealBotData deg) (H : DegMatrixCondition deg h) (x : L2Filtration L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ y : L2Filtration L, (Set.range y.step).Finite ∧
      (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ polynomialMvPolynomial_2 deg h y ≤ polynomialMvPolynomial_2 deg h x :=
  (H.matrixGt_61 hd).existsIsAlgebraicEval x hε
end L2Filtration

end ArithmeticProofFramework
