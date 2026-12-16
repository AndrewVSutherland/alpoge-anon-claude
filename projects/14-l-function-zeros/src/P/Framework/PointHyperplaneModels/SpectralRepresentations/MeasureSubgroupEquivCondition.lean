module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.Shift

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

structure MeasureSubgroupEquivCondition (X P₀ : PointHyperplaneModel a) (lo : ℝ) (D : Set ℝ) where
  E : ℝ → PointHyperplaneModel a
  Q : ℝ → PointHyperplaneModel a
  compatInProof : Compatible P₀ X
  base : ∀ t ∈ D, Compatible (E t) X
  hMem_14 : ∀ t ∈ D, Compatible (E t) P₀
  compat : ∀ s ∈ D, ∀ t ∈ D, Compatible (E s) (E t)
  mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (E s) (E t)
  supportIdentity : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → pairing (E s) (E t) = pairing (E s) (E s)
  bot : ∀ t ∈ D, t < lo → pairing (E t) (E t) = 0
  top : ∀ t ∈ D, p * lo ≤ t → Eqv (E t) P₀
  sum : ∀ t ∈ D, IsBoxSum P₀ (((p : ℝ≥0) - 1) • E t) (Q t)
  lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t)
  upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)

namespace MeasureSubgroupEquivCondition
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X P₀ : PointHyperplaneModel a} {lo : ℝ} {D : Set ℝ} (R : MeasureSubgroupEquivCondition X P₀ lo D)

theorem monoCompatLe {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) :
    pairing (R.E s) (R.E s) ≤ pairing (R.E t) (R.E t) := by
  obtain ⟨W, hW⟩ := R.mono s hs t ht h
  have hc := R.compat s hs t ht
  have hWt : Compatible W (R.E t) := hW.topBoxCondition_2 hc (topConstSmul _)
  linarith [hW.tendstoGtAtTop_4 hc hWt, hWt.valueNonneg_57, R.supportIdentity s hs t ht h]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem sumInProof_12 {t} (ht : t ∈ D) {W} (h₀ : Compatible P₀ W) (h : Compatible (R.E t) W) :
    Compatible (R.Q t) W :=
  (R.sum t ht).topBoxCondition h₀ (xIdentitySmul h _)
theorem differentiableAtIdentity {u : ℕ → ℝ} (hu' : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, subfieldInProof_3 (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, Compatible (R.E (u k)) W) → Compatible Y W := by
  have hu : CauchySeq fun k => pairing (R.E (u k)) (R.E (u k)) := (tendsto_atTop_ciInf (fun _ _ h =>
    R.monoCompatLe (hD _) (hD _) (hu' h)) ⟨0, by rintro _ ⟨k, rfl⟩; exact valueNonneg_76 _⟩).cauchySeq
  have hd : ∀ m n, dist ((R.E (u m)).f 0) ((R.E (u n)).f 0) ^ 2 ≤
      dist (pairing (R.E (u m)) (R.E (u m))) (pairing (R.E (u n)) (R.E (u n))) := fun m n => by
    rw [distEqAdd, Real.dist_eq]
    rcases le_total (u m) (u n) with h | h
    · rw [R.supportIdentity _ (hD m) _ (hD n) h]
      exact le_abs.2 (Or.inr (by linarith))
    · rw [matrixIdentityEq_4 (R.E (u m)) (R.E (u n)), R.supportIdentity _ (hD n) _ (hD m) h]
      exact le_abs.2 (Or.inl (by linarith))
  have hC : CauchySeq fun k => (R.E (u k)).f 0 := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε ^ 2) (by positivity)
    exact ⟨N, fun m hm n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ((hd m n).trans_lt (hN m hm n hn))⟩
  obtain ⟨Y, h₁, h₂, h₃⟩ := existsLimSig _ (fun m n => R.compat _ (hD m) _ (hD n)) hC
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem wittVectorIdentity_32 (hD : Dense D) : ∃ R' : MeasureSubgroupEquivCondition X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => pairing (R'.E t) (R'.E t)) (Ici t) t := by
  choose σ hσ hAlgEquivIdentity onePoint_32 using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E' hEImpl hc using fun t => R.differentiableAtIdentity (hσ t).antitone fun k => (hAlgEquivIdentity t k).2
  have ev : ∀ t s, t < s → ∀ᶠ k in atTop, σ t k < s := fun t s h =>
    (onePoint_32 t).eventually (gt_mem_nhds h)
  have hK : ∀ t, ∀ s ∈ D, t < s → pairing (E' t) (E' t) ≤ pairing (R.E s) (R.E s) := fun t s hs h =>
    le_of_tendsto (hEImpl t).tendstoGtAtTop_9 ((ev t s h).mono fun k hk => R.monoCompatLe (hAlgEquivIdentity t k).2 hs hk.le)
  have hmono : Monotone fun t => pairing (E' t) (E' t) := fun t t' h =>
    ge_of_tendsto (hEImpl t').tendstoGtAtTop_9 (Eventually.of_forall fun k =>
      hK t _ (hAlgEquivIdentity t' k).2 (h.trans_lt (hAlgEquivIdentity t' k).1))
  have subalgebraMatrixOfReal : ∀ t W, (∀ s ∈ D, Compatible (R.E s) W) → Compatible (E' t) W := fun t W h =>
    hc t W fun k => h _ (hAlgEquivIdentity t k).2
  have continuousGtFderiv : ∀ t t' m n, Compatible (R.E (σ t m)) (R.E (σ t' n)) := fun t t' m n =>
    R.compat _ (hAlgEquivIdentity t m).2 _ (hAlgEquivIdentity t' n).2
  have matrixInProof : ∀ s t, s < t → pairing (E' s) (E' t) = pairing (E' s) (E' s) := fun s t h => by
    have h₁ : ∀ r ∈ D, r < t → pairing (E' t) (R.E r) = pairing (R.E r) (R.E r) := fun r hr hrtImpl =>
      tendsto_nhds_unique ((hEImpl t).tendstoGtAtTop_4 _) (tendsto_const_nhds.congr fun k =>
        (R.supportIdentity r hr _ (hAlgEquivIdentity t k).2 (hrtImpl.trans (hAlgEquivIdentity t k).1).le).symm.trans (matrixIdentityEq_4 _ _))
    exact tendsto_nhds_unique ((hEImpl s).tendstoGtAtTop_4 (E' t)) ((hEImpl s).tendstoGtAtTop_9.congr'
      ((ev s t h).mono fun k hk => (h₁ _ (hAlgEquivIdentity s k).2 hk).symm.trans (matrixIdentityEq_4 _ _)))
  have hSumIdentity_27 : ∀ s ∈ D, Compatible (R.Q s) X := fun s hs => R.sumInProof_12 hs R.compatInProof (R.base s hs)
  have hCompat : ∀ t m n, Compatible (R.Q (σ t m)) (R.Q (σ t n)) := fun t m n =>
    R.sumInProof_12 (hAlgEquivIdentity t m).2 (R.sumInProof_12 (hAlgEquivIdentity t n).2 (topConstSmul P₀) (R.hMem_14 _ (hAlgEquivIdentity t n).2)).symm
      (R.sumInProof_12 (hAlgEquivIdentity t n).2 (R.hMem_14 _ (hAlgEquivIdentity t m).2).symm (continuousGtFderiv t t n m)).symm
  have countablePolynomial : ∀ t, Compatible P₀ (((p : ℝ≥0) - 1) • E' t) := fun t =>
    boxCondition (subalgebraMatrixOfReal t P₀ R.hMem_14).symm _
  have hQ : ∀ t, subfieldInProof_3 (fun k => R.Q (σ t k)) (P₀.box _ (countablePolynomial t)) := fun t =>
    subfieldInProof_61 (fun k => R.sum _ (hAlgEquivIdentity t k).2) (boxConditionBox _) (constIdentity_4 P₀)
      (limIdentity_2 tendsto_const_nhds (hEImpl t))
  refine ⟨⟨E', fun t => P₀.box _ (countablePolynomial t), R.compatInProof, fun t _ => subalgebraMatrixOfReal t X R.base,
    fun t _ => subalgebraMatrixOfReal t P₀ R.hMem_14, fun s _ t _ => subalgebraMatrixOfReal s _ fun r hr =>
      (subalgebraMatrixOfReal t _ fun r' hr' => R.compat r' hr' r hr).symm, fun s _ t _ h => ?_,
    fun s _ t _ h => h.eq_or_lt.elim (fun e => by rw [e]) (matrixInProof s t), fun t _ h => ?_,
    fun t _ h => ?_, fun t _ => boxConditionBox _, fun t _ => ?_, fun t _ h => ?_⟩, fun t => ?_⟩
  · rcases h.eq_or_lt with rfl | h
    · exact Le.reflImpl _
    exact eventuallyAtTopLeAddLeft ((ev s t h).mono fun k hk =>
      R.mono _ (hAlgEquivIdentity s k).2 _ (hAlgEquivIdentity t k).2 (hk.trans (hAlgEquivIdentity t k).1).le)
      (continuousGtFderiv s s) (continuousGtFderiv s t) (continuousGtFderiv t t) (hEImpl s) (hEImpl t)
  · exact tendsto_nhds_unique (hEImpl t).tendstoGtAtTop_9 (tendsto_const_nhds.congr'
      ((ev t lo h).mono fun k hk => (R.bot _ (hAlgEquivIdentity t k).2 hk).symm))
  · have e := fun k => R.top _ (hAlgEquivIdentity t k).2 (h.trans (hAlgEquivIdentity t k).1.le)
    exact ⟨tendsto_nhds_unique (hEImpl t).1 (tendsto_const_nhds.congr fun k => (e k).1.symm),
      tendsto_nhds_unique (hEImpl t).2 (tendsto_const_nhds.congr fun k => (e k).2.symm)⟩
  · exact eventuallyAtTopLeAddLeft (Eventually.of_forall fun k => R.lower _ (hAlgEquivIdentity t k).2)
      (fun _ _ => (topConstSmul X).smul _ _)
      (fun _ n => xIdentitySmul (hSumIdentity_27 _ (hAlgEquivIdentity t n).2).symm _) (hCompat t)
      (limIdentity_2 ((continuous_real_toNNReal.tendsto _).comp ((onePoint_32 t).min tendsto_const_nhds))
        (constIdentity_4 X)) (hQ t)
  · exact eventuallyAtTopLeAddLeft (Eventually.of_forall fun k => R.upper _ (hAlgEquivIdentity t k).2 (h.trans (hAlgEquivIdentity t k).1.le))
      (hCompat t) (fun m _ => boxCondition (hSumIdentity_27 _ (hAlgEquivIdentity t m).2) _)
      (fun _ _ => (topConstSmul X).smul _ _) (hQ t)
      (limIdentity_2 ((continuous_real_toNNReal.tendsto _).comp ((onePoint_32 t).const_mul _)) (constIdentity_4 X))
  refine tendsto_order.2 ⟨fun b hb => eventually_nhdsWithin_of_forall fun t' ht' =>
    hb.trans_le (hmono ht'), fun b hb => ?_⟩
  obtain ⟨k, hk⟩ := ((hEImpl t).tendstoGtAtTop_9.eventually (gt_mem_nhds hb)).exists
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hAlgEquivIdentity t k).1)] with t' ht'
  exact (hK t' _ (hAlgEquivIdentity t k).2 ht').trans_lt hk
end MeasureSubgroupEquivCondition

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
