module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.EReal

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 RealValuedLattice
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace MonotoneOnToRealTheory

structure ValuationCondition (x : submonoidEnd_2 Λ M) (f : ℕ) (𝔟 : SaturatedFamily M) (ε : ℝ) : Prop where
  fin : 𝔟.HasFiniteDegree
  isOpenMemTarget : rankDistance x (submonoidEnd_2.gen Λ f 𝔟 fin) ≤ ε
  dg : 𝔟.degree / Λ.Q f ≤ x.ringHomEqSupport.toReal + ε

theorem ValuationCondition.mono {x : submonoidEnd_2 Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} {ε ε' : ℝ} (h : ValuationCondition x f 𝔟 ε) (le : ε ≤ ε') :
    ValuationCondition x f 𝔟 ε' :=
  ⟨h.fin, h.isOpenMemTarget.trans le, by linarith [h.dg]⟩

theorem ValuationCondition.pull {x : submonoidEnd_2 Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : ValuationCondition x f 𝔟 ε) :
    ValuationCondition x (f + 1) (𝔟.pull Λ) ε := by
  refine ⟨(𝔟.pullIdentity_2 Λ).2.1.2 h.fin, by rw [submonoidEnd_2.subfieldEqAlgebraMap]; exact h.isOpenMemTarget, le_of_eq_of_le ?_ h.dg⟩
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  rw [(𝔟.pullIdentity_2 Λ).2.2, show ((Λ.Q (f + 1) : ℝ≥0) : ℝ) =
      Λ.q * Λ.Q f by simp [Frobenius.Q, pow_succ, mul_comm],
    mul_div_mul_left _ _ hq.ne']

private theorem submonoidEndIff_2 {x : submonoidEnd_2 Λ M} {f : ℕ} {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {ε : ℝ} :
    rankDistance x (submonoidEnd_2.gen Λ f 𝔟 h) ≤ ε ↔ CondSuccCondition Λ x.1 f 𝔟 ε :=
  (submonoidEnd_2.iffSubBoundMonotone _ _ ε).trans ⟨fun H => ⟨h, H⟩, fun H => H.2⟩

theorem latticeNeDerivWeierstrassPExcept {x : submonoidEnd_2 Λ M} (hx : x.ringHomEqSupport ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ 𝔟, ValuationCondition x f 𝔟 ε := by
  obtain ⟨f₀, -, 𝔟, hn, hd⟩ := submonoidEnd_2.genEqAeval x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf => ?_⟩
  induction f, hf using Nat.le_induction with
  | base => exact ⟨𝔟, hn.1, (submonoidEndIff_2 hn.1).2 hn, hd⟩
  | succ f _ ih => obtain ⟨𝔠, h⟩ := ih; exact ⟨_, h.pull⟩

omit [Infinite K] in
theorem submonoidEndIdentity_7 (f : ℕ) (S : M.Sub Unit) (h) : (submonoidEnd_2.gen Λ f (SaturatedFamily.const S) h).1 = fun _ => S :=
  funext fun _ => SaturatedFamily.constEqS S _

theorem valuationConditionAlgebraMap_3 (f : ℕ) (S : M.Sub Unit) {ε : ℝ} (hε : 0 ≤ ε) :
    ValuationCondition (submonoidEnd_2.coeffEqSupport Λ S) f (SaturatedFamily.const S) ε := by
  refine ⟨(SaturatedFamily.constEqZero S).1, ?_, ?_⟩
  · rw [show submonoidEnd_2.gen Λ f _ _ = submonoidEnd_2.coeffEqSupport Λ S from submonoidEnd_2.ext fun s => congrFun (submonoidEndIdentity_7 f S _) s, valueEqZero_30]
    exact hε
  · rw [(SaturatedFamily.constEqZero S).2, zero_div]
    exact add_nonneg ENNReal.toReal_nonneg hε

theorem toRealBound {x : submonoidEnd_2 Λ M} (hx : x.ringHomEqSupport ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∃ η >
    0, ∀ f 𝔡 (h : 𝔡.HasFiniteDegree),
    rankDistance x (submonoidEnd_2.gen Λ f 𝔡 h) ≤ η → x.ringHomEqSupport.toReal - ε ≤ 𝔡.degree / Λ.Q f := by
  by_cases h0 : x.ringHomEqSupport.toReal - ε ≤ 0
  · exact ⟨1, one_pos, fun f 𝔡 _ _ => h0.trans (div_nonneg 𝔡.valueNonneg_33 (NNReal.coe_nonneg _))⟩
  have lt : ENNReal.ofReal (x.ringHomEqSupport.toReal - ε) < x.ringHomEqSupport := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩
  simp only [submonoidEnd_2.ringHomEqSupport, lt_iSup_iff] at lt
  obtain ⟨η, hη, lt⟩ := lt
  refine ⟨η, hη, fun f 𝔡 h hd => ?_⟩
  have := lt.trans_le (iInf_le_of_le f (iInf_le_of_le 𝔡 (iInf_le _ ((submonoidEndIff_2 h).1 hd))))
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 this).1.le

private theorem addBound_497 {L : Type*} [Lattice L] [RealValuedLattice L] (a b c d : L) : rankDistance (a ⊓ b) (c ⊓ d) ≤
    rankDistance a c + rankDistance b d := by
  have h := relIdentityAddLeAddLe b d c
  rw [inf_comm b c, inf_comm d c] at h
  exact (relBound_4 _ (c ⊓ b) _).trans (add_le_add (relIdentityAddLeAddLe a c b) h)

private theorem addBound_503 {L : Type*} [Lattice L] [RealValuedLattice L] (a b c d : L) : rankDistance (a ⊔ b) (c ⊔ d) ≤
    rankDistance a c + rankDistance b d := by
  have h := relIdentityAddLeAddLe_2 b d c
  rw [sup_comm b c, sup_comm d c] at h
  exact (relBound_4 _ (c ⊔ b) _).trans (add_le_add (relIdentityAddLeAddLe_2 a c b) h)

theorem appEqRel {x y : submonoidEnd_2 Λ M} (le : y ≤ x) (hx : x.ringHomEqSupport ≠ ∞) (hy : y.ringHomEqSupport ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ f in atTop, ∀ 𝔠, ValuationCondition x f 𝔠 δ → ∃ 𝔟 ≤ 𝔠, ValuationCondition y f 𝔟 ε := by
  obtain ⟨η, hη, hx'⟩ := toRealBound hx (ε := ε / 3) (by positivity)
  have h1 := min_le_left η (ε / 3)
  have h2 := min_le_right η (ε / 3)
  have hδ : 0 < min η (ε / 3) / 2 := by positivity
  refine ⟨_, hδ, (latticeNeDerivWeierstrassPExcept hy hδ).mono fun f ⟨monoInProof_31, h₀⟩ 𝔠
      hc => ⟨monoInProof_31.degreeOfLeN 𝔠, SaturatedFamily.iffIffConst.2 fun e => inf_le_right,
    h₀.fin.degreeOfLeN hc.fin, ?_, ?_⟩⟩
  · have h := addBound_497 y x (submonoidEnd_2.gen Λ f monoInProof_31 h₀.fin) (submonoidEnd_2.gen Λ f 𝔠 hc.fin)
    rw [inf_eq_left.2 le, ← submonoidEnd_2.genIdentity_2 f h₀.fin hc.fin] at h
    linarith [h₀.isOpenMemTarget, hc.isOpenMemTarget]
  have join : rankDistance x (submonoidEnd_2.gen Λ f (monoInProof_31.algebraicIndependentAlgebraic 𝔠) (h₀.fin.algebraicIndependentAlgebraic hc.fin)) ≤ η := by
    have h := addBound_503 y x (submonoidEnd_2.gen Λ f monoInProof_31 h₀.fin) (submonoidEnd_2.gen Λ f 𝔠 hc.fin)
    rw [sup_eq_right.2 le, ← submonoidEnd_2.genIdentity_8 f h₀.fin hc.fin] at h
    linarith [h₀.isOpenMemTarget, hc.isOpenMemTarget]
  have comapInProof := SaturatedFamily.drop h₀.fin hc.fin ∅
  rw [Finset.sum_empty, add_zero] at comapInProof
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.starPos f
  have key : (monoInProof_31.degreeOfLeN 𝔠).degree / Λ.Q f ≤ monoInProof_31.degree / Λ.Q f + 𝔠.degree / Λ.Q f - (monoInProof_31.algebraicIndependentAlgebraic 𝔠).degree / Λ.Q f := by
    rw [← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hQ.le
  linarith [hx' f _ _ join, h₀.dg, hc.dg]

private theorem existsMatrixIsUnit (s : Finset (submonoidEnd_2 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (submonoidEnd_2 Λ M)))
    (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ z ∈ s, m ≤ z := by
  obtain ⟨m, hm, hminImpl⟩ := s.exists_min_image submonoidEnd_2.finrankLeMinpoly hs
  exact ⟨m, hm, fun z hz => (chain.total hm hz).elim id fun h => h.eq_or_lt.elim
      (fun e => e.symm.le)
    fun lt => absurd (submonoidEnd_2.strictMonoSubmonoidEnd lt) (not_lt.2 (hminImpl z hz))⟩

theorem monotoneOnMemValuationCondition (s : Finset (submonoidEnd_2 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (submonoidEnd_2 Λ M)))
    (hs : ∀ x ∈ s, x.ringHomEqSupport ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : submonoidEnd_2 Λ M → SaturatedFamily M, MonotoneOn F s ∧
        ∀ x ∈ s, ValuationCondition x f (F x) ε := by
  classical
  induction s using Finset.strongInduction generalizing ε with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hNeInProof
  · exact .of_forall
      fun _ => ⟨fun _ => SaturatedFamily.const ⊥, fun _ h => by simp at h, fun _ h => by simp at h⟩
  obtain ⟨y, hy, hChain⟩ := existsMatrixIsUnit s chain hNeInProof
  have tsub : s.erase y ⊂ s := Finset.erase_ssubset hy
  have hIsChainIdentity : IsChain (· ≤ ·) ((s.erase y : Finset _) : Set (submonoidEnd_2 Λ M)) :=
    chain.mono (Finset.coe_subset.2 (Finset.erase_subset y s))
  have ht : ∀ x ∈ s.erase y, x.ringHomEqSupport ≠ ∞ := fun x hx => hs x (Finset.mem_of_mem_erase hx)
  rcases (s.erase y).eq_empty_or_nonempty with mapMulMulNeZeroEq | toPNeZero
  · refine (latticeNeDerivWeierstrassPExcept (hs y hy) hε).mono fun f
      ⟨𝔟, hConstBound⟩ => ⟨fun _ => 𝔟, fun _ _ _ _ _ => le_rfl, fun x hx => ?_⟩
    obtain rfl : x = y := by_contra fun e => by simpa [mapMulMulNeZeroEq] using Finset.mem_erase.2 ⟨e, hx⟩
    exact hConstBound
  obtain ⟨m, hm, hFmono⟩ := existsMatrixIsUnit _ hIsChainIdentity toPNeZero
  obtain ⟨δ, hδ, ext⟩ := appEqRel (hChain m (Finset.mem_of_mem_erase hm)) (ht m hm) (hs y hy) hε
  refine ((ih _ tsub hIsChainIdentity ht (lt_min hε hδ)).and ext).mono fun f ⟨⟨F, Fmono, tsubLtMin⟩, E⟩ => ?_
  obtain ⟨𝔟, hMonoMinLeRight, hConstBound⟩ := E (F m) ((tsubLtMin m hm).mono (min_le_right _ _))
  refine ⟨fun z => if z = y then 𝔟 else F z, fun a ha b hb hab => ?_, fun x hx => ?_⟩
  · by_cases ay : a = y <;> by_cases hby : b = y <;> simp only [ay, hby, ite_true, ite_false]
    · exact le_rfl
    · exact hMonoMinLeRight.trans
        (Fmono hm (Finset.mem_erase.2 ⟨hby, hb⟩) (hFmono b (Finset.mem_erase.2 ⟨hby, hb⟩)))
    · exact absurd (le_antisymm (hby ▸ hab) (hChain a ha)) ay
    · exact Fmono (Finset.mem_erase.2 ⟨ay, ha⟩) (Finset.mem_erase.2 ⟨hby, hb⟩) hab
  · by_cases e : x = y
    · simp only [e, ite_true]; exact hConstBound
    · simp only [e, ite_false]; exact (tsubLtMin x (Finset.mem_erase.2 ⟨e, hx⟩)).mono (min_le_left _ _)

omit [Infinite K] in
theorem constBound (𝔟 : SaturatedFamily M) : 𝔟 ≤ SaturatedFamily.const ⊤ :=
  SaturatedFamily.iffIffConst.2 fun e => by rw [SaturatedFamily.constEqTop]; exact le_top
omit [Infinite K] in
theorem constBound_2 (𝔟 : SaturatedFamily M) : SaturatedFamily.const ⊥ ≤ 𝔟 :=
  SaturatedFamily.iffIffConst.2 fun e => by rw [SaturatedFamily.constEqBot_2]; exact bot_le

theorem monotoneOnEqConst (s : Finset (submonoidEnd_2 Λ M)) (chain : IsChain (· ≤ ·) (s : Set (submonoidEnd_2 Λ M)))
    (hs : ∀ x ∈ s, x.ringHomEqSupport ≠ ∞) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ F : submonoidEnd_2 Λ M →
        SaturatedFamily M, MonotoneOn F s ∧
      (∀ x ∈ s, ValuationCondition x f (F x) ε) ∧ F ⊤ = SaturatedFamily.const ⊤ ∧ F ⊥ = SaturatedFamily.const ⊥ := by
  classical
  have tb : (⊤ : submonoidEnd_2 Λ M) = ⊥ → SaturatedFamily.const (⊤ : M.Sub Unit) = SaturatedFamily.const ⊥ :=
      fun e => congrArg SaturatedFamily.const (by
    rw [← submonoidEnd_2.submonoidEndEqTop (Λ := Λ) OnePoint.infty, e, submonoidEnd_2.submonoidEndEqBot])
  refine (monotoneOnMemValuationCondition s chain hs hε).mono fun f ⟨F, Fmono, tsubLtMin⟩ =>
    ⟨fun z => if z = ⊤ then SaturatedFamily.const ⊤ else if z =
        ⊥ then SaturatedFamily.const ⊥ else F z, fun a ha b hb hab => ?_,
      fun x hx => ?_, by simp, ?_⟩
  ·
    dsimp only
    split_ifs <;> first | exact constBound _ | exact constBound_2 _ | exact Fmono ha hb hab |
        simp_all
  · dsimp only
    split_ifs with matrixInProof_30 submoduleInProof_41
    · rw [matrixInProof_30, ← submonoidEnd_2.subEqTop_4]; exact valuationConditionAlgebraMap_3 f ⊤ hε.le
    · rw [submoduleInProof_41, ← submonoidEnd_2.subEqBot_7]; exact valuationConditionAlgebraMap_3 f ⊥ hε.le
    · exact tsubLtMin x hx
  · by_cases h : (⊥ : submonoidEnd_2 Λ M) = ⊤
    · simp only [h, ite_true]; exact tb h.symm
    · simp only [h, ite_false, ite_true]

end MonotoneOnToRealTheory
end BinaryForms
end ArithmeticProofFramework
