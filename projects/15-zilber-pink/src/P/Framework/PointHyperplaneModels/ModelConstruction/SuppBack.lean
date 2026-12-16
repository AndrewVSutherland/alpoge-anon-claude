module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.StarEqLogb
public import P.Framework.PointHyperplaneModels.SpectralRepresentations.SmulNeg
import P.Framework.PointHyperplaneModels.SpectralRepresentations.OnePointZMod
import P.Framework.PointHyperplaneModels.SpectralRepresentations.ExistsEqv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 ZeroNeOneOnePointTheory DescentIsClosedRangeTheory

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}

private theorem matrixIdentity_111 (g : eventuallyFixingGL p) (x y : M.F) : conePairing (a.smul g x) y = conePairing x (a.smul g⁻¹ y) := by
  conv_rhs => rw [← matrixIdentity_145 g, ← Action.mulIdentity_47, mul_inv_cancel, Action.xIdentity_9]

private theorem sDistinct_4 (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  obtain ⟨v, w, hvImpl, hw, hvw⟩ := sDistinct_2 s
  exact (em (t = v)).elim (fun h => ⟨w, hw, by rwa [h]⟩) fun h => ⟨v, hvImpl, h⟩

private theorem xIdentity_144 (x : M.F) : (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • x) = x := by
  rw [← mul_smul, show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num, one_smul]

namespace SpectralRepresentation
open PointHyperplaneModel
variable [IsAlgClosed K] (hM : M.mass = 1) {X : PointHyperplaneModel a} (B : SpectralRepresentation X)
include hM
private theorem starEqConst (l : ℝ≥0) (s) : X.star l (onePointEmbedding p s) =
    (2 : ℝ≥0) • (B.ofWeight ((BoundedWeight.const l).logbPrimeSmul.add (BoundedWeight.const l).smulLogbPrime)).pointFiltration s := by
  rw [PointHyperplaneModel.starIdentity_9 hM, ((B.constEqv l).star hM 1 _).symm, starEqSmul hM B, smulEqSetoid]

theorem toLinearMapMembership {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K] {a : Action (eventuallyFixingGL p) M}
    {b : Action (eventuallyFixingGL p) N} (hN : N.mass = 1) {X : PointHyperplaneModel a} {X' : PointHyperplaneModel b} (B : SpectralRepresentation X)
    (B' : SpectralRepresentation X') (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.pointFiltration s, X'.pointFiltration s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (onePointEmbedding p s), X'.star l (onePointEmbedding p s)) ∈ 𝒦) (γ s) :
    ((B.ofWeight γ).pointFiltration s, (B'.ofWeight γ).pointFiltration s) ∈ 𝒦 := by
  have := B.fin; have := B'.fin
  have hm : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [Measure.add_apply, B.supp, B'.supp]
  obtain ⟨u, hsuImpl, -⟩ := sDistinct_4 s s
  rw [← B.constEqSetoid γ s u, ← B'.constEqSetoid γ s u]
  refine smulNeg (B.m + B'.m) hm (fun γ γ' => ∀ s t, s ≠ t →
    (B.onePointZMod_31 γ γ' s t, B'.onePointZMod_31 γ γ' s t) ∈ 𝒦) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ γ (.const 0) s u hsuImpl
  · intro γ γ' δ δ' e h s t hst
    rw [← B.powEqZeroIffTwoNeZeroEq hst e, ← B'.powEqZeroIffTwoNeZeroEq hst e]; exact h s t hst
  · intro γ γ' δ δ' h₁ h₂ s t hst
    rw [B.setoidIdentitySetoidEq hst, B'.setoidIdentitySetoidEq hst]; exact hb (_, _) (h₁ s t hst) (_, _) (h₂ s t hst)
  · intro c γ γ' h s t hst; rw [B.smulIdentity_4, B'.smulIdentity_4]; exact hs c (_, _) (h s t hst)
  · intro γ γ' h s t hst; rw [B.smulBoxIdentityEq, B'.smulBoxIdentityEq]; exact h t s hst.symm
  · intro γ γ' h s t hst
    obtain ⟨u, hsuImpl, htu⟩ := sDistinct_4 s t
    have := hs (1 / 2) _ (hb (_, _) (h s t hst) (_, _) (h s u hsuImpl))
    rw [B.constEqSetoid, B'.constEqSetoid]
    rwa [B.logbPrimeIdentity_6 hst hsuImpl htu, B'.logbPrimeIdentity_6 hst hsuImpl htu, xIdentity_144, xIdentity_144] at this
  · intro γ γ' h s t hst
    rw [← hc.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ, δ', hδ, isOpenMemTarget⟩ := h (ε ^ 2) (by positivity)
    refine ⟨_, hδ s t hst, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨B.distStrictBound_2 hst hm (Measure.le_add_right le_rfl) hε isOpenMemTarget,
      B'.distStrictBound_2 hst hm (Measure.le_add_left le_rfl) hε isOpenMemTarget⟩
  · intro s t _; rw [B.constEqSetoid, B'.constEqSetoid, B.one.setoidInProof, B'.one.setoidInProof]; exact hl s
  · intro l _ s t _
    have := hs (1 / 2) _ (hf l s)
    rw [B.constEqSetoid, B'.constEqSetoid]
    rwa [starEqConst hM B, starEqConst hN B', xIdentity_144, xIdentity_144] at this

theorem coneImpl (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.pointFiltration s ∈ 𝒦)
    (hf : ∀ l s, X.star l (onePointEmbedding p s) ∈ 𝒦) (γ s) : (B.ofWeight γ).pointFiltration s ∈ 𝒦 :=
  toLinearMapMembership hM hM B B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x hx => hs c x.1 hx)
    (fun _ hx _ hy => hb _ hx _ hy) hl hf γ s

private theorem matrixNonneg_45 {u : M.F} (h : ∀ s, 0 ≤ conePairing (X.pointFiltration s) u) (γ s) :
    0 ≤ conePairing ((B.ofWeight γ).pointFiltration s) u := by
  refine coneImpl hM B {z | 0 ≤ conePairing z u} (matrixBound_55 u).1 (matrixMembership_16 u) (matrixMembership_19 u) h
    (fun l t => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (matrixBound_6 (u := u) ..)
  simp only [matrixIdentity_4]; exact mul_nonneg l.2 (h _)

theorem matrixIdentity_400 (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, IsNonzeroFinitelySupported p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 →
      L2Filtration.PairingsCancelAt (X.F d) (X.H φ) S) (γ d φ)
    (hφ : IsNonzeroFinitelySupported p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    conePairing (L2Filtration.ofLatticeElement S) ((B.ofWeight γ).F d) = 0 ∧ conePairing (L2Filtration.ofLatticeElement S) ((B.ofWeight γ).H φ) = 0 := by
  obtain ⟨g, hg₁, hg₂⟩ := finsuppLapplyIdentity_10 hφ hd
  obtain ⟨N, hN⟩ := atTopIdentity g (n := n) (hg₂ ▸ hn)
  have setoidMembership : ∀ l > N, ∀ s, conePairing (L2Filtration.ofLatticeElement S) (a.smul (g * subgroupZMod_5 p 1 l) (X.pointFiltration s)) = 0 :=
    fun l hl => matrixEqZero_12 X _ fun s t hst =>
      h _ _ ((linearMapZeroApply t).toLinearMapOnePoint _) (hN l hl t) (by
        change pointCovector t ((g * subgroupZMod_5 p 1 l).1.symm ((g * subgroupZMod_5 p 1 l).1 (pointVector s))) ≠ 0
        rw [LinearEquiv.symm_apply_apply]; exact mt iffSubgroupZModAtTop.1 (Ne.symm hst))
  obtain ⟨hF, hH⟩ := limTendstoMem (B.ofWeight γ) (matrixBound_55 (a.smul g⁻¹ (L2Filtration.ofLatticeElement S))).1 (matrixMembership_16 _)
    (matrixMembership_19 _) N fun l hl s => by
      change 0 ≤ conePairing _ _
      rw [matrixIdentity_111, ← Action.mulIdentity_47, ← mul_inv_rev]
      refine matrixNonneg_45 hM B (fun s => ?_) γ s
      rw [← matrixIdentity_111, matrixIdentity]; exact (setoidMembership l hl s).ge
  have iooCarrier : a.smul g ((B.ofWeight γ).f 0) = (B.ofWeight γ).F d := by
    rw [← (B.ofWeight γ).F_smul _ d (inv_ne_zero hd), ← hg₁]; exact (B.ofWeight γ).smul_F g _ (valueNeZero_3 0)
  have logInProof_5 : a.smul g ((B.ofWeight γ).h 0) = (B.ofWeight γ).H φ := by
    rw [← hg₂]; exact (B.ofWeight γ).smul_H g _ (eventuallyGtAtTopMono 0)
  have := ((B.ofWeight γ).valueEqZero_32 hφ hd).matrixNonpos (L2Filtration.ofLatticeElement S)
  rw [← iooCarrier, ← logInProof_5] at this ⊢
  simp only [matrixIdentity (L2Filtration.ofLatticeElement S), matrixIdentity_111] at this ⊢
  constructor <;> linarith [hF.out, hH.out]

theorem comapBound (S : M.Sub Unit)
    (h : ∀ d φ, IsNonzeroFinitelySupported p φ → φ d ≠ 0 → L2Filtration.PairingsCancelAt (X.F d) (X.H φ) S) (γ d φ)
    (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0) :
    conePairing (L2Filtration.ofLatticeElement S) ((B.ofWeight γ).F d) = 0 ∧ conePairing (L2Filtration.ofLatticeElement S) ((B.ofWeight γ).H φ) = 0 :=
  matrixIdentity_400 hM B 0 S (fun d φ hφ _ hd => h d φ hφ hd) γ d φ hφ (by simp) hd

end SpectralRepresentation
theorem SpectralRepresentation.sizeBound [IsAlgClosed K] (hM : M.mass = 1) (i : SubAppZModLeComapData a b) (X : PointHyperplaneModel a)
    (B : SpectralRepresentation (X.topNullCondition i)) : Nonempty (SpectralRepresentation X) := by
  have hN : N.mass = 1 := (FiniteMassSubmoduleSystem.SubAppCondition.eNNRealLeMetric (φ := i.hom) i.logLeNatAbs).trans hM
  have setoidInProof : ∀ γ s, (B.ofWeight γ).pointFiltration s ∈ Set.range i.linearMapIff := fun γ s =>
    SpectralRepresentation.coneImpl hN B _ (isClosedRange i) (rangeMembership_5 i) (rangeMembership_7 i)
      (fun s => ⟨_, (PointHyperplaneModel.setoidIdentity_5 i X s).symm⟩)
      (fun l s => ⟨_, (PointHyperplaneModel.starIdentity_17 hM i X l _).symm⟩) γ s
  choose P hP using fun γ => existsEqv i (setoidInProof γ)
  have inj : ∀ {Y Z : PointHyperplaneModel a}, (Y.topNullCondition i).Eqv (Z.topNullCondition i) → Y.Eqv Z := fun h =>
    ⟨injectiveInProof_59 i h.1, injectiveInProof_59 i h.2⟩
  have pairIdentity : ∀ γ, i.linearMapIff ((P γ).f 0) = (B.ofWeight γ).f 0 := fun γ => (hP γ).1
  have h0 : ∀ γ, i.linearMapIff ((P γ).h 0) = (B.ofWeight γ).h 0 := fun γ => (hP γ).2
  have hP' : ∀ γ, (B.ofWeight γ).Eqv ((P γ).topNullCondition i) := fun γ => ⟨(pairIdentity γ).symm, (h0 γ).symm⟩
  have tendstoGtAtTop_4 : ∀ γ γ', (P γ).pairing (P γ') = (B.ofWeight γ).pairing (B.ofWeight γ') := fun γ γ' => by
    rw [PointHyperplaneModel.pairing, ← matrixIdentity_20 _ (i.logLeNatAbs Unit) ((P γ).f 0)]; exact congrArg₂ conePairing (pairIdentity γ) (pairIdentity γ')
  refine ⟨⟨B.m, B.fin, B.supp, P, fun γ γ' bsInProof_2 e => ?_, fun c γ γ' e => inj ?_,
    fun γ γ' => (tendstoGtAtTop_4 γ γ').trans (B.pairing_ofWeight_eq_integral γ γ'),
    inj ⟨(pairIdentity _).trans B.one.1, (h0 _).trans B.one.2⟩,
    fun I γ e => (PointHyperplaneModel.iffSetoidIffSetoidIdentity hM i).1 ((B.isStarExtremal_indicator I γ e).congr hN (hP' γ))⟩⟩
  · have s := B.add γ γ' bsInProof_2 e
    have box : ∀ x y : M.F, i.linearMapIff (x ⊞₂ y) = i.linearMapIff x ⊞₂ i.linearMapIff y := coneIdentity _ (i.logLeNatAbs Unit)
    refine ⟨(PointHyperplaneModel.iffSetoidMatrix i).1 (s.1.congr (hP' γ) (hP' γ')), injectiveInProof_59 i ?_,
      injectiveInProof_59 i ?_⟩
    · rw [box, pairIdentity, pairIdentity, pairIdentity]; exact s.2.1
    · rw [box, h0, h0, h0]; exact s.2.2
  · rw [PointHyperplaneModel.evalIdentityFinrankBoundEq_2]
    exact ⟨(pairIdentity γ').trans ((B.smul c γ γ' e).1.trans (congrArg (c • ·) (pairIdentity γ).symm)),
      (h0 γ').trans ((B.smul c γ γ' e).2.trans (congrArg (c • ·) (h0 γ).symm))⟩

end ArithmeticProofFramework.ResidueGeometry
