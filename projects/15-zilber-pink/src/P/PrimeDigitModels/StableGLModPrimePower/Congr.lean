module

public import P.PrimeDigitModels.StableGLModPrimePower.VectorModPow

import P.PrimeDigitModels.StableGLModPrimePower.OffPar

import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.CardIdentity

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (DirectionalUltralimit grpOverMembership reduceModP derivationIdentity)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SubfieldMassUltrafilterLowData
export _root_.ArithmeticProofFramework.ResidueGeometry.DirectionalUltralimit (distIdentity_27)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SubfieldMassUltrafilterLowData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData
export _root_.ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData (existsCharZeroIsAlgClosed_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SmulBoxSpanDisjointUnionRightData
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0 RenamingSupportSingleSubsetTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

theorem submoduleZModGt (g : stableGLModPow p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsUniformLocal fun ω α => evenForm (column g (i α)) ω :=
  coordGtLocGt evenEmbedding g i

theorem submoduleZModFinrankIdentity_2 (g : stableGLModPow p j) (l : ℕ) : (matrixZModSubgroupZMod evenEmbedding g l).Is (evenForm (column g l)) :=
  coordSubgroupZMod evenEmbedding g l

theorem submoduleZMod_15 {a : VectorModPow p j} (h : reduceModP a ≠ 0) : IsUniformLocal (evenForm a) := by
  obtain ⟨g, hg⟩ := derivationIdentity (m := 1) (fun _ => a) (linearIndependent_unique_iff.2 h)
    ⟨fun _ => 0, fun x y _ => Subsingleton.elim x y⟩
  rw [← (hg 0 : column g 0 = a)]
  exact memSingletonSelfSubgroupZMod evenEmbedding g 0

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)

include h hG

private theorem matrixEqSum_15 {g : stableGLModPow p j} {d : ℕ} {β : ℕ →₀ ℝ} (hg : stableGL.ActsBelow g d) (hβ : β.support ⊆ Finset.range d) :
    conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β) = (β.sum fun _ b => b) * (j * windowMass η) := by
  have hN := leSucc h hG
  show conePairing (V evenEmbedding (PrimePowerFiltrationRule.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [rangeIdentity_22 hN hg]
  exact matrixEqSum_2 hN hβ

private theorem matrixEqSum_13 {d : ℕ} {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) :
    conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β) = (β.sum fun _ b => b) * (j * windowMass η) :=
  matrixEqSum_15 h hG hg hβ

private theorem matrixIdentity_204 {d : ℕ} {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) {τ : Type} (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g (∑ v ∈ C, β v)) = ∑ v ∈ C, conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g (β v)) := by
  have hn := leSucc h hG
  have hk : coordBoxSum G d ∈ finrankIdentityLowRange W evenEmbedding g := Set.mem_of_eq_of_mem (rangeIdentity_22 hn hg) (spanMem hn.eqvRefl.eqv)
  refine ((sumGt_3 evenEmbedding g C β).lowIdentity _ hk).trans (Finset.sum_congr rfl ?_)
  intro v _
  exact ((sumGt evenEmbedding g (β v)).lowIdentity _ hk).symm

theorem leSuccSubgroupZModEq (g g' : stableGLModPow p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (column g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (column g' '' s')) :
    columnBoxSum G g s = columnBoxSum G g' s' :=
  rowFlatEq (ι := evenEmbedding) (leSucc h hG) e

theorem subgroupZModEqRangeRenaming (g : stableGLModPow p j) : ∀ᶠ d in atTop, (stableGLAction W j).smul g (coordBoxSum G d) = coordBoxSum G d ∧ coordBoxSum G d = columnBoxSum G g (Finset.range d) := by
  have hN := leSucc h hG
  filter_upwards [stableGL.atTopSubgroup g] with d hd
  have hr := rangeIdentity_22 (ι := evenEmbedding) hN hd
  refine ⟨?_, hr⟩
  rw [subgroupZModEqMatrixZMod]
  show stableGLToRenaming _ evenEmbedding g • V evenEmbedding (PrimePowerFiltrationRule.up (j + 1) G) 1 (Finset.range d) = V evenEmbedding (PrimePowerFiltrationRule.up (j + 1) G) 1 (Finset.range d)
  rw [matrixZModEqMul_2 hN.eqvRefl.eqv, mul_one, hr]

theorem matrixEqSum_5 (g : stableGLModPow p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β) = (β.sum fun _ b => b) * (j * windowMass η) := by
  filter_upwards [subgroupSubsetRange g β] with d hd
  exact matrixEqSum_15 h hG hd.1 hd.2

theorem matrixBound_32 {d : ℕ} {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u : W.M.F}
    (hu : RangeImageTopCondition d g β u) : conePairing (coordBoxSum G d) u ≤ conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β) := by
  rw [matrixEqSum_15 h hG hg hβ]
  exact matrixLeSum (leSucc h hG) hg hβ hu

theorem offPar {d : ℕ} {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d)
    (hβ' : β'.support ⊆ Finset.range d) {u u' : W.M.F} (hu : RangeImageTopCondition d g β u) (hu' : RangeImageTopCondition d g β' u')
    (e : conePairing (coordBoxSum G d) u = conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β)) (e' : conePairing (coordBoxSum G d) u' = conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β')) :
    RangeImageTopCondition d g (β + β') (u ⊞₂ u') ∧ conePairing (coordBoxSum G d) (u ⊞₂ u') = conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g (β + β')) ∧
      conePairing (coordBoxSum G d) (u ⊞₂ u') = conePairing (coordBoxSum G d) u + conePairing (coordBoxSum G d) u' := by
  have hs : (β + β').support ⊆ Finset.range d := Finsupp.support_add.trans (Finset.union_subset hβ hβ')
  have P := RenamingSupportSingleSubsetTheory.offPar hu hu'
  have up := matrixBound_32 h hG hg hs P
  have low : conePairing (coordBoxSum G d) u + conePairing (coordBoxSum G d) u' ≤ conePairing (coordBoxSum G d) (u ⊞₂ u') := by
    exact matrixBound (coordBoxSum G d) u u'
  have t := matrixEqSum_15 h hG hg hs
  rw [matrixEqSum_15 h hG hg hβ] at e
  rw [matrixEqSum_15 h hG hg hβ'] at e'
  rw [t, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at up ⊢
  exact ⟨P, by linarith, by linarith⟩

theorem monoOffPar (g : stableGLModPow p j) (β : ℕ →₀ ℝ) : AtTopMatrixCondition G g β (AddSubmonoidIsFormCondition W evenEmbedding g β) :=
  (subgroupSubsetRange g β).mono fun _ hd => ⟨offPar_2 hd.1 hd.2, rfl⟩

theorem subgroupMono (g : stableGLModPow p j) {y : W.M.F} (hy : SubmoduleDependsOnCondition p j y) : AtTopMatrixCondition G g 0 y := by
  have hN := leSucc h hG
  obtain ⟨I, hI, hO⟩ := hy
  filter_upwards [stableGL.atTopSubgroup g] with d hd
  refine ⟨offSubmoduleSize ⟨I, hI, hO⟩, ?_⟩
  rw [valueEqZero_109, matrixEqZero]
  show conePairing (V evenEmbedding (PrimePowerFiltrationRule.up (j + 1) G) 1 (Finset.range d)) y = 0
  rw [rangeIdentity_22 hN hd]
  exact matrixEqZero_6 (disjointInProof (fun l => hO _) d).symm (matrixCondition_16 hN.eqvRefl) (rangeImageRange hN.eqvRefl.eqv hd) hI

theorem finsuppSingle_4 (g : stableGLModPow p j) (i : ℕ) {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E => ϱ • entropyFiltration W E)
    (hip : ∀ L, IsUniformLocal L → conePairing (x L) (G.up (j + 1) L) = ϱ * (j * windowMass η)) :
    AtTopMatrixCondition G g (Finsupp.single i ϱ) (x (evenForm (column g i))) := by
  have hN := leSucc h hG
  filter_upwards [(stableGL.atTopSubgroup g).and (eventually_gt_atTop i)] with d ⟨hd, hi⟩
  refine ⟨finsuppEqMatrix hd hi hx hle, ?_⟩
  have hs : (Finsupp.single i (ϱ : ℝ)).support ⊆ Finset.range d :=
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hi))
  have affineInProof := memSingletonSelfSubgroupZMod evenEmbedding g i
  rw [matrixEqSum_15 h hG hd hs, Finsupp.sum_single_index rfl, ← hip _ affineInProof, matrixIdentity (x (vEqZero evenEmbedding g i))]
  show conePairing (V evenEmbedding (PrimePowerFiltrationRule.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [rangeIdentity_22 hN hd]
  exact matrixIdentity_223 hN.eqvRefl (Finset.mem_range.2 hi) fun σ hσ => by rw [hx σ _ affineInProof, hσ]

theorem AtTopMatrixCondition.box {g : stableGLModPow p j} {β β'} {u u' : W.M.F} (hu : AtTopMatrixCondition G g β u) (hu' : AtTopMatrixCondition G g β' u') :
    AtTopMatrixCondition G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', subgroupSubsetRange g β, subgroupSubsetRange g β'] with d ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ ⟨hd, hβ⟩ ⟨_, hβ'⟩
  exact (ArithmeticProofFramework.ResidueGeometry.offPar h hG hd hβ hβ' p₁ p₂ e₁ e₂).imp_right And.left

theorem AtTopMatrixCondition.smul {g : stableGLModPow p j} {β} {u : W.M.F} (hu : AtTopMatrixCondition G g β u) (c : ℝ≥0) : AtTopMatrixCondition G g ((c : ℝ) • β) (c • u) := by
  filter_upwards [hu] with d ⟨hp, e⟩
  exact ⟨offPar_3 hp c, by rw [sumGtIsomorphicEq, matrixIdentity_2, matrixIdentity_2, e]⟩

theorem AtTopMatrixCondition.mvPolynomialNeIsHomogeneous {g : stableGLModPow p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, AtTopMatrixCondition G g β (u i)) (N : ℕ) : AtTopMatrixCondition G g β (grpOver u N) := by
  have off : ∀ i, SubmoduleDependsOnCondition_3 p j (u i) := fun i => (hu i).exists.choose_spec.1.1
  have ev : ∀ᶠ d in atTop, ∀ i ∈ Finset.range (N + 1), RangeImageTopCondition d g β (u i) ∧ conePairing (coordBoxSum G d) (u i) = conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β) :=
    (eventually_all_finset _).2 fun i _ => hu i
  filter_upwards [ev, subgroupSubsetRange g β] with d hd ⟨hg, hβ⟩
  have P := grpOver_5 off fun i hi => (hd i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).1
  refine ⟨P, le_antisymm (matrixBound_32 h hG hg hβ P) ?_⟩
  have low := (grpOverMembership u N).1 (coordBoxSum G d)
  rw [Finset.sum_congr rfl fun i hi => by rw [matrixIdentity, (hd i hi).2], Finset.sum_const, Finset.card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ (by positivity)] at low
  linarith [matrixIdentity (AddSubmonoidIsFormCondition W evenEmbedding g β) (coordBoxSum G d), matrixIdentity (grpOver u N) (coordBoxSum G d)]

theorem AtTopMatrixCondition.ringHomBound {g : stableGLModPow p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, AtTopMatrixCondition G g (β v) (z v)) (s) :
    AtTopMatrixCondition G g (∑ v ∈ C, β v) (fibZMod p C z s) := by
  have ev := (subgroupSubsetRange g (∑ v ∈ C, β v)).and ((eventually_all_finset C).2 fun v hvImpl =>
    (hz v hvImpl).and (subgroupSubsetRange g (β v)))
  filter_upwards [ev] with d ⟨⟨hd, hs⟩, hvImpl⟩
  have P := sumMembership_8 (fun v hv' => (hvImpl v hv').1.1) s
  refine ⟨P, le_antisymm (matrixBound_32 h hG hd hs P) ?_⟩
  rw [matrixEqSum_15 h hG hd hs, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl), Finset.sum_mul]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun v hv' => ?_) (sumBound_10 _)
  rw [(hvImpl v hv').1.2, matrixEqSum_15 h hG hd (hvImpl v hv').2.2]

theorem AtTopMatrixCondition.move {g : stableGLModPow p j} {β} {u : W.M.F} (hu : AtTopMatrixCondition G g β u) (g' : stableGLModPow p j) :
    AtTopMatrixCondition G (g' * g) β (stableGLToRenaming _ evenEmbedding g' • u) := by
  have hN := leSucc h hG
  filter_upwards [hu, subgroupSubsetRange g β, stableGL.atTopSubgroup g', stableGL.atTopSubgroup (g' * g)] with d ⟨hp, e⟩ ⟨hd, hβ⟩ hd' hMulDvdMulIffLeftIdentity
  refine ⟨matrixZMod_17 hd hβ hd' hp, ?_⟩
  have fix : stableGLToRenaming (p ^ (j + 1)) evenEmbedding g' • coordBoxSum G d = coordBoxSum G d := by
    show stableGLToRenaming _ evenEmbedding g' • V evenEmbedding (PrimePowerFiltrationRule.up (j + 1) G) 1 (Finset.range d) = V evenEmbedding (PrimePowerFiltrationRule.up (j + 1) G) 1 (Finset.range d)
    rw [matrixZModEqMul_2 hN.eqvRefl.eqv, mul_one, ← rangeIdentity_22 hN hd']
  rw [matrixEqSum_15 h hG hMulDvdMulIffLeftIdentity hβ, ← matrixEqSum_15 h hG hd hβ, ← e, ← matrixIdentity_11 (stableGLToRenaming (p ^ (j + 1)) evenEmbedding g') (coordBoxSum G d) u, fix]

theorem AtTopMatrixCondition.congr {g g' : stableGLModPow p j} {β β'} {u : W.M.F} (hu : AtTopMatrixCondition G g β u) (e : AddSubmonoidIsFormCondition W evenEmbedding g β = AddSubmonoidIsFormCondition W evenEmbedding g' β') :
    AtTopMatrixCondition G g' β' u := by
  filter_upwards [hu, subgroupSubsetRange g β, subgroupSubsetRange g' β'] with d hd ⟨hg, hβ⟩ ⟨hg', hβ'⟩
  obtain ⟨τ, hτ⟩ := existsSubgroupZModSubgroup W j d
  have hO : AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β = AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g' β' := by rw [← hτ g β hg hβ, ← hτ g' β' hg' hβ', e]
  obtain ⟨⟨hoff, edgeInProof_6, hshift⟩, hip⟩ := hd
  exact ⟨⟨hoff, edgeInProof_6, fun σ hσ => hO ▸ hshift σ hσ⟩, e ▸ hip⟩

theorem onesFinsuppEq (g g' : stableGLModPow p j) (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (column g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (column g' '' s'))
    (ϱ : ℝ≥0) (β : ℕ →₀ ℝ) (β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : AddSubmonoidIsFormCondition W evenEmbedding g β = AddSubmonoidIsFormCondition W evenEmbedding g' β' := by
  have hind : ∀ (t : Finset ℕ) (γ : ℕ →₀ ℝ), (∀ i, γ i = if i ∈ t then (ϱ : ℝ) else 0) →
      γ = (ϱ : ℝ) • ∑ l ∈ t, Finsupp.single l 1 := by
    intro t γ hγ
    ext i
    rw [hγ, Finsupp.smul_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have arrGt : ∀ {g g' : stableGLModPow p j} {s s' : Finset ℕ}, Submodule.span (ZMod (p ^ (j + 1))) (column g '' s) =
      Submodule.span (ZMod (p ^ (j + 1))) (column g' '' s') → IsDeterminedBy (fun ω (l : s) => vEqZero evenEmbedding g l ω) fun ω (l : s') => vEqZero evenEmbedding g' l ω :=
    fun e ω ω' hz => funext fun l => evalIdentityLinearMapGt (by rw [← e]; exact Submodule.subset_span ⟨l, l.2, rfl⟩) ω ω' hz
  rw [hind s β hβ, hind s' β' hβ', sumGtIsomorphicEq, sumGtIsomorphicEq, finsuppIdentity_22, finsuppIdentity_22, leAntisymmSetoidBoundEq (arrGt e) (arrGt e.symm)]

theorem isClosedInProof_3 (g : stableGLModPow p j) : SmulBoxSpanDisjointUnionRightData (subInProof_15 G g) ∧ IsClosed (subInProof_15 G g) := by
  refine ⟨SmulBoxSpanDisjointUnionRightData.existsCharZeroIsAlgClosed_2 ⟨⟨0, ?_⟩, fun c u ⟨β, hu⟩ => ⟨_, AtTopMatrixCondition.smul h hG hu c⟩,
    fun u ⟨β, hu⟩ u' ⟨β', hu'⟩ => ⟨_, AtTopMatrixCondition.box h hG hu hu'⟩⟩, isClosed_closure⟩
  simpa [valueEqZero_109] using monoOffPar h hG g 0

private theorem matrixEqSum_16 {g : stableGLModPow p j} {β : ℕ →₀ ℝ} {u : W.M.F} (hu : AtTopMatrixCondition G g β u) :
    ∀ᶠ d in atTop, conePairing (coordBoxSum G d) u = (β.sum fun _ b => b) * (j * windowMass η) :=
  (hu.and (matrixEqSum_5 h hG g β)).mono fun _ hd => hd.1.2.trans hd.2

variable (T : DirectionalUltralimit (stableGLAction W j) (coordBoxSum G))

theorem distIdentity_9 {g : stableGLModPow p j} {u u' : W.M.F} (hu : u ∈ subInProof_15 G g) (hu' : u' ∈ subInProof_15 G g) :
    dist (T.embed.mapFiltration u) (T.embed.mapFiltration u') = dist u u' ∧ T.embed.mapFiltration (u ⊞₂ u') = T.embed.mapFiltration u ⊞₂ T.embed.mapFiltration u' ∧
      conePairing (T.embed.mapFiltration u) (T.embed.mapFiltration u') = conePairing u u' := by
  set S : Set W.M.F := {u | ∃ β, AtTopMatrixCondition G g β u}
  have hS : ∀ x ∈ S ×ˢ S, dist (T.embed.mapFiltration x.1) (T.embed.mapFiltration x.2) = dist x.1 x.2 := by
    rintro ⟨x, y⟩ ⟨⟨β, hx⟩, ⟨β', hy⟩⟩
    refine (DirectionalUltralimit.distIdentity_27 T ?_).1
    filter_upwards [matrixEqSum_16 h hG hx, matrixEqSum_16 h hG hy, matrixEqSum_16 h hG (AtTopMatrixCondition.box h hG hx hy)] with d e e' e''
    rw [e, e', e'', Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, add_mul]
  have hmem : (u, u') ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hu, hu'⟩
  have hdist : dist (T.embed.mapFiltration u) (T.embed.mapFiltration u') = dist u u' :=
    Set.EqOn.closure (f := fun x : W.M.F × W.M.F => dist (T.embed.mapFiltration x.1) (T.embed.mapFiltration x.2)) (g := fun x => dist x.1 x.2) hS
      (by have := T.embed.lipschitzWithInProof_2.continuous; fun_prop) continuous_dist hmem
  have hip : conePairing (T.embed.mapFiltration u) (T.embed.mapFiltration u') = conePairing u u' := by
    have e := integrableOnEqIoi (T.embed.mapFiltration u) (T.embed.mapFiltration u')
    have e' := integrableOnEqIoi u u'
    rw [hdist, T.embed.matrixIdentityEq_3, T.embed.matrixIdentityEq_3] at e
    linarith
  exact ⟨hdist, T.embed.continuousContinuousEq hip, hip⟩

theorem grpOverIdentity_4 {g : stableGLModPow p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ subInProof_15 G g) (N : ℕ) :
    T.embed.mapFiltration (grpOver u N) = grpOver (fun i => T.embed.mapFiltration (u i)) N :=
  grpOverIdentity_6 ((isClosedInProof_3 h hG g).1.projIdentitySmul isClosed_closure) (fun _ hx _ hy => (distIdentity_9 h hG T hx hy).1) hu N

theorem labEqCard {g : stableGLModPow p j} (C : Finset (OnePoint (ZMod p))) {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, AtTopMatrixCondition G g (β v) (z v)) (s) :
    T.embed.mapFiltration (fibZMod p C z s) = fibZMod p C (fun v => T.embed.mapFiltration (z v)) s := by
  refine T.bot C z s ?_
  have hallImpl : ∀ᶠ d in atTop, ∀ v ∈ C, conePairing (coordBoxSum G d) (z v) = ((β v).sum fun _ b => b) * (j * windowMass η) :=
    (eventually_all_finset C).2 fun v hvImpl => matrixEqSum_16 h hG (hz v hvImpl)
  filter_upwards [hallImpl, matrixEqSum_16 h hG (AtTopMatrixCondition.ringHomBound h hG C hz s)] with d e e'
  rw [e', Finset.sum_congr rfl e, ← Finset.sum_mul, Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
