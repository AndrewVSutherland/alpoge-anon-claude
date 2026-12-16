module

public import P.GaloisReductionEstimates.LiftingModels.ImageInjective

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (UnifSqIntegrableDiff eventuallyLeConstMono isClosedInProof dependsOnRangeImage measureIdentity_17)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory (spanEqZero spanIdentity_8)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j d : ℕ}

namespace SupportSingleSubsetIsDenseTheory
open _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
theorem rangeImageMemImageNe (q l l' : ℕ) : coordIndex q (evenEmbedding l) ≠ coordIndex q (submoduleSubfieldZMod_4 l') := by
  intro e
  have h : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem rangeImageNotMem {q : ℕ} (l : ℕ) : coordIndex q (submoduleSubfieldZMod_4 l) ∉ coordIndices q evenEmbedding d := by
  intro hm
  obtain ⟨m, -, e⟩ := Finset.mem_image.1 hm
  exact rangeImageMemImageNe q m l e
omit [Fact p.Prime] in
theorem shiftIdentity_8 {σ : mixedRenamingGroup} (hσ : RenamingRangeImageCondition p j d σ) {a : VectorModPow p j} (ha : a.support ⊆ Finset.range d) :
    moveVar σ (evenForm a) = (fun ω => evenForm a ω + linearForm _ submoduleSubfieldZMod_4 a ω) ∧ moveVar σ (linearForm _ submoduleSubfieldZMod_4 a) = linearForm _ submoduleSubfieldZMod_4 a := by
  refine ⟨funext fun ω => ?_, funext fun ω => ?_⟩ <;>
    simp only [moveVar, linearForm, Function.comp_apply, ← Finsupp.sum_add, ← mul_add] <;>
    refine Finsupp.sum_congr fun l hl => congrArg (a l * ·) ?_
  exacts [congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).1 ω,
    congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).2 ω]
omit [Fact p.Prime] in
theorem indepRangeImage {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) :
    Indep (evenForm (basisVec a : VectorModPow p j)) (submoduleSize (imageInjective (p ^ (j + 1)) evenEmbedding t)) := by
  exact indepInProof (dependsOnImageInjective evenEmbedding Finsupp.support_single_subset) (dependsOnSubmoduleSize _)
    (disjointImageInjective (Finset.disjoint_singleton_left.2 ha))
theorem supportIdentity_15 (s : Finset ℕ) :
    ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 := by
  exact ⟨Finsupp.indicator s fun _ _ => 1, Finsupp.support_indicator_subset _ _, fun i => by
    simp [Finsupp.indicator_apply]⟩
variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {g : stableGLModPow p j}
omit h hG in
theorem comapBoundSubgroup {β : ℕ →₀ ℝ} {u : W.M.F} (hu : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding d) u)
    (hσ : ∀ σ, RenamingRangeImageCondition p j d σ → σ • (u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) = u ⊞₂ AddSubmonoidIsFormCondition W submoduleSubfieldZMod_4 g β) :
    RangeImageTopCondition d g β u := by
  exact ⟨⟨_, hu, fun l => rangeImageNotMem l⟩, hu.comapBound, hσ⟩
include h hG
theorem finsuppEqMatrix (hg : stableGL.ActsBelow g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    RangeImageTopCondition d g (Finsupp.single i 1) (mvPolynomialEqAeval G c (evenForm (column g i))) ∧
      conePairing (coordBoxSum G d) (mvPolynomialEqAeval G c (evenForm (column g i))) = conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single i 1)) := by
  have sup := hg.2 i hi
  have hL := finrankIdentity_8 evenEmbedding g i
  have polynomialMvPolynomial (ι : ℕ ↪ ℕ) : AddSubmonoidIsFormCondition W ι g (.single i 1) = entropyFiltration W (linearForm _ ι (column g i)) := by
    rw [spanIdentity_50 ι g (s := {i}) fun k => by simp [Finsupp.single_apply, eq_comm],
      SupportSingleSubsetIsDenseTheory.spanIdentity_8]
  have e (y) (hy : SubmoduleTopMatrixConditionFixData (evenForm (column g i)) (mvPolynomialEqAeval G (i ∈ (∅ : Finset ℕ)) (evenForm (column g i))) y) :
      conePairing (coordBoxSum G d) y = conePairing (mvPolynomialEqAeval G (i ∈ (∅ : Finset ℕ)) (evenForm (column g i))) y := by
    rw [rangeRenamingEqEmpty h hG hg, spanIdentity_24]
    exact (matrixIdentity_102 (Z := fun l => evenForm (column g l)) (linearIndependentZMod g _)
      (fun l _ => elimMemRange (c := l ∈ (∅ : Finset ℕ)) h hG (finrankIdentity_8 evenEmbedding g l))
      (Finset.mem_range.2 hi) hy).1
  refine ⟨comapBoundSubgroup ((elimMemRange h hG hL).2.renamingZIdentity (dependsOnRangeImage evenEmbedding sup)) fun σ hσ => ?_, ?_⟩
  · have := shiftIdentity_8 hσ sup
    rw [polynomialMvPolynomial, isometrySmulLipschitzWithEq, (exactsAddIdentity (c := c) h hG).eqv σ _ hL, locIdentity σ (finrankIdentity_8 submoduleSubfieldZMod_4 g i).1, this.1,
      this.2]
    exact exactsAddIdentity_2 h hG _ _ (indepIff.2 ⟨hL, finrankIdentity_8 submoduleSubfieldZMod_4 g i, indepInProof
      (dependsOnRangeImage evenEmbedding sup) (dependsOnRangeImage submoduleSubfieldZMod_4 sup) (Finset.disjoint_right.2 fun _ hn =>
        let ⟨l, _, e⟩ := Finset.mem_image.1 hn; e ▸ rangeImageNotMem l)⟩)
  · rw [polynomialMvPolynomial, e _ (matrixConditionIfCongr h hG hL), e _ (indRangeIdentity hL (elimMemRange h hG hL))]
    simp [logIdentity_10 h hG hL, matrixEqLog_2 h hG hL]
theorem spanEqMatrix (hg : stableGL.ActsBelow g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ}
    (hs : s ⊆ Finset.range d) {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    RangeImageTopCondition d g β (boxSum s fun i => mvPolynomialEqAeval G (c i) (evenForm (column g i))) ∧
      conePairing (coordBoxSum G d) (boxSum s fun i => mvPolynomialEqAeval G (c i) (evenForm (column g i))) = conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β) := by
  obtain rfl : β = ∑ i ∈ s, .single i 1 := by
    ext
    simp [hβ, Finsupp.single_apply]
  clear hβ
  induction s using Finset.induction_on with
  | empty =>
    have t0 (ι) : AddSubmonoidIsFormCondition W ι g 0 = 0 := SupportSingleSubsetIsDenseTheory.spanEqZero _
    rw [Finset.sum_empty, SupportSingleSubsetIsDenseTheory.spanEqZero, t0]
    exact ⟨comapBoundSubgroup (isClosedInProof _).1.zero fun σ _ => by rw [t0, xIdentity, valueEqZero_4], rfl⟩
  | @insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := Finset.insert_subset_iff.1 hs
    obtain ⟨p₀, e₀⟩ := finsuppEqMatrix h hG hg (Finset.mem_range.1 h₁) (c a)
    obtain ⟨p₁, e₁⟩ := ih h₂
    rw [Finset.sum_insert ha, (submoduleZModGt_2 h hG g _ c).insertUpdate ha]
    exact (offPar h hG hg (by simpa using h₁) (Finsupp.support_finsetSum.trans
      (Finset.biUnion_subset.2 fun i hi => by simpa using h₂ hi)) p₀ p₁ e₀ e₁).imp_right And.left
theorem onePointEqMatrix {BsImpl : Submodule (ZMod p) (FpSpace p)} (hB : BsImpl ≤ coordSubspace p d) (hg : stableGL.ActsBelow g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    RangeImageTopCondition d' g β (subspaceFiltration G BsImpl d) ∧ conePairing (coordBoxSum G d') (subspaceFiltration G BsImpl d) = conePairing (coordBoxSum G d') (AddSubmonoidIsFormCondition W evenEmbedding g β) := by
  obtain ⟨g', s, ha⟩ := spanIdentity_27 (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := fun i => by simpa using hβ i
  have polynomialMvPolynomial (ι) : AddSubmonoidIsFormCondition W ι g' β = AddSubmonoidIsFormCondition W ι g β := by
    rw [spanIdentity_50 ι g' hβ', spanIdentity_50 ι g hβ', ← submoduleSizeEqSpan ι ha.1, ← submoduleSizeEqSpan ι hg]
  obtain ⟨hp, e⟩ := spanEqMatrix h hG (subalgebraInProof_33 ha.1 hd) (· ∈ s) (Finset.range_subset_range.2 hd) hβ'
  rw [onePointIdentity_3 h hG ha, spanIdentity_24]
  refine ⟨?_, e.trans (by rw [polynomialMvPolynomial])⟩
  unfold RangeImageTopCondition at hp ⊢
  rwa [← polynomialMvPolynomial]
end SupportSingleSubsetIsDenseTheory
open SupportSingleSubsetIsDenseTheory

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)}
include h hG
theorem onePointEqMatrix_2 (hB : BsImpl ≤ coordSubspace p d) {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    RangeImageTopCondition d g β (subspaceFiltration G BsImpl d) ∧ conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d) = conePairing (coordBoxSum G d) (AddSubmonoidIsFormCondition W evenEmbedding g β) := by
  exact onePointEqMatrix h hG hB hg hβ le_rfl
theorem matrixIdentity_129 (hB : BsImpl ≤ coordSubspace p d) (hB' : finrankZModSubmodule ≤ coordSubspace p d) :
    conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d ⊞₂ subspaceFiltration G finrankZModSubmodule d) = conePairing (coordBoxSum G d) (subspaceFiltration G BsImpl d) + conePairing (coordBoxSum G d) (subspaceFiltration G finrankZModSubmodule d) := by
  obtain ⟨β, hs, hβ⟩ := supportIdentity_15 (Finset.range d)
  have u (B) (hB : B ≤ coordSubspace p d) := onePointEqMatrix_2 h hG hB (submoduleEqElim d) β fun i => by simpa using hβ i
  exact (offPar h hG (submoduleEqElim d) hs hs (u _ hB).1 (u _ hB').1 (u _ hB).2 (u _ hB').2).2.2
theorem rangeRenamingOnePoint {d₀ : ℕ} (hB : BsImpl ≤ coordSubspace p d₀) : UnifSqIntegrableDiff (coordBoxSum G) (subspaceFiltration G BsImpl) := by
  refine eventuallyLeConstMono (y := subspaceFiltration G BsImpl d₀) (y' := coordBoxSum G d₀) ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hBd := hB.trans (finsuppSupportedMonoLe hd)
    have hw := elimMemRange (c := False) (L := evenForm (basisVec d)) h hG (submoduleZMod_15 (by simp [zModEqFinsupp]))
    rw [addIdentity_53 G not_false] at hw
    have primeInProof := (matrixNonneg_2 h hG hBd).2.1
    have hMatrixNonnegIdentity := (matrixNonneg_2 h hG (bot_le (a := coordSubspace p d))).2.1
    rw [onePointIdentity_6 h hG hBd, ← onePointEqRangeRenaming h hG, onePointIdentity_6 h hG bot_le, measureIdentity_17 _ _ _ (by
      rw [matrixEqZero_3 (indepRangeImage (by simp)) hw.1 hw.2 primeInProof, matrixEqZero_3 (indepRangeImage (by simp)) hw.1 hw.2 hMatrixNonnegIdentity,
        matrixEqZero_3 (indepRangeImage (by simp)) hw.1 hw.2 ((submoduleMatrixIsClosed _).1.box _ primeInProof _ hMatrixNonnegIdentity), add_zero]),
      onePointEqRangeRenaming h hG, ih]
theorem rangeRenamingGtRange (g : stableGLModPow p j) (i : ℕ) : UnifSqIntegrableDiff (coordBoxSum G) fun d => columnBoxSum G g ((Finset.range d).erase i) := by
  apply eventuallyLeConstMono
  filter_upwards [subgroupZModEqRangeRenaming h hG g, eventually_gt_atTop i] with d hd hi
  have fl : FixCondition (Finset.range d) fun l => G.up (j + 1) (evenForm (column g l)) :=
    submoduleZModGt_2 h hG g _ fun _ => False
  rw [hd.2, columnBoxSum, columnBoxSum, fl.erase (Finset.mem_range.2 hi)]
  simpa using measureIdentity_17 _ 0 _ (by simp)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
