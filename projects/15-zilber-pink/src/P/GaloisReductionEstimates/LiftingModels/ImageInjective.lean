module

public import P.GaloisReductionEstimates.LocalResidueTowers.MvPolynomialEqAeval2

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (Is topInProof_2 subringTop top topEqSubmoduleSize)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.Is
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.Is (detLog top)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.Is
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (SubmoduleMatrixSubmoduleSize isRatLeSqrt adjoinEqTop coordInProof submoduleSizeIdentity_2 finsuppIdentityEquivFinGt)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory (SubmoduleTopMatrixConditionFixData addIdentitySmul submoduleEqElim matrixConditionEqMatrix_2 matrixIdentity_102)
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

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

namespace SupportSingleSubsetIsDenseTheory
open _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory

abbrev imageInjective (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset MixedAlphabetIndex := s.image fun l => coordIndex q (ι l)

theorem injectiveGt_2 (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => coordIndex q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)

theorem disjointImageInjective {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) :
    Disjoint (imageInjective q ι s) (imageInjective q ι t) :=
  (Finset.disjoint_image (injectiveGt_2 q ι)).2 h

theorem dependsOnImageInjective {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ}
    (h : a.support ⊆ s) : DependsOn (linearForm q ι a) (imageInjective q ι s : Set MixedAlphabetIndex) := fun _ _ e =>
  Finsupp.sum_congr fun l hl => by
    simp only [coordVar]; rw [e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]

theorem submoduleSize_2 {Γ : Type} {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex)) :
    IsDeterminedBy Z (submoduleSize I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem dependsOnSubmoduleSize (I : Finset MixedAlphabetIndex) : DependsOn (submoduleSize I) (I : Set MixedAlphabetIndex) :=
  fun _ _ e => funext fun n => e n n.2

theorem topEqSubmoduleSize_2 (I : Finset MixedAlphabetIndex) : (FamElimInrDepNilData.cardLeMul I).top W = entropyFiltration W (submoduleSize I) := rfl

theorem oneSmulSubringEq (I : Finset MixedAlphabetIndex) : (FamElimInrDepNilData.cardLeMul I).existsCharZeroIsAlgClosed W = negCoordinateFiltration W I :=
  one_smul _ _

theorem subringIff_3 {I : Finset MixedAlphabetIndex} {y : W.M.F} : (FamElimInrDepNilData.cardLeMul I).subringInProof_3 y ↔ RenamingDisjointCondition I y := by
  show RenamingDisjointCondition I ((1 : mixedRenamingGroup)⁻¹ • y) ↔ _
  rw [inv_one, one_smul]

theorem submoduleSizeIdentity_7 {γ : mixedRenamingGroup} {I : Finset MixedAlphabetIndex} (h : Renaming γ.1 I) :
    γ • entropyFiltration W (submoduleSize I) = entropyFiltration W (submoduleSize I) ∧ γ • negCoordinateFiltration W I = negCoordinateFiltration W I :=
  ⟨(FamElimInrDepNilData.topEqSubmoduleSize ⟨γ, I⟩).symm.trans (congrArg (fun Y => W.F (PartitionPath.F Y)) h.valuationBoundIdentity.1),
    (FamElimInrDepNilData.subIdentityBackEq (B := ⟨γ, I⟩) (B' := FamElimInrDepNilData.cardLeMul I) h.valuationBoundIdentity.2).trans (one_smul _ _)⟩

theorem matrixZModIdentity_21 {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) {a : VectorModPow p j}
    (ha : IsUniformLocal (linearForm _ ι a)) : stableGLToRenaming _ ι g • x (linearForm _ ι a) = x (linearForm _ ι (g.1 a)) := by
  rw [hx _ _ ha, matrixZModIdentity_2 ι (logHeightLeLog p j)]

theorem finrankIdentity_8 (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (l : ℕ) : IsUniformLocal (linearForm _ ι (column g l)) :=
  (iffCardSubmoduleIndep.1 (finsuppIdentityEquivFinGt ι (fun _ : Unit => column g l)
    (linearIndependent_unique_iff.2 (zModNeZero g l)))).1 ()

theorem topEqFinrankIdentity_2 (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (l : ℕ) :
    (matrixZModSubgroupZMod ι g l).top W = entropyFiltration W (linearForm _ ι (column g l)) := by
  have hc := coordInProof (logHeightLeLog p j) (ι l)
  rw [FamElimInrDepNilData.topEqSubmoduleSize]; show stableGLToRenaming _ ι g • entropyFiltration W (submoduleSize {coordIndex (p ^ (j + 1)) (ι l)}) = _
  rw [(topEqSubmoduleSize_2 (W := W) _).symm.trans (FamElimInrDepNilData.Is.top hc), locIdentity _ (FamElimInrDepNilData.Is.detLog hc),
    ← finsuppEqCoord, matrixZModIdentity_2 ι (logHeightLeLog p j)]

private theorem submoduleSizeIdentity_16 {K : Type} [Field K] {W : GaussianGeometry K} (q : ℕ) (ι : ℕ ↪ ℕ) :
    ∀ L : List ℕ, L.Nodup → entropyFiltration W (submoduleSize (L.toFinset.image fun l => coordIndex q (ι l))) =
      (L.map fun l => entropyFiltration W (submoduleSize {coordIndex q (ι l)})).foldr (fun a b => box a b) 0
  | [], _ => by
    rw [List.toFinset_nil, Finset.image_empty, ← valueEqZero_20 (W := W) ()]
    exact leAntisymmSetoidBoundEq (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
  | a :: L, hn => by
    have hd : Disjoint ({coordIndex q (ι a)} : Finset MixedAlphabetIndex) (L.toFinset.image fun l => coordIndex q (ι l)) :=
      Finset.disjoint_singleton_left.2 fun hm => by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hm
        exact (List.nodup_cons.1 hn).1 (injectiveGt_2 q ι e ▸ List.mem_toFinset.1 hx)
    rw [List.toFinset_cons, Finset.image_insert, Finset.insert_eq, submoduleSizeIdentity_2 hd,
      submoduleSizeIdentity_16 q ι L (List.nodup_cons.1 hn).2]
    rfl

theorem submoduleSizeEqSpan_2 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    entropyFiltration W (submoduleSize (imageInjective q ι s)) = boxSum s fun l => entropyFiltration W (submoduleSize {coordIndex q (ι l)}) := by
  have := submoduleSizeIdentity_16 (W := W) q ι s.toList s.nodup_toList
  rwa [Finset.toList_toFinset] at this

theorem matrixZModEqSpan (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) (s : Finset ℕ) :
    stableGLToRenaming _ ι g • entropyFiltration W (submoduleSize (imageInjective (p ^ (j + 1)) ι s)) = boxSum s fun l => entropyFiltration W (linearForm _ ι (column g l)) := by
  rw [submoduleSizeEqSpan_2, spanIdentity_2]
  exact spanIdentity fun l _ => by rw [← topEqFinrankIdentity_2, FamElimInrDepNilData.topEqSubmoduleSize]; rfl

theorem submoduleSizeEqSpan (ι : ℕ ↪ ℕ) {g : stableGLModPow p j} {d : ℕ} (hg : stableGL.ActsBelow g d) :
    entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) ι d)) =
      boxSum (Finset.range d) fun l => entropyFiltration W (linearForm _ ι (column g l)) := by
  rw [← (submoduleSizeIdentity_7 (W := W) (renamingMatrixZMod ι (logHeightLeLog p j) hg)).1]
  exact matrixZModEqSpan ι g (Finset.range d)

theorem spanIdentity_50 (ι : ℕ ↪ ℕ) (g : stableGLModPow p j) {s : Finset ℕ} {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    AddSubmonoidIsFormCondition W ι g β = boxSum s fun l => entropyFiltration W (linearForm _ ι (column g l)) := by
  have e : β.support = s := by ext i; simp [Finsupp.mem_support_iff, hβ]
  rw [AddSubmonoidIsFormCondition, e]
  refine spanIdentity fun l hl => ?_
  rw [hβ, ite_eq_left hl, topEqFinrankIdentity_2]
  simp [subMembership]
  rw [Real.toNNReal_of_nonpos (by norm_num), RadialMetricAction.valueEqZero_3, boxEqTop]

variable [W.IsDense]

theorem indRangeIdentity {Γ : Type} [Fintype Γ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) {x : W.M.F}
    (hx : IsPolarToInvariants x ∧ IsFixedByStabilizer E x) : SubmoduleTopMatrixConditionFixData E x (entropyFiltration W E) := by
  obtain ⟨_, -, ind⟩ := isRatLeSqrt Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.rangeIdentity ind.symm
  have htop : FamElimInrDepNilData.top W B = entropyFiltration W E := FamElimInrDepNilData.Is.top hB
  rw [← htop]
  refine ⟨hx.1, (FamElimInrDepNilData.topInProof_2 B).1, ?_, hx.2, htop ▸ submoduleMatrix_3 (FamElimInrDepNilData.Is.detLog hB)⟩
  simpa using (matrixCondition_5 (FamElimInrDepNilData.topInProof B) ⟨(FamElimInrDepNilData.topInProof_2 B).1, (FamElimInrDepNilData.subringTop B).1.monoSubsetUnionLeft⟩
    ⟨(FamElimInrDepNilData.topInProof_2 B).2, (FamElimInrDepNilData.subringTop B).2.monoSubsetUnionLeft⟩ hx.1 (FamElimInrDepNilData.topInProof_3 (hx.2.on (le_of_eq hB.symm))) 1).1

variable {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : MixedSampleSpace → ZMod (p ^ (j + 1))}

include h hG

omit h hG in
private theorem polynomialIdentity_4 (hL : IsUniformLocal L) : IsUniformLocal (lowDigits p j ∘ L) := by
  convert hL.comp (cardEqFintypeCardCardSubtype (ZMod.castHom (pow_dvd_pow p j.le_succ)
    (ZMod (p ^ j))).toAddMonoidHom (ZMod.ringHom_surjective _)) using 1
  funext ω
  exact (ZMod.cast_eq_val (L ω)).symm

theorem matrixConditionIfCongr (hL : IsUniformLocal L) : SubmoduleTopMatrixConditionFixData L (mvPolynomialEqAeval G c L) (mvPolynomialEqAeval G c' L) := by
  have hf := elimMemRange h hG (c := True) hL
  have hg := elimMemRange h hG (c := False) hL
  have hb := (hG.matrixIdentity_57 h hL).2.2 1 1
  rw [one_smul, one_smul] at hb
  have hd : SubmoduleTopMatrixConditionFixData L (lowDigitExtension G L) (G.up (j + 1) L) := ⟨hf.1, hg.1, hb, hf.2, hg.2⟩
  unfold mvPolynomialEqAeval; split_ifs
  exacts [addIdentitySmul hf.1 hf.2, hd, hd.symm, addIdentitySmul hg.1 hg.2]

theorem logIdentity_10 (hL : IsUniformLocal L) :
    conePairing (mvPolynomialEqAeval G c L) (mvPolynomialEqAeval G c' L) = j * windowMass η + if c ∧ c' then Real.log p else 0 := by
  have := (hG.matrixIdentity_57 h hL).1
  unfold mvPolynomialEqAeval; split_ifs <;> simp_all [matrixEqPow, matrixIdentity (G.up _ _), (hG.matrixEqLog h hL).2,
    hG.powEqFinrank h (polynomialIdentity_4 hL)] <;> ring

theorem matrixEqLog_2 (hL : IsUniformLocal L) :
    conePairing (mvPolynomialEqAeval G c L) (entropyFiltration W L) = j * windowMass η + if c then Real.log p else 0 := by
  unfold mvPolynomialEqAeval; split_ifs
  · rw [matrixIdentity, (hG.matrixEqLog h hL).1, add_comm]
  · rw [matrixIdentity, (hG.matrixGtIndicatorBase h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem rangeEqCard_3 {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hs, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

theorem matrixConditionGtSubmoduleZMod (g : stableGLModPow p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c]
    {t : Finset ℕ} (ht : ∀ i ∈ s, (column g i).support ⊆ t) :
    IsPolarToInvariants (boxSum s fun i => mvPolynomialEqAeval G (c i) (evenForm (column g i))) ∧
      IsFixedByStabilizer (submoduleSize (imageInjective (p ^ (j + 1)) evenEmbedding t)) (boxSum s fun i => mvPolynomialEqAeval G (c i) (evenForm (column g i))) := by
  have hm := fun i => elimMemRange h hG (c := c i) (submoduleZModFinrankIdentity_3 g i)
  refine ⟨(matrixConditionEqMatrix_2 (linearIndependentZMod g s)
    fun i _ => addIdentitySmul (hm i).1 (hm i).2).1, ?_⟩
  exact (isClosedIdentity_2 _).1.spanInProof fun i hi =>
    (hm i).2.mono (submoduleSize_2 (dependsOnImageInjective evenEmbedding (ht i hi)))

end SupportSingleSubsetIsDenseTheory

open SupportSingleSubsetIsDenseTheory

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)} {d : ℕ}

include h hG

omit h hG [W.IsDense] in
private theorem rangeRenamingEqSpanRange (G : PrimePowerFiltrationRule W j) (d : ℕ) : coordBoxSum G d = adaptedBoxSum G 1 ∅ d :=
  spanIdentity fun l _ => by simp

private theorem matrixEqCard_10 (g : stableGLModPow p j) {s s' : Finset ℕ} (hs : s ⊆ Finset.range d) :
    conePairing (adaptedBoxSum G g s d) (adaptedBoxSum G g s' d) = d * (j * windowMass η) + (s ∩ s').card * Real.log p := by
  rw [spanIdentity_24, spanIdentity_24, (matrixConditionEqMatrix_2 (linearIndependentZMod g _)
      fun i _ => matrixConditionIfCongr h hG (c := i ∈ s) (c' := i ∈ s') (submoduleZModFinrankIdentity_3 g i)).2.1,
    ← rangeEqCard_3 (Finset.inter_subset_left.trans hs)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [logIdentity_10 h hG (submoduleZModFinrankIdentity_3 g i)]
  simp [Finset.mem_inter]

theorem SupportSingleSubsetIsDenseTheory.rangeRenamingEqEmpty {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d) : coordBoxSum G d = adaptedBoxSum G g ∅ d := by
  rw [rangeRenamingEqSpanRange, ← onePointIdentity_3 h hG (emptySubsetSubgroup (submoduleEqElim d)), onePointIdentity_3 h hG (emptySubsetSubgroup hg)]

theorem onePointEqRangeRenaming : subspaceFiltration G ⊥ d = coordBoxSum G d :=
  (onePointIdentity_3 h hG (emptySubsetSubgroup (submoduleEqElim d))).trans (rangeRenamingEqSpanRange G d).symm

theorem onePointIdentity_6 (hB : BsImpl ≤ coordSubspace p d) :
    subspaceFiltration G BsImpl (d + 1) = subspaceFiltration G BsImpl d ⊞₂ G.up (j + 1) (evenForm (basisVec d)) := by
  obtain ⟨g, s, hA⟩ := spanIdentity_27 hB
  rw [onePointIdentity_3 h hG (hA.mono (Nat.le_succ d)), onePointIdentity_3 h hG hA, spanIdentity_24, spanIdentity_24, Finset.range_add_one,
    (submoduleZModGt_2 h hG g (insert d (Finset.range d)) (· ∈ s)).insertUpdate (by simp), boxMidIdentityEq]
  have hd : d ∉ s := fun hs => by simpa using hA.2.1 hs
  rw [addIdentity_53 G hd, show column g d = basisVec d from hA.1.1 d le_rfl]

theorem matrixNonneg_2 (hB : BsImpl ≤ coordSubspace p d) :
    IsPolarToInvariants (subspaceFiltration G BsImpl d) ∧ IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d)) (subspaceFiltration G BsImpl d) ∧
      ∀ u, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (subspaceFiltration G BsImpl d) u := by
  obtain ⟨g, s, hA⟩ := spanIdentity_27 hB
  rw [onePointIdentity_3 h hG hA, spanIdentity_24]
  obtain ⟨hN, memStabilizerIff⟩ := matrixConditionGtSubmoduleZMod h hG g (Finset.range d) (· ∈ s)
    fun i hi => hA.1.2 i (Finset.mem_range.1 hi)
  refine ⟨hN, memStabilizerIff, fun u hu => ?_⟩
  rw [matrixIdentity]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (matrixBound_2 u _ _)
  rw [matrixIdentity]
  exact matrixNonneg (exactsAddIdentity h hG) (iioLePow h hG id) (submoduleZModFinrankIdentity_3 g i) hu

theorem matrixZModEqOnePoint (hB : BsImpl ≤ coordSubspace p d) {g : stableGLModPow p j} (hg : stableGL.ActsBelow g d)
    (hB' : ∀ a, reduceModP a ∈ BsImpl ↔ reduceModP (g.1 a) ∈ finrankZModSubmodule) : stableGLToRenaming _ evenEmbedding g • subspaceFiltration G BsImpl d = subspaceFiltration G finrankZModSubmodule d := by
  obtain ⟨g₀, s, hA⟩ := spanIdentity_27 hB
  rw [onePointIdentity_3 h hG hA, onePointIdentity_3 h hG (hA.move hg hB'), spanIdentity_24, spanIdentity_24, spanIdentity_2]
  exact spanIdentity fun i _ => matrixZModIdentity_21 (exactsAddIdentity h hG).eqv evenEmbedding g (submoduleZModFinrankIdentity_3 g₀ i)

theorem matrixEqFinrank (hB : BsImpl ≤ coordSubspace p d) (hB' : finrankZModSubmodule ≤ coordSubspace p d) : conePairing (subspaceFiltration G BsImpl d) (subspaceFiltration G finrankZModSubmodule d) =
    d * (j * windowMass η) + Module.finrank (ZMod p) (BsImpl ⊓ finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)) * Real.log p ∧
    subspaceFiltration G BsImpl d ⊞₂ subspaceFiltration G finrankZModSubmodule d = subspaceFiltration G (BsImpl ⊔ finrankZModSubmodule) d ⊞₂ subspaceFiltration G (BsImpl ⊓ finrankZModSubmodule) d := by
  obtain ⟨g, s, s', h1, h2, h3, h4⟩ := existsSubgroupZMod hB hB'
  rw [onePointIdentity_3 h hG h1, onePointIdentity_3 h hG h2, onePointIdentity_3 h hG h3, onePointIdentity_3 h hG h4, h4.finrankEqCard_2]
  refine ⟨matrixEqCard_10 h hG g h1.2.1, ?_⟩
  have P := fun (s s' : Finset ℕ) => (matrixConditionEqMatrix_2 (linearIndependentZMod g (.range d))
    fun i _ => matrixConditionIfCongr h hG (c := i ∈ s) (c' := i ∈ s') (submoduleZModFinrankIdentity_3 g i)).2.2
  simp only [spanIdentity_24]
  rw [P, P]
  refine spanIdentity fun i _ => ?_
  unfold mvPolynomialEqAeval
  by_cases ha : i ∈ s <;> by_cases hb : i ∈ s' <;> simp [ha, hb, boxMidIdentityEq]

theorem SupportSingleSubsetIsDenseTheory.matrixIdentity_212 (hB : BsImpl ≤ coordSubspace p d) :
    conePairing (subspaceFiltration G BsImpl d) (entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d))) = conePairing (subspaceFiltration G BsImpl d) (Vf G d) := by
  obtain ⟨g, s, hA⟩ := spanIdentity_27 hB
  rw [show Vf G d = subspaceFiltration G (coordSubspace p d) d from rfl, onePointIdentity_3 h hG hA, onePointIdentity_3 h hG (rangeInProof_15 hA.1),
    matrixEqCard_10 h hG g hA.2.1, submoduleSizeEqSpan evenEmbedding hA.1, spanIdentity_24,
    (matrixConditionEqMatrix_2 (linearIndependentZMod g _) fun i _ =>
      indRangeIdentity (submoduleZModFinrankIdentity_3 g i) (elimMemRange h hG (submoduleZModFinrankIdentity_3 g i))).2.1,
    Finset.inter_eq_left.2 hA.2.1, ← rangeEqCard_3 hA.2.1]
  exact Finset.sum_congr rfl fun i _ => matrixEqLog_2 h hG (submoduleZModFinrankIdentity_3 g i)

theorem matrixEqMul_3 (hB : BsImpl ≤ coordSubspace p d) {a : VectorModPow p j} (ha : reduceModP a ≠ 0)
    (sumBound : a.support ⊆ Finset.range d) : conePairing (subspaceFiltration G BsImpl d) (G.up (j + 1) (evenForm a)) = j * windowMass η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := finrankIdentityEqA_2 hB ha sumBound
  rw [onePointIdentity_3 h hG hA, spanIdentity_24, ← hga, ← addIdentity_53 G (Finset.notMem_empty i),
    (matrixIdentity_102 (linearIndependentZMod g _)
      (fun k _ => elimMemRange h hG (submoduleZModFinrankIdentity_3 g k)) (Finset.mem_range.2 hi)
      (matrixConditionIfCongr h hG (submoduleZModFinrankIdentity_3 g i))).1,
    logIdentity_10 h hG (submoduleZModFinrankIdentity_3 g i)]
  simp

theorem SupportSingleSubsetIsDenseTheory.matrixEqMul_36 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) (sumBound : a.support ⊆ Finset.range d) :
    conePairing (entropyFiltration W (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding d))) (G.up (j + 1) (evenForm a)) = j * windowMass η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := finrankIdentityEqA_2 (BsImpl := ⊥) bot_le ha sumBound
  have hD := fun k => indRangeIdentity (submoduleZModFinrankIdentity_3 g k) (elimMemRange h hG (c := False) (submoduleZModFinrankIdentity_3 g k))
  have hU := hG.matrixGtIndicatorBase h j.le_succ
  rw [submoduleSizeEqSpan evenEmbedding hA.1, ← hga,
    (matrixIdentity_102 (linearIndependentZMod g _)
      (fun k _ => ⟨(hD k).matrixCondition_13, (hD k).fix'⟩) (Finset.mem_range.2 hi)
      (indRangeIdentity (submoduleZModFinrankIdentity_3 g i) ⟨hU.1.isCentered _ (submoduleZModFinrankIdentity_3 g i), hU.1.eqv.aevalEqU (submoduleZModFinrankIdentity_3 g i)⟩).symm).1]
  exact hU.2.2.2.2.1 _ (submoduleZModFinrankIdentity_3 g i)

theorem submoduleZModEqOnePoint {a : VectorModPow p j} (ha : reduceModP a ≠ 0) (sumBound : a.support ⊆ Finset.range d) :
    lowDigitExtension G (evenForm a) ⊞₂ coordBoxSum G d = subspaceFiltration G (Submodule.span (ZMod p) {reduceModP a}) d ⊞₂ G.up (j + 1) (evenForm a) := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := finrankIdentityEqA_2 (BsImpl := ⊥) bot_le ha sumBound
  have hA1 := submoduleSpanInProof_3 hA.1 hi
  rw [hga] at hA1
  have P := fun (s : Finset ℕ) (c : Prop) [Decidable c] => (matrixIdentity_102
    (x := fun k => mvPolynomialEqAeval G (k ∈ s) (evenForm (column g k))) (linearIndependentZMod g _)
    (fun k _ => elimMemRange h hG (submoduleZModFinrankIdentity_3 g k)) (Finset.mem_range.2 hi)
    (matrixConditionIfCongr h hG (c := i ∈ s) (c' := c) (submoduleZModFinrankIdentity_3 g i))).2
  rw [onePointIdentity_3 h hG hA1, rangeRenamingEqEmpty h hG hA.1, spanIdentity_24, spanIdentity_24, boxMidIdentityEq (lowDigitExtension G _), ← hga,
    ← iteEqLeftIteEqRightEq G (Finset.mem_singleton_self i), ← addIdentity_53 G (Finset.notMem_empty i), P, P]
  refine spanIdentity fun k _ => ?_
  unfold mvPolynomialEqAeval
  by_cases hk : k = i
  · subst hk; simp [boxMidIdentityEq]
  · simp [hk]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
