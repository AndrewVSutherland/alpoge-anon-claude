module

public import P.GaloisReductionEstimates.LiftingModels.OnePointZMod

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (isClosedInProof_4)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (dependsOnSubmoduleSize zIdentity_4)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingDisjointCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.RenamingDisjointCondition (mono)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingDisjointCondition
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (distIdentity_23 submoduleInProof_68)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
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

namespace IsDenseAtTopTheory

theorem locEqCoord_2 (g : stableGLModPow p j) (i : ℕ) :
    moveVar (stableGLToRenaming _ evenEmbedding g)⁻¹ (evenForm (column g i)) = coordVar (p ^ (j + 1)) (evenEmbedding i) := by
  have h := ExportDependsOnTheory.zIdentity_4 (stableGLToRenaming (p ^ (j + 1)) evenEmbedding g)⁻¹ (evenForm (basisVec i : VectorModPow p j))
  rw [inv_inv, matrixZModIdentity_2 evenEmbedding powBoundInProof_21] at h
  exact h.trans (finsuppEqCoord evenEmbedding i)

theorem submoduleZModFinrankIdentity_6 (g : stableGLModPow p j) (i : ℕ) : IsUniformLocal (evenForm (column g i)) := SupportSingleSubsetIsDenseTheory.submoduleZModFinrankIdentity_3 g i

theorem subringInProof_62 {g : stableGLModPow p j} {i : ℕ} {y : W.M.F} (hy : IsFixedByStabilizer (evenForm (column g i)) y) :
    (matrixZModSubgroupZMod evenEmbedding g i).subringInProof_3 y := by
  have h := hy.smul (stableGLToRenaming (p ^ (j + 1)) evenEmbedding g)⁻¹
  rw [locEqCoord_2] at h
  exact h.renamingZIdentity (I := {coordIndex (p ^ (j + 1)) (evenEmbedding i)}) fun x y e => by
    simp only [coordVar]; rw [e _ (by simp)]

theorem imageIff_2 {q i : ℕ} {s : Finset ℕ} :
    coordIndex q (evenEmbedding i) ∈ s.image (fun l => coordIndex q (evenEmbedding l)) ↔ i ∈ s := by
  simp only [Finset.mem_image]
  refine ⟨fun ⟨l, hl, e⟩ => ?_, fun h => ⟨i, h, rfl⟩⟩
  rwa [← evenEmbedding.injective (congrArg Prod.snd e : evenEmbedding l = evenEmbedding i)]

theorem iffDisjointDisjointRight {q n i : ℕ} : coordIndex q (evenEmbedding i) ∈ coordIndices q evenEmbedding n ↔ i < n := by
  rw [coordIndices, imageIff_2, Finset.mem_range]

theorem rangeImage_3 {g : stableGLModPow p j} {i n : ℕ} (hg : stableGL.ActsBelow g n) (hi : i < n) {y : W.M.F}
    (hy : (matrixZModSubgroupZMod evenEmbedding g i).subringInProof_3 y) : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding n) y := by
  have h := (RenamingDisjointCondition.mono hy (Finset.singleton_subset_iff.2 (iffDisjointDisjointRight.2 hi))).renaming
    (renamingMatrixZMod evenEmbedding powBoundInProof_21 hg)
  simpa only [matrixZModSubgroupZMod, smul_inv_smul] using h

theorem dependsOnSubmoduleSize (I : Finset MixedAlphabetIndex) : DependsOn (submoduleSize I) (I : Set MixedAlphabetIndex) :=
  ExportDependsOnTheory.dependsOnSubmoduleSize I

variable [W.IsDense]

private theorem sizeZModEq {q l : ℕ} (hq : 2 ≤ q) {ω ω' : MixedSampleSpace} (h : coordVar q l ω = coordVar q l ω') :
    ω (coordIndex q l) = ω' (coordIndex q l) := by
  have hs : CoordinateAlphabet.size (coordIndex q l) = q := by simp [coordIndex, CoordinateAlphabet.size]; omega
  have := congrArg ZMod.val h
  simp only [coordVar] at this
  rw [ZMod.val_cast_of_lt ((ω _).2.trans_eq hs), ZMod.val_cast_of_lt ((ω' _).2.trans_eq hs)] at this
  exact Fin.ext this

theorem depDependsOn {g : stableGLModPow p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i)
    {y : W.M.F} (hy : IsFixedByStabilizer (fun ω α => evenForm (column g (ι α)) ω) y) : (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W y := by
  classical
  refine ((hy.smul (stableGLToRenaming (p ^ (j + 1)) evenEmbedding g)⁻¹).renamingZIdentity
    (I := Finset.univ.image fun α => coordIndex (p ^ (j + 1)) (evenEmbedding (ι α)))
    fun x x' e => funext fun α => ?_).existsMvPolynomialAeval
    (Finset.disjoint_singleton_left.2 ?_)
  · show moveVar _ (evenForm (column g (ι α))) x = moveVar _ (evenForm (column g (ι α))) x'
    rw [locEqCoord_2]; simp only [coordVar]; rw [e _ (by simp)]
  · simp only [Finset.mem_image, not_exists, not_and]
    exact fun α _ e => hι α (evenEmbedding.injective (congrArg Prod.snd e))

theorem monoInProof_12 {g : stableGLModPow p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : IsFixedByStabilizer (evenForm (column g l)) y) :
    (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W y :=
  depDependsOn (σ := Unit) (fun _ => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem monoSetoid {g : stableGLModPow p j} {i : ℕ} (hg : ∀ l < i, column g l = basisVec l) {y : W.M.F}
    (hy : IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding i)) y) : (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W y := by
  refine depDependsOn (σ := Fin i) Fin.val (fun α => α.2.ne)
    (hy.mono fun x x' e => funext fun ⟨n, hn⟩ => ?_)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  have hl := Finset.mem_range.1 hl
  have := congrFun e ⟨l, hl⟩
  simp only [hg l hl, finsuppEqCoord evenEmbedding l] at this
  exact sizeZModEq powBoundInProof_21 this

theorem fixMatrixZMod {g : stableGLModPow p j} {i n : ℕ} (hg : stableGL.ActsBelow g n) (hi : i < n) {I : Finset MixedAlphabetIndex}
    (hI : Disjoint (coordIndices (p ^ (j + 1)) evenEmbedding n) I) {y : W.M.F} (hy : RenamingDisjointCondition I y) :
    (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W y := by
  have e : (stableGLToRenaming (p ^ (j + 1)) evenEmbedding g)⁻¹ • y = y := hy _ _ (renamingMatrixZMod evenEmbedding powBoundInProof_21 hg).fderivIdentity hI.symm
  show StepIntegrableCondition W {coordIndex _ _} ((stableGLToRenaming _ evenEmbedding g)⁻¹ • y)
  rw [e]
  exact hy.existsMvPolynomialAeval (Finset.disjoint_singleton_left.2 (Finset.disjoint_left.1 hI (iffDisjointDisjointRight.2 hi)))

theorem matrixIdentity_362 {B : FamElimInrDepNilData} {x y u : W.M.F} (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y)
    (hu : B.subalgebraMvPolynomial W u) : conePairing (x ⊞₂ y) u = conePairing y u := by
  have hK : SmulBoxSpanDisjointUnionRightData (Set.range fun c : ℝ≥0 => c • x) := ⟨⟨0, RadialMetricAction.valueEqZero_3 x⟩,
    by rintro c _ ⟨c', rfl⟩; exact ⟨c * c', mul_smul c c' x⟩,
    by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (addIdentity_5 a b x).symm⟩⟩
  have := (distIdentity_23 hK (fun z ⟨c, e⟩ => e ▸ ⟨fun q hq => by
      rw [matrixIdentity_4]; exact mul_nonpos_of_nonneg_of_nonpos c.2 (hN q hq),
      (subringIsClosed B).1.smul c x hx⟩)
    ⟨1, one_smul _ x⟩ ⟨0, RadialMetricAction.valueEqZero_3 x⟩ hy hu).2.1
  rwa [xIdentity, matrixEqZero, zero_add] at this

theorem isFiniteMeasureGtIndicatorIdentity (g : stableGLModPow p j) (s : Finset ℕ) {x : ℕ → W.M.F}
    (hx : ∀ l, IsPolarToInvariants (x l) ∧ IsFixedByStabilizer (evenForm (column g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 := by
  obtain ⟨𝒦, spanInProof_19, hx', -⟩ := matrixConditionMembership (σ := s) (Z := fun α => evenForm (column g α))
    (iffCardSubmoduleIndep.1 (submoduleZModGt g (Function.Embedding.subtype _))).2 (x := fun α => x α) fun α => hx α
  exact ⟨𝒦, spanInProof_19, fun l hl => hx' ⟨l, hl⟩⟩

theorem spanIdentity_59 (g : stableGLModPow p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, IsPolarToInvariants (x l) ∧ IsFixedByStabilizer (evenForm (column g l)) (x l)) : boxSum s x = x i ⊞₂ boxSum (s.erase i) x := by
  classical
  obtain ⟨𝒦, spanInProof_19, hK⟩ := isFiniteMeasureGtIndicatorIdentity g s hx
  conv_lhs => rw [← Finset.insert_erase hi]
  exact spanIdentity_4 spanInProof_19 (by simp) fun l hl => hK l (by rwa [Finset.insert_erase hi] at hl)

omit [W.IsDense] in
theorem spanIdentity {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) :
    boxSum s x = boxSum s y := SupportSingleSubsetIsDenseTheory.spanIdentity e

theorem existsDisjointRangeImage {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
    {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) {n : ℕ} (hn : FinsuppSingleCondition_2 p n φ) :
    ∃ I, Disjoint (coordIndices (p ^ (j + 1)) evenEmbedding n) I ∧ RenamingDisjointCondition I (hyperplaneFiltration D η l G φ) := by
  obtain ⟨g, i, t, hi, ht, -⟩ := SupportSingleSubsetIsDenseTheory.existsSubgroupZModFinsupp (j := j) hφ
  refine ⟨t.image fun i => coordIndex (p ^ (j + 1)) (evenEmbedding i), Finset.disjoint_left.2 fun x hx hx' => ?_,
    (matrixConditionEqImage h hG hφ).2 t fun m hm => not_not.1 fun hNeInProof => hm ((ht m).2 hNeInProof)⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  exact (ht a).1 (imageIff_2.1 hx') (hn a (Finset.mem_range.1 ha))

variable {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)

include h hG

theorem eqvReflSubmoduleMatrix : IsCenteredEquivariant (G.up (j + 1)) := (IsGoodRule.matrixGtIndicatorBase h hG (Nat.le_succ j)).1

theorem matrixConditionSubmoduleZMod {a : VectorModPow p j} (ha : reduceModP a ≠ 0) :
    IsPolarToInvariants (G.up (j + 1) (evenForm a)) ∧ IsFixedByStabilizer (evenForm a) (G.up (j + 1) (evenForm a)) :=
  ⟨(eqvReflSubmoduleMatrix h hG).isCentered _ (submoduleZMod_15 ha),
    fun g hg => ((eqvReflSubmoduleMatrix h hG).eqv g _ (submoduleZMod_15 ha)).trans (by rw [hg])⟩

theorem matrixConditionSubmoduleZMod_2 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : IsPolarToInvariants (lowDigitExtension G (evenForm a)) ∧ IsFixedByStabilizer (evenForm a) (lowDigitExtension G (evenForm a)) :=
  have d := SupportSingleSubsetIsDenseTheory.topMatrixCondition h hG (submoduleZMod_15 ha); ⟨d.topInProof_2, d.fix⟩

theorem matrixConditionSubmoduleZMod_3 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) :
    IsPolarToInvariants (offWindowHighDigits D η l j (evenForm a)) ∧ IsFixedByStabilizer (evenForm a) (offWindowHighDigits D η l j (evenForm a)) :=
  SupportSingleSubsetIsDenseTheory.detMemS h hG (submoduleZMod_15 ha)

theorem powEqMul_5 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : radius (G.up (j + 1) (evenForm a)) ^ 2 = j * windowMass η :=
  IsGoodRule.powEqFinrank h hG ((submoduleZMod_15 ha).comp (polynomialIdentityZMod (Nat.le_succ j)))

theorem eraseInProof (g : stableGLModPow p j) (i : ℕ) (s : Finset ℕ) : (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W (columnBoxSum G g (s.erase i)) :=
  (FamElimInrDepNilData.isClosedInProof_4 _).1.spanInProof fun l hl =>
    monoInProof_12 (Finset.ne_of_mem_erase hl) (matrixConditionSubmoduleZMod h hG (zModNeZero g l)).2

theorem rangeRenamingEqSubmoduleZMod (g : stableGLModPow p j) (i : ℕ) : ∀ᶠ n in atTop,
    coordBoxSum G n = G.up (j + 1) (evenForm (column g i)) ⊞₂ columnBoxSum G g ((Finset.range n).erase i) := by
  filter_upwards [subgroupZModEqRangeRenaming h hG g, Filter.eventually_gt_atTop i] with n hn hi
  rw [hn.2, columnBoxSum, columnBoxSum, spanIdentity_59 g (Finset.mem_range.2 hi) fun l => matrixConditionSubmoduleZMod h hG (zModNeZero g l)]

theorem onePointEqSubmoduleZMod (g : stableGLModPow p j) (i : ℕ) :
    ∀ᶠ n in atTop, subspaceFiltration G (Submodule.span (ZMod p) {reduceModP (column g i)}) n =
      lowDigitExtension G (evenForm (column g i)) ⊞₂ columnBoxSum G g ((Finset.range n).erase i) := by
  classical
  filter_upwards [stableGL.atTopSubgroup g, Filter.eventually_gt_atTop i] with n hn hi
  have hi' := Finset.mem_range.2 hi
  rw [onePointIdentity_3 h hG (g := g) (s := {i}) ⟨hn, Finset.singleton_subset_iff.2 hi', by simp⟩, adaptedBoxSum,
    spanIdentity_59 g hi' fun l => by
      split_ifs
      exacts [matrixConditionSubmoduleZMod_2 h hG (zModNeZero g l), matrixConditionSubmoduleZMod h hG (zModNeZero g l)], columnBoxSum]
  simp only [Finset.mem_singleton, ite_true]
  exact congrArg _ (spanIdentity fun l hl => by simp [Finset.ne_of_mem_erase hl])

theorem matrixIdentity_132 {g : stableGLModPow p j} {i : ℕ} {u : W.M.F} (hu : (matrixZModSubgroupZMod evenEmbedding g i).subalgebraMvPolynomial W u) : ∀ᶠ n in atTop,
    conePairing (subspaceFiltration G (Submodule.span (ZMod p) {reduceModP (column g i)}) n) u = conePairing (coordBoxSum G n) u ∧
    conePairing (columnBoxSum G g ((Finset.range n).erase i)) u = conePairing (coordBoxSum G n) u := by
  filter_upwards [rangeRenamingEqSubmoduleZMod h hG g i, onePointEqSubmoduleZMod h hG g i] with n hV hz
  have hr := eraseInProof h hG g i (Finset.range n)
  have hG' := matrixConditionSubmoduleZMod h hG (zModNeZero g i)
  have hf := matrixConditionSubmoduleZMod_2 h hG (zModNeZero g i)
  rw [hz, hV, matrixIdentity_362 hG'.1 (subringInProof_62 hG'.2) hr hu, matrixIdentity_362 hf.1 (subringInProof_62 hf.2) hr hu]
  exact ⟨rfl, rfl⟩

theorem matrixEqMul_41 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) {x : PrimePowerFiltrationRule W (j + 1)} (hx : Eqv x) (hle : Le x (entropyFiltration W))
    (hip : ∀ L, IsUniformLocal L → conePairing (x L) (G.up (j + 1) L) = j * windowMass η) :
    ∀ᶠ n in atTop, conePairing (coordBoxSum G n) (x (evenForm a)) = j * windowMass η := by
  obtain ⟨g, rfl⟩ := finrankIdentityEqA ha
  have hU := finsuppSingle_4 h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip)
  filter_upwards [hU, matrixEqSum_5 h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem matrixEqMul_7 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) :
    ∀ᶠ n in atTop, conePairing (coordBoxSum G n) (lowDigitExtension G (evenForm a)) = j * windowMass η :=
  matrixEqMul_41 h hG ha (IsGoodRule.eqvReflInd h hG).eqv (IsGoodRule.eqvReflEqv h hG) fun _ hL => (IsGoodRule.matrixIdentity_57 h hG hL).1

theorem matrixEqMul_20 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) :
    ∀ᶠ n in atTop, conePairing (coordBoxSum G n) (entropyFiltration W (evenForm a)) = j * windowMass η :=
  matrixEqMul_41 h hG ha eqvSubmodule submoduleInProof_68 (IsGoodRule.matrixGtIndicatorBase h hG (Nat.le_succ j)).2.2.2.2.1

theorem matrixEqMul_8 {a : VectorModPow p j} (ha : reduceModP a ≠ 0) :
    ∀ᶠ n in atTop, conePairing (coordBoxSum G n) (G.up (j + 1) (evenForm a)) = j * windowMass η := by
  filter_upwards [Filter.eventually_ge_atTop (a.support.sup id + 1)] with n hn
  rw [← onePointEqRangeRenaming h hG (d := n)]
  exact matrixEqMul_3 h hG bot_le ha fun l hl =>
    Finset.mem_range.2 (by have := Finset.le_sup (f := id) hl; simp at this; omega)

theorem matrixEqMul_4 (n : ℕ) : conePairing (coordBoxSum G n) (coordBoxSum G n) = n * (j * windowMass η) := by
  have := (matrixEqFinrank h hG (BsImpl := ⊥) (finrankZModSubmodule := ⊥) (d := n) bot_le bot_le).1
  rwa [onePointEqRangeRenaming h hG, inf_idem, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem rangeRenamingEqMul {BsImpl : Submodule (ZMod p) (FpSpace p)} {n : ℕ} (hB : BsImpl ≤ coordSubspace p n) :
    conePairing (coordBoxSum G n) (subspaceFiltration G BsImpl n) = n * (j * windowMass η) := by
  have := (matrixEqFinrank h hG (BsImpl := ⊥) (finrankZModSubmodule := BsImpl) bot_le hB).1
  rwa [onePointEqRangeRenaming h hG, bot_inf_eq, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem onePointEqLog {d : FpSpace p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ coordSubspace p n) :
    radius (subspaceFiltration G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * windowMass η) + Real.log p := by
  have e := (matrixEqFinrank h hG hB hB).1
  rw [inf_idem, finrank_span_singleton hd, Nat.cast_one, one_mul] at e
  rw [← e, matrixEqPow]

theorem rangeRenamingOnePoint_2 (d : FpSpace p) : UnifSqIntegrableDiff (coordBoxSum G) (subspaceFiltration G (Submodule.span (ZMod p) {d})) := by
  refine rangeRenamingOnePoint h hG (d₀ := d.support.sup id + 1)
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((Finsupp.mem_supported _ _).2 fun l hl => ?_))
  simpa [Nat.lt_succ_iff] using Finset.le_sup (f := id) hl

end IsDenseAtTopTheory

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
