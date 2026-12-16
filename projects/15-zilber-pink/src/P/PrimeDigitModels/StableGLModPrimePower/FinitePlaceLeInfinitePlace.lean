module

public import P.PrimeDigitModels.StableGLModPrimePower.SeqCone
public import P.PrimeDigitModels.StableGLModPrimePower.LabDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime]

section WeightedProjectiveModel
theorem linearIndependentZMod_7 {d d' : FpSpace p} {φ : FpDual p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have e' := congrArg φ e
  simp [h, h'] at e'
  subst e'
  simp_all
theorem finsuppLapply_2 (a : ℕ) : IsNonzeroFinitelySupported p (Finsupp.lapply a) := IsDenseAtTopTheory.finsuppLapply_2 a
variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ)
  (hγ' : IsBoundedWeight p γ') {d d' : FpSpace p} {φ φ' : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hφ' : IsNonzeroFinitelySupported p φ')
include hγ hγ' hφ hφ'
theorem zMod_8 (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.SuccCondition k)
    (hk' : B.SuccCondition k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by rw [e, map_zero])
  have o := B.topInProof hγ' hφ' h₂
  have K := (coneSmul B.matrixEqRange o).cone
  have instFintypeInProof : L2Filtration.PairingsCancelOnSteps (B.F γ' d') (B.H γ' φ') (B.F γ d) := (o.sEqStep _).2 (by
    rw [B.matrixEqZero_7 hγ hγ' (linearIndependentZMod_7 hd h₃ h₂), B.matrixEqZero_13 hγ hγ' hφ' hd h₃, add_zero])
  have kkImpl := (hk.coneAckMembershipNe hγ').2.2 d' φ' hφ' h₂
  have hHkIdentity_2 := (hk'.coneAckMembershipNe hγ').2.2 d' φ' hφ' h₂
  rw [← o.elimShiftEq (K.box _ kkImpl _ instFintypeInProof) hHkIdentity_2, boxMidIdentityEq (k ⊞₂ _) k', ← (B.topInProof hγ hφ h₁).elimShiftEq
    ((hk'.coneAckMembershipNe hγ).2.2 d φ hφ h₁) ((hk.coneAckMembershipNe hγ).2.2 d φ hφ h₁), boxMidIdentityEq k' k,
    o.elimShiftEq (K.box _ kkImpl _ hHkIdentity_2) instFintypeInProof]
theorem integralLeMatrix (hδ : IsBoundedWeight p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0)
    (h₃ : φ' d = 0) (h₄ : φ' d' = 1) :
    ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ conePairing (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have ha := hγ.intermediateFieldGt hδ.1
  have hb := hγ'.intermediateFieldGt hδ.1
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have li := linearIndependentZMod_7 hd h₃ (show φ' d' ≠ 0 by simp [h₄])
  have carrierInProof_22 := linearIndependentZMod_7 (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : ∀ α, IsNonzeroFinitelySupported p (![φ, φ' - φ] α) := fun α => by
    fin_cases α
    · exact hφ
    · refine ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d', ?_⟩
      filter_upwards [hφ.2, hφ'.2] with n e e'
      simp [e, e']
  obtain ⟨𝒦, flat, mem, -⟩ := B.flatIdentity ![d + d', d'] ![φ, φ' - φ] hψ fun α β => by
    fin_cases α <;> fin_cases β <;> simp [h₁, h₂, h₃, h₄]
  have m₀ : ∀ ε, IsBoundedWeight p ε → B.F ε (d + d') ∈ 𝒦 := fun ε hε => (mem ε 0 hε).1
  have m₁ : ∀ ε, IsBoundedWeight p ε → B.F ε d' ∈ 𝒦 := fun ε hε => (mem ε 1 hε).1
  have s : ∀ ε, δ ≤ ε → ε = δ + (ε - δ) := fun ε le => (add_tsub_cancel_of_le le).symm
  rw [s γ le, s γ' le']
  rw [B.addIdentity_13 hδ ha (show d' ≠ 0 from li.ne_zero 1),
    B.addIdentity_13 hδ hb (show d + d' ≠ 0 from carrierInProof_22.ne_zero 1),
    IsDenseEqvTheory_2.elimBoxEq_2 flat (m₁ δ hδ) (m₁ _ ha) (m₀ δ hδ) (m₀ _ hb), boxMidIdentityEq (B.F δ d'),
    B.addIdentity_9 hδ li]
  refine le_trans ?_ ((add_le_add (matrixBound _ _ _) (matrixBound _ _ _)).trans (matrixBound _ _ _))
  rw [B.matrixEqIntegral hδ hδ hd, B.matrixEqZero_7 hδ hδ li, B.matrixEqZero_7 hδ ha li, B.matrixEqZero_7 hδ hb carrierInProof_22]
  simp
end WeightedProjectiveModel

variable {W : ResidueGaussianGeometry p} {j : ℕ}
theorem zModEqFinsupp (m : ℕ) : reduceModP (basisVec m : VectorModPow p j) = Finsupp.single m 1 := IsDenseAtTopTheory.zModEqFinsupp m
theorem zModIdentity_4 (a b : VectorModPow p j) : reduceModP (a + b) = reduceModP a + reduceModP b := IsDenseAtTopTheory.zModIdentity_4 a b
theorem zModNeZero_2 (m : ℕ) : reduceModP (basisVec m : VectorModPow p j) ≠ 0 := ConjMetricSpaceTheory.zModNeZero_2 m
theorem submoduleZModGt_5 : SubmoduleSubmoduleIndepCondition fun m => evenForm (basisVec m : VectorModPow p j) := fun _ _ _ i => submoduleZModGt 1 i
theorem finrankIdentityIdentity_13 {m : ℕ} (hm : m ≠ 0) :
    ∃ g : stableGLModPow p j, column g 0 = basisVec 0 + basisVec m ∧ column g m = basisVec m := by
  have e : (fun i => reduceModP (![basisVec 0 + basisVec m, basisVec m] i : VectorModPow p j)) =
      ![Finsupp.single 0 1 + Finsupp.single m 1, Finsupp.single m 1] := by
    funext i
    fin_cases i <;> simp [zModIdentity_4, zModEqFinsupp]
  obtain ⟨g, hg⟩ := derivationIdentity ![basisVec 0 + basisVec m, basisVec m]
    (e ▸ linearIndependentZMod_7 (φ := Finsupp.lapply m - Finsupp.lapply 0)
      (fun h => by simpa [hm, hm.symm] using DFunLike.congr_fun h 0) (by simp [hm, hm.symm])
      (by simp [hm, hm.symm]))
    ⟨![0, m], fun a b e => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  exact ⟨g, hg 0, hg 1⟩
private theorem submoduleIdentity_146 (g : stableGLModPow p j) {m : ℕ} (g₀ : column g 0 = basisVec 0 + basisVec m) (idealIdentity : column g m = basisVec m) :
    Submodule.span (ZMod (p ^ (j + 1))) (column g '' ({0, m} : Finset ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (column 1 '' ({0, m} : Finset ℕ)) := by
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton, g₀,
    idealIdentity, IsDenseAtTopTheory.finrankLeTotalDegree]
  refine Submodule.span_eq_span ?_ ?_ <;> rintro v (rfl | rfl) <;>
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 1, by simp⟩, ⟨0, 1, by simp⟩, ⟨1, -1, by simp⟩, ⟨0, 1, by simp⟩]
theorem finsuppEqSubmoduleZMod (g : stableGLModPow p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    AddSubmonoidIsFormCondition W evenEmbedding g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • entropyFiltration W (evenForm (column g a)) ⊞₂ t • entropyFiltration W (evenForm (column g b)) := by
  rw [AddSubmonoidIsFormCondition, ConjMetricSpaceTheory.spanIdentity_34 hab, (submoduleZModFinrankIdentity_2 g a).top, (submoduleZModFinrankIdentity_2 g b).top]
  · simp [ConjMetricSpaceTheory.subMembershipIdentity_7, Finsupp.single_apply, hab, hab.symm]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (ConjMetricSpaceTheory.subMembershipIdentity_7 _ _ 0).trans (RadialMetricAction.valueEqZero_3 _)
private theorem latticeIdentity_2 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {w a b : M.F} {c ϱ : ℝ≥0}
    (le : c ≤ ϱ) (e : c • w ⊞₂ c • a = c • w ⊞₂ c • b) : ϱ • w ⊞₂ c • a = ϱ • w ⊞₂ c • b := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le le
  have k : ∀ v, (c + δ) • w ⊞₂ c • v = (c • w ⊞₂ c • v) ⊞₂ δ • w := fun v => by
    rw [boxMidIdentityEq ((c + δ) • w), ← ResidueGeometry.addIdentity_28, boxMidIdentityEq (c • v)]
  rw [k, k, e]
variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j} {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l)
  (hG : IsGoodRule D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : PrimePowerFiltrationRule W (j + 1)} (hx : O.Lift ϱ β x)
  {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem zModGt_34 (c : ℝ≥0) : Eqv fun E : MixedSampleSpace → ZMod (p ^ (j + 1)) => c • entropyFiltration W E :=
  eqvSubmodule.smul c
include h hG
theorem finsuppGeSubmoduleZMod_2 (g : stableGLModPow p j) (i : ℕ) (c : ℝ≥0) :
    AtTopMatrixCondition G g (Finsupp.single i c) (c • entropyFiltration W (evenForm (column g i))) :=
  ((LiftingModel.finsuppGeSubmoduleZMod_2 h hG g i).smul h hG c).congr h hG (congrArg _ (by simp))
include hx hm
theorem finsuppSingle_13 (hc : c ≠ 0) (le : c ≤ ϱ) :
    AtTopMatrixCondition G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ))
      (submoduleEqv c x (evenForm (basisVec 0)) (evenForm (basisVec m))) := by
  obtain ⟨g, g₀, idealIdentity⟩ := finrankIdentityIdentity_13 (p := p) (j := j) hm
  have hu := (hx.finsuppSingle_2 h hG g m).box h hG (finsuppGeSubmoduleZMod_2 h hG g 0 c)
  rw [idealIdentity, g₀, show evenForm (basisVec 0 + basisVec m : VectorModPow p j) = _ from formEqSym evenEmbedding _ _] at hu
  refine hu.congr h hG ?_
  have hb : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single m (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, m} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    by_cases h₀ : i = 0 <;> by_cases h₁ : i = m <;> simp_all [Finsupp.single_apply, eq_comm]
  have hLamBound_3 : ϱ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hc) le).ne'
  have key := onesFinsuppEq h hG g 1 _ _ (submoduleIdentity_146 g g₀ idealIdentity) c _ _ hb hb
  rw [finsuppEqSubmoduleZMod g (Ne.symm hm) hc hc, finsuppEqSubmoduleZMod 1 (Ne.symm hm) hc hc, g₀, idealIdentity, IsDenseAtTopTheory.finrankLeTotalDegree,
    IsDenseAtTopTheory.finrankLeTotalDegree] at key
  rw [finsuppEqSubmoduleZMod g hm hLamBound_3 hc, finsuppEqSubmoduleZMod 1 hm hLamBound_3 hc, g₀, idealIdentity, IsDenseAtTopTheory.finrankLeTotalDegree, IsDenseAtTopTheory.finrankLeTotalDegree]
  exact latticeIdentity_2 le ((boxMidIdentityEq _ _).trans (key.trans (boxMidIdentityEq _ _)))
theorem submoduleZModEqFinsupp (le : c ≤ ϱ) : O.embed (submoduleEqv c x (evenForm (basisVec 0)) (evenForm (basisVec m))) =
    ((ϱ • O.G' (basisVec m) ⊞₂ c • O.G' (basisVec 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.embed (c • offWindowHighDigits D η l j (evenForm (basisVec 0 + basisVec m))) := by
  obtain ⟨g, g₀, idealIdentity⟩ := finrankIdentityIdentity_13 (p := p) (j := j) hm
  have b₀ : reduceModP (column g 0) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [g₀, zModIdentity_4, zModEqFinsupp, zModEqFinsupp]
  rw [← g₀, show submoduleEqv c x (evenForm (basisVec 0)) (evenForm (basisVec m)) = x (evenForm (basisVec m)) ⊞₂ c • entropyFiltration W (evenForm (column g 0)) by
    rw [submoduleEqv, g₀, show evenForm (basisVec 0 + basisVec m : VectorModPow p j) = _ from formEqSym evenEmbedding _ _]]
  have hp := (show SubmoduleSubmoduleIndepCondition fun l => evenForm (column g l) from fun _ _ _ i => submoduleZModGt g i).evalEqZero
    (a := 0) (b := m) hm.symm
  simp only [idealIdentity] at hp
  have hUMemZ : IsUniformLocal (evenForm (column g 0)) := submoduleSubmoduleHA hp
  have n₀ := IsDenseAtTopTheory.zModNeZero g 0
  have fix := (submoduleMatrixIsClosed (X := W.M.F) (evenForm (column g 0))).1
  have subtypeRange := hx.finsuppSingle_2 h hG g m
  have i₁ := LiftingModel.finsuppGeSubmoduleZMod h hG g m
  rw [idealIdentity] at subtypeRange i₁
  have fractionRingMvPolynomial_13 : AtTopMatrixCondition G g (Finsupp.single 0 (c : ℝ)) (c • lowDigitExtension G (evenForm (column g 0))) :=
    (((O.liftInProof_5 h hG).finsuppSingle_2 h hG g 0).smul h hG c).congr h hG (congrArg _ (by simp))
  have A := (distIdentity_2 (indepInProof_6 hp) (((hG.eqvReflInd h).isCentered _ hUMemZ).smul c)
    (((hG.subalgebraMatrixMatrix h).isCentered _ hUMemZ).smul c)
    (by rw [← boxIdentity, hG.indIndepEq h hUMemZ]; exact (matrixCondition hUMemZ.1).smul c)
    (fix.smul c _ ((hG.eqvReflInd h).eqv.aevalEqU hUMemZ)) (fix.smul c _ ((hG.subalgebraMatrixMatrix h).eqv.aevalEqU hUMemZ))
    (hx.isCenteredEquivariant.eqv.aevalEqU (submoduleHASubmodule hp)) (submoduleMatrixIsClosed (X := W.M.F) _).1.zero).2.2
  rw [boxEqTop, boxEqTop, ← boxIdentity, hG.indIndepEq h hUMemZ, boxMidIdentityEq (c • lowDigitExtension G (evenForm (column g 0))),
    boxMidIdentityEq (c • entropyFiltration W (evenForm (column g 0)))] at A
  have hV := leSuccSubgroupZModEq h hG g 1 {0, m} {0, m} (submoduleIdentity_146 g g₀ idealIdentity)
  simp only [columnBoxSum, IsDenseEqvTheory_2.spanIdentity_14 (Ne.symm hm), idealIdentity, IsDenseAtTopTheory.finrankLeTotalDegree] at hV
  have hSubtypeRangeIdentity := (O.huMatrixEq_2 h hG subtypeRange.zModIff fractionRingMvPolynomial_13.zModIff).trans (by
    rw [hx.submoduleZModEqZMod h hG (zModNeZero_2 m), zModEqFinsupp,
      ((O.liftInProof_5 h hG).smul h hG c).submoduleZModEqZMod h hG n₀, mul_one,
      show c • (1 : ℝ → ℝ≥0) = fun _ => c from funext fun _ => by simp, b₀])
  have cone := O.Z.succCondition.cone
  refine (congrArg O.embed A.symm).trans ((O.T.distIdentity_27 ?_).2.trans ?_)
  · filter_upwards [subtypeRange.box h hG (finsuppGeSubmoduleZMod_2 h hG g 0 c), subtypeRange.box h hG fractionRingMvPolynomial_13, IsDenseAtTopTheory.matrixEqZero_39 h hG g 0]
      with n e₁ e₂ e₃
    rw [A, e₁.2, ← e₂.2, matrixIdentity_2, e₃, mul_zero, add_zero]
  show O.embed _ ⊞₂ O.embed _ = _
  exact congrArg (· ⊞₂ _) (hSubtypeRangeIdentity.trans ((zMod_8 O.Z hx.isBoundedWeight (IsBoundedWeight.const c) (finsuppLapply_2 m)
    (finsuppLapply_2 0) (d := Finsupp.single m 1) (d' := Finsupp.single 0 1 + Finsupp.single m 1)
    (by simp) (by simp [hm]) (by simp [hm]) (cone.smul ϱ _ (O.succCondition_2 h hG (zModNeZero_2 m)))
    (cone.smul c _ (O.succCondition_2 h hG n₀))).trans (congrArg (· ⊞₂ _)
    (latticeIdentity_2 (w := O.G' (basisVec m)) (a := O.G' (column g 0)) (b := O.G' (basisVec 0))
      le ((boxIdentity c _ _).symm.trans ((congrArg (c • ·)
      ((O.huMatrixEq_2 h hG i₁.zModIff (LiftingModel.finsuppGeSubmoduleZMod h hG g 0).zModIff).symm.trans ((congrArg O.embed
        ((boxMidIdentityEq _ _).trans (hV.trans (boxMidIdentityEq _ _)))).trans
        (O.huMatrixEq_2 h hG (LiftingModel.finsuppGeSubmoduleZMod h hG 1 m).zModIff (LiftingModel.finsuppGeSubmoduleZMod h hG 1 0).zModIff)))).trans
      (boxIdentity c _ _)))))))
omit hx hm in
theorem powEqMul_14 (m : ℕ) : radius (O.G' (basisVec m)) ^ 2 = j * windowMass η := by
  rw [← matrixEqPow]
  exact O.matrixEqMul_17 h hG 1 m
theorem finitePlaceLeInfinitePlace (le : c ≤ ϱ) :
    c * c * (j * windowMass η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
      conePairing (O.embed (submoduleEqv c x (evenForm (basisVec 0)) (evenForm (basisVec m))))
        (c • O.G' (basisVec 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ := (IsBoundedWeight.const (p := p) c).min hx.isBoundedWeight.1
  have subringMembership_2 := (submoduleZModGt_5 (p := p) (j := j)).evalEqZero hm.symm
  have hBallMembership : IsUniformLocal (ResidueGeometry.pairVariables (evenForm (basisVec 0 : VectorModPow p j)) (evenForm (basisVec 0 + basisVec m : VectorModPow p j))) := by
    rw [show evenForm (basisVec 0 + basisVec m : VectorModPow p j) = _ from formEqSym evenEmbedding _ _]
    exact addGt_2 subringMembership_2
  have realInProof_41 := (O.liftInProof_2 h hG).isCenteredEquivariant
  have subalgebraMatrixGt := (submoduleMatrixIsClosed (X := W.M.F) _).1.smul c _ ((hG.subalgebraMatrixMatrix h).eqv.aevalEqU (submoduleHASubmodule hBallMembership))
  have k₀ := O.succCondition_2 h hG (zModNeZero_2 0)
  have cone := O.Z.succCondition.cone
  have gVImpl := matrixBound (O.G' (basisVec 0)) (ϱ • O.G' (basisVec m)) (c • O.G' (basisVec 0))
  rw [matrixIdentity_2, matrixIdentity_2, matrixEqPow, powEqMul_14 h hG] at gVImpl
  have dualNumberModel_2 := matrixBound (O.G' (basisVec 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [(k₀.coneAckMembershipNe hx.isBoundedWeight).1 _ (by simp), (k₀.coneAckMembershipNe (IsBoundedWeight.const c)).1 _ fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0] at dualNumberModel_2
  have subalgebraEqTop := mul_nonneg ϱ.coe_nonneg ((matrixEqZero_3 (indepInProof_6 subringMembership_2) (realInProof_41.isCentered _ (submoduleSubmoduleHA subringMembership_2))
    (realInProof_41.eqv.aevalEqU (submoduleSubmoduleHA subringMembership_2)) (realInProof_41.eqv.aevalEqU (submoduleHASubmodule subringMembership_2))).ge.trans (O.matrixBound_8 _ _))
  have maxInProof_7 := (matrixEqZero_3 (indepInProof_6 hBallMembership) (realInProof_41.isCentered _ (submoduleSubmoduleHA hBallMembership)) (realInProof_41.eqv.aevalEqU (submoduleSubmoduleHA hBallMembership))
    subalgebraMatrixGt).ge.trans (O.matrixBound_8 _ _)
  have hVMembership := ((cone.box _ (cone.smul ϱ _ (O.succCondition_2 h hG (zModNeZero_2 m))) _
    (cone.smul c _ k₀)).coneAckMembershipNe hδ).1 (Finsupp.single 0 1) (by simp)
  rw [matrixIdentity] at hVMembership
  have subringInProof_80 := integralLeMatrix O.Z hx.isBoundedWeight (IsBoundedWeight.const c) (finsuppLapply_2 0) (finsuppLapply_2 m) hδ
    inf_le_right inf_le_left (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp)
    (by simp [hm.symm]) (by simp [hm]) (by simp)
  have matrixInProof_49 := O.aIdentity h hG hδ (subalgebraMatrixGt.mono (Z' := submoduleSize (coordIndices _ evenEmbedding _)) fun _ _ e =>
    dependsOnRangeImage evenEmbedding (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩)
    (by simp : (Finsupp.single 0 1 : FpSpace p) ≠ 0)
  rw [submoduleZModEqFinsupp h hG hx hm le]
  refine le_trans ?_ (matrixBound _ _ _)
  rw [matrixIdentity_2, matrixIdentity _ (O.G' _), matrixIdentity _ (O.Z.F _ _), mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ c.2) ?_ <;>
    refine le_trans ?_ ((add_le_add (matrixBound _ _ _) le_rfl).trans (matrixBound _ _ _)) <;> linarith
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
