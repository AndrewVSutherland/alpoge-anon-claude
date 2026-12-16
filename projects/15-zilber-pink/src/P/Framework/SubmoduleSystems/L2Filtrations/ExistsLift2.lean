module
public import P.Framework.SubmoduleSystems.L2Filtrations.AlgebraMapIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.IsGLBPairIsLUBPair
public import P.Framework.SubmoduleSystems.L2Filtrations.SupLeIndEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.OnePointHzTheory
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

theorem smulIdentity_9 (c : TopIntSmulSubData M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [smulIdentity_3, smulIdentity_3, smulIdentity_3, smul_smul, Nat.cast_mul]
theorem smulIdentity_5 (c : TopIntSmulSubData M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [smulIdentity_2, smulIdentity_2, smulIdentity_2, smul_smul, Nat.cast_mul]

def subInProof_82 (Λ : Frobenius K) (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (𝔟 : SaturatedFamily M) : M.Sub Unit :=
  𝔟.subInProof_12 (toZeroMatrix (Λ.down f s)) c

theorem hzEq {f : ℕ} {s : OnePoint K} {c c' : TopIntSmulSubData M} (𝔟 : SaturatedFamily M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    subInProof_82 Λ f s c' 𝔟 = subInProof_82 Λ f s c 𝔟 := oneSmulHzEq (matrixNeZero_3 _) 𝔟 hz hz'

theorem smulIdentity_15 (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (𝔟 : SaturatedFamily M) :
    subInProof_82 Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = subInProof_82 Λ f s c 𝔟 := hzEq 𝔟 (by simp [smulIdentity_3]) (by simp [smulIdentity_2])

theorem smulIdentity_17 (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (𝔟 : SaturatedFamily M) :
    subInProof_82 Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = subInProof_82 Λ f s c 𝔟 := by
  unfold subInProof_82
  rw [SaturatedFamily.pullIdentity_4, Frobenius.addIdentity_84]

private theorem valEqEq (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (𝔟 : SaturatedFamily M) : val (subInProof_82 Λ f s c 𝔟) = 𝔟.rank :=
  (FiniteMassSubmoduleSystem.subCardEq _).trans (SaturatedFamily.swapIdentityEq (matrixNeZero_3 _) 𝔟 c)

variable [Infinite K]

private theorem relBound_68 (f : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) {𝔟 limInProof_3 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    RealValuedLattice.rel (subInProof_82 Λ f s c 𝔟) (subInProof_82 Λ f s c limInProof_3) ≤ RealValuedLattice.rel (submonoidEnd_2.gen Λ f 𝔟 h) (submonoidEnd_2.gen Λ f limInProof_3 h') := by
  have hvImpl := RealValuedLattice.strictMonotoneLe (le_inf (SaturatedFamily.iSupMonoInfLeInfRightLe c (SaturatedFamily.iffIffConst.2 fun _ => inf_le_left))
    (SaturatedFamily.iSupMonoInfLeInfRightLe c (SaturatedFamily.iffIffConst.2 fun _ => inf_le_right)) :
    subInProof_82 Λ f s c (𝔟.degreeOfLeN limInProof_3) ≤ subInProof_82 Λ f s c 𝔟 ⊓ subInProof_82 Λ f s c limInProof_3)
  rw [valEqEq] at hvImpl
  rw [RealValuedLattice.rel, RealValuedLattice.rel, ← submonoidEnd_2.genIdentity_2, submonoidEnd_2.genIdentity_7, submonoidEnd_2.genIdentity_7, valEqEq]
  linarith

theorem exists_liftImpl (f k : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : ∃ limInProof_3 h', submonoidEnd_2.gen Λ (f + k) limInProof_3 h' = submonoidEnd_2.gen Λ f 𝔟 h ∧
    ∀ s c, subInProof_82 Λ (f + k) s (c.smul (Λ.q ^ k)) limInProof_3 = subInProof_82 Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => smulIdentity_15 f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨limInProof_3, h', hg, ht⟩ := ih
    refine ⟨limInProof_3.pull Λ, (limInProof_3.pullIdentity_2 Λ).2.1.2 h', (submonoidEnd_2.subfieldEqAlgebraMap (f + k) h').trans hg, fun s c => ?_⟩
    refine ((hzEq _ ?_ ?_).trans (smulIdentity_17 (f + k) s (c.smul (Λ.q ^ k)) limInProof_3)).trans (ht s c) <;>
      simp only [smulIdentity_9, smulIdentity_5, pow_succ']

private theorem submonoidEndIdentity_22 (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) {i m : ℕ} (hm : i ≤ m) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    ∃ 𝔞 ha, submonoidEnd_2.gen Λ (j + m) 𝔞 ha = submonoidEnd_2.gen Λ (j + i) 𝔟 h ∧
      subInProof_82 Λ (j + m) s (c.smul (Λ.q ^ m)) 𝔞 = subInProof_82 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨𝔞, ha, hg, ht⟩ := exists_liftImpl (Λ := Λ) (j + i) k 𝔟 h
  refine ⟨𝔞, ha, by rw [← Nat.add_assoc]; exact hg, ?_⟩
  rw [← ht s (c.smul (Λ.q ^ i)), ← Nat.add_assoc]
  exact hzEq _ (by rw [smulIdentity_9, ← pow_add, Nat.add_comm k i])
    (by rw [smulIdentity_5, ← pow_add, Nat.add_comm k i])

def aevalEqZero_3 (Λ : Frobenius K) (M : FiniteMassSubmoduleSystem.{0} K) (j : ℕ) : Set (submonoidEnd_2 Λ M) := {x | ∃ i 𝔟 h, x = submonoidEnd_2.gen Λ (j + i) 𝔟 h}

theorem xMembership_9 (j : ℕ) (x : submonoidEnd_2 Λ M) : x ∈ RealValuedLattice.isAlgClosedIsLocalRing (aevalEqZero_3 Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, hn⟩ := x.2 (ε / 2) (half_pos hε)
  obtain ⟨limInProof_3, h', he, -⟩ := exists_liftImpl (Λ := Λ) f j 𝔟 h
  have isOpenMemTarget : RealValuedLattice.rankDistance x (submonoidEnd_2.gen Λ f 𝔟 h) ≤ ε / 2 := (submonoidEnd_2.iffSubBoundMonotone _ _ _).2 hn
  refine ⟨_, ⟨f, limInProof_3, h', rfl⟩, ?_⟩
  rw [Nat.add_comm, he]
  linarith

structure OnePointSubmonoidEndSubGenData (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) (F : submonoidEnd_2 Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (submonoidEnd_2.gen Λ (j + i) 𝔟 h) = subInProof_82 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem existsSubmonoidEndSub (j : ℕ) (s : OnePoint K) (c : TopIntSmulSubData M) : ∃ F : submonoidEnd_2 Λ M →o M.Sub Unit, OnePointSubmonoidEndSubGenData j s c F := by
  let P : submonoidEnd_2 Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = submonoidEnd_2.gen Λ (j + i) 𝔟 h ∧ S = subInProof_82 Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have short : ∀ {a a' b b'}, P a a' → P b b' → RealValuedLattice.rel a' b' ≤ RealValuedLattice.rel a b := by
    rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨i', limInProof_3, h', rfl, rfl⟩
    obtain ⟨𝔞, ha, ga, ta⟩ := submonoidEndIdentity_22 (Λ := Λ) j s c (le_max_left i i') 𝔟 h
    obtain ⟨hHaSingleIdentity, ha', placeMaxMembership, hLamEqHa⟩ := submonoidEndIdentity_22 (Λ := Λ) j s c (le_max_right i i') limInProof_3 h'
    rw [← ga, ← placeMaxMembership, ← ta, ← hLamEqHa]
    exact relBound_68 _ _ _ ha ha'
  have dense : ∀ a, a ∈ RealValuedLattice.isAlgClosedIsLocalRing {b | ∃ b', P b b'} := fun a ε hε => by
    obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := xMembership_9 j a ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, hb⟩
  have val_eq : ∀ {a a'}, P a a' → val a' = val a := by
    rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [valEqEq, submonoidEnd_2.genIdentity_7]
  obtain ⟨F, hP, hvImpl⟩ := RealValuedLattice.existsShortDense short dense val_eq
  exact ⟨F, ⟨hvImpl, fun i 𝔟 h => hP _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩⟩

theorem xMembershipSubBoundEq (j : ℕ) {L : Type*} [CompleteRankLattice L] {F G : submonoidEnd_2 Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (zMod_25 : ∀ x, val (F x) = val x) (genInProof_25 : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (submonoidEnd_2.gen Λ (j + i) 𝔟 h) = G (submonoidEnd_2.gen Λ (j + i) 𝔟 h)) (x : submonoidEnd_2 Λ M) : F x = G x := by
  refine RealValuedLattice.leAntisymmLeOfForallPosLeAddEq (xMembership_9 j) (f := F) (g := G)
    (RealValuedLattice.subLeSubLeMapSupLe hF fun a b _ => by rw [zMod_25, zMod_25])
    (RealValuedLattice.subLeSubLeMapSupLe hG fun a b _ => by rw [genInProof_25, genInProof_25]) ?_ x
  rintro _ ⟨i, 𝔟, h', rfl⟩
  exact h i 𝔟 h'

theorem genIdentity_6 (f : ℕ) (S : M.Sub Unit) : submonoidEnd_2.coeffEqSupport Λ S = submonoidEnd_2.gen Λ f (SaturatedFamily.const S) (SaturatedFamily.constEqZero S).1 :=
  submonoidEnd_2.ext fun _ => (SaturatedFamily.constEqS S _).symm

namespace OnePointSubmonoidEndSubGenData
variable {j : ℕ} {s : OnePoint K} {c : TopIntSmulSubData M} {F : submonoidEnd_2 Λ M →o M.Sub Unit} (hF : OnePointSubmonoidEndSubGenData j s c F)
include hF

theorem rankBound (x y : submonoidEnd_2 Λ M) : RealValuedLattice.rankDistance (F x) (F y) ≤ RealValuedLattice.rankDistance x y :=
  RealValuedLattice.subLeSubLeMapSupLe F.monotone (fun a b _ => by rw [hF.val, hF.val]) x y

theorem top : F ⊤ = ⊤ := CompleteRankLattice.aEqTop (by rw [hF.val, FiniteMassSubmoduleSystem.matrixEqRange, ← submonoidEnd_2.matrixEqRange (Λ := Λ)]; rfl)
theorem numberFieldEqOne : F ⊥ = ⊥ := CompleteRankLattice.aEqBot ((hF.val ⊥).trans_le (CompleteRankLattice.val_bot (L := submonoidEnd_2 Λ M)).le)

theorem submonoidEndIdentity_9 (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : F (submonoidEnd_2.gen Λ j 𝔟 h) = subInProof_82 Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (smulIdentity_15 j s c 𝔟)

theorem coeffEqSupport (S : M.Sub Unit) : F (submonoidEnd_2.coeffEqSupport Λ S) = c.subInProof_27 Unit S := by
  rw [genIdentity_6 j S, hF.submonoidEndIdentity_9]
  exact SaturatedFamily.constIdentity_5 (matrixNeZero_3 _) c S

theorem smulIdentity_7 (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).subInProof_27 Unit S = c.subInProof_27 Unit S := by
  have e := hF.gen i (SaturatedFamily.const S) (SaturatedFamily.constEqZero S).1
  rw [← genIdentity_6, hF.coeffEqSupport] at e
  exact (SaturatedFamily.constIdentity_5 (matrixNeZero_3 _) _ S).symm.trans e.symm

theorem aBound_4 {A : M.Sub Unit} (hA : L2Filtration.PairingsCancelAt c.z c.z' A) {x : submonoidEnd_2 Λ M} (hx : x ≤ submonoidEnd_2.coeffEqSupport Λ A) : F x ≤ A :=
  (F.monotone hx).trans (by rw [hF.coeffEqSupport, c.sIdentity_8 hA])
end OnePointSubmonoidEndSubGenData

end BinaryForms.OnePointHzTheory
end ArithmeticProofFramework
