import P.ResidueGeometry.ModuleRealizations.PrimeNeZeroCondition
import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition5
import P.ResidueGeometry.ModuleRealizations.PrimeSubfieldCondition

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace PrimeNeZeroCondition_4
open ResidueGeometry IioEqRangeMapValEmbeddingUnivTheory SupportSingleSubsetIsDenseTheory

variable {p m : ℕ}

theorem subgroupZModEqLow (l : ℕ) : (hyp (1 : stableGLModPow p m) l ⊓ low p m (l + 1) : subringInProof_5 p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, SupportedIUnionMemFrangeTheory.subgroupZModIff_2, low, Finsupp.mem_supported',
      Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem submoduleSubfieldMemSubring_2 {l k : ℕ} (hk : l + 1 ≤ k) : (basisVec k : VectorModPow p m) ∈ hyp (1 : stableGLModPow p m) l := by
  rw [SupportedIUnionMemFrangeTheory.subgroupZModIff_2]
  simp [Finsupp.single_apply]
  omega

end PrimeNeZeroCondition_4

open ResidueGeometry IioEqRangeMapValEmbeddingUnivTheory SupportSingleSubsetIsDenseTheory PrimeNeZeroCondition_4 in
theorem lamSubmoduleSubfield : PrimeNeZeroCondition_4 := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := isHomogeneousIdentity ι (basisVec l : VectorModPow p m)
  set I₀ := coordIndices (p ^ (m + 1)) ι l
  set B := boxSum (Finset.range l) fun k => S.co (gam U) lam (m + 1) (isHomogeneousIdentity ι (basisVec k : VectorModPow p m))
  have hConeLamIdentity := coneLam S ok.pf (submoduleZModSubmoduleSubfield (ι := ι) (m := m) l) lam
  have hSubmoduleMatrixEqSmul : DependsOn E ({elimBind p m ι l} : Finset MixedAlphabetIndex) :=
      dependsOnSubmoduleSubfield (Finset.mem_singleton_self _)
  have addBound_13 := matrixConditionSpan_2 (fun k => coneLam S ok.pf (submoduleZModSubmoduleSubfield (ι := ι) (m := m) k) lam) l
  have hValuationSubringEqRangeStep := submoduleMatrixSubmoduleSize (ι := ι) S ok.pf (le_refl (low p m l))
  have union : coordIndices (p ^ (m + 1)) ι (l + 1) = {elimBind p m ι l} ∪ I₀ := by
    rw [rangeImageIdentity, Finset.union_comm]
    simp [imageInjective]
    rfl
  have disjointSpan : Disjoint ({elimBind p m ι l} : Finset MixedAlphabetIndex) I₀ := by
    simpa [imageInjective] using (disjointRangeImage (ι := ι) (p ^ (m + 1)) l).symm
  have hUnionEqCoeSubset : I₀ ⊆ coordIndices (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have hInfLeRightIdentity := (hValuationSubringEqRangeStep.renamingZIdentity (dependsOnSubmoduleSize _)).mono hUnionEqCoeSubset
  have hAddBoundIdentity_2 := (addBound_13.2.renamingZIdentity (dependsOnSubmoduleSize _)).mono hUnionEqCoeSubset
  have hLtSuccSelfIdentity := (submoduleMatrixSubmoduleSize_2 (Nat.lt_succ_self l) hConeLamIdentity.2).renamingZIdentity (dependsOnSubmoduleSize _)
  have hSubmoduleMatrixIdentity_8 := (submoduleMatrix_3 (W := W) ⟨_, dependsOnSubmoduleSize I₀⟩).renamingZIdentity (dependsOnSubmoduleSize I₀) |>.mono hUnionEqCoeSubset
  have swap := (distIdentity_2 (indepSubmoduleSubfield (ι := ι) (m := m) l) matrixCondition_3 hConeLamIdentity.1
      (by rw [xIdentity]; exact hConeLamIdentity.1)
    ((submoduleMatrixIsClosed _).1.zero) hConeLamIdentity.2 hValuationSubringEqRangeStep addBound_13.2).2.2
  rw [xIdentity, xIdentity] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) l) =
      S.co (gam U) lam (m + 1) E ⊞₂ lam • negCoordinateFiltration W {elimBind p m ι l} := by
    rw [S.lamEqWittVector_2 ok (d := l + 1) fun k hk => submoduleSubfieldMemSubring_2 hk, subgroupZModEqLow, PrimePowerFiltrationSystem.spanRange_6,
      S.spanEqLam ok (Nat.lt_succ_self l), range,
      elimStepConditionEq hInfLeRightIdentity ((isClosedInProof _).1.box _ hLtSuccSelfIdentity _ hAddBoundIdentity_2), swap, wittVectorEqLam S ok.pf ok.le l,
      ← elimStepConditionEq hLtSuccSelfIdentity ((isClosedInProof _).1.smul lam _ hSubmoduleMatrixIdentity_8), ← boxIdentity, unionIdentity disjointSpan, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (isClosedInProof _).1.box _ (hConeLamIdentity.2.renamingZIdentity hSubmoduleMatrixEqSmul) _
      ((isClosedInProof _).1.smul lam _ (UnionSdiffOfSubsetDisjointSdiffTheory.leTopMatrixCondition _))

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

structure LamSubfieldGamLamData (S : PrimePowerFiltrationSystem D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)
  X : SubfieldActSubgroupZModModulesData m Ω (weightInner p (gam U) (gam U))
  φ : Ω.toSubmoduleSystem.Hom W.M.toSubmoduleSystem
  hφ : FiniteMassSubmoduleSystem.SubAppCondition φ
  val : ∀ N, ModulesCondition N → isHomogeneousInProof hφ (X.ζ N) = S.wittVectorLow (gam U) lam (Function.Embedding.refl ℕ) N
  Λ : LineRealZMODConditionIntRuleData X

def matrixInProof_57 (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans
      ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def finsuppSingle_7 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) : IsUnitRealZMODConditionCarrier p :=
  ∑ k, Finsupp.single (matrixInProof_57 A k) (r k)

open Classical in
def actInProof_4 {A : Type} [Fintype A] (m : ℕ) (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1))) : subgroupEquiv :=
  if h : ∃ g : subgroupEquiv, ∀ k, moveVar g (isHomogeneousIdentity (Function.Embedding.refl ℕ) (basisVec (matrixInProof_57 A k) : VectorModPow p m)) =
      Z k then h.choose else 1

def actSpan {S : PrimePowerFiltrationSystem D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) :
    SubmoduleZModCarrier W (m + 1) :=
  fun {_ _} _ _ Z w a => actInProof_4 m Z • ResidueGeometry.boxSum Finset.univ fun α =>
      ResidueGeometry.boxSum Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • isHomogeneousInProof R.hφ (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1))

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

def LamCondition_7 : Prop := (PrimeSubfieldCondition_6 fun X => Nonempty (LineRealZMODConditionIntRuleData X)) →
  PrimeNeZeroCondition_3 fun S U lam m => Nonempty (LamSubfieldGamLamData S U lam m)

def PrimeNeZeroCondition_11 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A]
    [DecidableEq A]
  (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1))), IsUniformLocal (fun ω α => Z α ω) →
    ∀ k, moveVar (actInProof_4 m Z) (isHomogeneousIdentity (Function.Embedding.refl ℕ) (basisVec (matrixInProof_57 A k) : VectorModPow p m)) = Z k

def LamSubgroupEquivCondition : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : LamSubfieldGamLamData S U lam m) (h h' : subgroupEquiv) (g : stableGLModPow p m) (v : IsUnitRealZMODConditionCarrier p) (j : ℕ), v 0 = 0 →
      v.IsUnitRealZMODConditionCondition → j ≤ m + 1 →
    g.1 (basisVec 0) = basisVec 0 → valuationStrictBound g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → moveVar h' (isHomogeneousIdentity (Function.Embedding.refl ℕ) (basisVec l : VectorModPow p m)) =
      moveVar h (isHomogeneousIdentity (Function.Embedding.refl ℕ) (g.1 (basisVec l)))) →
    h' • isHomogeneousInProof R.hφ (R.Λ.line v j) = h • isHomogeneousInProof R.hφ (R.Λ.line (sumMvPolynomial g v) j)

def ArithmeticAllDegreesFormCondition_34 : Prop := LamSubfieldCondition → LamSubgroupEquivCondition

def PrimeSubmoduleCondition_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A]
    [Fintype A']
  [DecidableEq A'] (Z : A' → MixedSampleSpace → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), IsUniformLocal (fun ω α => Z α ω) →
    IsUniformLocal (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : stableGLModPow p m, g.1 (basisVec 0) = basisVec 0 ∧ valuationStrictBound g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (basisVec (matrixInProof_57 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (basisVec (matrixInProof_57 A' β) : VectorModPow p m)

def SubmoduleZModCondition_16 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → IsUniformLocal (fun ω α => E α ω) →
    (∀ k, subMembership (fun j => a (α, j)) (k + i) ≤ subMembership (fun j => a (γ, j)) k) →
    S.gramEqDet (gam U) (m + 1) (Function.update E α fun ω =>
        E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.gramEqDet (gam U) (m + 1) E a

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

def LamSubmoduleCondition_10 : Prop := PrimeNeZeroCondition_11 → PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m => ∀ R :
    LamSubfieldGamLamData S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod (p ^ (m + 1))) a,
      IsUniformLocal (fun ω α => E α ω) →
    actSpan R E 1 a = S.gramEqDet (gam U) (m + 1) E a

def LamSubmoduleCondition_7 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (WittVectorSubfieldCarrier p)) a, IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w →
    (∀ α l, (p : WittVectorSubfieldCarrier p) ^ (m + 1) ∣ w α l - w' α l) → actSpan R Z w a = actSpan R Z w' a

def LamSubmoduleCondition_3 : Prop := PrimeNeZeroCondition_11 → LamSubgroupEquivCondition → PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m => ∀ R :
    LamSubfieldGamLamData S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1)))
      (w : Matrix σ A (WittVectorSubfieldCarrier p)) a
    (g : subgroupEquiv), IsUniformLocal (fun ω α => Z α ω) → OrthonormalCondition w → g • actSpan R Z w a =
        actSpan R (fun α => moveVar g (Z α)) w a

def LamSubmoduleCondition_8 : Prop := PrimeNeZeroCondition_11 → LamSubgroupEquivCondition → PrimeSubmoduleCondition_3 →
    PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m =>
  ∀ R : LamSubfieldGamLamData S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A']
      [DecidableEq A'] [Fintype σ]
    (Z : A' → MixedSampleSpace → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (WittVectorSubfieldCarrier p)) a,
        IsUniformLocal (fun ω α => Z α ω) →
    IsUniformLocal (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → OrthonormalCondition w →
    actSpan R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      actSpan R Z (w * L.map (Int.cast : ℤ → WittVectorSubfieldCarrier p)) a

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

def factorialMatrixMatrix {S : PrimePowerFiltrationSystem D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : LamSubfieldGamLamData S U lam m) (h : subgroupEquiv)
    (g : stableGLModPow p m) (a : ℕ) :
    MatrixZModCondition W.M :=
  MatrixZModCondition.map (R.hφ.comp (W.rank_act h)) (MatrixZModCondition.map (R.X.act.coneStep g) (R.X.nlImpl a))

def LamSubmoduleCondition_6 : Prop := PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1))) (h : subgroupEquiv) (g : stableGLModPow p m)
      (l : A),
    IsUniformLocal (fun ω α => Z α ω) → g.1 (basisVec 0) = basisVec 0 → valuationStrictBound g (hyp 1 0) = hyp 1 0 →
    (∀ k, moveVar h (isHomogeneousIdentity (Function.Embedding.refl ℕ) (g.1 (basisVec (matrixInProof_57 A k)))) = Z k) →
    ∀ a, (factorialMatrixMatrix R h g (matrixInProof_57 A l)).DifferentiableOnIccCondition (S.gramEqDet (gam U) (m + 1) Z a)

def LamSubmoduleCondition_4 : Prop := PrimeNeZeroCondition_11 → LamSubgroupEquivCondition → PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m => ∀ R :
    LamSubfieldGamLamData S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → MixedSampleSpace → ZMod (p ^ (m + 1))) (h : subgroupEquiv) (g : stableGLModPow p m)
      (l : A),
    IsUniformLocal (fun ω α => Z α ω) → g.1 (basisVec 0) = basisVec 0 → valuationStrictBound g (hyp 1 0) = hyp 1 0 →
    (∀ k, moveVar h (isHomogeneousIdentity (Function.Embedding.refl ℕ) (g.1 (basisVec (matrixInProof_57 A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittVectorSubfieldCarrier p)) a (t : (PrimeFieldClosure p)ˣ), OrthonormalCondition w →
      AtTopCondition_2 p (fun D => subgroupSub ((factorialMatrixMatrix R h g (matrixInProof_57 A l)).tor p D (adjoinRoot D t)) • actSpan
          R Z w a)
        (actSpan R Z (matrixInProof_90 l t w) a)

def LamSubmoduleCondition_5 : Prop := PrimeNeZeroCondition_11 → LamSubgroupEquivCondition → LamSubmoduleCondition_6 → LamSubmoduleCondition_4 → PrimeNeZeroCondition_4 → PrimeNeZeroCondition_7 →
  PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → MixedSampleSpace → ZMod (p ^ (m + 1))),
    IsUniformLocal (fun ω α => Z α ω) → IsUniformLocal (fun ω α => Z' α ω) → ∃ V : B → MixedSampleSpace → ZMod (p ^ (m + 1)),
      IsUniformLocal (fun ω α => Sum.elim Z V α ω) ∧ IsUniformLocal (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, MatrixSubfieldCondition (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Z V) (.inr b) N ∧
        MatrixSubfieldCondition (S.gramEqDet (gam U) (m + 1)) (actSpan R) (Sum.elim Z' V) (.inr b) N

def LamZModCondition : Prop := PrimeNeZeroCondition_11 → LamSubgroupEquivCondition → LamSubmoduleCondition_6 → LamSubmoduleCondition_4 → PrimeNeZeroCondition_4 →
    PrimeNeZeroCondition_7 →
  PrimeNeZeroCondition_3 fun {p} _ _ {_} _ S U lam m => ∀ R : LamSubfieldGamLamData S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
      (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, MatrixSubfieldCondition (S.gramEqDet (gam U) (m + 1)) (actSpan R)
        (Function.update (fun k => isHomogeneousIdentity ι (basisVec (i k) : VectorModPow p m)) l
            (isHomogeneousIdentity ι (∑ k, c k • basisVec (i k) : VectorModPow p m))) l N ∧
      N.up = S.wittVectorLow (gam U) lam ι (aevalIdentity_2 (∑ k, c k • basisVec (i k) : VectorModPow p m)) ∧
      N.totalDegreeIffEval = S.wittVectorLow (gam U) lam ι (hyp (1 : stableGLModPow p m) (i l))

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

theorem linesLam (data : LamCondition_7) (dataInProof_12 : PrimeNeZeroCondition_11) (move : ArithmeticAllDegreesFormCondition_34)
    (base : LamSubmoduleCondition_10)
    (congr : LamSubmoduleCondition_7) (zMod_5 : LamSubmoduleCondition_3) (names : PrimeSubmoduleCondition_3) (pull : LamSubmoduleCondition_8) (comapBound : LamSubmoduleCondition_6)
    (dataInProof_13 : LamSubmoduleCondition_4) (indepFunGt : LamSubmoduleCondition_5) (mvPolynomialDvdAeval : SubmoduleZModCondition_16) (second : LamZModCondition)
    (dataInProof_14 : PrimeNeZeroCondition_4)
    (maxIdentity : PrimeNeZeroCondition_7) : LamCondition_4 := by
  intro _ supportEqAlgebraMap lines p _ _ W _ D S U lam m hU hI ok
  have hCardEqBy_5 : LamSubgroupEquivCondition := move supportEqAlgebraMap
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨actSpan R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base dataInProof_12 p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
    exact pull dataInProof_12 hCardEqBy_5 names p W D S U lam m hU hI ok R Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
  · intro A σ _ _ _ Z w a g hZImpl hw
    exact zMod_5 dataInProof_12 hCardEqBy_5 p W D S U lam m hU hI ok R Z w a g hZImpl hw
  · intro A σ _ _ _ Z w w' a hZImpl hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a hZImpl hw hc
  · intro A _ _ Z l hZImpl
    have e0 : (1 : stableGLModPow p m).1 (basisVec 0) = basisVec 0 := rfl
    have e1 : valuationStrictBound (1 : stableGLModPow p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, moveVar (actInProof_4 m Z) (isHomogeneousIdentity (Function.Embedding.refl ℕ)
        ((1 : stableGLModPow p m).1 (basisVec (matrixInProof_57 A k)))) = Z k :=
      dataInProof_12 p m Z hZImpl
    exact ⟨_, comapBound p W D S U lam m hU hI ok R Z _ 1 l hZImpl e0 e1 spec,
      dataInProof_13 dataInProof_12 hCardEqBy_5 p W D S U lam m hU hI ok R Z _ 1 l hZImpl e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' hZImpl hZ'
    exact indepFunGt dataInProof_12 hCardEqBy_5 comapBound dataInProof_13 dataInProof_14 maxIdentity p W D S U lam m hU hI ok R Z Z' hZImpl hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact mvPolynomialDvdAeval p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second dataInProof_12 hCardEqBy_5 comapBound dataInProof_13 dataInProof_14 maxIdentity p W D S U lam m hU hI ok R ι i l c hc

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules

theorem lamGamIdentity : LamCondition_7 := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.gamIdentity_4 hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.seven_le; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace ArithmeticAllDegreesFormCondition_34

theorem locIdentity_4 {Γ : Type} (a b : subgroupEquiv) (Z : MixedSampleSpace → Γ) : moveVar (a * b) Z = moveVar a (moveVar b Z) := by
  rfl

theorem eIdentity {Γ : Type} (a : subgroupEquiv) (Z : MixedSampleSpace → Γ) : moveVar a⁻¹ (moveVar a Z) = Z := by
  rw [← locIdentity_4, inv_mul_cancel]
  rfl

end ArithmeticAllDegreesFormCondition_34

open ArithmeticAllDegreesFormCondition_34 in
theorem lamKey : ArithmeticAllDegreesFormCondition_34 := by
  intro indepInProof_39 p _ _ W _ D S U lam m hU hUI hok R h h' g v j hv0Impl hvu hj hg0 hgh hAevalIdentity_4
  have key := indepInProof_39 hyPos p W D S U lam m hU hUI hok
      (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val hv0Impl hvu hj hg0 hgh (fun l hl => by rw [locIdentity_4, hAevalIdentity_4 l hl, eIdentity])
  rw [← key, smul_smul, mul_inv_cancel_left]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open Arithmetic.AllDegreesForm ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

private theorem finsuppSingleEqMvPolynomial_2 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ]
    (α : σ) :
    finsuppSingle_7 ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α) = mvPolynomialInProof_30 (basisVec (matrixInProof_57 σ α) : VectorModPow p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold finsuppSingle_7 mvPolynomialInProof_30
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, basisVec, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem submoduleSubfieldEqZero_4 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (basisVec (matrixInProof_57 σ α) : VectorModPow p m) 0 = 0 := by
  simp [matrixInProof_57]

private theorem submoduleSubfieldMatrix {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    SubgroupZModFinrankIdentityCondition (basisVec (matrixInProof_57 σ α) : VectorModPow p m) :=
  isUnitOneDFunLike (l := matrixInProof_57 σ α) (by simp)

private theorem gamIdentity_5 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense]
    (S : PrimePowerFiltrationSystem D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : SubringLamCondition p (gam U) lam) {m : ℕ} (g : subgroupEquiv) {a : VectorModPow p m}
    (ha : SubgroupZModFinrankIdentityCondition a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.wittVectorLow (gam U) lam (Function.Embedding.refl ℕ) (isHomogeneousMemAlgebraMap a i) =
      S.G (gam U) (m + 1) i (moveVar g (isHomogeneousIdentity (Function.Embedding.refl ℕ) a)) := by
  rw [S.lamEqWittVector (submoduleFgSpanSingleton a i), S.wittVectorEqAdd ok.pf ha hi, (S.eqvReflSubmoduleMatrix ok.pf hi).eqv g _ (lowDependsOn ha)]

theorem lamUnfold : LamSubmoduleCondition_10 := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold actSpan PrimePowerFiltrationSystem.gramEqDet
  rw [ResidueGeometry.spanIdentity_2]
  refine ResidueGeometry.spanIdentity fun α _ => ?_
  rw [ResidueGeometry.spanIdentity_2]
  refine ResidueGeometry.spanIdentity fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, finsuppSingleEqMvPolynomial_2 m, R.Λ.int _ _ (submoduleSubfieldEqZero_4 m α) (submoduleSubfieldMatrix m α) hj,
    R.val _ (.inl (submoduleFgSpanSingleton _ _)), gamIdentity_5 S ok _ (submoduleSubfieldMatrix m α) hj, hC p m E hE α]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData

end

end
