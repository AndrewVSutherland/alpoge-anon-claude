import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.LiftsAndGenerators.MemInterDependsOn
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2
import P.GaussianGeometryEstimates.IndependenceAndRenaming.SubmoduleCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace DepPrimesCondition_2

theorem isUnitZMod_3 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hNeInProof : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hNeInProof)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

def toFunInvFun_19 (σ M : Type) (r : ℕ) :
    (σ → M) × ({l : σ × Finset (Fin r) // l.2 ≠ ∅} → M) ≃ (σ × Finset (Fin r) → M) where
  toFun p l := if h : l.2 = ∅ then p.1 l.1 else p.2 ⟨l, h⟩
  invFun f := (fun α => f (α, ∅), fun s => f s.1)
  left_inv _ := Prod.ext (funext fun _ => by simp) (funext fun s => dif_neg s.2)
  right_inv f := funext fun l => by
    dsimp only
    split_ifs with h
    exacts [congrArg f (Prod.ext rfl h.symm), rfl]

end DepPrimesCondition_2

theorem varArithmeticDep_4 : DepConditionCondition_6 := by
  intro parInProof_21 hNames hDepIdentity_6 coeUnitOfCoprime shiftInProof_6 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hDep_7, -, -, -, hDep_8, -, -, -, -, -, -, -, -, -, -, -, -, resInProof_22, hVarArithmeticVar,
    -, -, -, -, submoduleCondition_68, -, varArithmeticVar_2, -⟩ := arithmeticElimInr
  have hFilterIdentity_6 : UnivFilterCondition.NeZeroSubmoduleCondition_3 := UnivFilterCondition.filterInProof.FilterPrimesPrimesCondition.existsDisjointRenaming_2 arithmeticElimInr
  have pderivGt := hDepIdentity_6 K dep τ hN hS
  have sl := coeUnitOfCoprime K dep τ hN hS
  have hπ : 0 < K.π := hN.arithmeticOrder.1
  have hHNames_3 := ResidueGeometry.ExportDependsOnTheory.dependsOnSubmoduleSize
  have card : Fintype.card (matrixInProof_2 dep) ≤ K.Q ^ 60 :=
    pderivGt.card.2.2.trans (Nat.pow_le_pow_right (by linarith [hN.hLe_4]) (by norm_num))
  have hMatrixIdentity_217 := ((shiftInProof_6 K hN).1 _ _ 1 (hDep_7 R.Z _ 0 R.hElimGt ⟨fun α : matrixInProof_2 dep => (.inr α, ∅), fun _ _ h => by simpa using h⟩)
    (fun _ => le_max_left _ _) (card.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) le_rfl).1
  have hDepFilterIdentity := ((shiftInProof_6 K hN).1 _ _ 1 (hDep_7 _ _ 0 R.depFilter (Function.Embedding.subtype fun l => l.2 ≠ ∅))
    (fun _ => le_max_left _ _) ((Fintype.card_subtype_le _).trans (by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ card)) le_rfl).1
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : matrixInProof_2 dep × K.C → submoduleInProof_16 := fun β ω => eNNRealIdentity (updateTopUpdate (depInProof_8 K dep τ u)) R.Z (algebraMapIdentity K dep τ β.1, β.2) ω
  have hDepGt : subalgebraMvPolynomial L (submoduleInProof_21 g R.F) (K.π / 4) :=
    submoduleCondition_68 _ _ _ (hDep_8 _ _ _ hoff fun (β : matrixInProof_2 dep × K.C) v => v (algebraMapIdentity K dep τ β.1, β.2))
  have L₀ : ∀ α ω, L (α, ∅) ω = depInProof_8 K dep τ u (fun x => R.Z (x, ∅) ω) (algebraMapIdentity K dep τ α) := fun _ _ => by
    simp [L, eNNRealIdentity, updateTopUpdate]
  have L₁ : ∀ l ω, l.2 ≠ ∅ → L l ω = R.F l ω := fun _ _ h => if_neg h
  change K.S.EvalGtNcardCondition 1 _
  refine (parInProof_21 K.S).mono ((parInProof_21 K.S).ne q) le_rfl fun P hP realInProof_31 => ?_
  obtain ⟨S₀, hCardIdentity_4⟩ := hDepFilterIdentity P hP
  obtain ⟨S, J, hS₁, submoduleExpIdentity_5, zMod_16⟩ := hNames _ _ (R.I \ R.I₀ ∪ R.I') R.I₀ S₀ _ (fun l => R.side.2.1 _ _ l.2)
    (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, (R.disjointSpan.mono_left R.side.1).symm⟩) hCardIdentity_4
  rw [Finset.disjoint_union_left] at submoduleExpIdentity_5
  obtain ⟨E₀, distInProof_12⟩ := hMatrixIdentity_217 P hP
  obtain ⟨E, hE, hind⟩ := hFilterIdentity_6 _ _ (R.I ∪ J) R.I' E₀ _ R.dependsOnInr (Finset.disjoint_union_left.2 ⟨R.disjointSpan, submoduleExpIdentity_5.2.symm⟩) distInProof_12
  have hq : IsUnit ((q : ℕ) : ZMod ((P.1 : ℕ) ^ n)) := DepPrimesCondition_2.isUnitZMod_3 realInProof_31 n
  choose fs hfsImpl using sl.hDepIdentity_3 u
  let e : ResidueGeometry.ExportDependsOnTheory.SizeCarrier_2 (R.I ∪ J) → (matrixInProof_2 dep → ZMod ((P.1 : ℕ) ^ n)) ≃ (matrixInProof_2 dep → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => if α.2 then Equiv.refl _ else
      (Units.mulLeft ((hq.unit ^ m) ^ top K τ (G.FamElimInrDepNilData.submatrixIdentity α.1))).trans
        (Equiv.addLeft (fs α.1 fun x => R.Z (.inl x, ∅) (extendByZero (R.I ∪ J) c) : ℤ))
  obtain ⟨hU, hI⟩ := ResidueGeometry.Indep.mvPolynomialDvdAeval hE.1 hind e
  generalize hCoeffMemExpBound : (fun ω => e (ResidueGeometry.submoduleSize (R.I ∪ J) ω) fun α => E α ω) = E₁ at hU hI
  have key : ∀ ω, (∀ α, E α ω = (R.Z (.inr α, ∅) ω : ℤ)) → ∀ α, E₁ ω α = (L (α, ∅) ω : ℤ) := by
    rintro ω h ⟨β, _ | _⟩
    · have hY : (fun x => R.Z (.inl x, ∅) (extendByZero (R.I ∪ J) (ResidueGeometry.submoduleSize (R.I ∪ J) ω))) =
          (fun α => R.Z (α, ∅) ω) ∘ Sum.inl := funext fun x => ResidueGeometry.ExportDependsOnTheory.submoduleSizeIdentity
            ((R.dependsOnInl x ∅).mono (Finset.coe_subset.2 Finset.subset_union_left)) ω
      rw [L₀, hfsImpl, ← hCoeffMemExpBound, ← hY]
      simp [e, u, h]
    · rw [L₀, ← hCoeffMemExpBound]
      exact h _
  have hIicIdentity : ResidueGeometry.IsDeterminedBy (fun ω l => S l ω) (ResidueGeometry.submoduleSize (R.I ∪ J)) := fun _ _ e => funext fun l =>
    submoduleSize_2 ((zMod_16 l).mono (Finset.coe_subset.2 Finset.subset_union_right)) _ _ e
  let H : matrixInProof_2 dep × K.C → MixedSampleSpace → ZMod ((P.1 : ℕ) ^ n) := fun l ω => DepPrimesCondition_2.toFunInvFun_19 _ _ _ (E₁ ω, fun l => S l ω) l
  have hH : ZModCondition ((P.1 : ℕ) ^ n) L H ((1 : ℕ) * K.π + (1 : ℕ) * K.π) := by
    refine ⟨ResidueGeometry.ExportDependsOnTheory.submoduleIndep (ResidueGeometry.indepIff.2 ⟨hU, hS₁.1, hI.mono (fun _ _ e => e) hIicIdentity⟩)
      (DepPrimesCondition_2.toFunInvFun_19 _ _ _), le_trans (le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
        (MeasureTheory.measureReal_union_le _ _)) (add_le_add hE.2 hS₁.2)⟩
    by_contra hc
    obtain ⟨h₁, h₂⟩ := not_or.1 hc
    obtain ⟨⟨α, c⟩, hl⟩ := hω
    by_cases h : c = ∅
    · subst h
      exact hl (by simpa [H, DepPrimesCondition_2.toFunInvFun_19] using key ω (fun α => not_not.1 fun hα => h₁ ⟨α, hα⟩) α)
    · exact h₂ ⟨⟨(α, c), h⟩, fun hs => hl ((dif_neg h).trans (hs.trans (congrArg _ (L₁ (α, c) ω h).symm)))⟩
  have monicInProof_35 := resInProof_22 _ _ _ H _ (K.π / 4) hH hDepGt
  have hloc : ∀ β, Loc (submoduleInProof_21 g R.F β) := fun β => (R.hElimGt.1 (algebraMapIdentity K dep τ β.1, β.2)).locInProof g
  have hMonoIdentity := hVarArithmeticVar _ (submoduleInProof_21 g R.F) H _ monicInProof_35 hloc g⁻¹
  have hback : submoduleInProof_21 g⁻¹ (submoduleInProof_21 g R.F) = R.F := by
    funext β
    change moveVar (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hback] at hMonoIdentity
  refine ⟨fun l => moveVar g⁻¹ (H l), varArithmeticVar_2 _ _ _ _ _ hMonoIdentity (by push_cast; linarith), _,
    ResidueGeometry.pairVariables E₁ (ResidueGeometry.submoduleSize (J \ R.I)), ((hI.mono (fun _ _ e => e) fun _ _ e => Prod.ext
      (submoduleSize_2 ((hHNames_3 _).mono (Finset.coe_subset.2 (Finset.sdiff_subset.trans Finset.subset_union_right))) _ _ e)
      (submoduleSize_2 ((hHNames_3 _).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)).elimInProof
      (ResidueGeometry.indepInProof (hHNames_3 _) (hHNames_3 _) Finset.sdiff_disjoint)).1, fun h k hV l => ?_⟩
  have hAddEqFromBlocks : DifferentiableOnIccCondition J h := funext fun ω => funext fun x => by
    by_cases hx : x.1 ∈ R.I
    · exact congrFun (congrFun k ω) ⟨x, not_not.1 fun h₀ =>
        Finset.disjoint_left.1 submoduleExpIdentity_5.1 (Finset.mem_sdiff.2 ⟨hx, h₀⟩) x.2⟩
    · exact congrFun (congrArg Prod.snd (congrFun hV ω)) ⟨x, Finset.mem_sdiff.2 ⟨x.2, hx⟩⟩
  rw [show moveVar g (moveVar g⁻¹ (H l)) = H l from congrArg (moveVar · (H l)) (mul_inv_cancel g)]
  exact funext fun ω => congrArg (DepPrimesCondition_2.toFunInvFun_19 _ _ _ · l)
    (Prod.ext (congrArg Prod.fst (congrFun hV ω) :) (funext fun s => congrFun (hAddEqFromBlocks.zIdentity_2 (zMod_16 s)) ω))

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
