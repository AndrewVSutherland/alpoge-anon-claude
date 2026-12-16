module

public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.Framework.SubmoduleSystems.MeasuredSystems.PreorderMatrixRowFromRowsData
public import P.Framework.SubmoduleSystems.MeasuredSystems.FromColsFromRows
public import P.Framework.SubmoduleSystems.MeasuredSystems.DirectSumSubmodules

@[expose] public section

open Matrix
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.PreorderOrderTopTheory

variable {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : PreorderMatrixRowFromRowsData R T) {ι κ : Type}
  [Fintype ι] [Fintype κ]

def MatrixAttributeFromColsData.lengthInProof (w : MatrixAttributeFromColsData R T ι) : ℝ := r.N w.a (fromRows w.k w.p) - r.N w.a w.k

theorem MatrixAttributeFromColsData.relIdentityLeOfMulLeMulLeft {w w' : MatrixAttributeFromColsData R T ι} (h : w.val (submoduleGeneralPosition R) ≤ w'.val (submoduleGeneralPosition R)) :
    w.lengthInProof r ≤ w'.lengthInProof r := by
  obtain ⟨y, hy⟩ := ncardEqAlgebraMap (R := R) w.a w.k
  have hmem : arithmeticAction (GeneralPositionImpl R T) w.p y ∈ w'.val (submoduleGeneralPosition R) :=
    h (arithmeticActionIff_4.2 ⟨y, hy.mem, hy.ker, rfl⟩)
  obtain ⟨z, hz, hLogLeZ_2, hpz⟩ := arithmeticActionIff_4.1 hmem
  obtain ⟨θ, hθ, hlift⟩ := hy.lift w'.a z hz
  obtain ⟨l, hl⟩ := hlift w'.k 0 (by rw [hLogLeZ_2, arithmeticActionEqZero])
  obtain ⟨l', hl'⟩ := hlift w'.p w.p hpz
  exact r.elimBound_5 hθ (l := l) (l' := l') (by rw [hl, zero_add]) hl'

variable (R T) in
@[reducible] def linearIndependentEqInl : SubmoduleSystem.{0} R :=
  SubmoduleSystem.subringLinearMap (GeneralPositionImpl R T) (fun ι => Set.range (MatrixAttributeFromColsData.val (submoduleGeneralPosition R) : MatrixAttributeFromColsData R T ι → _)) (rangeInProof_35 topIdentity_19)

def lengthInProof (A : (linearIndependentEqInl R T).Sub ι) : ℝ := A.2.choose.lengthInProof r

theorem len_eqImpl (A : (linearIndependentEqInl R T).Sub ι) (w : MatrixAttributeFromColsData R T ι) (h : w.val (submoduleGeneralPosition R) = A.1) :
    lengthInProof r A = w.lengthInProof r :=
  le_antisymm (MatrixAttributeFromColsData.relIdentityLeOfMulLeMulLeft r (A.2.choose_spec.trans h.symm).le)
    (MatrixAttributeFromColsData.relIdentityLeOfMulLeMulLeft r (h.trans A.2.choose_spec.symm).le)

theorem monoLeTrans_2 : ValuationSubringMvPolynomial (M := linearIndependentEqInl R T) (lengthInProof r) where
  mono {ι} _ A B hAB := MatrixAttributeFromColsData.relIdentityLeOfMulLeMulLeft r (by rwa [A.2.choose_spec, B.2.choose_spec])
  matrixSub_14 {ι κ} _ _ t A := by
    obtain ⟨w, hw⟩ := A.2
    rw [len_eqImpl r A w hw, len_eqImpl r (A.map t) ⟨w.a, w.k, t * w.p⟩ (by
        rw [SubmoduleSystem.Sub.arithmeticActionIdentity_14, ← hw]; exact (aevalIdentity_55 _ _ _ _).symm),
      len_eqImpl r _ ⟨w.a, fromRows w.k (t * w.p), w.p⟩ (by
        rw [SubmoduleSystem.Sub.subMatrixEq, SubmoduleSystem.Sub.comapSubmoduleEqComap, SubmoduleSystem.Sub.subEqBot_3, ← hw]
        exact (comapEqFromRows _ _ _ _).symm)]
    simp only [MatrixAttributeFromColsData.lengthInProof, r.fromRowsIdentity_2]
    ring

variable (R) in
def subInProof_69 (t : T) : (linearIndependentEqInl R T).Sub Unit :=
  ⟨_, ⟨fun _ : Unit => t, (0 : Matrix Empty Unit R), (1 : Matrix Unit Unit R)⟩, rfl⟩

theorem iffSupUnivEqISup {t : T} {x : Unit → GeneralPositionImpl R T} : x ∈ (subInProof_69 R t).1 ↔ x () ∈ submoduleGeneralPosition R t := by
  change x ∈ bindEqAdd _ _ _ _ ↔ _
  simpa [arithmeticActionIff_4] using ⟨fun h => h (), fun h _ => h⟩

theorem monotoneInProof_46 : Monotone (subInProof_69 R : T → _) := fun _ _ h =>
  SubmoduleSystem.Sub.iffIffConst.2 fun _ hx => iffSupUnivEqISup.2 (monotoneSubmodule_2 h (iffSupUnivEqISup.1 hx))

theorem topIdentity_42 : subInProof_69 R (⊤ : T) = ⊤ :=
  SubmoduleSystem.Sub.ext fun x => by simp [iffSupUnivEqISup, topIdentity_19]

theorem univIdentity_49 (a : ι → T) (t : Matrix κ ι R) :
    lengthInProof r (Finset.univ.sup fun i => SubmoduleSystem.Sub.columnImage (fun k => t k i) (subInProof_69 R (a i))) = r.N a t := by
  rw [len_eqImpl r _ ⟨a, (0 : Matrix Empty ι R), t⟩ ?_]
  · simp only [MatrixAttributeFromColsData.lengthInProof, r.fromRowsIdentity, r.zero, sub_zero]
  · change bindEqAdd _ _ _ _ = _
    rw [matrixEqLinearMap_2, SubmoduleSystem.Sub.supIdentity_2, Finset.sup_univ_eq_iSup]
    refine iSup_congr fun i => Submodule.ext fun y => ?_
    simp [SubmoduleSystem.Sub.columnImage, iffSupUnivEqISup, funext_iff, arithmeticActionEqSum]
    exact ⟨fun ⟨w, hw, e⟩ => ⟨fun _ => w, hw, e⟩, fun ⟨x, hx, e⟩ => ⟨x (), hx, e⟩⟩

theorem relIdentity_42 {M : FiniteMassSubmoduleSystem.{0} R} (A : ι → M.Sub κ) :
    FiniteMassSubmoduleSystem.rank (⨆ i, A i) = (M.rel (Finset.univ.sup A) ⊥).toReal := by
  rw [FiniteMassSubmoduleSystem.rank, Finset.sup_univ_eq_iSup]

theorem PreorderMatrixRowFromRowsData.surjectiveEqRel : ∃ (M : FiniteMassSubmoduleSystem.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
      FiniteMassSubmoduleSystem.rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (U (a i))) = r.N a t := by
  have hx := monoLeTrans_2 r
  obtain ⟨N, φ, hφ⟩ := MeasuredSubmoduleSystem.algebraicIndependentLeCard (MeasuredSubmoduleSystem.subringLinearMap (linearIndependentEqInl R T) _ hx.towGt)
  have key : ∀ {ι : Type} [Fintype ι] (A : (linearIndependentEqInl R T).Sub ι),
      N.rel (φ.app ι A) ⊥ = ENNReal.ofReal (lengthInProof r A) := fun A => by
    rw [← φ.appEqBot, hφ]
    change ENNReal.ofReal (_ - lengthInProof r (A ⊓ ⊥)) = _
    simp [hx.numberFieldEqOne]
  refine ⟨⟨N, ?_⟩, fun s => φ.app Unit (subInProof_69 R s), fun _ _ h => φ.mono (monotoneInProof_46 h),
    by simp only [topIdentity_42, φ.appEqTop], ?_⟩
  · rw [← φ.appEqTop, key]; exact ENNReal.ofReal_ne_top
  intro ι κ _ _ a t
  rw [relIdentity_42]
  change (N.rel _ ⊥).toReal = _
  simp only [← SubmoduleSystem.Hom.appIdentity_6, ← SubmoduleSystem.Hom.appEqSup]
  rw [key, ENNReal.toReal_ofReal (hx.numberFieldEqOne.symm.le.trans (hx.mono bot_le)), univIdentity_49]

end ArithmeticProofFramework.PreorderOrderTopTheory
