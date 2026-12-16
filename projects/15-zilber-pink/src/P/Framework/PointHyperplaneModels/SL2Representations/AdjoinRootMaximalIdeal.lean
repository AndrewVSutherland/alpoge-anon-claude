module
public import P.Framework.PointHyperplaneModels.SL2Representations.LeTop
public import P.Framework.PointHyperplaneModels.SL2Representations.StabOff

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open SubmoduleSystem BinaryForms Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {O : M.Sub Unit}

namespace SubalgebraEndIdemSupportIdentityData_2
variable (G : SubalgebraEndIdemSupportIdentityData_2 M) (h : ∀ i, Stab (G.π i) O)

def adjoinRootMaximalIdeal : SubalgebraEndIdemSupportIdentityData_2 (BinaryForms.sNeMass ⊤ O le_top) where
  π i := leTopInProof O ⟨G.π i, h i⟩
  idem i := by rw [← map_mul]; exact congrArg _ (Subtype.ext (G.idem i))
  supportIdentity i j hij := by rw [← map_mul, ← map_zero (leTopInProof O)]; exact congrArg _ (Subtype.ext (G.supportIdentity i j hij))
  total := by simp only [leTopEqFinrankBound, ← finrankBoundIdentity_8, G.total, finrankBoundEqTop]
  sq := G.sq.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 _)) fun i =>
    mul_le_mul_of_nonneg_left (by rw [leTopEqFinrankBound]; exact finrankBoundBound_2 _) (sq_nonneg _)

theorem leTopIdentity_2 (i : ℤ) : (G.adjoinRootMaximalIdeal h).π i = leTopInProof O ⟨G.π i, h i⟩ := rfl

theorem finrankBoundIdentity_25 (i : ℤ) : (G.adjoinRootMaximalIdeal h).oneLeFinrank i = finrankBound ⊤ O le_top Unit (G.oneLeFinrank i) := by
  show ⨆ l ≥ i, integrableGtNorm (leTopInProof O ⟨G.π l, h l⟩) = finrankBound ⊤ O le_top Unit (⨆ l ≥ i, integrableGtNorm (G.π l))
  simp only [leTopEqFinrankBound, finrankBoundIdentity_8]

theorem finrankBoundIdentity_43 (i : ℤ) : (G.adjoinRootMaximalIdeal h).valuationStrictBound_2 i = finrankBound ⊤ O le_top Unit (G.valuationStrictBound_2 i) := by
  show ⨆ l < i, integrableGtNorm (leTopInProof O ⟨G.π l, h l⟩) = finrankBound ⊤ O le_top Unit (⨆ l < i, integrableGtNorm (G.π l))
  simp only [leTopEqFinrankBound, finrankBoundIdentity_8]

theorem mapMulMapSmulEq (φ : ℤ → K) (hφ : Stab (G.instMulIdentityCard φ) O) : leTopInProof O ⟨G.instMulIdentityCard φ, hφ⟩ = (G.adjoinRootMaximalIdeal h).instMulIdentityCard φ :=
  (G.adjoinRootMaximalIdeal h).fEqG fun i => by
    rw [mulIdentity_39, leTopIdentity_2, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (G.mulIdentity_39 φ i))

theorem iioIci {n : ℕ} (h₁ : G.oneLeFinrank n ≤ O) (h₂ : G.valuationStrictBound_2 (-n) ≤ O) : (G.adjoinRootMaximalIdeal h).lamInProof_5 n := fun i hi => by
  rw [leTopIdentity_2]
  exact leTopEqZero (hi.elim (fun hl => (G.leISupOfLeLe_2 hl).trans h₂) fun hg => (G.leISupOfLeLe hg).trans h₁)
end SubalgebraEndIdemSupportIdentityData_2

namespace SubalgebraEndUZeroStabData
variable {S : SubalgebraEndUZeroStabData M} {T : M.Sub Unit}

theorem DerivationIntermediateFieldCondition.stabInProof_17 (h : S.DerivationIntermediateFieldCondition T) (α : K) : Stab (S.u α) T :=
  S.signInl.adjoinLeSubmodule h.1 (fun l => (h.2 l).1) α

theorem DerivationIntermediateFieldCondition.stabInProof_14 (h : S.DerivationIntermediateFieldCondition T) (β : K) : Stab (S.v β) T :=
  S.signInr.adjoinLeSubmodule h.1 (fun l => (h.2 l).2) β

def adjoinRootMaximalIdeal (S : SubalgebraEndUZeroStabData M) (h : S.DerivationIntermediateFieldCondition O) : SubalgebraEndUZeroStabData (BinaryForms.sNeMass ⊤ O le_top) where
  toSubalgebraEndIdemSupportIdentityData_2 := S.toSubalgebraEndIdemSupportIdentityData_2.adjoinRootMaximalIdeal h.1
  U l := leTopInProof O ⟨S.U l, (h.2 l).1⟩
  V l := leTopInProof O ⟨S.V l, (h.2 l).2⟩
  u α := leTopInProof O ⟨S.u α, h.stabInProof_17 α⟩
  v β := leTopInProof O ⟨S.v β, h.stabInProof_14 β⟩
  U_zero := (congrArg _ (Subtype.ext S.U_zero)).trans (map_one _)
  valueEqZero_93 := (congrArg _ (Subtype.ext S.valueEqZero_93)).trans (map_one _)
  natDegreeLeD i l := by
    simp only [SubalgebraEndIdemSupportIdentityData_2.leTopIdentity_2, ← map_mul]
    exact congrArg _ (Subtype.ext (S.natDegreeLeD i l))
  hAddEqMul i l := by
    simp only [SubalgebraEndIdemSupportIdentityData_2.leTopIdentity_2, ← map_mul]
    exact congrArg _ (Subtype.ext (S.hAddEqMul i l))
  hAddEqPow α i l := by
    simp only [SubalgebraEndIdemSupportIdentityData_2.leTopIdentity_2, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.hAddEqPow α i l))
  updateMembership α i j hij := by
    simp only [SubalgebraEndIdemSupportIdentityData_2.leTopIdentity_2, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.updateMembership α i j hij))).trans (map_zero _)
  hAddEqPow_2 β i l := by
    simp only [SubalgebraEndIdemSupportIdentityData_2.leTopIdentity_2, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.hAddEqPow_2 β i l))
  hMulEqZero β i j hij := by
    simp only [SubalgebraEndIdemSupportIdentityData_2.leTopIdentity_2, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.hMulEqZero β i j hij))).trans (map_zero _)
  addEqMul_3 α β := (congrArg _ (Subtype.ext (S.addEqMul_3 α β))).trans (map_mul _ _ _)
  hAddEqMul_2 α β := (congrArg _ (Subtype.ext (S.hAddEqMul_2 α β))).trans (map_mul _ _ _)
  join i := by
    rw [SubalgebraEndIdemSupportIdentityData_2.finrankBoundIdentity_25, SubalgebraEndIdemSupportIdentityData_2.finrankBoundIdentity_43, finrankBoundIdentity_11, finrankBoundIdentity_11]
    exact congrArg _ (S.join i)

theorem DerivationIntermediateFieldCondition.adjoinRootMaximalIdeal (h : S.DerivationIntermediateFieldCondition O) (hT : S.DerivationIntermediateFieldCondition T) : (S.adjoinRootMaximalIdeal h).DerivationIntermediateFieldCondition (finrankBound ⊤ O le_top Unit T) :=
  ⟨fun i => Stab.grpOver (f := ⟨S.π i, h.1 i⟩) (hT.1 i),
    fun l => ⟨Stab.grpOver (f := ⟨S.U l, (h.2 l).1⟩) (hT.2 l).1, Stab.grpOver (f := ⟨S.V l, (h.2 l).2⟩) (hT.2 l).2⟩⟩
end SubalgebraEndUZeroStabData

namespace SpecialLinearGroupSubalgebraEndOne
variable (S : SpecialLinearGroupSubalgebraEndOne M) (h : S.DerivationIntermediateFieldCondition O) (hρ : ∀ g, Stab (S.ρ g).1 O)

def specialLinearGroup_7 : SpecialLinearGroup (Fin 2) K →* subalgebraSubalgebraEnd_2 O :=
  ((Units.coeHom _).comp S.ρ).codRestrict (subalgebraSubalgebraEnd_2 O) hρ

def adjoinRootMaximalIdeal : SpecialLinearGroupSubalgebraEndOne (BinaryForms.sNeMass ⊤ O le_top) where
  toSubalgebraEndUZeroStabData := S.toSubalgebraEndUZeroStabData.adjoinRootMaximalIdeal h
  ρ := ((leTopInProof O).toRingHom.toMonoidHom.comp (S.specialLinearGroup_7 hρ)).toHomUnits
  hRangeIdentity_2 α := congrArg (leTopInProof O) (Subtype.ext (S.hRangeIdentity_2 α))
  hRangeIdentity β := congrArg (leTopInProof O) (Subtype.ext (S.hRangeIdentity β))
  hIcoIdentity t := (congrArg (leTopInProof O) (Subtype.ext (S.hIcoIdentity t))).trans
    (S.toSubalgebraEndIdemSupportIdentityData_2.mapMulMapSmulEq h.1 _ (S.hIcoIdentity t ▸ hρ (specialLinearGroup_2 t)))

theorem leTopIdentity (s : OnePoint K) : (S.adjoinRootMaximalIdeal h hρ).isWeightedHomogeneousIffFilter s = constantCoeffMemRange ⊤ O le_top (S.isWeightedHomogeneousIffFilter s) := by
  refine L2Filtration.ext (funext fun a => ?_)
  show (subalgebraEndStep _ _).step a = finrankBound ⊤ O le_top Unit ((subalgebraEndStep _ _).step a)
  rw [stepIdentity_6, stepIdentity_6, SubalgebraEndIdemSupportIdentityData_2.valuationEqSub, SubalgebraEndIdemSupportIdentityData_2.valuationEqSub]
  show Sub.subInProof_3 (leTopInProof O (S.specialLinearGroup_7 hρ (specialLinearGroup_4 s))) ((S.toSubalgebraEndIdemSupportIdentityData_2.adjoinRootMaximalIdeal h.1).oneLeFinrank _) = _
  rw [SubalgebraEndIdemSupportIdentityData_2.finrankBoundIdentity_25, finrankBoundIdentity_11]
  rfl
end SpecialLinearGroupSubalgebraEndOne
end ArithmeticProofFramework.ResidueGeometry
