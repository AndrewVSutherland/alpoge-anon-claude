module
public import P.SmallPlaneModels.DifferentialsAndResidues.LogHeightLeBound
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationSubringWithZeroCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (TruncatedWittVectorCarrier p k) A] [CharP K p] [IsAlgClosed k] [submoduleInProof_4 k K]

omit [CharP K p] [IsAlgClosed k] in
structure LiftValuationSubringLiftIsRegular (M : RedCoordAlgebraMapRedData p k K A) (E : α → A) where
  lift : valuationSubringInProof k K → M.Lift
  isRegular : ∀ P, M.RelIndexCondition E P (lift P)
  hLiftMembership : (fun P => (lift P).logHeightLeFinrank_3 M.coord) ∈ submoduleValuationSubring k K

variable {M : RedCoordAlgebraMapRedData p k K A} {E : α → A}

omit [CharP K p] in
theorem coordInProof_9 [Finite α] (h : ∀ P : valuationSubringInProof k K, ∃ φ : M.Lift, M.RelIndexCondition E P φ) :
    Nonempty (LiftValuationSubringLiftIsRegular M E) := by
  classical
  obtain ⟨φ₀⟩ := M.redInProof_10
  let L : valuationSubringInProof k K → M.Lift := fun P => if M.RelIndexCondition E P φ₀ then φ₀ else (h P).choose
  have hL : ∀ P, M.RelIndexCondition E P (L P) := fun P => by
    by_cases hP : M.RelIndexCondition E P φ₀
    · simp [L, hP]
    · simpa only [L, hP, ite_false] using (h P).choose_spec
  have hfin : {P : valuationSubringInProof k K | ¬P.1 ((L P).logHeightLeFinrank_3 M.coord - φ₀.logHeightLeFinrank_3 M.coord) ≤ 1}.Finite := by
    refine (RedCoordAlgebraMapRedData.valuationSubringInProof_73 (M := M) (E := E) φ₀).subset fun P hP hreg => hP ?_
    simp [L, hreg]
  refine ⟨⟨L, hL, ?_⟩⟩
  convert add_mem (finsuppOnFinsetMem hfin) (smulDefSmulMemMem (φ₀.logHeightLeFinrank_3 M.coord)) using 1
  funext P
  simp

namespace LiftValuationSubringLiftIsRegular
variable (F : LiftValuationSubringLiftIsRegular M E)

def valuationSubringInProof_43 : valuationSubringInProof k K → K := fun P => (F.lift P).logHeightLeFinrank_3 M.coord

omit [CharP K p] in
theorem valuationSubringMembership_9 : F.valuationSubringInProof_43 ∈ submoduleValuationSubring k K := F.hLiftMembership

def valuationSubringInProof_32 (h : K) : k := valuationSubringInProof_13 k M.algebraMapIdentity (h • F.valuationSubringInProof_43)

variable (hx : CoeffSubfieldCondition k M.algebraMapIdentity)
include hx

omit [CharP K p] in
theorem valuationSubringIdentity_41 (h h' : K) : F.valuationSubringInProof_32 (h + h') = F.valuationSubringInProof_32 h + F.valuationSubringInProof_32 h' := by
  unfold valuationSubringInProof_32
  rw [add_smul, valuationSubringIdentity_10 hx (Submodule.smul_mem _ h F.valuationSubringMembership_9) (Submodule.smul_mem _ h' F.valuationSubringMembership_9)]

omit [CharP K p] in
theorem valuationSubringIdentity_39 (c : k) (h : K) : F.valuationSubringInProof_32 (c • h) = c * F.valuationSubringInProof_32 h := by
  unfold valuationSubringInProof_32
  rw [smul_assoc, valuationSubringIdentity_14 hx (Submodule.smul_mem _ h F.valuationSubringMembership_9)]

variable (hc : ∀ P : valuationSubringInProof k K, M.SubalgebraRedCondition E P)
include hc

theorem valuationSubringInProof_83 : ValuationSubringWithZeroCondition_3 k p M.algebraMapIdentity F.valuationSubringInProof_43 :=
  ⟨F.hLiftMembership, fun P => RedCoordAlgebraMapRedData.RelIndexCondition.logHeightLeBound hx (hc P) (F.isRegular P)⟩

theorem valuationSubringIdentity_36 (F' : LiftValuationSubringLiftIsRegular M E) {h : K} (hh : h ∈ submoduleInProof_62 k M.algebraMapIdentity (p + 1)) :
    F.valuationSubringInProof_32 h = F'.valuationSubringInProof_32 h := by
  have hmem : h • F.valuationSubringInProof_43 - h • F'.valuationSubringInProof_43 ∈ AdImpl (supportValuationSubring k M.algebraMapIdentity) := fun P => by
    have h1 : P.1 h ≤ WithZero.exp ((((p + 1 : ℕ) : ℤ) • supportValuationSubring k M.algebraMapIdentity) P) := withZeroIff.1 hh P
    have h2 := RedCoordAlgebraMapRedData.RelIndexCondition.coordLeWithZero hx (hc P) (F.isRegular P) (F'.isRegular P)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, map_mul]
    rw [Valuation.map_sub_swap]
    calc _ ≤ WithZero.exp ((((p + 1 : ℕ) : ℤ) • supportValuationSubring k M.algebraMapIdentity) P) *
          WithZero.exp (-(p * supportValuationSubring k M.algebraMapIdentity P)) := mul_le_mul' h1 h2
      _ = _ := by
        rw [← WithZero.exp_add]
        congr 1
        simp only [Finsupp.smul_apply, smul_eq_mul]
        push_cast
        ring
  unfold valuationSubringInProof_32
  rw [← sub_eq_zero,
    ← valuationSubringIdentity_6 hx (Submodule.smul_mem _ h F.valuationSubringMembership_9) (Submodule.smul_mem _ h F'.valuationSubringMembership_9),
    valuationSubringEqZero_2 hx hmem]

theorem valuationSubringEqRed {h : K} (hh : h ∈ submoduleInProof_62 k M.algebraMapIdentity (p + 1)) {u : A} (hu : CoeffSubfieldCondition k (M.red u))
    {ψ : valuationSubringInProof k K → M.Lift} (hψ : ∀ P, M.RelIndexCondition E P (ψ P)) (hfin : {P | (ψ P).logHeightLeFinrank_3 u ≠ 0}.Finite) :
    F.valuationSubringInProof_32 h =
      valuationSubringInProof_13 k (M.red u) ((h / derivationRatFunc k M.algebraMapIdentity (M.red u) ^ (p + 1)) • fun P => (ψ P).logHeightLeFinrank_3 u) := by
  have hu' : derivationRatFunc k M.algebraMapIdentity (M.red u) ≠ 0 := (iffMulIdentityOneIdentity hx).1 hu
  have hd : derivationRatFunc k M.algebraMapIdentity M.algebraMapIdentity = 1 := oneIdentity_3 hx
  obtain ⟨hLamGtEqValuationEqOneIff, hRingHomEqBy⟩ := M.valueEqZero_203 hu'
  have key : ∀ P, (ψ P).logHeightLeFinrank_3 u =
      derivationRatFunc k M.algebraMapIdentity (M.red u) ^ p * ((ψ P).logHeightLeFinrank_3 M.coord - hLamGtEqValuationEqOneIff.logHeightLeFinrank_3 M.coord) := fun P => by
    have := M.subEqRed hd hLamGtEqValuationEqOneIff (ψ P) u
    rwa [hRingHomEqBy, sub_zero] at this
  have hfin' : {P : valuationSubringInProof k K | ¬P.1 ((ψ P).logHeightLeFinrank_3 M.coord - hLamGtEqValuationEqOneIff.logHeightLeFinrank_3 M.coord) ≤ 1}.Finite := by
    refine hfin.subset fun P hP h0 => hP ?_
    rw [key P, mul_eq_zero] at h0
    simp [h0.resolve_left (pow_ne_zero _ hu')]
  let G : LiftValuationSubringLiftIsRegular M E := ⟨ψ, hψ, by
    convert add_mem (finsuppOnFinsetMem hfin') (smulDefSmulMemMem (hLamGtEqValuationEqOneIff.logHeightLeFinrank_3 M.coord)) using 1
    funext P
    simp⟩
  rw [F.valuationSubringIdentity_36 hx hc G hh, valuationSubringIdentity_17 hx hu]
  have hfunImpl : derivationRatFunc k M.algebraMapIdentity (M.red u) • (h / derivationRatFunc k M.algebraMapIdentity (M.red u) ^ (p + 1)) •
      (fun P => (ψ P).logHeightLeFinrank_3 u) = h • G.valuationSubringInProof_43 - fun _ => h * hLamGtEqValuationEqOneIff.logHeightLeFinrank_3 M.coord := by
    funext P
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, key P, valuationSubringInProof_43, G]
    field_simp
    ring
  rw [hfunImpl, valuationSubringIdentity_6 hx (Submodule.smul_mem _ h G.valuationSubringMembership_9) (smulDefSmulMemMem _), valuationSubringEqZero hx, sub_zero]
  rfl

end LiftValuationSubringLiftIsRegular
end Arithmetic.CurveReduction
