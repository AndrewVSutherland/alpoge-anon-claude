module

public import P.AbcPolynomialMethod.WittCellGeometry.MatrixMembershipRepIdealSpanRepMem

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryRepMemTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {c : ℕ}
  {w : SubReadSurjReadData M j c} {s : B → ℕ} {C : ClosedConditionDimCondition_2 w s} {r : ℝ} {Z : FieldCharZeroCharZeroData C.𝕄 r} {a : SubalgebraEndRepCellData Z.N j}

namespace MatrixMembershipRepIdealSpanRepMem
variable (ha : MatrixMembershipRepIdealSpanRepMem C Z a)
include ha

theorem rangeNonneg {d : B → ℕ} {y : Z.N.toSubmoduleSystem.W} (hy : (fun _ : Unit => y) ∈ (a.G.intermediateFieldGt {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.intermediateFieldGt {h | repMem I h = d}).1 := by
  rw [← (iffInterIdentityInterSelf a.G).1 hy, SubalgebraEndIdemSupportIdentityData.inlIdentitySumEqSingleEq, ha.matrixMembership, statementEqProofTypeMemOfPredEqEq]
  exact disjointComplRightMem w.G _ _

theorem liftBound {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.intermediateFieldGt {d} ≤ Z.lift (w.G.intermediateFieldGt {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := by
  intro y hy
  refine (Z.mem_lift _ y).2 fun I =>
    w.G.sBoundSubLe (fun h (hh : repMem I h = d) _ => ?_) (ha.rangeNonneg (y := y ()) hy I)
  subst hh
  exact fun β => ⟨(powLeRepMem I h β).1, (powLeRepMem I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem liftLePow {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.intermediateFieldGt H) ≤
    a.G.intermediateFieldGt {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := by
  intro y hy
  refine disjointComplRightUnionComplSelfMem a.G (v := y ()) fun d hd => Z.inj ?_
  rw [ha.matrixMembership, map_zero]
  funext I
  have hI := (iffInterIdentityInterSelf w.G).1 ((Z.mem_lift _ y).1 hy I)
  have e : {h | repMem I h = d} ∩ H = ∅ := Set.subset_empty_iff.1 fun h ⟨(hh : repMem I h = d), hH⟩ =>
    hd ⟨h, hH, fun β => hh ▸ ⟨(powLeRepMem I h β).1,
      (powLeRepMem I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [statementEqProofTypeMemOfPredEqEq, ← hI, interIdentity_4, e, emptyEqZero]
  rfl

theorem move (ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (d : B → ℕ) : (a.G.intermediateFieldGt {d}).subInProof_3 (idealSpan a.T ε) ≤
    Z.lift ((w.G.intermediateFieldGt {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).subInProof_3 (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  refine (Z.mem_lift _ _).2 fun k => ⟨_, xIdentityValuesMem w.G
    (x := fun I => (w.U ε)⁻¹.1.1 (Z.rep ((idealSpan a.T ε).1 (y ())) I)) (fun ξ => ?_) k,
    funext fun _ => LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _⟩
  rw [mapSumMapSmulGt, ha.val]
  refine hiLinearMapMem w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
    (sumSumMemMem (fun I => w.G.sBoundSubLe (s' := {h | ∀ β, h β * p ^ j β ≤ d β})
      (fun h (hh : repMem I h = d) _ β => hh ▸ (powLeRepMem I h β).1)
      (ha.rangeNonneg (y := y ()) hy I)) _)
  obtain ⟨β, hβ⟩ := not_forall.1 hh'
  refine w.castGtDistinct ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (?_ : (h β + c) * p ^ j β < _))
  have := hh β
  rw [add_mul]; omega
end MatrixMembershipRepIdealSpanRepMem

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryRepMemTheory
