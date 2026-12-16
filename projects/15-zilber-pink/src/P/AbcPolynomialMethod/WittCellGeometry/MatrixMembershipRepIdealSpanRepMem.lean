module

public import P.AbcPolynomialMethod.WittCellGeometry.ClosedConditionDimCondition
public import P.AbcPolynomialMethod.WittCellGeometry.MemLiftRepMem
public import P.AbcPolynomialMethod.WittCellGeometry.ValueEqZero

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryRepMemTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem xIdentity_117 {x x' : submoduleInProof_39 p j s → M.toSubmoduleSystem.W}
    (h : ∀ ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p), mvPolynomialMonomial ξ x = mvPolynomialMonomial ξ x') : x = x' :=
  sub_eq_zero.1 <| xEqZero_18 fun ξ => by simpa [mvPolynomialMonomial, smul_sub, sub_eq_zero] using h ξ

theorem mapSumMapSmulGt (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (f : M.toSubmoduleSystem.subalgebraEnd)
    (x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W) :
    mvPolynomialMonomial ξ (fun I => f.1 (x I)) = f.1 (mvPolynomialMonomial ξ x) := by
  simp [mvPolynomialMonomial, map_sum]

theorem sumSumMemMem {S : M.Sub Unit} {x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) : (fun _ : Unit => mvPolynomialMonomial ξ x) ∈ S.1 := by
  convert S.1.sum_mem fun I (_ : I ∈ Finset.univ) =>
    S.1.smul_mem (WittCoordinatePolynomials.ev (intermediateFieldAlgebraicClosure p) (elimInrDep j) ξ (MvPolynomial.monomial I.1 1)) (h I) using 1
  funext
  simp [mvPolynomialMonomial]

theorem xIdentityValuesMem {ι : Type} (G : SubalgebraEndIdemSupportIdentityData M ι) {H : Set ι} {x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W}
    (h : ∀ ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p), (fun _ : Unit => mvPolynomialMonomial ξ x) ∈ (G.intermediateFieldGt H).1)
    (I : submoduleInProof_39 p j s) :
    (fun _ : Unit => x I) ∈ (G.intermediateFieldGt H).1 := by
  rw [iffInterIdentityInterSelf G]
  exact congrFun (xIdentity_117 (x := fun I => (G.degreeOfEqMinpoly H).1 (x I)) fun ξ => by
    rw [mapSumMapSmulGt, (iffInterIdentityInterSelf G).1 (h ξ)]) I
end Values

section Degree
variable (w : SubReadSurjReadData M j c) {s : B → ℕ}

def repMem (I : submoduleInProof_39 p j s) (h : B → ℕ) : B → ℕ :=
  fun β => h β * p ^ j β + s β - WittCoordinatePolynomials.mapDomainEqDegree p I.1 β

theorem statementEqProofTypeMemOfPredEqEq (d : B → ℕ) (x : submoduleInProof_39 p j s → M.toSubmoduleSystem.W) (I : submoduleInProof_39 p j s) :
    linearMapProj (w.ringHomEqSupport s d) x I = (w.G.degreeOfEqMinpoly {h | repMem I h = d}).1 (x I) := by
  classical
  have e : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + WittCoordinatePolynomials.mapDomainEqDegree p I.1 β} =
      {h | repMem I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, funext_iff, repMem]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [sumIdentity_15, Finset.sum_eq_single I
    (fun I' _ hI => by simp [SubReadSurjReadData.ringHomEqSupport, Matrix.diagonal_apply_ne _ hI.symm]) (by simp),
    SubReadSurjReadData.ringHomEqSupport, Matrix.diagonal_apply_eq, e]

omit [Fintype B] [Fact p.Prime] in
theorem powLeRepMem (I : submoduleInProof_39 p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ repMem I h β ∧ repMem I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  constructor <;> simp only [repMem] <;> omega

variable {A : M.Sub (submoduleInProof_39 p j s)} {r : ℝ} (Z : FieldCharZeroCharZeroData A r)

theorem repIdentity_15 (hA : ∀ d, A.subInProof_34 (w.ringHomEqSupport s d) ≤ A) :
    ∃ G : SubalgebraEndIdemSupportIdentityData Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = linearMapProj (w.ringHomEqSupport s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op _ (hA d)
  let D := Finset.image₂ (repMem (p := p) (j := j) (s := s)) Finset.univ w.G.π.support
  have hSupportIdentity_12 I h (hh : h ∈ w.G.π.support) : repMem I h ∈ D :=
    Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
  have leftInvSourceEq d y I : Z.rep ((g d).1 y) I = (w.G.degreeOfEqMinpoly {h | repMem I h = d}).1 (Z.rep y I) := by
    rw [hg, statementEqProofTypeMemOfPredEqEq]
  have mul d d' y I : Z.rep ((g d * g d').1 y) I =
      (w.G.degreeOfEqMinpoly ({h | repMem I h = d} ∩ {h | repMem I h = d'})).1 (Z.rep y I) := by
    show Z.rep ((g d).1 ((g d').1 y)) I = _
    rw [leftInvSourceEq, leftInvSourceEq, interIdentity_4]
  have off d (hd : d ∉ D) : g d = 0 := Z.gIdentity_11 fun y => funext fun I => by
    rw [leftInvSourceEq, valueEqZero_213 (s := {h | repMem I h = d}) _ fun h hh e => hd (e ▸ hSupportIdentity_12 I h hh)]
    simp
  refine ⟨{ π := Finsupp.onFinset D g fun d hd => by_contra fun h => hd (off d h)
            idem := fun d => ?_, supportIdentity := fun d d' hdd' => ?_, total := ?_ }, hg⟩
  · exact Z.gIdentity_11 fun y => funext fun I => by
      rw [Finsupp.onFinset_apply, mul, Set.inter_self, leftInvSourceEq]
  · refine Z.gIdentity_11 fun y => funext fun I => ?_
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul,
      Set.eq_empty_of_forall_notMem (s := {h | repMem I h = d} ∩ {h | repMem I h = d'})
        fun h e => hdd' (e.1.symm.trans e.2), emptyEqZero]
    simp
  · rw [Finsupp.onFinset_sum _ fun _ => rfl]
    refine Z.gIdentity_11 fun y => funext fun I => ?_
    have e := LinearMap.congr_fun (congrArg Subtype.val (sumEqOne_2 w.G _ (hSupportIdentity_12 I))) (Z.rep y I)
    simp only [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finset.sum_apply,
      leftInvSourceEq] at e ⊢
    simp [e]
end Degree

variable {w : SubReadSurjReadData M j c} {s : B → ℕ} (C : ClosedConditionDimCondition_2 w s) {r : ℝ} (Z : FieldCharZeroCharZeroData C.𝕄 r)

structure MatrixMembershipRepIdealSpanRepMem (a : SubalgebraEndRepCellData Z.N j) : Prop where
  matrixMembership : ∀ d y, Z.rep ((a.G.π d).1 y) = linearMapProj (w.ringHomEqSupport _ d) (Z.rep y)
  val : ∀ (ξ ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) y,
    mvPolynomialMonomial ξ (Z.rep ((idealSpan a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (mvPolynomialMonomial (ξ + ε) (Z.rep y))

theorem derivationEqAlgebraMap : ∃ T : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ Z.N.toSubmoduleSystem.subalgebraEnd,
    (∀ J y, Z.rep ((T J).1 y) = linearMapProj (C.τ J) (Z.rep y)) ∧
      ∀ (ξ ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) y,
      mvPolynomialMonomial ξ (Z.rep ((idealSpan T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (mvPolynomialMonomial (ξ + ε) (Z.rep y)) := by
  classical
  choose t ht using fun J => Z.op (C.τ J) (C.adjoinLeSubmodule J)
  have hT J (hJImpl : t J ≠ 0) : J ∈ C.τ.support := Finsupp.mem_support_iff.2 fun h0 =>
    hJImpl (Z.gIdentity_11 fun y => by rw [ht, h0]; funext I; simp [sumIdentity_15])
  refine ⟨Finsupp.onFinset _ t hT, ht, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y) ξ ε, idealSpan, WittCoordinatePolynomials.val,
    Finsupp.onFinset_sum _ fun _ => smul_zero _]
  simp [Finsupp.sum, map_sum, ht]

theorem existsRepIdentitySubmoduleIdentity : ∃ a : SubalgebraEndRepCellData Z.N j, MatrixMembershipRepIdealSpanRepMem C Z a := by
  obtain ⟨G, hG⟩ := repIdentity_15 w Z C.submoduleIdentity
  obtain ⟨T, coefficientNormInProof, hT2Impl⟩ := derivationEqAlgebraMap C Z
  refine ⟨⟨G, T, ⟨?_, fun ε ε' => ?_⟩, fun I d => ?_⟩, ⟨hG, hT2Impl⟩⟩
  · exact Z.gIdentity_11 fun y => by rw [coefficientNormInProof, C.zero _ (Z.rep_mem y)]; rfl
  · refine Z.gIdentity_11 fun y => xIdentity_117 fun ξ => ?_
    change mvPolynomialMonomial ξ (Z.rep ((idealSpan T (ε + ε')).1 y)) = mvPolynomialMonomial ξ (Z.rep ((idealSpan T ε).1 ((idealSpan T ε').1 y)))
    rw [hT2Impl, hT2Impl, hT2Impl, ← add_assoc]
    conv_lhs => rw [← mul_inv_cancel_left (w.U (ξ + ε)) (w.U (ξ + ε + ε')), ← mul_assoc]
    rfl
  · refine Z.gIdentity_11 fun y => ?_
    change Z.rep ((T I).1 ((G.π d).1 y)) = Z.rep ((G.π _).1 ((T I).1 y))
    simp only [coefficientNormInProof, hG]
    exact C.hom _ (Z.rep_mem y) I d

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryRepMemTheory
