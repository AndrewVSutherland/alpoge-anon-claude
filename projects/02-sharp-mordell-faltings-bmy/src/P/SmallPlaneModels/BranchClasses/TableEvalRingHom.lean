module
public import P.SmallPlaneModels.BranchClasses.AevalMonomialCoeff
public import P.SmallPlaneModels.BranchClasses.LeadingDenominatorConditionMap
public import P.SmallPlaneModels.BranchClasses.PrimeSubfieldCarrierCondition
public import P.SmallPlaneModels.BranchClasses.TraceEqAeval

@[expose] public section

noncomputable section

open ArithmeticProofFramework AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {φ A : Type} [CommRing A]

def elimInProof_12 (p : ℕ) [Fact p.Prime] (Z : Set A) : RootParFinrankBoundJacData.LevelSubmoduleMonoLevelData (ResidueGeometry.PrimeFieldClosure p) (SubfieldCarrier p A) where
  level := submoduleInProof_17 p Z
  mono _ _ h := monotoneInProof_3 subset_rfl h
  one_mem := submoduleZeroMemMem
  mul_mem := mulMemAdd

private lemma depthMemSubfieldCarrier_2 {p : ℕ} [Fact p.Prime] {Z : Set A} {a : A} (ha : a ∈ Z) :
    depthInProof_2 p a ∈ (subfieldCarrier_5 p Z).F 1 0 := by
  have h := (subfieldCarrierIffSubmodule (p := p) (Z := Z) (a := 1) (b := 0)).2 (by simpa using depthMemSubmodule (p := p) ha)
  simpa using h

private lemma depthMemSubfieldCarrier {p : ℕ} [Fact p.Prime] {Z : Set A} {q : A[X]} {B : ℕ} {a : ℤ}
    (hq : q.natDegree ≤ B) (ha : 1 + (B : ℤ) ≤ a) (hZImpl : ∀ e, q.coeff e ∈ Z) :
    q.map (depthInProof_2 p) ∈ ((subfieldCarrier_5 p Z).carrierCoeff 1).F a 0 := by
  refine ((subfieldCarrier_5 p Z).carrierCoeff 1).mono (by push_cast; omega) le_rfl
    ((subfieldCarrier_5 p Z).fMemCarrierCoeff 1 (a := 1) (b := 0) (n := B) (natDegree_map_le.trans hq) fun e => ?_)
  rw [coeff_map]
  exact depthMemSubfieldCarrier_2 (hZImpl e)

private lemma qMemSubmodule_4 {p : ℕ} [Fact p.Prime] {Z : Set A} {Q : (SubfieldCarrier p A)[X]} {n : ℕ}
    (hQ : Q ∈ ((subfieldCarrier_5 p Z).carrierCoeff 1).F n 0) : Q ∈ RootParFinrankBoundJacData.submoduleInProof_121 (elimInProof_12 p Z) n := by
  intro j
  refine ⟨fun hj => ?_, fun hj => (subfieldCarrier_5 p Z).eq_zero_of_neg (by omega) (hQ j)⟩
  have h := hQ j
  have he : (n : ℤ) - ((1 : ℕ) : ℤ) * j = ((n - j : ℕ) : ℤ) := by push_cast [Nat.cast_sub hj]; ring
  rw [he, subfieldCarrierIffSubmodule] at h
  have h' : Q.coeff j ∈ submoduleInProof_17 p Z (n - j) := by simpa using h
  exact h'

theorem PadicValNatData.LeadingDenominatorCondition.submoduleEqAeval [Finite φ] {b : CoreBranchComputableGtBranchData s A} {t : PadicValNatData s φ A}
    {c : LinesBranchData s φ} (hb : b.LeadingDenominatorCondition) (ht : t.LeadingDenominatorCondition c b) :
    ∃ D : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : φ), ∀ η ∈ c.lines f, ∀ β : BranchCarrierCarrier s.σ.g → ℕ,
      ∃ Q ∈ RootParFinrankBoundJacData.submoduleInProof_121 (elimInProof_12 p (t.cardLeN c b f)) (D * (∑ i, β i + 1)),
        ∀ (x : IsPointWittVectorCondition p A) (C : NumberFieldMvPolynomialCondition (b.toFunAdditive x.existsPresheafStalk).core),
          Algebra.trace (ResidueGeometry.PrimeFieldClosure p)⟮(b.toFunAdditive x.existsPresheafStalk).functionFieldInProof_4 C η⟯ C.K
              (∏ i, (b.toFunAdditive x.existsPresheafStalk).jumpInProof C ((t.toFunAdditive x.existsPresheafStalk).scale f) η i ^ β i) =
            aeval (AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) ((b.toFunAdditive x.existsPresheafStalk).functionFieldInProof_4 C η))
              (Q.map (Pi.evalRingHom (fun _ => ResidueGeometry.PrimeFieldClosure p) x)) := by
  classical
  obtain ⟨B₁, hB₁⟩ := (Set.finite_range fun v : φ × s.ArithmeticCarrierCarrier × BranchCarrierCarrier s.σ.g × Fin s.branchInProof_2 =>
    (((t.table v.1 v.2.1).χ v.2.2.1).coeff v.2.2.2).natDegree).bddAbove
  obtain ⟨B₂, hB₂⟩ := (Set.finite_range fun v : φ × s.ArithmeticCarrierCarrier × (BranchCarrierCarrier s.σ.g → Fin s.branchInProof_2) =>
    ((t.table v.1 v.2.1).τ v.2.2).natDegree).bddAbove
  refine ⟨1 + (B₁ + B₂), fun p _ f η hη β => ?_⟩
  have hZImpl : (t.table f η).matrixInProof_74 ⊆ t.cardLeN c b f := fun a ha =>
    Set.mem_insert_of_mem _ (Set.mem_biUnion hη ha)
  have hcert := ht f η hη
  have hn := s.powBoundInProof_134 η
  obtain ⟨Q, hQ, hQeq⟩ := traceEqAeval_2 ((subfieldCarrier_5 p (t.cardLeN c b f)).carrierCoeff 1) hn.le
    (χ := fun c => ((t.table f η).χ c).map (mapRingHom (depthInProof_2 p)))
    (τ := fun γ => ((t.table f η).τ γ).map (depthInProof_2 p))
    (c₀ := ((1 + (B₁ + B₂) : ℕ) : ℤ)) (c₁ := ((1 + (B₁ + B₂) : ℕ) : ℤ)) (by positivity)
    (fun c => by rw [coeff_map, (hcert.monic c).1, map_one])
    (fun c => natDegree_map_le.trans (hcert.monic c).2)
    (fun c i hi => by
      rw [coeff_map, coe_mapRingHom]
      exact depthMemSubfieldCarrier (hB₁ ⟨(f, η, c, ⟨i, hi.trans hn⟩), rfl⟩) (by push_cast; omega)
        fun e => hZImpl (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, ⟨(e, i), rfl⟩⟩)))
    (fun γ => depthMemSubfieldCarrier (hB₂ ⟨(f, η, γ), rfl⟩) (by push_cast; omega)
      fun e => hZImpl (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, ⟨e, rfl⟩⟩))) β
  have hQ' : Q ∈ ((subfieldCarrier_5 p (t.cardLeN c b f)).carrierCoeff 1).F ((1 + (B₁ + B₂)) * (∑ i, β i + 1) : ℕ) 0 :=
    ((subfieldCarrier_5 p (t.cardLeN c b f)).carrierCoeff 1).mono (le_of_eq (by push_cast; ring)) le_rfl hQ
  refine ⟨Q, qMemSubmodule_4 hQ', fun x C => ?_⟩
  have logHeightLeFinrank : (Pi.evalRingHom (fun _ => ResidueGeometry.PrimeFieldClosure p) x).comp (depthInProof_2 p) = x.existsPresheafStalk :=
    RingHom.ext fun _ => rfl
  have hb' : (b.toFunAdditive x.existsPresheafStalk).LeadingDenominatorCondition := CoreBranchComputableGtBranchData.LeadingDenominatorCondition.map (f := x.existsPresheafStalk) hb
  have hh := CoreBranchComputableGtBranchData.LeadingDenominatorCondition.functionFieldJump (C := C) hb' (ht.map hb x.existsPresheafStalk f η hη)
  refine hQeq _ _ (Pi.evalRingHom _ x) _ _ (fun c' => ?_) (fun γ => ?_)
  · rw [Polynomial.map_map, mapRingHom_comp, logHeightLeFinrank]
    exact hh.eqn c'
  · rw [Polynomial.map_map, logHeightLeFinrank]
    exact hh.trace γ

end Arithmetic.CurveReduction
