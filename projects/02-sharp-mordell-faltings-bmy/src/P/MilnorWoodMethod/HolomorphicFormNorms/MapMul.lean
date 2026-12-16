import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.BirationalData

noncomputable section

namespace Arithmetic.MilnorWood.GenusImpl.MetricBallCondition

open NormalForms (TopIntSmulSubData)
open RootMonodromy (MonicNatDegreeCondition AnalyticAtSeparableCondition)
open NormalForms (TopIntSmulSubData)
open RootMonodromy (MonicNatDegreeCondition AnalyticAtSeparableCondition)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace cellsFilter

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

theorem coeffIdentity_119 (ρ : R →+* R') (y : R⸨X⸩) (n : ℤ) : (y.map ρ).coeff n = ρ (y.coeff n) := rfl

theorem hIdentity (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (ρ' : R' →+* R'') :
    (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

theorem homogeneousEqP (C : MvPolynomialPolynomialConstBallData R g) : C.map (RingHom.id R) = C := rfl

theorem map_mul' (ρ : R →+* R') (x y : R⸨X⸩) : (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem algebraMapMemSubmodule (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') {y : R⸨X⸩}
    (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y.map ρ ∈ Submodule.span R' (Set.range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    have h : (0 : R⸨X⸩).map ρ = 0 := by ext n; simp
    rw [h]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h : (x + y).map ρ = x.map ρ + y.map ρ := by ext n; simp
    rw [h]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h : (a • x).map ρ = ρ a • x.map ρ := by ext n; simp
    rw [h]; exact Submodule.smul_mem _ _ hx

theorem isAdmissibleInProof_2 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (ρ : R →+* R') : (C.map ρ).IsAdmissibleImpl where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one]; ext n
    rw [coeffIdentity_119, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj]; ext n; simp
  mvPolynomialEqCoeff j hj i hi := by
    show ρ ((C.f j).coeff _) = _
    rw [hC.mvPolynomialEqCoeff j hj i hi]; split_ifs <;> simp
  mul i j := by
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← map_mul']
    exact algebraMapMemSubmodule C ρ (hC.mul i j)

theorem isUnitInProof_99 [Subsingleton R] (C : MvPolynomialPolynomialConstBallData R g) : C.SubMatrixLowRelEqCases ∧ IsUnit C.arithmeticEqMvPolynomial :=
  ⟨⟨HahnSeries.ext (funext fun _ => Subsingleton.elim _ _), fun _ _ _ => Subsingleton.elim _ _⟩,
    isUnit_of_subsingleton _⟩

theorem cellsHRGt (cells : TopIntSmulSubData) (hg : 0 < g) (ρ : R →+* R') (C : MvPolynomialPolynomialConstBallData R g) {ι : Type}
    (C' : ι → MvPolynomialPolynomialConstBallData R g) (hs : IsUnit (small g : R)) (hC : C.IsAdmissibleImpl) (hslImpl : C.CellDataCondition C') :
    (C.map ρ).CellDataCondition fun a => (C' a).map ρ := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := hslImpl.1 a
    have hSt := (cells.extensionsInProof_2 R g C hg hs hC).1 _ b (C' a) hb.1
    have hCells_3 : (C.map ρ).IsAdmissibleSubsemiringDepCondition_2 (C' a).cardLeDistBound (ρ ∘ b) ((C' a).map ρ) := hSt.2.2 R' ρ
    refine ⟨ρ ∘ b, hCells_3, ?_⟩
    by_cases hR' : Nontrivial R'
    · have : Nontrivial R := ρ.domain_nontrivial
      obtain ⟨P, m, hP⟩ := cells.extensionsInProof_8 R g C (C' a).cardLeDistBound hg hs hC
      have h1 := (hP R (RingHom.id R) b).1 ⟨C' a, by rw [homogeneousEqP]; exact hb⟩
      obtain ⟨C'', hC''⟩ : ∃ C'', (C.map ρ).SmoothMatrixMembershipCondition (C' a).cardLeDistBound (ρ ∘ b) C'' := by
        refine (hP R' ρ (ρ ∘ b)).2 ⟨?_, fun i => ?_⟩
        · have h := h1.1.map ρ
          rwa [MvPolynomial.eval₂_comp_left, RingHom.comp_id] at h
        · have h := congrArg ρ (h1.2 i)
          rwa [MvPolynomial.eval₂_comp_left, RingHom.comp_id, map_zero] at h
      have hs' : IsUnit (small g : R') := by simpa using hs.map ρ
      have he := ((cells.extensionsInProof_2 R' g (C.map ρ) hg hs' (isAdmissibleInProof_2 hC ρ)).1 _ _ _
        hC''.1).2.1 _ hCells_3
      show ((C' a).map ρ).SubMatrixLowRelEqCases ∧ IsUnit ((C' a).map ρ).arithmeticEqMvPolynomial
      rw [he]; exact hC''.2
    · have : Subsingleton R' := not_nontrivial_iff_subsingleton.mp hR'
      exact isUnitInProof_99 _
  · rw [hIdentity] at hD
    obtain ⟨a, rfl⟩ := hslImpl.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, rfl⟩

theorem existsIsUnitSmall (cells : TopIntSmulSubData) (hg : 0 < g) {K : Type} [Field K] [CharZero K] (C : MvPolynomialPolynomialConstBallData K g)
    (hC : C.IsAdmissibleImpl) (P : (K →+* K) → Prop)
    (hP : ∀ (L : Type) [Field L] [Algebra K L], FiniteDimensional K L →
      ∃ τ : L →+* K, P (τ.comp (algebraMap K L))) :
    ∃ τ : K →+* K, P τ ∧ ∃ (r : ℕ) (C' : Fin r → MvPolynomialPolynomialConstBallData K g), (C.map τ).CellDataCondition C' := by
  have hs : IsUnit (small g : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have : FaithfulSMul K (AlgebraicClosure K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap K (AlgebraicClosure K)).injective
  obtain ⟨T, hT⟩ := cells.extensionsInProof_6 K (AlgebraicClosure K) g C hg hs hC
  let L := IntermediateField.adjoin K (T : Set (AlgebraicClosure K))
  have hfd : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨r, C'', hC''⟩ := hT L.toSubalgebra (IntermediateField.subset_adjoin _ _)
  obtain ⟨τ, hτ⟩ := hP L hfd
  let i : L.toSubalgebra →+* L :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs' : IsUnit (small g : L.toSubalgebra) := by simpa using hs.map (algebraMap K L.toSubalgebra)
  have h := cellsHRGt cells hg (τ.comp i) _ C'' hs' (isAdmissibleInProof_2 hC _) hC''
  rw [hIdentity] at h
  exact ⟨τ.comp (algebraMap K L), hτ, r, _, h⟩

end cellsFilter

theorem cellsFilter : ArithmeticGenusCondition_18 := by
  intro cells filterInProof_8 g hg
  refine ⟨fun R R' ι _ _ ρ C C' hs hC hslImpl => cellsFilter.cellsHRGt cells hg ρ C C' hs hC hslImpl,
    fun G C hC => ?_⟩
  obtain ⟨τ, ⟨N, hN, hτ⟩, r, C', h⟩ := cellsFilter.existsIsUnitSmall cells hg C hC
    (fun τ => ∃ N > 0, G.ClosedSubMatrixActData N τ) fun L _ _ hfd => by
      obtain ⟨N, hN, τ, hτ⟩ := filterInProof_8 G L hfd
      exact ⟨τ, N, hN, hτ⟩
  exact ⟨N, hN, τ, r, C', hτ, h⟩

end Arithmetic.MilnorWood.GenusImpl.MetricBallCondition
