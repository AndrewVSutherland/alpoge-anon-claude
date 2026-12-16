module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
open MvPolynomial WittVectorDegrees

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def finitePlaceEqFinrank (u : elimInr dep) : Set (elimInr dep) := {t | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2}

variable (p K) in
def depInProof_6 (u : elimInr dep) : idealMvPowerSeries (idealMvPowerSeries K dep) dep := isRelPrimeBind p dep K (X u) - C (X u) - X u

theorem mvPolynomialMemSupported_2 {σ R : Type*} [CommRing R] {T : Set σ} {t : σ} (ht : t ∈ T) :
    (X t : MvPolynomial σ R) ∈ supported R T :=
  Algebra.subset_adjoin (Set.mem_image_of_mem X ht)

theorem depMemA (u : elimInr dep) (A : Subring (idealMvPowerSeries (idealMvPowerSeries K dep) dep))
    (hw : ∀ t ∈ finitePlaceEqFinrank u, C (X t) ∈ A) (he : ∀ t ∈ finitePlaceEqFinrank u, X t ∈ A) : depInProof_6 p K u ∈ A := by
  have key := coeffMemA A u.1.2 (b := aevalIdentity p dep (idealMvPowerSeries K dep) u.1.1)
    (a := WittVector.map (C : idealMvPowerSeries K dep →+* idealMvPowerSeries (idealMvPowerSeries K dep) dep) (aevalIdentity p dep K u.1.1))
    (fun i hi => by rw [WittVector.map_coeff, aevalIdentityIdentity (hi.trans u.2)]; exact hw _ ⟨rfl, hi⟩)
    (fun i hi => by rw [aevalIdentityIdentity (hi.trans u.2)]; exact he _ ⟨rfl, hi⟩)
  simpa only [depInProof_6, depEqWittVector, WittVector.map_coeff, aevalIdentityEqZero] using key

theorem depEqZero_7 {u v : elimInr dep} (hvImpl : v ∉ finitePlaceEqFinrank u) :
    (depInProof_6 p K u).coeff (Finsupp.single v 1) = 0 := by
  have hs := depMemA (p := p) u (supported (idealMvPowerSeries K dep) (finitePlaceEqFinrank u)).toSubring
    (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => mvPolynomialMemSupported_2 ht
  rw [Subalgebra.mem_toSubring, mem_supported] at hs
  by_contra h0
  exact hvImpl (hs ((mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h0, by simp⟩))

theorem depMemSupported (u : elimInr dep) (I : ProjectiveVarietiesCondition dep) :
    (depInProof_6 p K u).coeff I ∈ supported K (finitePlaceEqFinrank u) := by
  obtain ⟨Q, hQ⟩ : depInProof_6 p K u ∈ (MvPolynomial.map (σ := elimInr dep)
      (supported K (finitePlaceEqFinrank u)).val.toRingHom).range :=
    depMemA u _ (fun t ht => ⟨C ⟨X t, mvPolynomialMemSupported_2 ht⟩, by simp⟩) fun t _ =>
      ⟨X t, by simp⟩
  rw [← hQ, coeff_map]; exact (Q.coeff I).2

theorem depIdentity_41 [DecidableEq ι] (u v : elimInr dep) :
    (isRelPrimeBind p dep K (X u)).coeff (Finsupp.single v 1) =
      (if u = v then 1 else 0) + (depInProof_6 p K u).coeff (Finsupp.single v 1) := by
  rw [depInProof_6, coeff_sub, coeff_sub, coeff_C,
    ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm, coeff_X]
  by_cases h : u = v <;> simp [h, Finsupp.single_left_inj one_ne_zero]

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.DepWittVectorTheory
