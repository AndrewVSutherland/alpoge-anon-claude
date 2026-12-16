module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.FinsuppMembership
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.GenEquivFin
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.CoordBlowupChartRing

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition
open MvPolynomial Module Arithmetic.V.EffectiveForm

variable (S : UltrafilterTendstoTendstoCharZero) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

theorem symMemGen (symInProof : Fin N × Fin (S.r + 1)) : y symInProof ∈ gen (finsuppMembership θ lam y) :=
  IntermediateField.subset_adjoin _ _ ⟨some (.inr symInProof), rfl⟩

theorem algebraMapMemGen_2 (ia : Fin p × Fin S.ω.g) : algebraMap S.E C (lam ia) ∈ gen (finsuppMembership θ lam y) :=
  IntermediateField.subset_adjoin _ _ ⟨some (.inl ia), rfl⟩

theorem algebraMapMembership (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (t : S.k) :
    algebraMap S.k C t ∈ gen (finsuppMembership θ lam y) := by
  have hAlgebraMapEqIntermediateField_2 : algebraMap S.k C θ ∈ gen (finsuppMembership θ lam y) := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have ht : t ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have hmapImpl : (IntermediateField.adjoin ℚ {θ}).map (IsScalarTower.toAlgHom ℚ S.k C) ≤ gen (finsuppMembership θ lam y) := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 hAlgebraMapEqIntermediateField_2)
  exact hmapImpl ⟨t, ht, rfl⟩

def valuationIdentity_4 (j : Fin N) (l : Fin (S.r + 1)) : gen (finsuppMembership θ lam y) := ⟨y (j, l), symMemGen S θ lam y (j, l)⟩

def algebraMapLam_2 (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j : Fin N) (i : Fin p) (l : Fin (S.r + 1)) : C :=
  (n j : C)⁻¹ * ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m)) (S.ω.c a (o j) l)

theorem lamMemGen (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (j : Fin N) (i : Fin p) (l : Fin (S.r + 1)) : algebraMapLam_2 S lam y n o j i l ∈ gen (finsuppMembership θ lam y) := by
  refine mul_mem (inv_mem (natCast_mem _ _)) (sum_mem fun a _ => mul_mem (algebraMapMemGen_2 S θ lam y _) ?_)
  exact IntegralCondition_2.aevalMemAdjoin (gen (finsuppMembership θ lam y)).toSubalgebra (algebraMapMembership S θ lam y hθ)
    (fun m => symMemGen S θ lam y (j, m)) _

def coeff (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j : Fin N)
    (i : Fin p) (l : Fin (S.r + 1)) : gen (finsuppMembership θ lam y) :=
  ⟨algebraMapLam_2 S lam y n o j i l, lamMemGen S θ lam y hθ n o j i l⟩

def adjugateEqPerm (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j₀ : Fin N) {d : ℕ}
    (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    (J : Fin d → Fin p) : gen (finsuppMembership θ lam y) :=
  (Matrix.of fun i t => ∑ l, coeff S θ lam y hθ n o j₀ (J i) l * aevalEqPolynomial t (valuationIdentity_4 S θ lam y j₀ l)).det

end Corollaries.LogCotangent.GPointConditionCondition
