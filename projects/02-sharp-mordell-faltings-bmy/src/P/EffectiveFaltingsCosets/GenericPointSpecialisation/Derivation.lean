module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SubmoduleDerivation2
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.ValueEqZero

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace PointLamCondition
variable (S : UltrafilterTendstoTendstoCharZero) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem aevalIdentity_111 (D : Derivation S.E L L) {P : S.G.Point L} {o x} (h : P.SrcCompatAevalIffTgtData x) (ho : S.ω.AevalCondition o x)
    (a : Fin S.ω.g) : S.homogeneousRestrictScalars D P a = S.ω.value a o x D :=
  LogForms.GroupLaw.evalIdentity_11 S.G S.homogeneous a _ h ho

theorem addIdentity_102 (D D' : Derivation S.E L L) (P : S.G.Point L) (a : Fin S.ω.g) :
    S.homogeneousRestrictScalars (D + D') P a = S.homogeneousRestrictScalars D P a + S.homogeneousRestrictScalars D' P a := by
  obtain ⟨o, x, ho, hx⟩ := LogForms.Point.existsPointSmul S.homogeneous P
  simp only [aevalIdentity_111 S _ hx ho, LogForms.value, Derivation.coe_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem mulIdentity_352 (f : L) (D : Derivation S.E L L) (P : S.G.Point L) (a : Fin S.ω.g) :
    S.homogeneousRestrictScalars (f • D) P a = f * S.homogeneousRestrictScalars D P a := by
  obtain ⟨o, x, ho, hx⟩ := LogForms.Point.existsPointSmul S.homogeneous P
  simp only [aevalIdentity_111 S _ hx ho, LogForms.value, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem subIdentity_240 (t u : Derivation S.E L L) (P : S.G.Point L) (a : Fin S.ω.g) :
    t (S.homogeneousRestrictScalars u P a) - u (S.homogeneousRestrictScalars t P a) = S.homogeneousRestrictScalars ⁅t, u⁆ P a := by
  obtain ⟨o, x, ho, hx⟩ := LogForms.Point.existsPointSmul S.homogeneous P
  have hb : (⇑(⁅t.restrictScalars S.k, u.restrictScalars S.k⁆ : Derivation S.k L L)) =
      ⇑(⁅t, u⁆ : Derivation S.E L L) := by
    funext y
    simp [Derivation.commutator_apply, Derivation.coe_restrictScalars]
  have h := S.closed L o x ho a (t.restrictScalars S.k) (u.restrictScalars S.k)
  rw [hb] at h
  rw [aevalIdentity_111 S _ hx ho, aevalIdentity_111 S _ hx ho, aevalIdentity_111 S _ hx ho]
  exact h

def derivationInProof_90 (n p : ℕ) (η : Fin n → S.G.Point L) (lam : Fin p → Fin S.ω.g → S.E) :
    Derivation S.E L L →ₗ[L] (Fin (n * p) → L) where
  toFun D i := ∑ a, lam (finProdFinEquiv.symm i).2 a • S.homogeneousRestrictScalars D (η (finProdFinEquiv.symm i).1) a
  map_add' D D' := by
    funext i
    simp only [addIdentity_102, smul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' f D := by
    funext i
    simp only [mulIdentity_352, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring

theorem derivationIdentity_80 (n p : ℕ) (η : Fin n → S.G.Point L) (lam : Fin p → Fin S.ω.g → S.E)
    (t u : Derivation S.E L L) (i : Fin (n * p)) :
    t (derivationInProof_90 S n p η lam u i) - u (derivationInProof_90 S n p η lam t i) = derivationInProof_90 S n p η lam ⁅t, u⁆ i := by
  simp only [derivationInProof_90, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Derivation.map_smul, ← Finset.sum_sub_distrib,
    ← smul_sub, subIdentity_240]

theorem valueEqZero_853 (n p : ℕ) (η : Fin n → S.G.Point L) (lam : Fin p → Fin S.ω.g → S.E)
    (C : IntermediateField S.E L) (s : L) (μ : Fin (n * p) → C)
    (hs : ∀ v : Derivation C L L, v s = ∑ i, μ i • derivationInProof_90 S n p η lam (v.restrictScalars S.E) i)
    (v : Derivation C L L) : v s = 0 := by
  classical
  haveI : IsScalarTower S.k C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose o x hx hMulEqLog_2 using fun j => LogForms.Point.existsPointSmul S.homogeneous (η j)
  refine valueEqZero_716 S.homogeneous S.ω (E := C) o x hx s
    (fun j a => ∑ b, μ (finProdFinEquiv (j, b)) * algebraMap S.E C (lam b a)) (fun v' => ?_) v
  rw [hs v']
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [derivationInProof_90, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    aevalIdentity_111 S _ (hMulEqLog_2 j) (hx j), Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply S.E C L, map_mul]
  rw [mul_assoc]
  rfl

end PointLamCondition

theorem lamHaveI : PointLamCondition := by
  intro S L _ _ _ _ n p η lam w
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨Y, hHahnSeriesIdentity, hOneIdentity_12⟩ := PointLamCondition.isAlgebraicEqSum_2 (PointLamCondition.derivationInProof_90 S n p η lam)
    (PointLamCondition.derivationIdentity_80 S n p η lam) (PointLamCondition.valueEqZero_853 S n p η lam)
  have hT : ∀ D i, PointLamCondition.derivationInProof_90 S n p η lam D i = w D (finProdFinEquiv.symm i) := fun _ _ => rfl
  refine ⟨Y, fun s hs => hHahnSeriesIdentity s fun D => ?_, fun μ hμ => ?_⟩
  · obtain ⟨D', hD'⟩ := hs D
    exact ⟨D', funext fun i => by rw [hT, hT]; exact congrFun hD' _⟩
  · obtain ⟨N, t, y, halg, hrep⟩ := hOneIdentity_12 (fun i => μ (finProdFinEquiv.symm i)) fun v' ⟨D, hD⟩ => by
      have hvImpl : w D = fun mulIdentity_23 => algebraMap S.E L (v' (finProdFinEquiv mulIdentity_23)) := funext fun mulIdentity_23 => by
        have := congrFun hD (finProdFinEquiv mulIdentity_23)
        rw [hT, Equiv.symm_apply_apply] at this
        exact this
      have h := hμ _ ⟨D, hvImpl⟩
      rw [← h]
      exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => by simp only [Equiv.apply_symm_apply]
    refine ⟨N, t, y, halg, fun D => ?_⟩
    rw [← hrep D]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun mulIdentity_23 => by simp only [hT, Equiv.symm_apply_apply]

end Corollaries.LogCotangent
