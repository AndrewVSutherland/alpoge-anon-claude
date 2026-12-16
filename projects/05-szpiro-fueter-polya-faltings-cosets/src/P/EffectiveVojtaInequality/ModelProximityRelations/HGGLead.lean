module
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition
public import P.EffectiveVojtaInequality.HeightBounds.ExistsMulMemOfAlgebraMapMemMap

public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open MvPolynomial Arithmetic.V.valuationInProof Arithmetic.V.valuationInProof.SystemLeadCondition_3

variable {S : System} {lead : S.B → S.σ}

private def mvPolynomialInProof_775 (S : System) (lead : S.B → S.σ) (s : S.σ) : MvPolynomial S.σ ℤ :=
  if lead (S.β (.inl s)) = s then 1 else X s

private theorem aevalIdentityNeZero_6 (hl : S.InlLeadCondition_2 lead) {H : MvPolynomial (S.LeadInlCarrier lead) ℤ}
    (hH : H ≠ 0) : aevalIdentity_19 S lead (rename Subtype.val H) ≠ 0 := by
  intro h0
  have hy : ∀ s, mvPolynomialInProof_775 S lead (lead (S.β (.inl s))) = 1 := fun s => by
    simp [mvPolynomialInProof_775, hl s]
  have key := aevalIdentity_38 (mvPolynomialInProof_775 S lead) hy (rename Subtype.val H)
  have hvalImpl : (mvPolynomialInProof_775 S lead ∘ Subtype.val : S.LeadInlCarrier lead → _) = X ∘ Subtype.val :=
    funext fun t => by simp [mvPolynomialInProof_775, t.2]
  rw [h0, map_zero, aeval_rename, hvalImpl] at key
  refine hH (rename_injective _ Subtype.val_injective ?_)
  rw [map_zero, rename_eq_aeval]
  exact key.symm

private theorem aevalIdentityLeTotalDegree (p : MvPolynomial S.σ ℤ) :
    (aevalIdentity_19 S lead p).totalDegree ≤ (Fintype.card S.σ + 1) * p.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun α hα => (totalDegree_monomial_le _ _).trans ?_)
  change Finsupp.degree (α + univImageFinsupp S lead p.totalDegree α) ≤ _
  have hα : Finsupp.degree α ≤ p.totalDegree := le_totalDegree hα
  have hcard : (univImage_8 S).card ≤ Fintype.card S.σ := Finset.card_image_le
  rw [map_add, univImageFinsupp, map_sum]
  simp only [Finsupp.degree_single]
  calc _ ≤ p.totalDegree + ∑ _b ∈ univImage_8 S, p.totalDegree :=
        add_le_add hα (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _)
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      nlinarith

private theorem aevalIdentityLeSupport (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((aevalIdentity_19 S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [aevalIdentity_19, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

private theorem renameEqSupport {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) : ∑ α ∈ (rename f p).support, ((rename f p).coeff α).natAbs =
      ∑ α ∈ p.support, (p.coeff α).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

private theorem powBoundInProof_395 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    (g + 2) ^ (g + 2) ≤ G' g := by
  have hidImpl : id ≤ G := fun b =>
    (Nat.le_self_pow (by omega) b).trans ((Nat.pow_le_pow_left (by omega) _).trans (hG.1.2 b))
  calc (g + 2) ^ (g + 2) ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le hidImpl 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

theorem hGGLead : LiftCondition_46 := by
  intro G G' hG S lead g hl hσ F _ x hx ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩
  have hpowImpl := powBoundInProof_395 hG g
  refine ⟨aevalIdentity_19 S lead (rename Subtype.val H), aevalIdentityNeZero_6 hl hH0,
    ⟨⟨_, aevalIdentityGtUnivImage hl _⟩, ?_, fun γ => ?_⟩, ?_⟩
  · calc _ ≤ (Fintype.card S.σ + 1) * (rename Subtype.val H).totalDegree :=
          aevalIdentityLeTotalDegree _
      _ ≤ (g + 2) * (g + 2) :=
        Nat.mul_le_mul (by omega) (((totalDegree_rename_le _ _).trans boundedDegree_138.1).trans (by omega))
      _ = (g + 2) ^ 2 := (sq _).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans hpowImpl
  · refine (aevalIdentityLeSupport _ γ).trans ?_
    rw [renameEqSupport Subtype.val_injective]
    calc _ ≤ 2 ^ g := boundedDegree_138.2
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans hpowImpl
  · rw [aevalIdentity_38 _ (fun s => hx.2 s), aeval_rename]
    exact hAevalIdentity_5

end Arithmetic.V.EffectiveForm.HeightBounds
