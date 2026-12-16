module
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition
public import P.EffectiveVojtaInequality.HeightBounds.ExistsMulMemOfAlgebraMapMemMap

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open Arithmetic.V.EffectiveForm Arithmetic.V.valuationInProof Arithmetic.V.valuationInProof.SystemLeadCondition_3 IsWeightedHomogeneousLogHeightTheory MvPolynomial

namespace SystemLeadCondition

theorem powBoundInProof_278 {G : ℕ → ℕ} (hG : ValuationCondition G) (b k : ℕ) : G b ≤ G^[k + 1] b := by
  have hb : b ≤ G b := (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hG.1 (hb.trans ih)

theorem powBoundInProof_395 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : (g + 2) ^ (g + 2) ≤ G' g :=
  (h.1.2 g).trans ((powBoundInProof_278 h.1 g 98).trans (h.2 g))

theorem addLePow_48 (g : ℕ) : g + g * g ≤ (g + 2) ^ (g + 2) ∧ 2 ^ g ≤ (g + 2) ^ (g + 2) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨le_trans (by nlinarith) h2, ?_⟩
  calc 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

variable {S : System} {lead : S.B → S.σ}

theorem leadLeCard (D : ℕ) (α : S.σ →₀ ℕ) :
    (univImageFinsupp S lead D α).degree ≤ Fintype.card S.σ * D := by
  rw [univImageFinsupp, map_sum]
  simp only [Finsupp.degree_single]
  calc ∑ b ∈ univImage_8 S, (D - Finsupp.weight (singleInl_2 S) α b) ≤ ∑ _b ∈ univImage_8 S, D :=
        Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = (univImage_8 S).card * D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card S.σ * D := by
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_image_le).trans (by rw [Finset.card_univ])

theorem aevalIdentityLeTotalDegree (p : MvPolynomial S.σ ℤ) :
    (aevalIdentity_19 S lead p).totalDegree ≤ p.totalDegree + Fintype.card S.σ * p.totalDegree := by
  rw [aevalIdentity_19]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change (α + univImageFinsupp S lead p.totalDegree α).degree ≤ _
  rw [map_add]
  exact Nat.add_le_add (le_totalDegree hα) (leadLeCard _ α)

theorem aevalIdentityLeSupport (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((aevalIdentity_19 S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [aevalIdentity_19, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

theorem renameEqSupport_2 {ι τ : Type} [DecidableEq τ] {f : ι → τ} (hf : Function.Injective f)
    (H : MvPolynomial ι ℤ) :
    ∑ α ∈ (rename f H).support, ((rename f H).coeff α).natAbs = ∑ α ∈ H.support, (H.coeff α).natAbs := by
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

def mvPolynomialPolynomial_5 (S : System) (lead : S.B → S.σ) : S.σ → MvPolynomial (S.LeadInlCarrier lead) ℤ :=
  fun s => if h : lead (S.β (.inl s)) ≠ s then X ⟨s, h⟩ else 1

theorem aevalIdentity_361 (hl : S.InlLeadCondition_2 lead) (H : MvPolynomial (S.LeadInlCarrier lead) ℤ) :
    aeval (mvPolynomialPolynomial_5 S lead) (aevalIdentity_19 S lead (rename Subtype.val H)) = H := by
  erw [aevalIdentity_38 (lead := lead)]
  · rw [aeval_rename]
    conv_rhs => rw [← aeval_X_left_apply H]
    congr 2
    funext t
    simp [mvPolynomialPolynomial_5, t.2]
  · intro s
    simp [mvPolynomialPolynomial_5, hl s]

end SystemLeadCondition

open SystemLeadCondition in
theorem hGGLead : LiftCondition_46 := by
  intro G G' hGG' S lead g hl hg F _ x hx ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩
  have hpowImpl := powBoundInProof_395 hGG' g
  have finsuppSingle_53 := addLePow_48 g
  refine ⟨aevalIdentity_19 S lead (rename Subtype.val H), ?_, ⟨⟨_, aevalIdentityGtUnivImage hl _⟩, ?_, ?_⟩, ?_⟩
  · intro h0
    apply hH0
    rw [← aevalIdentity_361 hl H, h0, map_zero]
  · refine (aevalIdentityLeTotalDegree _).trans ?_
    have hd : (rename Subtype.val H).totalDegree ≤ g := (totalDegree_rename_le _ _).trans boundedDegree_138.1
    calc (rename Subtype.val H).totalDegree + Fintype.card S.σ * (rename Subtype.val H).totalDegree
        ≤ g + g * g := Nat.add_le_add hd (Nat.mul_le_mul hg hd)
      _ ≤ G' g := finsuppSingle_53.1.trans hpowImpl
  · intro γ
    refine (aevalIdentityLeSupport _ γ).trans ?_
    rw [renameEqSupport_2 Subtype.val_injective]
    exact boundedDegree_138.2.trans (finsuppSingle_53.2.trans hpowImpl)
  · rw [aevalIdentity_38 (lead := lead) _ (fun s => hx.2 s), aeval_rename]
    exact hAevalIdentity_5

end Arithmetic.V.EffectiveForm.HeightBounds
