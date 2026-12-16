import P.TranscendenceValuations.PrimeReductionFilters.MonMkQ

set_option autoImplicit false
noncomputable section
namespace PointwiseStopTheory.StopLinTheory
open Submodule Set Module
open UniformBounds.subgroupRingAut
theorem stop {k Ω R τ : Type} [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] {p : ℕ} {C : R →+ R} {Y : R} (h1 : ∀ a b, C (a ^ p * b) = a * C b) [Fact p.Prime] [CharP R p]
    (δ : τ → Derivation k R R) (h4 : ∀ g, ∀ F : Submodule Ω R, (∀ c : Ω, C (c • g) ∈ F) → g ∈ submoduleInProof_12 p C Y F)
    (h5 : ∀ S ≥ submoduleInProof_18 Ω C, (∀ a, ∀ g ∈ S, δ a g ∈ S) → ∀ g ∈ S, C g ^ p * Y ∈ S) (h6Impl : ∀ a, ∀ g ∈ submoduleInProof_18 Ω C, δ a g ∈ submoduleInProof_18 Ω C)
    {F V : Submodule Ω R} {K : ℕ → Submodule Ω R} {ρ J : ℕ} (f : V.FG) (r : finrank Ω V < ρ) (hJBound_3 : ρ ≤ J)
    (ch : ∀ i < ρ, ∀ v ∈ F, ∀ η ∈ K i, v * η ∈ K (i + 1) ∧ ∀ a, δ a v * η ∈ K (i + 1) ∧ v * δ a η ∈ K (i + 1)) (cl : ∀ i ≤ ρ, ∀ g ∈ F ^ (J - i) * K i, C g ∈ V) :
    ∃ n ≤ ρ, submoduleInProof_12 p C Y (submoduleInProof_146 h1 (F ^ (J - n) * K n)) ≤ F ^ (J - n) * K n ⊔ submoduleInProof_18 Ω C := by
  obtain ⟨fVImpl, mvPolynomialInProof_44⟩ := fin (p := p) (C := C) (Y := Y) f
  have lt : ∀ {U U' : Submodule Ω R}, submoduleInProof_18 Ω C ≤ U → U < U' → U' ≤ submoduleInProof_12 p C Y V → zilberPinkConjectureEqToL C U < zilberPinkConjectureEqToL C U' := fun n l q => iffFgFinrankLtFinrankOfLtLt (fVImpl.of_le (map_mono q)) n l
  have valuationLePow : ∀ j ≤ ρ, F ^ (J - j) * K j ⊔ submoduleInProof_18 Ω C ≤ submoduleInProof_12 p C Y V := fun j l => sup_le (fun g m => h4 g _ fun c => cl j l _ (smul_mem _ c m)) le_sup_right
  have argInProof : ∀ j < ρ, J - j = J - (j + 1) + 1 := fun j l => by omega
  have finsuppAntidiagIffDegree : ∀ j < ρ, F ^ (J - j) * K j ⊔ submoduleInProof_18 Ω C ≤ F ^ (J - (j + 1)) * K (j + 1) ⊔ submoduleInProof_18 Ω C := fun j l => sup_le_sup_right (by
    rw [argInProof j l, pow_succ, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le.2 fun v m η q => (ch j l v m η q).1)) _
  obtain ⟨n, b1Impl, b4Impl⟩ : ∃ n, n < ρ ∧ F ^ (J - n) * K n ⊔ submoduleInProof_18 Ω C = F ^ (J - (n + 1)) * K (n + 1) ⊔ submoduleInProof_18 Ω C := by
    by_contra! H
    have : ∀ n ≤ ρ, n ≤ zilberPinkConjectureEqToL C (F ^ (J - n) * K n ⊔ submoduleInProof_18 Ω C) := fun n => by
      induction n with
      | zero => exact fun _ => Nat.zero_le _
      | succ n ih => exact fun l => (ih (by omega)).trans_lt (lt le_sup_right ((finsuppAntidiagIffDegree _ l).lt_of_ne (H n l)) (valuationLePow _ l))
    have c := this ρ le_rfl
    rcases (valuationLePow ρ le_rfl).eq_or_lt with e | l
    · rw [e] at c; omega
    · have := lt le_sup_right l le_rfl
      omega
  refine ⟨n, b1Impl.le, sup_le (span_le.2 ?_) le_sup_right⟩
  rintro _ ⟨_, ⟨g, m, rfl⟩, rfl⟩
  refine h5 _ le_sup_right (fun a g m => ?_) g (mem_sup_left m)
  obtain ⟨g, u, z, v, rfl⟩ := mem_sup.1 m
  rw [map_add, b4Impl]
  refine add_mem (mem_sup_left ?_) (mem_sup_right (h6Impl a z v))
  rw [argInProof _ b1Impl] at u
  refine Submodule.mul_induction_on (C := fun g => δ a g ∈ F ^ (J - (n + 1)) * K (n + 1)) u (fun x c η q => ?_) fun _ _ p q => map_add (δ a) _ _ ▸ add_mem p q
  rw [(δ a).leibniz, smul_eq_mul, smul_eq_mul, mul_comm η]
  refine add_mem ?_ ?_
  · have : F * span Ω {δ a η} ≤ K (n + 1) := mul_le.2 fun v m z l => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 l
      exact mul_smul_comm c v _ ▸ smul_mem _ c ((ch _ b1Impl v m η q).2 a).2
    refine mul_le_mul' le_rfl this ?_
    rw [← mul_assoc, ← pow_succ]
    exact mul_mem_mul c (subset_span rfl)
  · have : span Ω (δ a '' F) * span Ω {η} ≤ K (n + 1) := by
      rw [span_mul_span]
      refine span_le.2 ?_
      rintro _ ⟨_, ⟨v, m, rfl⟩, _, rfl, rfl⟩
      exact ((ch _ b1Impl v m _ q).2 a).1
    refine mul_le_mul' le_rfl this ?_
    rw [← mul_assoc]
    exact mul_mem_mul (spanMembership_7 _ F _ x c) (subset_span rfl)
end PointwiseStopTheory.StopLinTheory
