module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.RelIdentity

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem matrixClosedLe (a : O) : subInProof_36 T ω a (T.o.pow (κ × D)) ≤ T.o.pow (κ × D) := by
  have h := StrictSupLeSupRightTheory.supEqRightSubmoduleSystemLe (T := T) (0 : ℝ) (idealMemAdjoin ω (a • (1 : Matrix κ κ O)))
  rw [ClosedSubmoduleSystem.sIdentity ClosedSubmoduleSystem.hSSIdentityMem] at h
  exact h

theorem powNeZeroNeZeroLe {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {a b : O} (N : ℕ)
    (h : a - b ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    subInProof_36 T ω a (T.o.pow (κ × D)) ≤ subInProof_36 T ω b (T.o.pow (κ × D)) ⊔ T.scale N (T.o.pow (κ × D)) := by
  have h2 := PadicValIntPureTheory.padicValIntBound (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := idealMemAdjoin ω (a • (1 : Matrix κ κ O))) (t' := idealMemAdjoin ω (b • (1 : Matrix κ κ O)))
    (fun k i => powDvdMatrix_3 ω h k i) (le_refl (T.o.pow (κ × D)))
  rw [padicValIntEqN_2] at h2
  exact h2

theorem subZeroSupLeLe {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {a : O} (N : ℕ)
    (h : a ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    subInProof_36 T ω a (T.o.pow (κ × D)) ≤ T.scale N (T.o.pow (κ × D)) := by
  refine (powNeZeroNeZeroLe T ω hT (b := 0) N (by rwa [sub_zero])).trans (sup_le ?_ le_rfl)
  rw [botIdentity_38]
  exact bot_le

theorem hprodIdealLe [IsDedekindDomain O] {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P)
    (hradImpl : ∀ (N : ℕ) (a : O), (∀ 𝔔 : Ideal O, 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → a ∈ 𝔔 ^ N) →
      a ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {𝔓 idealInProof_68 : Ideal O} [𝔓.IsPrime] [idealInProof_68.IsPrime] (hP' : ((P : ℕ) : O) ∈ idealInProof_68) (hNeInProof : idealInProof_68 ≠ 𝔓) {ε ε' : ℕ → O}
    (hε : IdealSpanCondition_2 P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε N ∈ 𝔔 ^ N)
    (hε' : IdealSpanCondition_2 P ε') (hSubMemPow_2 : ∀ N : ℕ, ε' N - 1 ∈ idealInProof_68 ^ N)
    (hε'0 : ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ idealInProof_68 → ε' N ∈ 𝔔 ^ N)
    {v u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hvImpl : SubCondition T ω ε' v)
    (hu' : SubCondition T ω (fun N => 1 - ε N) u') :
    v κ ≤ u' κ := by
  have hprodImpl : ∀ N : ℕ, ε' N * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N =>
    hradImpl N _ fun 𝔔 isPrimeInProof_26 primesOverInProof => by
      by_cases h : 𝔔 = 𝔓
      · have hByIdentity_201 : ((P : ℕ) : O) ∈ 𝔓 := h ▸ primesOverInProof
        rw [h]
        exact Ideal.mul_mem_right _ _ (hε'0 N 𝔓 inferInstance hByIdentity_201 hNeInProof.symm)
      · exact Ideal.mul_mem_left _ _ (hε0 N 𝔔 isPrimeInProof_26 primesOverInProof h)
  refine ClosedSubmoduleSystem.sBound (hvImpl κ).1 (hu' κ).1 fun N => ?_
  show v κ ≤ u' κ ⊔ T.scale (N : ℝ) (T.o.pow (κ × D))
  rw [(hu' κ).2 N]
  show v κ ≤ subInProof_36 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.scale (N : ℝ) (T.o.pow (κ × D))
  have hv1 : v κ ≤ subInProof_36 T ω (ε' N) (T.o.pow (κ × D)) ⊔ T.scale (N : ℝ) (T.o.pow (κ × D)) := by
    rw [← (hvImpl κ).2 N]
    exact le_sup_left
  refine hv1.trans (sup_le ?_ le_sup_right)
  calc subInProof_36 T ω (ε' N) (T.o.pow (κ × D))
      ≤ subInProof_36 T ω (ε' N) (subInProof_36 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ subInProof_36 T ω (ε N) (T.o.pow (κ × D))) :=
        submoduleSystemSubLe_6 T ω _ (xBound_14 T ω (1 - ε N) (ε N) (sub_add_cancel _ _) _)
    _ = subInProof_36 T ω ((1 - ε N) * ε' N) (T.o.pow (κ × D)) ⊔ subInProof_36 T ω (ε' N * ε N) (T.o.pow (κ × D)) := by
        rw [submoduleSystemSubEq_4, mulIdentity_785, mulIdentity_785, mul_comm (ε' N) (1 - ε N)]
    _ ≤ subInProof_36 T ω (1 - ε N) (T.o.pow (κ × D)) ⊔ T.scale (N : ℝ) (T.o.pow (κ × D)) := by
        refine sup_le_sup ?_ (subZeroSupLeLe T ω hT N (hprodImpl N))
        rw [← mulIdentity_785]
        exact submoduleSystemSubLe_6 T ω _ (matrixClosedLe T ω _)

theorem submoduleSystemSub_36 {S S' : T.Sub (κ × D)} (hS : SubCondition_2 T ω S) (hS' : SubCondition_2 T ω S') :
    SubCondition_2 T ω (S ⊓ S') := fun a =>
  (SubmoduleSystem.Sub.leInfInfLeLeftLe _ _ _).trans (inf_le_inf (hS a) (hS' a))

theorem relBound_52 [IsDedekindDomain O] {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P)
    (hradImpl : ∀ (N : ℕ) (a : O), (∀ 𝔔 : Ideal O, 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → a ∈ 𝔔 ^ N) →
      a ∈ Ideal.span {((P : ℕ) : O) ^ N})
    (s : Finset (Ideal O)) (hs : ∀ 𝔓 ∈ s, 𝔓.IsPrime ∧ ((P : ℕ) : O) ∈ 𝔓) (ε : Ideal O → ℕ → O)
    (hε : ∀ 𝔓 ∈ s, IdealSpanCondition_2 P (ε 𝔓)) (hSubMemPow : ∀ 𝔓 ∈ s, ∀ N : ℕ, ε 𝔓 N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ 𝔓 ∈ s, ∀ (N : ℕ) (𝔔 : Ideal O), 𝔔.IsPrime → ((P : ℕ) : O) ∈ 𝔔 → 𝔔 ≠ 𝔓 → ε 𝔓 N ∈ 𝔔 ^ N)
    (u : Ideal O → ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (hu : ∀ 𝔓 ∈ s, SubCondition T ω (ε 𝔓) (u 𝔓))
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSMembership_2 : SubCondition_2 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (infLeRightInProof : SubCondition_2 T ω S') (hLe_115 : S' ≤ T.o.pow (κ × D)) :
    ∑ 𝔓 ∈ s, T.rel (S ⊓ u 𝔓 κ) (S' ⊓ u 𝔓 κ) ≤ T.rel S S' := by
  classical
  revert S S' hS hSMembership_2 hSo hS' infLeRightInProof hLe_115 hs hε hSubMemPow hε0 hu
  induction s using Finset.induction_on with
  | empty => intros; simp
  | @insert 𝔓 s hIdealMembership ih =>
    intro hs hε hSubMemPow hε0 hu S S' hS hSMembership_2 hSo hS' infLeRightInProof hLe_115
    have hInsertEqMemInsertSelf : 𝔓 ∈ insert 𝔓 s := Finset.mem_insert_self _ _
    have ms : ∀ 𝔔 ∈ s, 𝔔 ∈ insert 𝔓 s := fun 𝔔 h => Finset.mem_insert_of_mem h
    haveI : 𝔓.IsPrime := (hs 𝔓 hInsertEqMemInsertSelf).1
    obtain ⟨u', hu'⟩ := existsSubCondition T ω hT (subGt_19 (hε 𝔓 hInsertEqMemInsertSelf))
    have hSubmoduleIdentity_52 := subCondition T ω hT (subGt_19 (hε 𝔓 hInsertEqMemInsertSelf)) hu' (κ := κ)
    have hle : ∀ 𝔔 ∈ s, u 𝔔 κ ≤ u' κ := by
      intro 𝔔 isPrimeInProof_26
      haveI : 𝔔.IsPrime := (hs 𝔔 (ms 𝔔 isPrimeInProof_26)).1
      have hNeInProof : 𝔔 ≠ 𝔓 := fun e => hIdealMembership (e ▸ isPrimeInProof_26)
      exact hprodIdealLe T ω hT hradImpl (hs 𝔔 (ms 𝔔 isPrimeInProof_26)).2 hNeInProof (hε 𝔓 hInsertEqMemInsertSelf) (hSubMemPow 𝔓 hInsertEqMemInsertSelf) (hε0 𝔓 hInsertEqMemInsertSelf)
        (hε 𝔔 (ms 𝔔 isPrimeInProof_26)) (hSubMemPow 𝔔 (ms 𝔔 isPrimeInProof_26)) (hε0 𝔔 (ms 𝔔 isPrimeInProof_26)) (hu 𝔔 (ms 𝔔 isPrimeInProof_26)) hu'
    have hrw : ∀ 𝔔 ∈ s, T.rel (S ⊓ u 𝔔 κ) (S' ⊓ u 𝔔 κ)
        = T.rel ((S ⊓ u' κ) ⊓ u 𝔔 κ) ((S' ⊓ u' κ) ⊓ u 𝔔 κ) := by
      intro 𝔔 isPrimeInProof_26
      rw [inf_assoc S, inf_assoc S', inf_eq_right.mpr (hle 𝔔 isPrimeInProof_26)]
    have hihImpl := ih (fun 𝔔 h => hs 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hε 𝔔 (ms 𝔔 h))
      (fun 𝔔 h => hSubMemPow 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hε0 𝔔 (ms 𝔔 h)) (fun 𝔔 h => hu 𝔔 (ms 𝔔 h))
      (S ⊓ u' κ) (S' ⊓ u' κ) ((T.C _).inf_mem hS (hu' κ).1) (submoduleSystemSub_36 T ω hSMembership_2 hSubmoduleIdentity_52.2)
      (inf_le_left.trans hSo) ((T.C _).inf_mem hS' (hu' κ).1) (submoduleSystemSub_36 T ω infLeRightInProof hSubmoduleIdentity_52.2)
      (inf_le_left.trans hLe_115)
    rw [Finset.sum_insert hIdealMembership, Finset.sum_congr rfl hrw,
      relIdentity_20 T ω hT (hε 𝔓 hInsertEqMemInsertSelf) (hu 𝔓 hInsertEqMemInsertSelf) hu' S S' hS hSMembership_2 hSo hS' infLeRightInProof hLe_115]
    exact add_le_add le_rfl hihImpl

end ZeroFreeHalfPlane.Field
