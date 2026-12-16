module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SublatticeSubEqENNReal
public import P.IntegralSubmoduleSystems.ScalarRestriction.ExistsSublatticeSub
public import P.IntegralSubmoduleSystems.ScalarRestriction.TendstoGtRel
public import P.IntegralSubmoduleSystems.ScalarRestriction.SublatticeSubMembership
public import P.IntegralSubmoduleSystems.ScalarRestriction.InfMemSubringClosureEq
public import P.IntegralSubmoduleSystems.ScalarRestriction.CardIdentity

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace NeTopOfLeNeTopAddNeTopTheory
variable {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {f : ℕ}

def closedInProof_24 (hf : 0 < f) (isoInProof_2 : ClosedBasisSubIsoData T ω f) (B : ClosedBasisSubPureData T ω f) : ClosedSubmoduleSystem where
  toCompleteMeasuredSubmoduleSystem := isoInProof_2.Q
  o := isoInProof_2.subInProof_41 B
  L := sublatticeSub_2 isoInProof_2 B
  pow_mem := sublatticeSubMembership_2
  fin := relDistinct_29 hf
  inf_comap_mem := comapSubmoduleMembership_5
  map_sup_mem := hASublatticeSubMem
  map_mem' t s h := by classical exact comapSubmoduleMembership_4 t s h
  directSum_mem := sublatticeSubMembership_7
  closed A A' hA h := tendstoRelMem hf A A' hA h
  shift := sublatticeSub_4 isoInProof_2 B
  shift_add s t κ _ A := sublatticeSubIdentity_8 s t κ A
  rel_shift_shift s κ _ A A' := relIdentity_88 hf s κ A A'
  pow_le_shift_and_rel_eq s κ _ hs := sublatticeSubEqENNReal hf s κ hs
  shift_map_sup s {ι κ} _ _ t A A' := by
    change subInProof_43 isoInProof_2 (-s) (A.1.map t ⊔ A'.1) = (subInProof_43 isoInProof_2 (-s) A.1).map t ⊔ subInProof_43 isoInProof_2 (-s) A'.1
    rw [injectiveSublatticeSubEq _ (sublatticeSubMembership_15 t _ A.2.1) A'.2.1, injectiveCastEqEq _ t A.2.1]
  shift_inf_comap s {ι κ} _ _ t A A' := by
    change subInProof_43 isoInProof_2 (-s) (A.1 ⊓ A'.1.comap t) = subInProof_43 isoInProof_2 (-s) A.1 ⊓ (subInProof_43 isoInProof_2 (-s) A'.1).comap t
    exact comapSubmoduleIdentity_70 _ t A.2.1 A'.2.1
  shift_map_and_comap r {ι κ} _ _ _ t s h A := by
    classical
    exact ⟨injectiveCastEqEq _ t A.2.1, comapSubmoduleIdentity_83 _ h A.2.1⟩
  shift_directSum r {ι κ} _ _ A A' := by
    change subInProof_43 isoInProof_2 (-r) (A.1.directSum A'.1) = (subInProof_43 isoInProof_2 (-r) A.1).directSum (subInProof_43 isoInProof_2 (-r) A'.1)
    exact directSumSubmodulesIdentity_18 _ A.2.1 A'.2.1
  C := sublatticeSub isoInProof_2 B
  L_le_C := sublatticeSubBound
  bot_mem' _ _ := subMemSublatticeSub
  map_mem_C := sublatticeSubMembership_15
  inf_comap_mem_C := sublatticeSubMembership_11
  directSum_mem_C := sublatticeSubMembership_12
  scale r := fun A => subInProof_43 isoInProof_2 r A
  scale_mem_C r := fun S hS => sublatticeSubMembership hS r
  scale_eq_shift_neg t := fun A => by
    change subInProof_43 isoInProof_2 t A.1 = subInProof_43 isoInProof_2 (-(-t)) A.1
    rw [neg_neg]
  scale_le t ht := fun S hS => sBound_19 t ht S hS
  scale_sup_scale t φ := fun S hS => subIdentity_152 t φ S hS
  sup_scale_mem_L φ := fun S hS => sublatticeSub_8 φ S hS
  rel_eq_iSup_rel_sup_scale := sublatticeSubEqRel hf
  limit S hS h := existsSublatticeSub_2 hf S hS h
  tails := tendstoGtRel_17 hf

variable {isoInProof_2 : ClosedBasisSubIsoData T ω f} {B : ClosedBasisSubPureData T ω f} {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem isoIdentity_3 (t : Matrix κ' κ O) (S : isoInProof_2.Q.toSubmoduleSystem.Sub κ) :
    isoInProof_2.J κ' (isoInProof_2.iso κ' (((isoInProof_2.iso κ).symm S).map t)) = subInProof_33 T ω t (isoInProof_2.J κ S) := by
  have h := isoInProof_2.matrixSub_4 t ((isoInProof_2.iso κ).symm S)
  rwa [OrderIso.apply_symm_apply] at h

theorem isoIdentity_2 (t : Matrix κ' κ O) (S : isoInProof_2.Q.toSubmoduleSystem.Sub κ') :
    isoInProof_2.J κ (isoInProof_2.iso κ (((isoInProof_2.iso κ').symm S).comap t)) = subInProof_70 T ω t (isoInProof_2.J κ' S) := by
  have h := isoInProof_2.matrixSub_10 t ((isoInProof_2.iso κ').symm S)
  rwa [OrderIso.apply_symm_apply] at h

theorem isoMemSublatticeSub (t : Matrix κ' κ O) : ∀ S ∈ sublatticeSub isoInProof_2 B κ, isoInProof_2.iso κ' (((isoInProof_2.iso κ).symm S).map t) ∈ sublatticeSub isoInProof_2 B κ' := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [isoIdentity_3]
  exacts [T.map_mem_C _ _ hS.1, ClosedBasisSubPureData.subalgebraInProof.optionEquivLeftEqAeval_3 B hS.2 t]

theorem sublatticeSubMembership_9 (t : Matrix κ' κ O) : ∀ S ∈ sublatticeSub isoInProof_2 B κ, ∀ S' ∈ sublatticeSub isoInProof_2 B κ',
    S ⊓ isoInProof_2.iso κ (((isoInProof_2.iso κ').symm S').comap t) ∈ sublatticeSub isoInProof_2 B κ := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [isoInProof_2.leAntisymmLeInfEq, isoIdentity_2]
  exacts [T.inf_comap_mem_C _ _ hS.1 _ hS'.1, ClosedBasisSubPureData.subalgebraInProof.mono B hS.2 inf_le_left]

theorem isoIdentity_4 (r : ℝ) (t : Matrix κ' κ O) {S : isoInProof_2.Q.toSubmoduleSystem.Sub κ} (hS : S ∈ sublatticeSub isoInProof_2 B κ) :
    subInProof_43 isoInProof_2 r (isoInProof_2.iso κ' (((isoInProof_2.iso κ).symm S).map t)) = isoInProof_2.iso κ' (((isoInProof_2.iso κ).symm (subInProof_43 isoInProof_2 r S)).map t) := by
  apply (isoInProof_2.J κ').injective
  rw [sIdentityEq_3 (isoMemSublatticeSub t S hS), isoIdentity_3, isoIdentity_3, sIdentityEq_3 hS]
  exact ClosedSubmoduleSystem.mapMatrixEqUnits _ _ hS.1

theorem isoIdentity_5 (r : ℝ) (t : Matrix κ' κ O) {S : isoInProof_2.Q.toSubmoduleSystem.Sub κ} (hS : S ∈ sublatticeSub isoInProof_2 B κ)
    {S' : isoInProof_2.Q.toSubmoduleSystem.Sub κ'} (hS' : S' ∈ sublatticeSub isoInProof_2 B κ') :
    subInProof_43 isoInProof_2 r (S ⊓ isoInProof_2.iso κ (((isoInProof_2.iso κ').symm S').comap t)) =
      subInProof_43 isoInProof_2 r S ⊓ isoInProof_2.iso κ (((isoInProof_2.iso κ').symm (subInProof_43 isoInProof_2 r S')).comap t) := by
  apply (isoInProof_2.J κ).injective
  rw [sIdentityEq_3 (sublatticeSubMembership_9 t S hS S' hS'), isoInProof_2.leAntisymmLeInfEq, isoInProof_2.leAntisymmLeInfEq, isoIdentity_2, isoIdentity_2, sIdentityEq_3 hS, sIdentityEq_3 hS']
  exact ClosedSubmoduleSystem.comapSubmoduleIdentity_8 _ _ hS.1 hS'.1

theorem isoBound (t : Matrix κ' κ O) :
    isoInProof_2.iso κ' (((isoInProof_2.iso κ).symm ((isoInProof_2.subInProof_41 B).pow κ)).map t) ≤ (isoInProof_2.subInProof_41 B).pow κ' := by
  rw [← (isoInProof_2.J κ').le_iff_le, isoIdentity_3, hAEq_2, hAEq_2]
  exact B.op t

end NeTopOfLeNeTopAddNeTopTheory

theorem uIdentity_23 [IsDedekindDomain O] {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {P : Nat.Primes}
    (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hvalImpl : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal O), idealInProof_68.IsPrime → ((P : ℕ) : O) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → ε N ∈ idealInProof_68 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (hdetImpl : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ B : ClosedBasisSubPureData T ω f, B.u = u := by
  classical
  have hε' : IdealSpanCondition_2 P (fun N => 1 - ε N) := by
    intro N
    obtain ⟨h1, h2⟩ := hε N
    refine ⟨?_, ?_⟩
    · have e : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
      rw [e]
      exact h1
    · have e : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
      rw [e]
      exact neg_mem_iff.mpr h2
  obtain ⟨u', hu'⟩ := existsSubCondition T ω hT hε'
  exact ⟨{ u := u, u' := u'
           pure := fun κ _ => (subCondition T ω hT hε hu).1
           pure' := fun κ _ => (subCondition T ω hT hε' hu').1
           intermediateFieldAlgebraicNumbers := fun κ _ _ => (subCondition T ω hT hε hu).2
           subCondition_3 := fun κ _ _ => (subCondition T ω hT hε' hu').2
           op := fun t => isPrimeLe T ω hT hε hu t
           sup := fun κ _ => (botIdentity_9 T ω hT hε hu hu').1
           inf := fun κ _ => (botIdentity_9 T ω hT hε hu hu').2
           rk := fun κ _ => cardIdentity_106 hT hε 𝔓 val hvalImpl hP hSubMemPow hε0 hu f hf hcard hdetImpl κ }, rfl⟩

end ZeroFreeHalfPlane.Field
