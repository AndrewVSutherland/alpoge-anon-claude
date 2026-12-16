module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SIdentity2
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Shift2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure ClosedBasisSubAppData (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : ClosedSubmoduleSystem
  J : ∀ (κ : Type) [Fintype κ], T'.Sub κ ↪o T.Sub (κ × D)
  subInProof_94 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ SubCondition_2 T ω S
  hRelIdentity_3 : ∀ {κ : Type} [Fintype κ] (A B : T'.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * T'.rel A B
  carrierInProof_7 : ∀ (κ : Type) [Fintype κ], J κ (T'.o.pow κ) = u κ
  castInProof_15 : ∀ {κ : Type} [Fintype κ] (S : T'.Sub κ), S ∈ T'.C κ ↔ J κ S ∈ T.C (κ × D) ∧
    Tendsto (fun φ : ℝ => T.rel (J κ S) (T.scale (-φ) (u κ))) atTop (𝓝 0)
  powMemMul_3 : ∀ (r : ℝ) {κ : Type} [Fintype κ], ∀ S ∈ T'.C κ, J κ (T'.scale r S) = T.scale r (J κ S)
  castInProof_5 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ),
    J κ' (S.map t) = subInProof_33 T ω (toidealMvPowerSeries t) (J κ S)
  matrixSub_13 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ'),
    J κ (S.comap t) = subInProof_70 T ω (toidealMvPowerSeries t) (J κ' S)

namespace ClosedBasisSubAppData
variable {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ}
  (SubalgebraLocCondition : ClosedBasisSubAppData T ω u f)

open Classical in
def fderivIdentity {κ : Type} [Fintype κ] (S : T.Sub (κ × D)) : SubalgebraLocCondition.T'.Sub κ :=
  if h : ∃ A, SubalgebraLocCondition.J κ A = S then h.choose else ⊥

theorem lamIdentity_35 {κ : Type} [Fintype κ] {S : T.Sub (κ × D)} (h : ∃ A, SubalgebraLocCondition.J κ A = S) : SubalgebraLocCondition.J κ (SubalgebraLocCondition.fderivIdentity S) = S := by
  simp only [fderivIdentity, h, ↓reduceDIte]
  exact h.choose_spec

theorem subCondition_4 {κ : Type} [Fintype κ] [DecidableEq κ] (A : SubalgebraLocCondition.T'.Sub κ) : SubCondition_2 T ω (SubalgebraLocCondition.J κ A) :=
  (SubalgebraLocCondition.subInProof_94 _).1 ⟨A, rfl⟩

theorem submoduleSystemSub_34 {κ : Type} [Fintype κ] [DecidableEq κ] {S S' : T.Sub (κ × D)} (h : SubCondition_2 T ω S)
    (h' : SubCondition_2 T ω S') : SubCondition_2 T ω (S ⊔ S') := fun c => by
  have h1 := h c
  have h2 := h' c
  simp only [subInProof_36, subInProof_33] at h1 h2 ⊢
  rw [SubmoduleSystem.Sub.subDirectSumSubmodules]
  exact sup_le_sup h1 h2

theorem leInfSubmoduleSystem_2 {κ : Type} [Fintype κ] [DecidableEq κ] {S S' : T.Sub (κ × D)} (h : SubCondition_2 T ω S)
    (h' : SubCondition_2 T ω S') : SubCondition_2 T ω (S ⊓ S') := fun c => by
  have h1 := h c
  have h2 := h' c
  simp only [subInProof_36, subInProof_33] at h1 h2 ⊢
  exact le_inf ((SubmoduleSystem.Sub.monoIdentity _ inf_le_left).trans h1) ((SubmoduleSystem.Sub.monoIdentity _ inf_le_right).trans h2)

theorem leAntisymmLeIffLeEq {κ : Type} [Fintype κ] (A B : SubalgebraLocCondition.T'.Sub κ) : SubalgebraLocCondition.J κ (A ⊔ B) = SubalgebraLocCondition.J κ A ⊔ SubalgebraLocCondition.J κ B := by
  classical
  obtain ⟨W, hW⟩ := (SubalgebraLocCondition.subInProof_94 (SubalgebraLocCondition.J κ A ⊔ SubalgebraLocCondition.J κ B)).2 (submoduleSystemSub_34 (SubalgebraLocCondition.subCondition_4 A) (SubalgebraLocCondition.subCondition_4 B))
  have hA : A ≤ W := (SubalgebraLocCondition.J κ).le_iff_le.1 (by rw [hW]; exact le_sup_left)
  have hB : B ≤ W := (SubalgebraLocCondition.J κ).le_iff_le.1 (by rw [hW]; exact le_sup_right)
  refine le_antisymm ?_ (sup_le ((SubalgebraLocCondition.J κ).monotone le_sup_left) ((SubalgebraLocCondition.J κ).monotone le_sup_right))
  rw [← hW]
  exact (SubalgebraLocCondition.J κ).monotone (sup_le hA hB)

theorem leAntisymmLeInfEq {κ : Type} [Fintype κ] (A B : SubalgebraLocCondition.T'.Sub κ) : SubalgebraLocCondition.J κ (A ⊓ B) = SubalgebraLocCondition.J κ A ⊓ SubalgebraLocCondition.J κ B := by
  classical
  obtain ⟨W, hW⟩ := (SubalgebraLocCondition.subInProof_94 (SubalgebraLocCondition.J κ A ⊓ SubalgebraLocCondition.J κ B)).2 (leInfSubmoduleSystem_2 (SubalgebraLocCondition.subCondition_4 A) (SubalgebraLocCondition.subCondition_4 B))
  have hA : W ≤ A := (SubalgebraLocCondition.J κ).le_iff_le.1 (by rw [hW]; exact inf_le_left)
  have hB : W ≤ B := (SubalgebraLocCondition.J κ).le_iff_le.1 (by rw [hW]; exact inf_le_right)
  refine le_antisymm (le_inf ((SubalgebraLocCondition.J κ).monotone inf_le_left) ((SubalgebraLocCondition.J κ).monotone inf_le_right)) ?_
  rw [← hW]
  exact (SubalgebraLocCondition.J κ).monotone (le_inf hA hB)

variable {P : Nat.Primes} {ε : ℕ → O} {Γ : Type} [Group Γ]

theorem fderivIdentityEqApp (hT : T.SubmoduleSystemSubCondition P) (hε : IdealSpanCondition_2 P ε) (hu : SubCondition T ω ε u) (a : T.Action Γ) (g : Γ)
    {κ : Type} [Fintype κ] {S : SubalgebraLocCondition.T'.Sub κ} (hS : S ∈ SubalgebraLocCondition.T'.C κ) :
    SubalgebraLocCondition.J κ (SubalgebraLocCondition.fderivIdentity (a.app g (SubalgebraLocCondition.J κ S))) = a.app g (SubalgebraLocCondition.J κ S) ∧ SubalgebraLocCondition.fderivIdentity (a.app g (SubalgebraLocCondition.J κ S)) ∈ SubalgebraLocCondition.T'.C κ := by
  classical
  obtain ⟨hC, hlim⟩ := (SubalgebraLocCondition.castInProof_15 S).1 hS
  have hst : SubCondition_2 T ω (a.app g (SubalgebraLocCondition.J κ S)) := fun c => by
    have h1 := SubalgebraLocCondition.subCondition_4 S c
    simp only [subInProof_36, subInProof_33] at h1 ⊢
    have hm : (SubalgebraLocCondition.J κ S).map (idealMemAdjoin ω (c • (1 : Matrix κ κ O))) ∈ T.C (κ × D) := T.map_mem_C _ _ hC
    rw [← a.map g _ _ hC]
    exact (a.valuationIffComap g hm hC).2 h1
  have hJImpl : SubalgebraLocCondition.J κ (SubalgebraLocCondition.fderivIdentity (a.app g (SubalgebraLocCondition.J κ S))) = a.app g (SubalgebraLocCondition.J κ S) := SubalgebraLocCondition.lamIdentity_35 ((SubalgebraLocCondition.subInProof_94 _).2 hst)
  refine ⟨hJImpl, (SubalgebraLocCondition.castInProof_15 _).2 ⟨?_, ?_⟩⟩
  · rw [hJImpl]
    exact a.mem g _ hC
  · rw [hJImpl]
    have hSpaceMemSubmodule : u κ ∈ T.C (κ × D) := (hu κ).1
    have hfunImpl : (fun φ : ℝ => T.rel (a.app g (SubalgebraLocCondition.J κ S)) (T.scale (-φ) (u κ))) =
        fun φ : ℝ => T.rel (SubalgebraLocCondition.J κ S) (T.scale (-φ) (u κ)) := by
      funext φ
      have h1 : a.app g (T.scale (-φ) (u κ)) = T.scale (-φ) (u κ) := by
        rw [a.scale g (-φ) _ hSpaceMemSubmodule, appIdentity_28 T ω hT hε hu a g]
      calc T.rel (a.app g (SubalgebraLocCondition.J κ S)) (T.scale (-φ) (u κ))
          = T.rel (a.app g (SubalgebraLocCondition.J κ S)) (a.app g (T.scale (-φ) (u κ))) := by rw [h1]
        _ = T.rel (SubalgebraLocCondition.J κ S) (T.scale (-φ) (u κ)) := a.rel g _ hC _ (T.scale_mem_C (-φ) _ hSpaceMemSubmodule)
    rw [hfunImpl]
    exact hlim

open Classical in
def subInProof_173 (a : T.Action Γ) (g : Γ) {κ : Type} [Fintype κ] (S : SubalgebraLocCondition.T'.Sub κ) : SubalgebraLocCondition.T'.Sub κ :=
  if S ∈ SubalgebraLocCondition.T'.C κ then SubalgebraLocCondition.fderivIdentity (a.app g (SubalgebraLocCondition.J κ S)) else S

theorem fderivIdentityIdentity (a : T.Action Γ) (g : Γ) {κ : Type} [Fintype κ] {S : SubalgebraLocCondition.T'.Sub κ} (hS : S ∈ SubalgebraLocCondition.T'.C κ) :
    SubalgebraLocCondition.subInProof_173 a g S = SubalgebraLocCondition.fderivIdentity (a.app g (SubalgebraLocCondition.J κ S)) := by
  unfold subInProof_173
  split_ifs
  rfl

theorem sIdentity_76 (a : T.Action Γ) (g : Γ) {κ : Type} [Fintype κ] {S : SubalgebraLocCondition.T'.Sub κ}
    (hS : S ∉ SubalgebraLocCondition.T'.C κ) : SubalgebraLocCondition.subInProof_173 a g S = S := by
  unfold subInProof_173
  split_ifs
  rfl

variable (hT : T.SubmoduleSystemSubCondition P) (hε : IdealSpanCondition_2 P ε) (hu : SubCondition T ω ε u) (a : T.Action Γ)
include hT hε hu

theorem appIdentity_57 (g : Γ) {κ : Type} [Fintype κ] {S : SubalgebraLocCondition.T'.Sub κ} (hS : S ∈ SubalgebraLocCondition.T'.C κ) :
    SubalgebraLocCondition.J κ (SubalgebraLocCondition.subInProof_173 a g S) = a.app g (SubalgebraLocCondition.J κ S) := by
  rw [SubalgebraLocCondition.fderivIdentityIdentity a g hS]
  exact (SubalgebraLocCondition.fderivIdentityEqApp hT hε hu a g hS).1

theorem appMem_3 (g : Γ) {κ : Type} [Fintype κ] {S : SubalgebraLocCondition.T'.Sub κ} (hS : S ∈ SubalgebraLocCondition.T'.C κ) :
    SubalgebraLocCondition.subInProof_173 a g S ∈ SubalgebraLocCondition.T'.C κ := by
  rw [SubalgebraLocCondition.fderivIdentityIdentity a g hS]
  exact (SubalgebraLocCondition.fderivIdentityEqApp hT hε hu a g hS).2

theorem injectiveAppIdentityEq (g : Γ) {κ : Type} [Fintype κ] {S S' : SubalgebraLocCondition.T'.Sub κ} (hS : S ∈ SubalgebraLocCondition.T'.C κ)
    (hS' : S' ∈ SubalgebraLocCondition.T'.C κ) : SubalgebraLocCondition.subInProof_173 a g (S ⊔ S') = SubalgebraLocCondition.subInProof_173 a g S ⊔ SubalgebraLocCondition.subInProof_173 a g S' := by
  apply (SubalgebraLocCondition.J κ).injective
  rw [SubalgebraLocCondition.appIdentity_57 hT hε hu a g (Sublattice.sup_mem hS hS'), SubalgebraLocCondition.leAntisymmLeIffLeEq, SubalgebraLocCondition.leAntisymmLeIffLeEq,
    SubalgebraLocCondition.appIdentity_57 hT hε hu a g hS, SubalgebraLocCondition.appIdentity_57 hT hε hu a g hS']
  exact a.sup g _ ((SubalgebraLocCondition.castInProof_15 S).1 hS).1 _ ((SubalgebraLocCondition.castInProof_15 S').1 hS').1

theorem injectiveAppIdentityEq_2 (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : SubalgebraLocCondition.T'.Sub ι}
    (hS : S ∈ SubalgebraLocCondition.T'.C ι) : SubalgebraLocCondition.subInProof_173 a g (S.map t) = (SubalgebraLocCondition.subInProof_173 a g S).map t := by
  apply (SubalgebraLocCondition.J κ).injective
  rw [SubalgebraLocCondition.appIdentity_57 hT hε hu a g (SubalgebraLocCondition.T'.map_mem_C t S hS), SubalgebraLocCondition.castInProof_5, SubalgebraLocCondition.castInProof_5, SubalgebraLocCondition.appIdentity_57 hT hε hu a g hS]
  simp only [subInProof_33]
  exact a.map g _ _ ((SubalgebraLocCondition.castInProof_15 S).1 hS).1

theorem comapSubmoduleIdentity_89 (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : SubalgebraLocCondition.T'.Sub ι}
    (hS : S ∈ SubalgebraLocCondition.T'.C ι) {B : SubalgebraLocCondition.T'.Sub κ} (hB : B ∈ SubalgebraLocCondition.T'.C κ) :
    SubalgebraLocCondition.subInProof_173 a g (S ⊓ B.comap t) = SubalgebraLocCondition.subInProof_173 a g S ⊓ (SubalgebraLocCondition.subInProof_173 a g B).comap t := by
  apply (SubalgebraLocCondition.J ι).injective
  rw [SubalgebraLocCondition.appIdentity_57 hT hε hu a g (SubalgebraLocCondition.T'.inf_comap_mem_C t S hS B hB), SubalgebraLocCondition.leAntisymmLeInfEq, SubalgebraLocCondition.leAntisymmLeInfEq, SubalgebraLocCondition.matrixSub_13, SubalgebraLocCondition.matrixSub_13,
    SubalgebraLocCondition.appIdentity_57 hT hε hu a g hS, SubalgebraLocCondition.appIdentity_57 hT hε hu a g hB]
  simp only [subInProof_70]
  exact a.inf_comap g _ _ ((SubalgebraLocCondition.castInProof_15 S).1 hS).1 _ ((SubalgebraLocCondition.castInProof_15 B).1 hB).1

theorem injectiveAppIdentityEq_3 (g : Γ) (r : ℝ) {κ : Type} [Fintype κ] {S : SubalgebraLocCondition.T'.Sub κ} (hS : S ∈ SubalgebraLocCondition.T'.C κ) :
    SubalgebraLocCondition.subInProof_173 a g (SubalgebraLocCondition.T'.scale r S) = SubalgebraLocCondition.T'.scale r (SubalgebraLocCondition.subInProof_173 a g S) := by
  apply (SubalgebraLocCondition.J κ).injective
  rw [SubalgebraLocCondition.appIdentity_57 hT hε hu a g (SubalgebraLocCondition.T'.scale_mem_C r S hS), SubalgebraLocCondition.powMemMul_3 r S hS,
    SubalgebraLocCondition.powMemMul_3 r _ (SubalgebraLocCondition.appMem_3 hT hε hu a g hS), SubalgebraLocCondition.appIdentity_57 hT hε hu a g hS]
  exact a.scale g r _ ((SubalgebraLocCondition.castInProof_15 S).1 hS).1

theorem relIdentity_107 (g : Γ) {κ : Type} [Fintype κ] {S S' : SubalgebraLocCondition.T'.Sub κ} (hS : S ∈ SubalgebraLocCondition.T'.C κ)
    (hS' : S' ∈ SubalgebraLocCondition.T'.C κ) : SubalgebraLocCondition.T'.rel (SubalgebraLocCondition.subInProof_173 a g S) (SubalgebraLocCondition.subInProof_173 a g S') = SubalgebraLocCondition.T'.rel S S' := by
  have key : (f : ℝ≥0∞) * SubalgebraLocCondition.T'.rel (SubalgebraLocCondition.subInProof_173 a g S) (SubalgebraLocCondition.subInProof_173 a g S') = (f : ℝ≥0∞) * SubalgebraLocCondition.T'.rel S S' := by
    rw [← SubalgebraLocCondition.hRelIdentity_3, ← SubalgebraLocCondition.hRelIdentity_3, SubalgebraLocCondition.appIdentity_57 hT hε hu a g hS, SubalgebraLocCondition.appIdentity_57 hT hε hu a g hS']
    exact a.rel g _ ((SubalgebraLocCondition.castInProof_15 S).1 hS).1 _ ((SubalgebraLocCondition.castInProof_15 S').1 hS').1
  rcases Nat.eq_zero_or_pos f with hf | hf
  · subst hf
    have hsub : ∀ A B : SubalgebraLocCondition.T'.Sub κ, A = B := fun A B => by
      apply (SubalgebraLocCondition.J κ).injective
      apply le_antisymm
      · exact T.strict (by rw [SubalgebraLocCondition.hRelIdentity_3]; simp)
      · exact T.strict (by rw [SubalgebraLocCondition.hRelIdentity_3]; simp)
    rw [hsub (SubalgebraLocCondition.subInProof_173 a g S) S, hsub (SubalgebraLocCondition.subInProof_173 a g S') S']
  · have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
    have htop : (f : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top f
    have := congrArg (fun z => (f : ℝ≥0∞)⁻¹ * z) key
    simpa [← mul_assoc, ENNReal.inv_mul_cancel h0 htop] using this

def arithmeticActionImpl : SubalgebraLocCondition.T'.Action Γ where
  app g := SubalgebraLocCondition.subInProof_173 a g
  mem := by
    intro g ι _ S hS
    exact SubalgebraLocCondition.appMem_3 hT hε hu a g hS
  one := by
    intro ι _ S hS
    apply (SubalgebraLocCondition.J ι).injective
    rw [SubalgebraLocCondition.appIdentity_57 hT hε hu a 1 hS]
    exact a.one _ ((SubalgebraLocCondition.castInProof_15 S).1 hS).1
  mul := by
    intro g h ι _ S hS
    apply (SubalgebraLocCondition.J ι).injective
    rw [SubalgebraLocCondition.appIdentity_57 hT hε hu a (g * h) hS, SubalgebraLocCondition.appIdentity_57 hT hε hu a g (SubalgebraLocCondition.appMem_3 hT hε hu a h hS),
      SubalgebraLocCondition.appIdentity_57 hT hε hu a h hS]
    exact a.mul g h _ ((SubalgebraLocCondition.castInProof_15 S).1 hS).1
  rel := by
    intro g ι _ S hS S' hS'
    exact SubalgebraLocCondition.relIdentity_107 hT hε hu a g hS hS'
  o := by
    intro g ι _
    by_cases h : SubalgebraLocCondition.T'.o.pow ι ∈ SubalgebraLocCondition.T'.C ι
    · apply (SubalgebraLocCondition.J ι).injective
      rw [SubalgebraLocCondition.appIdentity_57 hT hε hu a g h, SubalgebraLocCondition.carrierInProof_7]
      classical
      exact appIdentity_28 T ω hT hε hu a g
    · exact SubalgebraLocCondition.sIdentity_76 a g h
  sup := by
    intro g ι _ S hS S' hS'
    exact SubalgebraLocCondition.injectiveAppIdentityEq hT hε hu a g hS hS'
  map := by
    intro g ι κ _ _ t S hS
    exact SubalgebraLocCondition.injectiveAppIdentityEq_2 hT hε hu a g t hS
  inf_comap := by
    intro g ι κ _ _ t S hS B hB
    exact SubalgebraLocCondition.comapSubmoduleIdentity_89 hT hε hu a g t hS hB
  directSum := by
    intro g ι κ _ _ S hS B hB
    classical
    have h1 : S.map (Matrix.fromRows (1 : Matrix ι ι ℤ) (0 : Matrix κ ι ℤ)) ∈ SubalgebraLocCondition.T'.C (ι ⊕ κ) :=
      SubalgebraLocCondition.T'.map_mem_C _ S hS
    have h2 : B.map (Matrix.fromRows (0 : Matrix ι κ ℤ) (1 : Matrix κ κ ℤ)) ∈ SubalgebraLocCondition.T'.C (ι ⊕ κ) :=
      SubalgebraLocCondition.T'.map_mem_C _ B hB
    rw [DepCondition.directSumSubmodulesEqMatrix, DepCondition.directSumSubmodulesEqMatrix, SubalgebraLocCondition.injectiveAppIdentityEq hT hε hu a g h1 h2, SubalgebraLocCondition.injectiveAppIdentityEq_2 hT hε hu a g _ hS,
      SubalgebraLocCondition.injectiveAppIdentityEq_2 hT hε hu a g _ hB]
  scale := by
    intro g r ι _ S hS
    exact SubalgebraLocCondition.injectiveAppIdentityEq_3 hT hε hu a g r hS

end ClosedBasisSubAppData

theorem appIdentity_47 {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P)
    {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε) {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : SubCondition T ω ε u) {f : ℕ} (SubalgebraLocCondition : ClosedBasisSubAppData T ω u f) {Γ : Type} [Group Γ] (a : T.Action Γ) :
    ∃ a' : SubalgebraLocCondition.T'.Action Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ SubalgebraLocCondition.T'.C κ, SubalgebraLocCondition.J κ (a'.app g S) = a.app g (SubalgebraLocCondition.J κ S) :=
  ⟨SubalgebraLocCondition.arithmeticActionImpl hT hε hu a, fun g _ _ _ hS => SubalgebraLocCondition.appIdentity_57 hT hε hu a g hS⟩

end ZeroFreeHalfPlane.Field
