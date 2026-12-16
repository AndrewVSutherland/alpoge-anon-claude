module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SIdentity2
public import P.IntegralSubmoduleSystems.ScalarRestriction.Closed
public import P.IntegralSubmoduleSystems.ScalarRestriction.ArithmeticAction

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure ClosedBasisPrimesIsoData (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O) (P : Nat.Primes) (𝔓 : Ideal O)
    (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : ClosedSubmoduleSystem
  isoInProof : MeasuredSubmoduleSystem.{0} O
  iso : ∀ (κ : Type) [Fintype κ], isoInProof.toSubmoduleSystem.Sub κ ≃o T'.Sub κ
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
  matrixSub_4 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ),
    J κ' (iso κ' (((iso κ).symm S).map t)) = subInProof_33 T ω t (J κ S)
  matrixSub_10 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ'),
    J κ (iso κ (((iso κ').symm S).comap t)) = subInProof_70 T ω t (J κ' S)
  hRelIdentity_4 : ∀ {κ : Type} [Fintype κ] (A B : isoInProof.toSubmoduleSystem.Sub κ), T'.rel (iso κ A) (iso κ B) = isoInProof.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : isoInProof.toSubmoduleSystem.Sub κ),
    iso κ' (A.map (toidealMvPowerSeries t)) = (iso κ A).map t
  matrixSub_5 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : isoInProof.toSubmoduleSystem.Sub κ'),
    iso κ (B.comap (toidealMvPowerSeries t)) = (iso κ' B).comap t
  subInProof_101 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : isoInProof.toSubmoduleSystem.Sub κ) (B : isoInProof.toSubmoduleSystem.Sub κ'),
    iso (κ ⊕ κ') (A.directSum B) = (iso κ A).directSum (iso κ' B)
  matrixInProof_159 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T'.C κ'
  matrixInProof_308 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ, ∀ S' ∈ T'.C κ',
    S ⊓ iso κ (((iso κ').symm S').comap t) ∈ T'.C κ
  powMembership_5 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    T'.scale r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T'.scale r S)).map t)
  matrixInProof_312 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    ∀ S' ∈ T'.C κ', T'.scale r (S ⊓ iso κ (((iso κ').symm S').comap t)) =
      T'.scale r S ⊓ iso κ (((iso κ').symm (T'.scale r S')).comap t)
  matrixInProof_271 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T'.o.pow κ)).map t) ≤ T'.o.pow κ'
  val : O → ℕ
  algebraMapInProof_8 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  hOneIdentity_6 : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T'.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T'.scale (val a : ℝ) S

namespace ClosedBasisPrimesIsoData
variable {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {P : Nat.Primes} {𝔓 : Ideal O}
  {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (logIdeal_4 : ClosedBasisPrimesIsoData T ω P 𝔓 u f)

open Classical in
def logIdealSub_2 {κ : Type} [Fintype κ] (S : T.Sub (κ × D)) : logIdeal_4.T'.Sub κ :=
  if h : ∃ A, logIdeal_4.J κ A = S then h.choose else ⊥

end ClosedBasisPrimesIsoData

theorem logIdealEqVal [IsDedekindDomain O] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O) {P : Nat.Primes}
    (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hvalImpl : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal O), idealInProof_68.IsPrime → ((P : ℕ) : O) ∈ idealInProof_68 → idealInProof_68 ≠ 𝔓 → ε N ∈ idealInProof_68 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (hdetImpl : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ logIdeal_4 : ClosedBasisPrimesIsoData T ω P 𝔓 u f, logIdeal_4.val = val := by
  classical
  obtain ⟨isoInProof_2⟩ := spanIdentity_40 T ω f hf
  obtain ⟨B, hB⟩ := uIdentity_23 hT hε 𝔓 val hvalImpl hP hSubMemPow hε0 hu f hf hcard hdetImpl
  subst hB
  exact ⟨{ T' := NeTopOfLeNeTopAddNeTopTheory.closedInProof_24 hf isoInProof_2 B
           isoInProof := isoInProof_2.isoInProof
           iso := isoInProof_2.iso
           J := isoInProof_2.J
           subInProof_94 := isoInProof_2.subInProof_94
           hRelIdentity_3 := isoInProof_2.hRelIdentity_3
           carrierInProof_7 := NeTopOfLeNeTopAddNeTopTheory.hAEq_2
           castInProof_15 := fun _ => Iff.rfl
           powMemMul_3 := fun r => fun S hS => NeTopOfLeNeTopAddNeTopTheory.sIdentityEq_3 hS r
           castInProof_5 := isoInProof_2.castInProof_5
           matrixSub_13 := isoInProof_2.matrixSub_13
           matrixSub_4 := NeTopOfLeNeTopAddNeTopTheory.isoIdentity_3
           matrixSub_10 := NeTopOfLeNeTopAddNeTopTheory.isoIdentity_2
           hRelIdentity_4 := isoInProof_2.hRelIdentity_4
           iso_map := isoInProof_2.iso_map
           matrixSub_5 := isoInProof_2.matrixSub_5
           subInProof_101 := isoInProof_2.subInProof_101
           matrixInProof_159 := NeTopOfLeNeTopAddNeTopTheory.isoMemSublatticeSub
           matrixInProof_308 := NeTopOfLeNeTopAddNeTopTheory.sublatticeSubMembership_9
           powMembership_5 := fun r => fun t S hS => NeTopOfLeNeTopAddNeTopTheory.isoIdentity_4 r t hS
           matrixInProof_312 := fun r => fun t S hS S' hS' => NeTopOfLeNeTopAddNeTopTheory.isoIdentity_5 r t hS hS'
           matrixInProof_271 := NeTopOfLeNeTopAddNeTopTheory.isoBound
           val := val
           algebraMapInProof_8 := hvalImpl
           hOneIdentity_6 := hP
           scalar := fun a ha S hS => (isoInProof_2.J _).injective (by
             refine (NeTopOfLeNeTopAddNeTopTheory.isoIdentity_3 (a • (1 : Matrix _ _ O)) S).trans ?_
             change subInProof_36 T ω a (isoInProof_2.J _ S) = isoInProof_2.J _ (NeTopOfLeNeTopAddNeTopTheory.subInProof_43 isoInProof_2 (val a : ℝ) S)
             rw [NeTopOfLeNeTopAddNeTopTheory.sIdentityEq_3 hS]
             exact infMemSubringClosureEq hT hε 𝔓 val hvalImpl hP hSubMemPow hε0 B hu hS.1 (isoInProof_2.leIffLe S) hS.2 a ha) }, rfl⟩

theorem logIdealEqApp {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P)
    {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε) {𝔓 : Ideal O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : SubCondition T ω ε u) {f : ℕ} (logIdeal_4 : ClosedBasisPrimesIsoData T ω P 𝔓 u f) {Γ : Type} [Group Γ] (a : T.Action Γ) :
    ∃ a' : logIdeal_4.T'.Action Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ logIdeal_4.T'.C κ, logIdeal_4.J κ (a'.app g S) = a.app g (logIdeal_4.J κ S) :=
  appIdentity_47 hT hε hu ⟨logIdeal_4.T', logIdeal_4.J, logIdeal_4.subInProof_94, logIdeal_4.hRelIdentity_3, logIdeal_4.carrierInProof_7, logIdeal_4.castInProof_15, logIdeal_4.powMemMul_3, logIdeal_4.castInProof_5, logIdeal_4.matrixSub_13⟩ a

end ZeroFreeHalfPlane.Field
