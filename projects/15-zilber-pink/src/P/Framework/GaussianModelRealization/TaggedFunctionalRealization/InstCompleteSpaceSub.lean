module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace EMetricSpaceEqOfEdistEqZeroTheory
variable {R : Type} [CommRing R] {M : CompleteMeasuredSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relBound_4 (A B C : M.toSubmoduleSystem.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by
  calc M.rel A C + M.rel C A ≤ (M.rel A B + M.rel B C) + (M.rel C B + M.rel B A) :=
        add_le_add (M.relBound_2 _ _ _) (M.relBound_2 _ _ _)
    _ = M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by ring

theorem aEqB_5 {A B : M.toSubmoduleSystem.Sub ι} (h : M.rel A B + M.rel B A = 0) : A = B := by
  obtain ⟨h1, h2⟩ := add_eq_zero.1 h
  exact le_antisymm (M.strict h1) (M.strict h2)

scoped instance instEMetricSpaceSub : EMetricSpace (M.toSubmoduleSystem.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by simp [M.rel_eq_zero_of_le le_rfl]
  edist_comm A B := add_comm _ _
  edist_triangle := relBound_4
  eq_of_edist_eq_zero := aEqB_5

theorem edistEqRel (A B : M.toSubmoduleSystem.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl

theorem relLeEdist (A B : M.toSubmoduleSystem.Sub ι) : M.rel A B ≤ edist A B := le_self_add

theorem relLeEdist_2 (A B : M.toSubmoduleSystem.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem filterIff {α : Type*} {l : Filter α} {A : α → M.toSubmoduleSystem.Sub ι} {B : M.toSubmoduleSystem.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  _root_.tendsto_iff_edist_tendsto_0

theorem continuousGtRel : Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι => M.rel p.1 p.2 := by
  refine _root_.continuous_of_le_add_edist 2 (by norm_num) fun p q => ?_
  have h1 : edist p.1 q.1 ≤ edist p q := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 : edist p.2 q.2 ≤ edist p q := Prod.edist_eq p q ▸ le_max_right _ _
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + (M.rel q.1 q.2 + M.rel q.2 p.2) :=
        (M.relBound_2 _ q.1 _).trans (by gcongr; exact M.relBound_2 _ _ _)
    _ ≤ edist p q + (M.rel q.1 q.2 + edist p q) := by
        gcongr
        exacts [(relLeEdist _ _).trans h1, (relLeEdist_2 _ _).trans h2]
    _ = M.rel q.1 q.2 + 2 * edist p q := by ring

theorem continuousInProof_21 {f : M.toSubmoduleSystem.Sub ι → M.toSubmoduleSystem.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) : Continuous f :=
  (LipschitzWith.of_edist_le fun A B => add_le_add (h A B) (h B A)).continuous

theorem continuousGt_6 {μ : Type} [Fintype μ]
    {f : M.toSubmoduleSystem.Sub ι → M.toSubmoduleSystem.Sub κ → M.toSubmoduleSystem.Sub μ}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub κ => f p.1 p.2 := by
  refine (show LipschitzWith 2 _ from fun p q => ?_).continuous
  have h1 : edist p.1 q.1 ≤ edist p q := Prod.edist_eq p q ▸ le_max_left _ _
  have h2 : edist p.2 q.2 ≤ edist p q := Prod.edist_eq p q ▸ le_max_right _ _
  calc edist (f p.1 p.2) (f q.1 q.2) ≤ edist p.1 q.1 + edist p.2 q.2 := by
        rw [edistEqRel, edistEqRel, edistEqRel]
        calc _ ≤ M.rel p.1 q.1 + M.rel p.2 q.2 + (M.rel q.1 p.1 + M.rel q.2 p.2) :=
              add_le_add (h _ _ _ _) (h _ _ _ _)
          _ = _ := by ring
    _ ≤ edist p q + edist p q := add_le_add h1 h2
    _ = (2 : NNReal) * edist p q := by rw [ENNReal.coe_ofNat, two_mul]

theorem continuousSubmoduleSystem (t : Matrix κ ι R) : Continuous (SubmoduleSystem.Sub.map (M := M.toSubmoduleSystem) t) :=
  continuousInProof_21 fun A B => M.relBound_5 t A B

theorem continuousSubmoduleSystem_2 (t : Matrix κ ι R) : Continuous (SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) t) :=
  continuousInProof_21 fun A B => M.relBound_8 t A B

theorem continuousGt_10 : Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι => p.1 ⊓ p.2 :=
  continuousGt_6 (f := fun A B => A ⊓ B) fun _ _ _ _ => M.relBound_15 _ _ _ _

theorem continuousGt_9 : Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι => p.1 ⊔ p.2 :=
  continuousGt_6 (f := fun A B => A ⊔ B) fun _ _ _ _ => M.relBound_9 _ _ _ _

theorem continuousGtDirectSumSubmodules : Continuous fun p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub κ => p.1.directSum p.2 :=
  continuousGt_6 (f := fun A B => A.directSum B) fun _ _ _ _ => (M.relIdentity_13 _ _ _ _).le

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toSubmoduleSystem.Sub ι} {S S' : M.toSubmoduleSystem.Sub ι}
  {B : α → M.toSubmoduleSystem.Sub κ} {T : M.toSubmoduleSystem.Sub κ}

theorem tendstoGtRel (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuousGtRel.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem tendstoGt_4 (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) :
    Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuousSubmoduleSystem t).tendsto S).comp h

theorem tendstoGtComapSubmodule (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).comap t) l (𝓝 (T.comap t)) :=
  ((continuousSubmoduleSystem_2 t).tendsto T).comp h

theorem tendstoGt_2 (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) :=
  (continuousGt_10.tendsto (S, S')).comp (h.prodMk_nhds h')

theorem tendstoGtDirectSumSubmodules (h : Tendsto A l (𝓝 S)) (h' : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (A x).directSum (B x)) l (𝓝 (S.directSum T)) :=
  by
    have hc := ((continuousGtDirectSumSubmodules (M := M) (ι := ι) (κ := κ)).tendsto (S, T)).comp
      (h.prodMk_nhds h')
    simp only [Function.comp_def] at hc
    exact hc
end Tendsto

theorem isClosedBound : IsClosed {p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι | p.1 ≤ p.2} := by
  have h : ∀ p : M.toSubmoduleSystem.Sub ι × M.toSubmoduleSystem.Sub ι, p.1 ≤ p.2 ↔ M.rel p.1 p.2 = 0 :=
    fun p => ⟨M.rel_eq_zero_of_le, M.strict⟩
  simp_rw [h]
  exact isClosed_eq continuousGtRel continuous_const

private theorem existsTendstoAtTop_4 {u : ℕ → M.toSubmoduleSystem.Sub ι} (hu : CauchySeq u) :
    ∃ E, Tendsto u atTop (𝓝 E) := by
  obtain ⟨E, hE⟩ := M.complete.existsLimSig u fun ε hε => by
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun m hm n hn => (relLeEdist _ _).trans (hN m hm n hn).le⟩
  exact ⟨E, filterIff.2 hE⟩

theorem existsTendstoAtTop (u : ℕ → M.toSubmoduleSystem.Sub ι) (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) :
    ∃ E, Tendsto u atTop (𝓝 E) :=
  existsTendstoAtTop_4 (cauchySeq_of_edist_le_of_tsum_ne_top _ (fun _ => le_rfl) h)

scoped instance instCompleteSpaceSub : CompleteSpace (M.toSubmoduleSystem.Sub ι) :=
  EMetric.complete_of_cauchySeq_tendsto fun _ hu => existsTendstoAtTop_4 hu
end EMetricSpaceEqOfEdistEqZeroTheory

end ArithmeticProofFramework
