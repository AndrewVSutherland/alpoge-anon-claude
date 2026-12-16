module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Sub

theorem iffSub_2 {f : M.subalgebraEnd} {A B : M.Sub ι} :
    A.subInProof_3 f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 := by
  rw [Sub.iffIffConst]
  refine ⟨fun h x hx => h (Sub.iffIffSub.2 ⟨x, hx, rfl⟩), fun h y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Sub.iffIffSub.1 hy
  exact h x hx

theorem lSupEq (f : M.subalgebraEnd) (A B : M.Sub ι) : (A ⊔ B).subInProof_3 f = A.subInProof_3 f ⊔ B.subInProof_3 f :=
  (Sub.galoisConnectionSub f).l_sup

theorem subEqBot_5 (f : M.subalgebraEnd) : (⊥ : M.Sub ι).subInProof_3 f = ⊥ :=
  (Sub.galoisConnectionSub f).l_bot

theorem smulMemLe (c : R) (f : M.subalgebraEnd) (A : M.Sub ι) : A.subInProof_3 (c • f) ≤ A.subInProof_3 f :=
  iffSub_2.2 fun x hx => (A.subInProof_3 f).1.smul_mem c (Sub.iffIffSub.2 ⟨x, hx, rfl⟩)

theorem negMemLeAntisymmEq (f : M.subalgebraEnd) (A : M.Sub ι) : A.subInProof_3 (-f) = A.subInProof_3 f := by
  refine le_antisymm ?_ (by simpa using smulMemLe (-1) (-f) A)
  simpa using smulMemLe (-1) f A

theorem sBound_3 (f g : M.subalgebraEnd) (A : M.Sub ι) :
    A.subInProof_3 (f - g) ≤ A.subInProof_3 f ⊔ A.subInProof_3 g := by
  simpa only [sub_eq_add_neg, negMemLeAntisymmEq] using Sub.addBound_11 f (-g) A

theorem sumLeB {J : Type*} {s : Finset J} {f : J → M.subalgebraEnd} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.subInProof_3 (f j) ≤ B) : A.subInProof_3 (∑ j ∈ s, f j) ≤ B := by
  refine Finset.sum_induction f (fun g => A.subInProof_3 g ≤ B)
    (fun a b ha hb => (Sub.addBound_11 _ _ _).trans (sup_le ha hb)) ?_ h
  simp [Sub.botIdentity]

theorem subBound_9 (f g : M.subalgebraEnd) :
    (⊤ : M.Sub ι).subInProof_3 (f * g) ≤ (⊤ : M.Sub ι).subInProof_3 f := by
  rw [Sub.mulIdentity_15]
  exact Sub.monotoneLLe f le_top

theorem subIff_8 {f : M.subalgebraEnd} : (⊤ : M.Sub Unit).subInProof_3 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ Sub.botIdentity _⟩
  have hw : (fun _ : Unit => f.1 w) ∈ ((⊤ : M.Sub Unit).subInProof_3 f).1 :=
    Sub.iffIffSub.2 ⟨fun _ => w, by simp, rfl⟩
  rw [h, Sub.subEqBot_3, Submodule.mem_bot] at hw
  exact congrFun hw ()

theorem aIdentity_30 (u : M.subalgebraEndˣ) (A : M.Sub ι) : (A.subInProof_3 u.1).subInProof_3 u⁻¹.1 = A := by
  rw [← Sub.mulIdentity_15, Units.inv_mul, Sub.aIdentity_4]

theorem aIdentity_40 (u : M.subalgebraEndˣ) (A : M.Sub ι) : (A.subInProof_3 u⁻¹.1).subInProof_3 u.1 = A := by
  rw [← Sub.mulIdentity_15, Units.mul_inv, Sub.aIdentity_4]

theorem subIff_15 {e : M.subalgebraEnd} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).subInProof_3 e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨fun hx => ?_, fun h => Sub.iffIffSub.2 ⟨x, by simp, funext h⟩⟩
  obtain ⟨y, -, rfl⟩ := Sub.iffIffSub.1 hx
  exact fun i => LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem subIffMul {e f : M.subalgebraEnd} (he : e * e = e) :
    (⊤ : M.Sub Unit).subInProof_3 f ≤ (⊤ : M.Sub Unit).subInProof_3 e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ subBound_9 e f⟩
  have hw := h (Sub.iffIffSub.2 ⟨fun _ : Unit => w, by simp, rfl⟩)
  exact (subIff_15 he).1 hw ()

theorem subIdentity_51 {e e' : M.subalgebraEnd} (he : e * e = e) (heImpl : e' * e' = e')
    (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).subInProof_3 e ⊓ (⊤ : M.Sub ι).subInProof_3 e' = (⊤ : M.Sub ι).subInProof_3 (e * e') := by
  refine le_antisymm (Sub.iffIffConst.2 fun x hx => ?_)
    (le_inf (subBound_9 e e') (by rw [h]; exact subBound_9 e' e))
  rw [Sub.subMatrixEq, Submodule.mem_inf, subIff_15 he, subIff_15 heImpl] at hx
  exact Sub.iffIffSub.2
    ⟨x, by simp, funext fun i => show e.1 (e'.1 (x i)) = x i by rw [hx.2, hx.1]⟩

theorem isComplSub {e : M.subalgebraEnd} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).subInProof_3 e) ((⊤ : M.Sub ι).subInProof_3 (1 - e)) := by
  refine ⟨disjoint_iff_inf_le.2 (Sub.iffIffConst.2 fun x hx => ?_),
    codisjoint_iff_le_sup.2 (Sub.iffIffConst.2 fun x _ => ?_)⟩
  · rw [Sub.subMatrixEq, Submodule.mem_inf, subIff_15 he,
      subIff_15 (IsIdempotentElem.one_sub he)] at hx
    rw [Sub.subEqBot_3, Submodule.mem_bot]
    exact funext fun i => by simpa [hx.1 i] using (hx.2 i).symm
  · rw [Sub.subMatrixEq_2]
    exact Submodule.mem_sup.2 ⟨_, Sub.iffIffSub.2 ⟨x, by simp, rfl⟩,
      _, Sub.iffIffSub.2 ⟨x, by simp, rfl⟩, funext fun i => by simp⟩

end Sub
end SubmoduleSystem

namespace FiniteMassSubmoduleSystem
open SubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

theorem valueNonneg_51 (f : M.toSubmoduleSystem.subalgebraEnd) (S : M.Sub ι) : rank (M := M) (S.subInProof_3 f) ≤ rank S := by
  linarith [subIdentity_6 f S, valueNonneg_5 (S ⊓ SubmoduleSystem.Sub.subInProof_18 f ⊥)]

theorem infLeInfRightSub (f : M.toSubmoduleSystem.subalgebraEnd) {S T : M.Sub ι} (h : T ≤ S) :
    rank (M := M) (S.subInProof_3 f) - rank (M := M) (T.subInProof_3 f) ≤ rank S - rank T := by
  linarith [subIdentity_6 f S, subIdentity_6 f T,
    strictMono_rank.monotone (inf_le_inf_right (SubmoduleSystem.Sub.subInProof_18 f ⊥) h)]

theorem subIdentity_11 {J : Sort*} (f : M.toSubmoduleSystem.subalgebraEnd) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).subInProof_3 f = ⨆ j, (A j).subInProof_3 f :=
  (SubmoduleSystem.Sub.galoisConnectionSub f).l_iSup

theorem addBound_38 (A B : M.Sub ι) : rank (A ⊔ B) ≤ rank A + rank B := by
  linarith [rank_sup_add_rank_inf A B, valueNonneg_5 (A ⊓ B)]

theorem addIdentity_64 {A B : M.Sub Unit} (h : IsCompl A B) : rank A + rank B = M.mass := by
  have := rank_sup_add_rank_inf A B
  rw [h.sup_eq_top, h.inf_eq_bot, rank_bot, add_zero] at this
  exact this.symm

theorem aLeB_4 {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => rank (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  have hle : rank (A ⊔ B) ≤ rank B := ge_of_tendsto (by simpa using hT.const_add (rank B)) (h.mono
    fun n hn => (strictMono_rank.monotone (sup_le hn le_sup_left)).trans (addBound_38 B (T n)))
  exact sup_eq_right.1
    (by_contra fun hNeInProof => not_le.2 (strictMono_rank (le_sup_right.lt_of_ne' hNeInProof)) hle)
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
