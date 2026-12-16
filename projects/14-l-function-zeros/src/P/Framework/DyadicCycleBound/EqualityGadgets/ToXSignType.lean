module
public import P.Framework.DyadicCycleBound.EqualityGadgets.FailPerm

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G Bl matrixInProof_2 L Y X : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype matrixInProof_2] [Fintype L] [Fintype Y]
  {J z lo hi κ : ℕ}

def LogIdentityCondition (Y : Type) [Fintype Y] (fl : G → Equiv.Perm H) (toX : (H × L → F) → X) (t : X → ℤ) : Prop :=
  ∃ A : H → (L → F) → ((Bool × G) × Y → F) → SignType, ∀ y, t (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A v (fun l => y (v, l)) (fun p => u (evalEqZero_2 fl v p.1, p.2)) : ℤ)

lemma mvPolynomialEquivFinOfCardEqGt {Λ : Type} {M : ℕ} {i2Impl : DecidableEq H} {i3Impl : Fintype (H × G)}
    {i4Impl : DecidableEq (H × G)} {fl : G → Equiv.Perm H} {t : (H → Λ) → ℤ}
    (h : @SignTypeCondition H (H × G) _ i2Impl i3Impl i4Impl (fun _ => Λ) (fun p c => cond c (fl p.2 p.1) p.1) (fun _ => M) t)
    (hM : card Y = M) (hasDerivAtInProof : (L → F) → Λ) : LogIdentityCondition Y fl (fun y v => hasDerivAtInProof fun l => y (v, l)) t := by
  obtain rfl : i3Impl = instFintypeProd H G := Subsingleton.elim _ _
  obtain ⟨A, h1, h2⟩ := h
  have mvPolynomialInProof_12 : (Y → F) ≃ Fin (2 ^ M) := Fintype.equivFinOfCardEq (by simp [hM])
  refine ⟨fun v l w => A v (hasDerivAtInProof l) fun p => mvPolynomialInProof_12 fun q => w ((decide (p.1 ≠ v), p.2), q), fun y => ?_⟩
  rw [h2]
  symm
  convert Fintype.sum_equiv ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => mvPolynomialInProof_12)) _ _ fun u => ?_
  refine Finset.prod_congr rfl fun v _ => congrArg _ (h1 v _ _ _ fun ⟨a, g⟩ ⟨b, hb⟩ => ?_)
  show mvPolynomialInProof_12 _ = mvPolynomialInProof_12 _
  congr 2; funext q
  by_cases ha : a = v
  · simp [evalEqZero_2, ha]
  · cases b
    · exact absurd hb ha
    · simp only [Bool.cond_true] at hb
      subst hb
      simp [evalEqZero_2, ha]

lemma monoIdentity_6 (j : ℕ) (s : SignType) (a : ℤ) : mono j (s, a) = ((s : ℤ) : submoduleInProof_3) * mono j (1, a) := by
  rw [mono, mono, AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, zero_add]; simp
lemma monoEqSubmodule_3 (j : ℕ) (s : SignType) : mono j (s, 0) = ((s : ℤ) : submoduleInProof_3) := by
  rw [mono, AddMonoidAlgebra.intCast_def, Finsupp.single_zero]; rfl
def mulEqSubmonoid (p : Prop) : SignType := if p then 1 else 0
lemma monoIdentity_10 (j : ℕ) (p : Prop) : mono j (mulEqSubmonoid p, 0) = adjoinEqTop p := by
  rw [monoEqSubmodule_3, mulEqSubmonoid, adjoinEqTop]; split_ifs <;> simp
lemma extendInProof {α β γ : Type} (Q : γ → Prop) {f : α → β} {g : α → γ} {e : β → γ} (hg : ∀ a, Q (g a))
    (he : ∀ b, Q (e b)) (b : β) : Q (Function.extend f g e b) := by
  rw [Function.extend_def]; split_ifs; exacts [hg _, he _]

variable (B : FamElimInrDepNilData X J z) (lo hi) (I : X → Prop) (toX : (H × L → F) → X) (nm : BsImpl J z ↪ (matrixInProof_2 → F)) (v₀ : H)
  (A : Fin J → H → (L → F) → ((Bool × G) × Y → F) → SignType)

def signType_5 (u : (dualNumber ⊕ matrixInProof_2) ⊕ H × L → F) : SignType × ℤ :=
  if u (.inl fail) = 1 then Function.extend (encardLeB nm) (Sum.elim (fun _ => (1, 0)) fun o =>
    o.elim (mulEqSubmonoid (I (toX fun p => u (.inr p))), 0) fun d => B.signType lo hi d.1 d.2 (toX fun p => u (.inr p)))
    (fun _ => (0, 0)) fun k => u (.inl k) else (1, 0)
def signType_7 (v : H) (u : (dualNumber ⊕ matrixInProof_2) ⊕ L ⊕ (Bool × G) × Y → F) : SignType × ℤ :=
  Function.extend (encardLeB nm) (Sum.elim
    (fun j => (A j v (fun l => u (.inr (.inl l))) fun p => u (.inr (.inr p)), if v = v₀ then -B.h j else 0))
    fun _ => (mulEqSubmonoid (∀ p, u (.inr (.inr p)) = 0), 0)) (fun _ => (0, 0)) fun k => u (.inl k)

lemma signTypeLeD_2 {D : ℕ} (h1 : lo ≤ D) (h2 : hi + z ≤ D) (u) : |(signType_5 lo hi B I toX nm u).2| ≤ D := by
  unfold signType_5; split_ifs
  · refine extendInProof (fun q : SignType × ℤ => |q.2| ≤ D) ?_ (fun _ => by simp) _
    rintro (j | _ | ⟨c, k⟩)
    · simp
    · simp
    · have := k.2; fin_cases c <;> simp [FamElimInrDepNilData.signType] <;> rw [abs_le] <;> constructor <;> omega
  · simp
lemma signTypeLeD {D : ℕ} (h : ∀ j, |B.h j| ≤ D) (v u) : |(signType_7 B nm v₀ A v u).2| ≤ D := by
  refine extendInProof (fun q : SignType × ℤ => |q.2| ≤ D) ?_ (fun _ => by simp) _
  rintro (j | _)
  · dsimp only [Sum.elim_inl]; split_ifs
    · simpa using h j
    · simp
  · simp

def valInProof_6 (j : ℕ) : MatrixSubmoduleGoodFailData H G matrixInProof_2 L Y where
  TotalDegreeValuationSubringCondition_2 u := mono j (signType_5 lo hi B I toX nm u)
  artinLSeriesFilter v u := mono j (signType_7 B nm v₀ A v u)
  good c y h := by simp [signType_5, h, monoEqSubmodule_3]

variable (fl : G → Equiv.Perm H) (hA : ∀ j y, B.t j (toX y) =
    ∑ u : (H × G) × Y → F, ∏ v, (A j v (fun l => y (v, l)) (fun p => u (evalEqZero_2 fl v p.1, p.2)) : ℤ))

include hA in
lemma toXEqTerm (j : ℕ) (st : BsImpl J z) (y : H × L → F) :
    ∑ u, (valInProof_6 lo hi B I toX nm v₀ A j).detEqFromCols fl (encardLeB nm st) y u = B.term lo hi j I (toX y) st := by
  have hinj := encardBound nm
  rcases st with i | o
  · have hf : ¬ encardLeB nm (.inl i) fail = 1 := by rw [inlIff_3]; simp [maximalIdealMembership]
    simp only [MatrixSubmoduleGoodFailData.detEqFromCols, valInProof_6, signType_5, signType_7, Sum.elim_inl, Sum.elim_inr, hf, ↓reduceIte, hinj.extend_apply]
    rw [monoEqSubmodule_3]
    simp_rw [monoIdentity_6 _ (A i _ _ _)]
    simp_rw [Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single v₀ (fun v _ hvImpl => by simp [hvImpl, monoEqSubmodule_3]) (by simp)]
    simp [FamElimInrDepNilData.term, ← Finset.sum_mul, hA]
  · have hf : encardLeB nm (.inr o) fail = 1 := by rw [inlIff_3]; simp [maximalIdealMembership]
    simp only [MatrixSubmoduleGoodFailData.detEqFromCols, valInProof_6, signType_5, signType_7, Sum.elim_inl, Sum.elim_inr, hf, ↓reduceIte, hinj.extend_apply, monoIdentity_10]
    rw [← Finset.mul_sum]
    have h1 : ∑ u : (H × G) × Y → F, ∏ v, (adjoinEqTop (∀ p : (Bool × G) × Y, u (evalEqZero_2 fl v p.1, p.2) = 0) : submoduleInProof_3) = 1 := by
      simp_rw [prodIdentity]
      rw [sumIdentity_19 (p := True) (fun _ _ => trivial) fun _ => ⟨0, fun _ _ => rfl, fun u hu => ?_⟩, oneIdentity_4]
      funext ⟨⟨a, g⟩, w⟩
      exact hu a ((false, g), w)
    rw [h1, mul_one]
    rcases o with _ | d
    · exact monoIdentity_10 _ _
    · rfl

lemma toXEqZero (j : ℕ) {c : dualNumber ⊕ matrixInProof_2 → F} (hc : ¬ ∃ st, encardLeB nm st = c) (y : H × L → F) :
    ∑ u, (valInProof_6 lo hi B I toX nm v₀ A j).detEqFromCols fl c y u = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [MatrixSubmoduleGoodFailData.detEqFromCols, Finset.prod_eq_zero (Finset.mem_univ v₀), mul_zero]
  simp only [valInProof_6, signType_7, Sum.elim_inl]
  rw [Function.extend_apply' _ _ _ hc, monoEqSubmodule_3]; simp

include hA in
lemma toXIdentity (j : ℕ) (s : addMonoidAlgebra) (x : Bl → H × L → F) :
    (valInProof_6 lo hi B I toX nm v₀ A j).inlGt fl κ s x = B.matrixNeNatAbs lo hi j κ I (fun b => toX (x b)) s := by
  rw [MatrixSubmoduleGoodFailData.inlGt, matrixInProof_349 nm s _ fun b c hc => toXEqZero (hc := hc) ..]
  exact Finset.sum_congr rfl fun st _ => congrArg _ (Finset.prod_congr rfl fun b _ => toXEqTerm (hA := hA) ..)

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
